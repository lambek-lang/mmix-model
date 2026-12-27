// Native stdio for the single-process CLI. The Lean host owns permissions
// and direction transitions. Keep filenames and payloads byte-transparent.
#include <lean/lean.h>
#include <stdio.h>
#include <string.h>

static FILE *files[256];

static FILE *stream(uint8_t fd) {
    if (files[fd]) return files[fd];
    return fd == 0 ? stdin : fd == 1 ? stdout : fd == 2 ? stderr : NULL;
}

static lean_obj_res status(int64_t x) {
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)x));
}

lean_obj_res mmrun_close(uint8_t fd) {
    FILE *f = files[fd];
    files[fd] = NULL;
    return status(f && fclose(f) ? -1 : 0);
}

lean_obj_res mmrun_open(uint8_t fd, b_lean_obj_arg name, uint64_t mode) {
    static const char *modes[] = {"r", "w", "rb", "wb", "w+b"};
    char buf[FILENAME_MAX];
    size_t n = lean_sarray_size(name);
    if (mode > 4 || n >= sizeof buf) return status(-1);
    memcpy(buf, lean_sarray_cptr(name), n);
    buf[n] = 0;
    if (files[fd]) fclose(files[fd]);
    files[fd] = fopen(buf, modes[mode]);
    return status(files[fd] ? 0 : -1);
}

lean_obj_res mmrun_seek(uint8_t fd, uint64_t bits) {
    int64_t off = (int64_t)bits;
    if (off < INT32_MIN || off > INT32_MAX) return status(-1);
    return status(fseek(stream(fd), off < 0 ? off+1 : off, off < 0 ? SEEK_END : SEEK_SET) ? -1 : 0);
}

lean_obj_res mmrun_tell(uint8_t fd) {
    long pos = ftell(stream(fd));
    return status(pos < 0 ? -1 : (int64_t)(uint32_t)pos);
}

lean_obj_res mmrun_write(uint8_t fd, b_lean_obj_arg bytes, uint8_t flush) {
    FILE *f = stream(fd);
    size_t n = lean_sarray_size(bytes);
    if (fwrite(lean_sarray_cptr(bytes), 1, n, f) != n) return status(-1);
    if (flush) fflush(f);
    return status(0);
}

// MMIX-SIM stdin_chr uses a private 255-byte line buffer. EOF on the
// simulator's own stdin is fatal, unlike EOF on an opened file.
static int stdin_byte(void) {
    static char buf[256];
    static size_t next, end;
    if (next == end) {
        if (!fgets(buf, sizeof buf, stdin)) return EOF;
        next = 0;
        for (end = 0; end < 254 && buf[end] != '\n'; ++end) {}
        ++end;
    }
    return (unsigned char)buf[next++];
}

// width 0 reads a block. Widths 1 and 2 read one MMIX-IO line chunk.
lean_obj_res mmrun_read(uint8_t fd, uint32_t count, uint8_t width) {
    FILE *f = stream(fd);
    size_t cap = (size_t)count * (width == 2 ? 2 : 1);
    lean_object *a = lean_alloc_sarray(1, 0, cap+1);
    unsigned char *p = lean_sarray_cptr(a);
    size_t n = 0;
    if (f == stdin) {
        while (n < cap) {
            int c = stdin_byte();
            if (c == EOF) {
                lean_dec(a);
                return lean_io_result_mk_error(lean_mk_io_user_error(
                    lean_mk_string("End of file on standard input; use the -f option, not <")));
            }
            p[n++] = c;
            if (c == '\n' && (width == 1 || (width == 2 && n%2 == 0 && !p[n-2]))) break;
        }
    } else if (width == 0) {
        clearerr(f);
        n = fread(p, 1, cap, f);
        if (ferror(f)) goto failure;
    } else if (width == 1) {
        if (!fgets((char *)p, count+1, f)) goto failure;
        while (n < cap && (p[n] || !feof(f))) {
            if (p[n++] == '\n') break;
        }
    } else {
        while (n < cap) {
            if (fread(p+n, 1, 2, f) != 2) {
                if (!feof(f)) goto failure;
                break;
            }
            n += 2;
            if (!p[n-2] && p[n-1] == '\n') break;
        }
    }
    lean_sarray_set_size(a, n);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, a);
    return lean_io_result_mk_ok(some);
failure:
    lean_dec(a);
    return lean_io_result_mk_ok(lean_box(0));
}
