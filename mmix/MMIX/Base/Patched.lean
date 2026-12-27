-- Trie representation adapted from X86/Base/Trie.lean
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import MMIX.Base.Bits

namespace MMIX

private inductive Trie (κ α : Type) where
  | leaf
  | node (key : κ) (val : α) (even odd : Trie κ α)

variable {κ α : Type} [DecidableEq κ]

private def Trie.get (base : α) (j : κ) : Trie κ α → Nat → α
  | .leaf, _ => base
  | .node k v l r, p =>
    if j = k then v
    else if p % 2 = 0 then get base j l (p / 2) else get base j r (p / 2)

private def Trie.set (j : κ) (v : α) : Trie κ α → Nat → Trie κ α
  | .leaf, _ => .node j v .leaf .leaf
  | .node k a l r, p =>
    if j = k then .node k v l r
    else if p % 2 = 0 then .node k a (set j v l (p / 2)) r
    else .node k a l (set j v r (p / 2))

private theorem Trie.get_set (base : α) (t : Trie κ α) (k j : κ) (a : α) (p q : Nat)
    (same : j = k → q = p) :
    get base j (set k a t p) q = if j = k then a else get base j t q := by
  fun_induction set k a t p generalizing q <;> by_cases h : j = k <;>
    simp_all [get]

/-- Paths spread keys by low hash bits. Equality at each node resolves
collisions even when two keys have identical hashes. -/
structure Patched (κ α : Type) where
  private base : α
  private changes : Trie κ α

namespace Patched

def empty (base : α) : Patched κ α := ⟨base, .leaf⟩

variable [Hashable κ]

private def path (k : κ) : Nat := (hash k).toNat % 2 ^ 62

def get (t : Patched κ α) (k : κ) : α := t.changes.get t.base k (path k)

def set (t : Patched κ α) (k : κ) (v : α) : Patched κ α :=
  ⟨t.base, t.changes.set k v (path k)⟩

theorem get_set (t : Patched κ α) (k j : κ) (v : α) :
    (t.set k v).get j = if j = k then v else t.get j :=
  Trie.get_set _ _ _ _ _ _ _ (congrArg path)

end Patched

structure Mem where
  private data : Patched UInt64 UInt8

namespace Mem

def empty : Mem := ⟨.empty 0⟩
def get (m : Mem) (a : UInt64) : UInt8 := m.data.get a
def set (m : Mem) (a : UInt64) (v : UInt8) : Mem := ⟨m.data.set a v⟩
def Equiv (m n : Mem) : Prop := ∀ a, m.get a = n.get a

@[simp] theorem get_empty (a : UInt64) : empty.get a = 0 := rfl

theorem get_set (m : Mem) (a b : UInt64) (v : UInt8) :
    (m.set a v).get b = if b = a then v else m.get b :=
  Patched.get_set _ _ _ _

def readBytes (m : Mem) (a : UInt64) : Nat → List UInt8
  | 0 => []
  | n + 1 => m.get a :: readBytes m (a + 1) n

def writeBytes (m : Mem) (a : UInt64) : List UInt8 → Mem
  | [] => m
  | v :: vs => writeBytes (m.set a v) (a + 1) vs

/-- Raw accesses start at exactly a. The instruction handler is responsible
for alignment and segment checks. Addresses here are modulo 2^64. -/
def readBE (m : Mem) (w : Width) (a : UInt64) : UInt64 :=
  decodeBE (m.readBytes a w.byteWidth)

def writeBE (m : Mem) (w : Width) (a v : UInt64) : Mem :=
  m.writeBytes a (encodeBE w v)

private theorem next (a : UInt64) (i : Nat) :
    a + 1 + UInt64.ofNat i = a + UInt64.ofNat (i + 1) := by
  rw [UInt64.add_assoc, Nat.add_comm i, UInt64.ofNat_add]
  rfl

theorem write_preserves_outside (m : Mem) (a b : UInt64) (bs : List UInt8)
    (h : ∀ i < bs.length, b ≠ a + UInt64.ofNat i) :
    (m.writeBytes a bs).get b = m.get b := by
  induction bs generalizing m a with
  | nil => rfl
  | cons v vs ih =>
    rw [writeBytes, ih, get_set, ite_eq_right]
    · simpa using h 0 (by simp)
    · intro i hi
      rw [next]
      exact h (i + 1) (Nat.succ_lt_succ hi)

theorem readBytes_writeBytes (m : Mem) (a : UInt64) (bs : List UInt8)
    (h : bs.length ≤ 2 ^ 64) :
    (m.writeBytes a bs).readBytes a bs.length = bs := by
  induction bs generalizing m a with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at h
    rw [writeBytes, List.length_cons, readBytes, ih _ _ (by omega),
      write_preserves_outside, get_set, ite_eq_left rfl]
    intro i hi heq
    rw [next] at heq
    have hz : (0 : UInt64) = UInt64.ofNat (i + 1) :=
      (UInt64.add_right_inj a).mp (by simpa using heq)
    have := congrArg UInt64.toNat hz
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    change 0 = i + 1 at this
    omega

@[simp] theorem readBE_writeBE (m : Mem) (w : Width) (a v : UInt64) :
    (m.writeBE w a v).readBE w a = zeroExtend w v := by
  have h : (encodeBE w v).length ≤ 2 ^ 64 := by
    rw [encodeBE_length]
    cases w <;> decide
  unfold readBE writeBE
  rw [← encodeBE_length w v, readBytes_writeBytes _ _ _ h, decodeBE_encodeBE]

theorem writeBE_preserves_disjoint (m : Mem) (w r : Width) (a b v : UInt64)
    (h : ∀ i < r.byteWidth, ∀ j < w.byteWidth, b + UInt64.ofNat i ≠ a + UInt64.ofNat j) :
    (m.writeBE w a v).readBE r b = m.readBE r b := by
  unfold readBE writeBE
  apply congrArg decodeBE
  generalize r.byteWidth = n at *
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [readBytes, readBytes, write_preserves_outside, ih]
    · intro i hi
      rw [next]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    · rw [encodeBE_length]
      simpa using h 0 (Nat.zero_lt_succ _)

end Mem
end MMIX
