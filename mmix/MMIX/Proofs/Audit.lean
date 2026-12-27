import Lean

/-! Build-time check for a whole library. Run from an import-only driver
after importing all semantic modules. Audit itself imports Lean and belongs
to the checker, outside the executable model. -/
namespace MMIX.Audit
open Lean Elab Command

private def checkCoverage (lib : Name) : CommandElabM Unit := do
  let here ← getMainModule
  let root := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p)
    (← IO.FS.realPath (← getFileName))
  let folder := lib.components.foldl (fun p c => p / c.toString) root
  unless ← folder.isDir do throwError "Missing library directory {folder}"
  let mods := (← getEnv).header.moduleNames
  if ← (folder.withExtension "lean").pathExists then
    unless lib == here || mods.contains lib do throwError "{lib} is not imported"
  for file in ← folder.walkDir do
    if file.extension == some "lean" then
      let parts := (file.withExtension "").components.drop folder.components.length
      let mod := parts.foldl Name.mkStr lib
      unless mod == here || mods.contains mod do throwError "{mod} is not imported"

private def allowedRootsFor (lib : Name) : List Name :=
  match lib with
  | `MMIX => [`Init, `Std, `MMIX]
  | `MMIXWare => [`Init, `Std, `MMIX, `MMIXWare]
  | `MMIXDemo => [`Init, `Std, `MMIX, `MMIXWare, `MMIXDemo]
  | _ => [`Init, `Std, lib.getRoot]

-- Bound the depth of each body, including local functions, join points and case arms.
private def collectCallees : Nat → Compiler.LCNF.Code .pure → Array Name → Option (Array Name)
  | 0, _, _ => none
  | n + 1, .let d k, acc =>
    let acc := match d.value with
      | .const name .. => acc.push name
      | _ => acc
    collectCallees n k acc
  | n + 1, .fun d k, acc | n + 1, .jp d k, acc => do
    collectCallees n k (← collectCallees n d.value acc)
  | n + 1, .cases cs, acc =>
    cs.alts.foldlM (fun acc a => collectCallees n a.getCode acc) acc
  | _ + 1, .jmp .., acc | _ + 1, .return .., acc | _ + 1, .unreach .., acc => some acc

private def checkRuntimeQuot (defs : Array Name) : CommandElabM Nat := do
  -- A library body may first be reached as a callee of another root.
  let own := Std.HashSet.ofArray defs
  let mut seen : Std.HashSet Name := {}
  let mut bodies := 0
  for root in defs do
    let mut work := #[root]
    while h : work.size > 0 do
      let cur := work[work.size - 1]
      work := work.pop
      if seen.contains cur then continue
      seen := seen.insert cur
      let some base ← liftCoreM (Compiler.LCNF.getBaseDecl? cur) | continue
      match base.value with
      | .extern .. =>
        if own.contains cur then throwError "{cur} has an external LCNF body"
      | .code code =>
        if own.contains cur then bodies := bodies + 1
        let some callees := collectCallees 8192 code #[]
          | throwError "{root} exceeds the LCNF traversal bound (via {cur})"
        for callee in callees do
          if callee.getRoot == `Quot then throwError "{root} uses runtime Quot (via {cur})"
          unless seen.contains callee do work := work.push callee
  return bodies

private def checkReplacements (env : Environment) (idx : Nat) (mod : Name) :
    CommandElabM Unit := do
  let forbidden := [``externAttr, ``exportAttr, ``regularInitAttr, ``builtinInitAttr]
  for (ext, entries) in env.header.moduleData[idx]!.entries do
    if forbidden.contains ext && !entries.isEmpty then
      throwError "{mod} replaces compiled code via {ext}"
  for (decl, impl) in Compiler.implementedByAttr.ext.getModuleEntries env idx do
    unless (isCtorIdxCore? env decl).isSome && impl == Name.mkStr decl "_impl" &&
        (← findDeclarationRanges? impl).isNone do
      throwError "{mod} uses implemented_by ({decl} -> {impl})"

private def checkSafety (env : Environment) (c : ConstantInfo) : CommandElabM Unit := do
  -- Structural recursion produces a compiler-only partial _unsafe_rec.
  -- Require a checked recursive definition, never an opaque partial parent.
  if let some f := Compiler.isUnsafeRecName? c.name then
    unless (← findDeclarationRanges? c.name).isNone &&
        ((← getConstInfo f) matches .defnInfo _) &&
        (← liftCoreM (Meta.isRecursiveDefinition f)) do
      throwError "{c.name} has an unchecked partial implementation"
  else if c.isPartial then throwError "{c.name} is partial"
  if c.isUnsafe then
    unless c.name == Name.mkStr c.name.getPrefix "_impl" &&
        (isCtorIdxCore? env c.name.getPrefix).isSome &&
        (← findDeclarationRanges? c.name).isNone do
      throwError "{c.name} is unsafe"

-- Independent visited sets keep proof-only choice from masking a later
-- executable dependency on the same constant.
private def checkAxioms (roots : Array Name) (executable : Bool) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let kernel := env.checked.get
  let mut seen : Std.HashSet Name := {}
  for root in roots do
    let mut work := #[root]
    while h : work.size > 0 do
      let name := work[work.size - 1]
      work := work.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some c := kernel.find? name | throwError "{root} has missing dependency {name}"
      if c matches .axiomInfo _ then
        if (env.getModuleIdxFor? name).isSome && !(getOriginalConstKind? env name matches some .axiom) then
          throwError "{root} has unresolved dependency {name}"
        unless name == ``propext || name == ``Quot.sound || (!executable && name == ``Classical.choice) do
          throwError "{root} depends on forbidden axiom {name}"
      for dep in c.getUsedConstantsAsSet do
        unless seen.contains dep do work := work.push dep

private def checkImports (env : Environment) (allowedRoots : List Name)
    (mod : Name) (idx : Nat) : CommandElabM Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut work := env.header.moduleData[idx]!.imports.map (·.module)
  while h : work.size > 0 do
    let cur := work[work.size - 1]
    work := work.pop
    if seen.contains cur then continue
    seen := seen.insert cur
    if cur == `MMIX.Proofs.Audit then
      throwError "{mod} must not import MMIX.Proofs.Audit"
    unless allowedRoots.contains cur.getRoot do
      throwError "{mod} has forbidden import {cur}"
    if let some curIdx := env.getModuleIdx? cur then
      for imp in env.header.moduleData[curIdx]!.imports do
        unless seen.contains imp.module do work := work.push imp.module

def checkLibrary (lib : Name) : CommandElabM Unit := do
  checkCoverage lib
  let env ← getEnv
  let here ← getMainModule
  unless env.constants.map₂.isEmpty do
    throwError "{here} must be an import-only audit driver"
  let allowedRoots := allowedRootsFor lib
  let mut defs := #[]
  let mut proofs := #[]
  let mut total := 0
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    if mod.getRoot == `Mathlib then throwError "Forbidden import {mod}"
    unless lib.isPrefixOf mod do continue
    if mod != `MMIX.Proofs.Audit && mod != here then
      checkImports env allowedRoots mod idx
    checkReplacements env idx mod
    for c in env.header.moduleData[idx]!.constants do
      total := total + 1
      checkSafety env c
      let executable := mod != `MMIX.Proofs.Audit &&
        (c matches .defnInfo _ | .opaqueInfo _)
      if executable && isNoncomputable env c.name then
        throwError "{c.name} is noncomputable"
      if executable then defs := defs.push c.name
      else unless c.isUnsafe do proofs := proofs.push c.name
  if total == 0 then throwError "No declarations found under {lib}"
  let bodies ← checkRuntimeQuot defs
  checkAxioms defs true
  checkAxioms proofs false
  logInfo m!"{lib} audit passed for {total} declarations and {bodies} Quot-free LCNF .base bodies"

end MMIX.Audit
