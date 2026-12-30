/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Compile-Time Object-Atom Reification (`ProofLib.Object.ReifyAtom`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, meta elaborator).
- **Purpose & Key Exports**:
  - `AtomSep.ObjLink.unfoldAtomIds`: recursively replaces constant references whose names end with
    `"AtomId"` or contain `"_includeBytes"` / `"_reifyBytes"` / `"_relocs_chunk_"` by their
    definition bodies in a given `Environment`.
  - `AtomSep.ObjLink.proveConcreteBytesEq?`, `AtomSep.ObjLink.proveConcreteBytesLen?`: bounded-depth
    (`≤ 128` kernel recursion depth, `O(log k)` balanced append trees) proof builders for concrete
    `List (BitVec 8)` equalities and lengths across raw `List.cons`, `IncludeBytes.cons16`,
    `AtomSep.ObjLink.cons16`, `*_includeBytes*` chains, and `reify_gen_atom%` balanced trees.
  - `prove_bytes_eq`, `prove_bytes_len`, `prove_atom_eq`: user-facing tactics discharging concrete
    byte-list equalities, concrete byte-list lengths (including `atom.bytes.length = atom.size`),
    and `CodeAtom` / `ObjDataAtom` equalities at default `maxRecDepth` (`512`).
  - `reify_gen_atom% "<Full.Decl.Name>"`: term elaborator that copies the definition body of a
    `meta import`ed generated `CodeAtom` or `ObjDataAtom` (unfolding any `*AtomId` and
    `*_relocs_chunk_*` helper constants) without `public import`ing the generated atom table, while
    re-chunking concrete `bytes : List (BitVec 8)` payloads into balanced `List.append` trees of
    inline `≤ 128`-byte `cons16` blocks (zero auxiliary definitions) so large atoms compile at
    default `maxRecDepth` (`512`) with low LCNF/IR time and full `rfl` definitional equality.
-/

set_option autoImplicit false

public meta section

namespace AtomSep.ObjLink

open Lean Meta Elab Term Tactic

/-- Parse a dot-separated fully qualified Lean declaration name (e.g. `"Alpha.fooAtom"`). -/
private def parseDotName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

/-- Maximum byte count per chunk block emitted by `reify_gen_atom%`.
    At 128 bytes (8 `cons16` calls), both LCNF/IR depth and chunk-wise kernel `rfl`
    verification stay far below default `maxRecDepth` (`512`). -/
def reifyChunkSize : Nat := 128

/-- Shared `BitVec 8` `Expr` constants for byte values `0..255` so emitted chunks share DAG nodes. -/
private def bv8Exprs : Array Expr :=
  let ofNat := mkApp (mkConst ``BitVec.ofNat) (mkNatLit 8)
  (Array.range 256).map fun b => mkApp ofNat (mkNatLit b)

/-- Recursively replace constant references in `e` whose names end with `"AtomId"` or contain
    `"_includeBytes"` / `"_reifyBytes"` / `"_relocs_chunk_"` by their definition bodies in `env`,
    bounded by `fuel`. -/
private def unfoldAtomIdsAux : Nat → Environment → Expr → Expr
  | 0, _, e => e
  | fuel + 1, env, e =>
    e.replace fun sub =>
      match sub with
      | .const nm lvls =>
        let s := nm.toString
        if s.endsWith "AtomId" || (s.splitOn "_includeBytes").length > 1 ||
            (s.splitOn "_reifyBytes").length > 1 ||
            (s.splitOn "_relocs_chunk_").length > 1 then
          match env.find? nm with
          | some (.defnInfo info) =>
            some (unfoldAtomIdsAux fuel env (info.value.instantiateLevelParams info.levelParams lvls))
          | _ => none
        else
          none
      | _ => none

/-- Recursively replace every constant reference in `e` whose name ends with `"AtomId"` or
    contains `"_includeBytes"` / `"_reifyBytes"` / `"_relocs_chunk_"` by its definition body in
    `env` (bounded by `fuel`, default `64`), leaving all other subexpressions unchanged. -/
def unfoldAtomIds (env : Environment) (e : Expr) (fuel : Nat := 64) : Expr :=
  unfoldAtomIdsAux fuel env e

/-- Decode a concrete `Nat` literal expression (`Expr.lit (.natVal n)`, `OfNat.ofNat Nat n _`, `Nat.zero`). -/
private def decodeNatLit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ =>
    match ec.getAppFnArgs with
    | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
    | _ => none

/-- Decode a concrete `BitVec 8` literal expression (`BitVec.ofNat 8 n`, `OfNat.ofNat`,
    `BitVec.ofFin (Fin.mk n _)`). -/
private def decodeBv8Lit? (e : Expr) : Option UInt8 :=
  let ec := e.cleanupAnnotations
  match ec.getAppFnArgs with
  | (``BitVec.ofNat, #[_, nExpr]) =>
    (decodeNatLit? nExpr).map fun n => (n % 256).toUInt8
  | (``OfNat.ofNat, #[_, nExpr, _]) =>
    (decodeNatLit? nExpr).map fun n => (n % 256).toUInt8
  | (``BitVec.ofFin, #[_, finExpr]) =>
    match finExpr.cleanupAnnotations.getAppFnArgs with
    | (``Fin.mk, #[_, nExpr, _]) => (decodeNatLit? nExpr).map fun n => (n % 256).toUInt8
    | _ => none
  | _ => none

/-- Return the constructor argument index of the `bytes : List (BitVec 8)` field for known
    object-atom constructors (`CodeAtom.mk`, `ObjDataAtom.mk`, `CodeAtomFor.mk`, `ObjDataAtomFor.mk`). -/
def atomBytesArgIdx? (ctorNm : Name) (numArgs : Nat) : Option Nat :=
  if ctorNm == `AtomSep.ObjLink.CodeAtom.mk && numArgs == 5 then some 3
  else if ctorNm == `AtomSep.ObjLink.ObjDataAtom.mk && numArgs == 7 then some 5
  else if ctorNm == `AtomSep.ObjLink.CodeAtomFor.mk && numArgs == 6 then some 4
  else if ctorNm == `AtomSep.ObjLink.ObjDataAtomFor.mk && numArgs == 8 then some 6
  else none

/-- Unfold an object-atom expression (constant alias chain) to its constructor application. -/
def unfoldAtomToCtor (env : Environment) (e : Expr) (fuel : Nat := 16) : Expr :=
  match fuel with
  | 0 => e.cleanupAnnotations
  | fuel + 1 =>
    let ec := e.cleanupAnnotations
    let (fn, args) := ec.getAppFnArgs
    if (atomBytesArgIdx? fn args.size).isSome then
      ec
    else
      match ec with
      | .const nm lvls =>
        match env.find? nm with
        | some (.defnInfo info) =>
          unfoldAtomToCtor env (info.value.instantiateLevelParams info.levelParams lvls) fuel
        | _ => ec
      | _ => ec

/-- Unwrap outer transparent constant aliases and object-atom `.bytes` projections on a
    `List (BitVec 8)` expression without unfolding `*_includeBytes*` / `*_reifyBytes*` chunks. -/
private def unwrapBytesHead (env : Environment) (e : Expr) (fuel : Nat := 16) : Expr :=
  match fuel with
  | 0 => e.cleanupAnnotations
  | fuel + 1 =>
    let ec := e.cleanupAnnotations
    match ec with
    | .proj _ idx s =>
      let unfolded := unfoldAtomToCtor env s
      let (ctor, fArgs) := unfolded.getAppFnArgs
      if let some bytesIdx := atomBytesArgIdx? ctor fArgs.size then
        let paramCount :=
          if ctor == `AtomSep.ObjLink.CodeAtomFor.mk || ctor == `AtomSep.ObjLink.ObjDataAtomFor.mk
          then 1 else 0
        if paramCount + idx == bytesIdx then
          unwrapBytesHead env fArgs[bytesIdx]! fuel
        else
          ec
      else if idx < fArgs.size then
        unwrapBytesHead env fArgs[idx]! fuel
      else
        ec
    | .const nm lvls =>
      let s := nm.toString
      if nm == ``List.nil ||
          (s.splitOn "_includeBytes").length > 1 ||
          (s.splitOn "_reifyBytes").length > 1 then
        ec
      else
        match env.find? nm with
        | some (.defnInfo info) =>
          unwrapBytesHead env (info.value.instantiateLevelParams info.levelParams lvls) fuel
        | _ => ec
    | _ =>
      match ec.getAppFnArgs with
      | (`AtomSep.ObjLink.CodeAtom.bytes, #[a])
      | (`AtomSep.ObjLink.ObjDataAtom.bytes, #[a])
      | (`AtomSep.ObjLink.CodeAtomFor.bytes, #[_, a])
      | (`AtomSep.ObjLink.ObjDataAtomFor.bytes, #[_, a]) =>
        let unfolded := unfoldAtomToCtor env a
        let (ctor, fArgs) := unfolded.getAppFnArgs
        if let some bytesIdx := atomBytesArgIdx? ctor fArgs.size then
          unwrapBytesHead env fArgs[bytesIdx]! fuel
        else
          ec
      | _ => ec

/-- Iteratively extract a concrete `ByteArray` from a `List (BitVec 8)` expression composed of
    `List.nil`, `List.cons`, `AsmCore.IncludeBytes.cons16`, `AtomSep.ObjLink.cons16`,
    `List.append` / `HAppend.hAppend`, `List.flatten`, and `*_includeBytes*` / `*_reifyBytes*`
    helper definitions (zero recursion depth, so arbitrarily large byte lists never overflow the
    stack). Returns `none` if any non-literal subterm is encountered. -/
def extractConcreteBytes? (env : Environment) (e : Expr) : Option ByteArray := Id.run do
  let mut out : ByteArray := ByteArray.empty
  let mut work : Array Expr := #[e]
  let mut steps : Nat := 0
  let maxSteps : Nat := 4_000_000
  while !work.isEmpty do
    steps := steps + 1
    if steps > maxSteps then return none
    let cur := work.back!.cleanupAnnotations
    work := work.pop
    let cur :=
      match cur with
      | .proj .. => unwrapBytesHead env cur
      | .const nm _ =>
        let s := nm.toString
        if (s.splitOn "_includeBytes").length > 1 || (s.splitOn "_reifyBytes").length > 1 then
          cur
        else
          unwrapBytesHead env cur
      | _ =>
        match cur.getAppFnArgs with
        | (`AtomSep.ObjLink.CodeAtom.bytes, _)
        | (`AtomSep.ObjLink.ObjDataAtom.bytes, _)
        | (`AtomSep.ObjLink.CodeAtomFor.bytes, _)
        | (`AtomSep.ObjLink.ObjDataAtomFor.bytes, _) => unwrapBytesHead env cur
        | _ => cur
    match cur with
    | .const nm lvls =>
      let s := nm.toString
      if (s.splitOn "_includeBytes").length > 1 || (s.splitOn "_reifyBytes").length > 1 then
        match env.find? nm with
        | some (.defnInfo info) =>
          work := work.push (info.value.instantiateLevelParams info.levelParams lvls)
        | _ => return none
      else
        return none
    | _ =>
      match cur.getAppFnArgs with
      | (``List.nil, #[_]) => pure ()
      | (``List.cons, #[_, bExpr, rest]) =>
        match decodeBv8Lit? bExpr with
        | some b =>
          out := out.push b
          work := work.push rest
        | none => return none
      | (`AsmCore.IncludeBytes.cons16, args) | (`AtomSep.ObjLink.cons16, args) =>
        if args.size != 17 then return none
        for j in [0:16] do
          match decodeBv8Lit? args[j]! with
          | some b => out := out.push b
          | none => return none
        work := work.push args[16]!
      | (``List.append, #[_, a, b]) =>
        work := work.push b
        work := work.push a
      | (``HAppend.hAppend, #[_, _, _, _, a, b]) =>
        work := work.push b
        work := work.push a
      | (``List.flatten, #[_, xss]) =>
        -- Unroll the outer list of chunks and push them in reverse order so the first chunk runs first.
        let mut chunks : Array Expr := #[]
        let mut xs := xss.cleanupAnnotations
        let mut ok := true
        while ok do
          match xs.getAppFnArgs with
          | (``List.nil, #[_]) => break
          | (``List.cons, #[_, hd, tl]) =>
            chunks := chunks.push hd
            xs := tl.cleanupAnnotations
          | _ => ok := false
        if !ok then return none
        for k in [0:chunks.size] do
          work := work.push chunks[chunks.size - 1 - k]!
      | _ => return none
  return some out

/-- Build `cons16`-packed `List (BitVec 8)` expression prepending `bs` onto `tail`. -/
private def toCons16TailExpr (cons16Name? : Option Name) (bs : ByteArray) (tail : Expr) : Expr :=
  Id.run do
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let cons := mkApp (mkConst ``List.cons [Level.zero]) bv8
    match cons16Name? with
    | none =>
      let mut acc := tail
      for i in [0:bs.size] do
        let b := (bs.get! (bs.size - 1 - i)).toNat
        acc := mkApp2 cons bv8Exprs[b]! acc
      return acc
    | some c16Nm =>
      let c16 := Lean.mkConst c16Nm
      let rem := bs.size % 16
      let mut acc := tail
      for k in [0:rem] do
        let b := (bs.get! (bs.size - 1 - k)).toNat
        acc := mkApp2 cons bv8Exprs[b]! acc
      let mut pos := bs.size - rem
      for _ in [0 : bs.size / 16] do
        pos := pos - 16
        let mut f := c16
        for j in [0:16] do
          let b := (bs.get! (pos + j)).toNat
          f := mkApp f bv8Exprs[b]!
        acc := mkApp f acc
      return acc

/-- Build a balanced binary `List.append` tree over a non-empty array of `List (BitVec 8)` expressions. -/
private partial def mkBalancedListAppend (bv8 : Expr) (xs : Array Expr) (lo hi : Nat) : Expr :=
  if lo + 1 ≥ hi then
    xs[lo]!
  else
    let mid := (lo + hi) / 2
    let l := mkBalancedListAppend bv8 xs lo mid
    let r := mkBalancedListAppend bv8 xs mid hi
    mkApp3 (mkConst ``List.append [Level.zero]) bv8 l r

/-- Emit a `ByteArray` as a balanced `List.append` tree of inline `≤ 128`-byte `cons16` blocks
    (zero extra `addAndCompile` auxiliary definitions), so:
    1. Large computable atoms (`4,000–20,000+` bytes) have AST depth `≤ 22 + ⌈log₂(N / 128)⌉`
       (`≤ 8 + ⌈log₂(N / 128)⌉` when 16-byte aligned), compiling cleanly at default `maxRecDepth`
       (`512`) with zero overrides.
    2. `noncomputable def` atoms incur `0 ms` LCNF/IR compilation and zero compiled chunk bloat.
    3. Every emitted term remains 100% definitionally (`rfl`) equal to the original byte list. -/
private def elabChunkedReifyBytes (bs : ByteArray) : TermElabM Expr := do
  let curEnv ← getEnv
  let cons16Name? : Option Name :=
    if curEnv.contains `AtomSep.ObjLink.cons16 then some `AtomSep.ObjLink.cons16
    else if curEnv.contains `AsmCore.IncludeBytes.cons16 then some `AsmCore.IncludeBytes.cons16
    else none
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let nilExpr := mkApp (mkConst ``List.nil [Level.zero]) bv8
  let chunk := match cons16Name? with
    | some _ => reifyChunkSize
    | none => 128
  if bs.size ≤ chunk then
    return toCons16TailExpr cons16Name? bs nilExpr
  let numChunks := (bs.size + chunk - 1) / chunk
  let mut chunks : Array Expr := Array.mkEmpty numChunks
  for k in [0 : numChunks] do
    let slice := bs.extract (k * chunk) (Nat.min bs.size ((k + 1) * chunk))
    chunks := chunks.push (toCons16TailExpr cons16Name? slice nilExpr)
  return mkBalancedListAppend bv8 chunks 0 chunks.size

/-- Flatten a `List.append` tree of `List (BitVec 8)` chunks into a right-associated `List.append`
    chain using `list_append_flat_node` / `list_append_flat_last` (zero list-element unfolding). -/
private partial def flattenAppendTreeAux (bv8 listBv8 : Expr) (e : Expr) (acc? : Option Expr) :
    Expr × Expr :=
  let ec := e.cleanupAnnotations
  match ec.getAppFnArgs with
  | (``List.append, #[_, a, b]) =>
    match acc? with
    | some acc =>
      let (mid, hb) := flattenAppendTreeAux bv8 listBv8 b (some acc)
      let (out, ha) := flattenAppendTreeAux bv8 listBv8 a (some mid)
      let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_append_flat_node)
        #[bv8, a, b, acc, mid, out, hb, ha]
      (out, prf)
    | none =>
      let (mid, hb) := flattenAppendTreeAux bv8 listBv8 b none
      let (out, ha) := flattenAppendTreeAux bv8 listBv8 a (some mid)
      let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_append_flat_last)
        #[bv8, a, b, mid, out, hb, ha]
      (out, prf)
  | _ =>
    match acc? with
    | some acc =>
      let out := mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 ec acc
      (out, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 out)
    | none =>
      (ec, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 ec)

/-- Check whether `bExpr` is syntactically identical to the canonical `bv8Exprs[b]` literal. -/
private def isCanonBv8Expr (bExpr : Expr) : Bool :=
  match decodeBv8Lit? bExpr with
  | some b => bExpr == bv8Exprs[b.toNat]!
  | none => false

/-- Collect the leaves of a `List.append` tree left-to-right, matching `flattenAppendTreeAux`. -/
private partial def collectAppendLeaves (e : Expr) (acc : Array Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  match ec.getAppFnArgs with
  | (``List.append, #[_, a, b]) =>
    collectAppendLeaves b (collectAppendLeaves a acc)
  | _ => acc.push ec

/-- Check whether `leaf` matches the exact syntax produced by
    `toCons16TailExpr (some cons16Name) slice nilExpr`:
    - non-last leaves (`isLast = false`): exactly `reifyChunkSize` bytes (`reifyChunkSize / 16`
      nested `cons16Name` applications, zero `List.cons`, ending in `nilExpr`),
    - last leaf (`isLast = true`): `1 ≤ n ≤ reifyChunkSize` bytes (or `0` only when `allowEmpty`)
      formatted as `n / 16` `cons16Name` applications followed by `n % 16` (`< 16`) `List.cons`
      applications ending in `nilExpr`.
    Every byte argument must match `bv8Exprs[b]!` and every `List.cons`/`List.nil` type argument
    must match `bv8`, guaranteeing syntactic equality with `sliceSpineToCanon?` output. -/
private def isCanonLeaf (bv8 nilExpr : Expr) (cons16Name : Name) (isLast allowEmpty : Bool)
    (leaf : Expr) : Bool := Id.run do
  let mut cur := leaf
  let mut cons16Count : Nat := 0
  let maxCons16 := reifyChunkSize / 16
  while cons16Count < maxCons16 do
    match cur.getAppFnArgs with
    | (nm, args) =>
      if nm == cons16Name && args.size == 17 then
        if !(args.extract 0 16).all isCanonBv8Expr then
          return false
        cons16Count := cons16Count + 1
        cur := args[16]!
      else
        break
  if !isLast then
    return cons16Count == maxCons16 && cur == nilExpr
  let mut remCount : Nat := 0
  while remCount < 15 do
    match cur.getAppFnArgs with
    | (``List.cons, #[ty, bExpr, rest]) =>
      if ty != bv8 || !isCanonBv8Expr bExpr then
        return false
      remCount := remCount + 1
      cur := rest
    | _ => break
  if cur != nilExpr then
    return false
  let totalBytes := cons16Count * 16 + remCount
  if totalBytes == 0 then
    return allowEmpty
  else
    return decide (totalBytes ≤ reifyChunkSize)

/-- Check whether `e` is a `List.append` tree whose leaves match exact `reify_gen_atom%` canonical
    chunking (all non-last leaves exactly `reifyChunkSize` bytes of `cons16Name`, final leaf
    `≤ reifyChunkSize` bytes in exact `toCons16TailExpr` form using `bv8Exprs`). -/
private def isCanonAppendTree (bv8 nilExpr : Expr) (cons16Name : Name) (e : Expr) : Bool := Id.run do
  let leaves := collectAppendLeaves e #[]
  if leaves.isEmpty then
    return false
  let lastIdx := leaves.size - 1
  let allowEmpty := leaves.size == 1
  for i in [0 : leaves.size] do
    if !isCanonLeaf bv8 nilExpr cons16Name (i == lastIdx) allowEmpty leaves[i]! then
      return false
  return true

/-- Type of `cons16` (`BitVec 8 → ... → List (BitVec 8) → List (BitVec 8)`). -/
private def mkCons16FnTy (bv8 listBv8 : Expr) : Expr := Id.run do
  let mut ty := mkForall `rest .default listBv8 listBv8
  for _ in [0:16] do
    ty := mkForall `b .default bv8 ty
  return ty

/-- Placeholder `FVar` abstracted into a single top-level `let hcInc : IncludeBytes.cons16 = cons16 := rfl`
    so the kernel checks the definitional equality between the two `cons16` definitions once per proof. -/
private def hcIncPlaceholder : Expr := mkFVar ⟨`_reifyAtom_hcInc⟩

/-- Wrap `prf` in a single top-level `let` binding for `hcIncPlaceholder` whenever `usedInc` is true. -/
private def wrapHcIncLet (bv8 listBv8 : Expr) (usedInc : Bool) (prf : Expr) : Expr :=
  if !usedInc then prf
  else
    let c16Ty := mkCons16FnTy bv8 listBv8
    let incC16 := Lean.mkConst `AsmCore.IncludeBytes.cons16
    let objC16 := Lean.mkConst `AtomSep.ObjLink.cons16
    let eqTy := mkApp3 (Lean.mkConst ``Eq [Level.one]) c16Ty incC16 objC16
    let eqVal := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) c16Ty objC16
    Expr.letE `_hcInc eqTy eqVal (prf.abstract #[hcIncPlaceholder]) false

/-- Fold sliced 128-byte canonical steps into a balanced binary `List.append` tree matching
    `mkBalancedListAppend`, keeping both expression depth and proof depth `O(log k)` (`≤ 20` even
    at multi-megabyte sizes).
    Each entry in `steps` is `(stepCur, stepCanon, stepNext, hStep)` where:
    - for `idx + 1 == steps.size`: `hStep : stepCur = stepCanon`,
    - for `idx + 1 < steps.size`: `hStep : stepCur = stepCanon ++ stepNext`. -/
private partial def buildBalancedSteps (bv8 listBv8 : Expr) (steps : Array (Expr × Expr × Expr × Expr))
    (lo hi : Nat) : Expr × Expr :=
  if lo + 1 ≥ hi then
    let (_, stepCanon, _, hStep) := steps[lo]!
    (stepCanon, hStep)
  else
    let mid := (lo + hi) / 2
    let (treeL, hL) := buildBalancedSteps bv8 listBv8 steps lo mid
    let (treeR, hR) := buildBalancedSteps bv8 listBv8 steps mid hi
    let stepCur := steps[lo]!.1
    let midCur := steps[mid]!.1
    let out := mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 treeL treeR
    if hi ≥ steps.size then
      let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_append_step)
        #[bv8, stepCur, treeL, midCur, treeR, hL, hR]
      (out, prf)
    else
      let hiCur := steps[hi]!.1
      let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_append_split)
        #[bv8, stepCur, treeL, midCur, treeR, hiCur, hL, hR]
      (out, prf)

/-- Peel a spine-structured concrete `List (BitVec 8)` expression (raw `List.cons`,
    `IncludeBytes.cons16`, `AtomSep.ObjLink.cons16`, and `*_includeBytes*`/`*_reifyBytes*`
    chunk defs, as well as outer transparent defs or `atom.bytes` projections) into 128-byte
    canonical `cons16Name` blocks joined in a balanced binary `List.append` tree matching
    `reify_gen_atom%`, proving `e = canonTree` with zero kernel `cons16`/`List.append` unfolding
    on `cons16`-chunked inputs and `O(log k)` proof depth. -/
private def sliceSpineToCanon? (env : Environment) (cons16Name : Name) (e : Expr) :
    Option (Expr × Expr) := Id.run do
  let bv8 := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (Lean.mkConst ``List [Level.zero]) bv8
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Level.zero]) bv8
  let canUseCons16Steps :=
    cons16Name == `AtomSep.ObjLink.cons16 &&
    env.contains `AtomSep.ObjLink.list_cons16_append_step &&
    env.contains `AtomSep.ObjLink.list_cons16_eq_step
  let c16Ty := mkCons16FnTy bv8 listBv8
  let objC16 := Lean.mkConst `AtomSep.ObjLink.cons16
  let hcObj := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) c16Ty objC16
  let eCore := unwrapBytesHead env e
  let wrapHead (canonTree hCore : Expr) : Expr × Expr :=
    if e == eCore then
      (canonTree, hCore)
    else if eCore == canonTree then
      (canonTree, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e)
    else
      let hHead := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e
      (canonTree, mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 e eCore canonTree hHead hCore)
  -- If `eCore` is already a canonical `List.append` tree of 128B blocks:
  -- return `Eq.refl` in `O(1)` when it is already balanced, or rebalance via `flattenAppendTreeAux`.
  if isCanonAppendTree bv8 nilExpr cons16Name eCore then
    let leaves := collectAppendLeaves eCore #[]
    let balanced := mkBalancedListAppend bv8 leaves 0 leaves.size
    if eCore == balanced then
      return some (wrapHead balanced (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 eCore))
    let (flatE, hFlatE) := flattenAppendTreeAux bv8 listBv8 eCore none
    let (flatBal, hFlatBal) := flattenAppendTreeAux bv8 listBv8 balanced none
    if flatE == flatBal then
      let hSymm := mkApp4 (Lean.mkConst ``Eq.symm [Level.one]) listBv8 balanced flatBal hFlatBal
      let hCore := mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 eCore flatE balanced hFlatE hSymm
      return some (wrapHead balanced hCore)
    else
      return none
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[] -- `(cur, canonChunk, nextCur, hStep)`
  let mut usedInc := false
  let mut cur := eCore
  let mut outerGuard : Nat := 0
  while outerGuard < 100_000 do
    outerGuard := outerGuard + 1
    -- Unfold leading `_includeBytes` / `_reifyBytes` const if we sit directly on one.
    let mut c := cur
    let mut unfoldGuard : Nat := 0
    while unfoldGuard < 16 do
      unfoldGuard := unfoldGuard + 1
      match c with
      | .const nm lvls =>
        let s := nm.toString
        if (s.splitOn "_includeBytes").length > 1 || (s.splitOn "_reifyBytes").length > 1 then
          match env.find? nm with
          | some (.defnInfo info) =>
            c := (info.value.instantiateLevelParams info.levelParams lvls).cleanupAnnotations
          | _ => return none
        else
          break
      | _ => break
    if c.isAppOfArity ``List.nil 1 then
      if steps.isEmpty then
        return some (wrapHead nilExpr (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 eCore))
      else
        break
    let mut slice := ByteArray.emptyWithCapacity reifyChunkSize
    let mut pos := c
    -- Track exact `cons16` prefix `(origPos, srcC16Nm, byteArgs16, nextPos)` when all bytes are
    -- canonical `bv8Exprs` and no `List.cons` has appeared yet, for zero-unfolding step proofs.
    let mut c16Prefix : Array (Expr × Name × Array Expr × Expr) := #[]
    let mut prefixOk := canUseCons16Steps
    let mut tailStartPos := c
    let mut remBytes := ByteArray.emptyWithCapacity 16
    while slice.size < reifyChunkSize do
      -- Unfold `_includeBytes` / `_reifyBytes` if encountered mid-window.
      let origPos := pos
      let mut p := pos.cleanupAnnotations
      let mut ug : Nat := 0
      while ug < 16 do
        ug := ug + 1
        match p with
        | .const nm lvls =>
          let s := nm.toString
          if (s.splitOn "_includeBytes").length > 1 || (s.splitOn "_reifyBytes").length > 1 then
            match env.find? nm with
            | some (.defnInfo info) =>
              p := (info.value.instantiateLevelParams info.levelParams lvls).cleanupAnnotations
            | _ => return none
          else
            break
        | _ => break
      match p.getAppFnArgs with
      | (``List.nil, #[_]) =>
        pos := p
        if remBytes.isEmpty then tailStartPos := origPos
        break
      | (``List.cons, #[_, bExpr, rest]) =>
        match decodeBv8Lit? bExpr with
        | some b =>
          if remBytes.isEmpty then tailStartPos := origPos
          slice := slice.push b
          remBytes := remBytes.push b
          pos := rest.cleanupAnnotations
        | none => return none
      | (`AsmCore.IncludeBytes.cons16, args) | (`AtomSep.ObjLink.cons16, args) =>
        if args.size != 17 || slice.size + 16 > reifyChunkSize then
          return none
        let mut allCanon := true
        for j in [0:16] do
          let bExpr := args[j]!
          match decodeBv8Lit? bExpr with
          | some b =>
            slice := slice.push b
            if !isCanonBv8Expr bExpr then allCanon := false
          | none => return none
        if prefixOk && remBytes.isEmpty && allCanon then
          let srcNm := p.getAppFn.constName!
          c16Prefix := c16Prefix.push (origPos, srcNm, args.extract 0 16, args[16]!.cleanupAnnotations)
          tailStartPos := args[16]!.cleanupAnnotations
        else
          prefixOk := false
        pos := args[16]!.cleanupAnnotations
      | _ => return none
    if slice.isEmpty then return none
    let canonChunk := toCons16TailExpr (some cons16Name) slice nilExpr
    let isLast := pos.isAppOfArity ``List.nil 1
    let hStep : Expr ←
      if prefixOk && !c16Prefix.isEmpty then do
        let mut tailCanon := toCons16TailExpr none remBytes nilExpr
        let mut curExpr := tailStartPos
        let mut prf := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 curExpr
        for k in [0 : c16Prefix.size] do
          let idx := c16Prefix.size - 1 - k
          let (origPos, srcNm, bArgs, nextPos) := c16Prefix[idx]!
          let srcC16 := Lean.mkConst srcNm
          let hc1 ←
            if srcNm == `AtomSep.ObjLink.cons16 then pure hcObj
            else do
              usedInc := true
              pure hcIncPlaceholder
          -- Build `srcC16 b0..b15 nextPos` and `objC16 b0..b15 tailCanon`.
          let mut srcApp := srcC16
          let mut dstApp := objC16
          for j in [0:16] do
            srcApp := mkApp srcApp bArgs[j]!
            dstApp := mkApp dstApp bArgs[j]!
          srcApp := mkApp srcApp nextPos
          dstApp := mkApp dstApp tailCanon
          let nextPrf : Expr ←
            if isLast then do
              let mut args := Array.mkEmpty 23
              args := args.push srcC16 |>.push objC16 |>.push hc1 |>.push hcObj
              for j in [0:16] do args := args.push bArgs[j]!
              args := args.push nextPos |>.push tailCanon |>.push prf
              pure (mkAppN (Lean.mkConst `AtomSep.ObjLink.list_cons16_eq_step) args)
            else do
              let mut args := Array.mkEmpty 24
              args := args.push srcC16 |>.push objC16 |>.push hc1 |>.push hcObj
              for j in [0:16] do args := args.push bArgs[j]!
              args := args.push nextPos |>.push tailCanon |>.push pos |>.push prf
              pure (mkAppN (Lean.mkConst `AtomSep.ObjLink.list_cons16_append_step) args)
          let rhsExpr :=
            if isLast then dstApp
            else mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 dstApp pos
          if origPos != srcApp then
            let hUnfold := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 origPos
            prf := mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 origPos srcApp rhsExpr hUnfold nextPrf
          else
            prf := nextPrf
          curExpr := origPos
          tailCanon := dstApp
        if cur != curExpr then
          let rhsExpr :=
            if isLast then canonChunk
            else mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 canonChunk pos
          let hUnfold := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 cur
          pure (mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 cur curExpr rhsExpr hUnfold prf)
        else
          pure prf
      else
        pure (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 cur)
    steps := steps.push (cur, canonChunk, pos, hStep)
    if isLast then
      break
    cur := pos
  if steps.isEmpty then return none
  let (canonTree, hCoreRaw) := buildBalancedSteps bv8 listBv8 steps 0 steps.size
  let hCore := wrapHcIncLet bv8 listBv8 usedInc hCoreRaw
  return some (wrapHead canonTree hCore)

/-- Construct a bounded-depth (`O(log k)` balanced append trees with zero kernel `cons16` unfolding)
    kernel proof of `e1 = e2` for two concrete `List (BitVec 8)` expressions with identical byte
    payloads (even when one uses raw `List.cons`, `IncludeBytes.cons16` chunks, `*_includeBytes*`
    chains, or `atom.bytes` projections and the other uses balanced `List.append` +
    `AtomSep.ObjLink.cons16` chunks from `reify_gen_atom%`). -/
def proveConcreteBytesEq? (env : Environment) (e1 e2 : Expr) : Option Expr := do
  let bs1 ← extractConcreteBytes? env e1
  let bs2 ← extractConcreteBytes? env e2
  if bs1 != bs2 then none
  let bv8 := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (Lean.mkConst ``List [Level.zero]) bv8
  if e1 == e2 then
    return mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e1
  let cons16Name : Name :=
    if env.contains `AtomSep.ObjLink.cons16 then `AtomSep.ObjLink.cons16
    else `AsmCore.IncludeBytes.cons16
  let (canon1, h1) ← sliceSpineToCanon? env cons16Name e1
  let (canon2, h2) ← sliceSpineToCanon? env cons16Name e2
  if canon1 != canon2 then none
  let h2Symm := mkApp4 (Lean.mkConst ``Eq.symm [Level.one]) listBv8 e2 canon2 h2
  return mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 e1 canon1 e2 h1 h2Symm

/-- Prove `leaf.length = n` for a canonical `≤ 128`-byte `cons16` / `List.cons` / `List.nil` leaf
    using `list_length_cons16_diff` + `list_length_of_diff` (depth `≤ 8`, zero kernel `cons16`
    unfolding). -/
private partial def proveCanonLeafLen? (bv8 hcObj : Expr) (leaf : Expr) : Option (Nat × Expr) := do
  let natTy := Lean.mkConst ``Nat
  let lc := leaf.cleanupAnnotations
  match lc.getAppFnArgs with
  | (`AtomSep.ObjLink.cons16, args) =>
    if args.size != 17 then none
    let rest := args[16]!.cleanupAnnotations
    let (nRest, hRest) ← proveCanonLeafLen? bv8 hcObj rest
    let n := nRest + 16
    let nLit := mkNatLit n
    let mut callArgs := Array.mkEmpty 19
    callArgs := callArgs.push (Lean.mkConst `AtomSep.ObjLink.cons16) |>.push hcObj
    for j in [0:16] do callArgs := callArgs.push args[j]!
    callArgs := callArgs.push rest
    let hDiff := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_cons16_diff) callArgs
    let hSum := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) natTy nLit
    let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_of_diff)
      #[bv8, lc, rest, mkNatLit 16, mkNatLit nRest, nLit, hDiff, hRest, hSum]
    return (n, prf)
  | _ =>
    let mut cur := lc
    let mut count : Nat := 0
    let mut guard : Nat := 0
    while guard < 128 do
      guard := guard + 1
      match cur.getAppFnArgs with
      | (``List.nil, #[_]) =>
        return (count, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) natTy (mkNatLit count))
      | (``List.cons, #[_, _, rest]) =>
        count := count + 1
        cur := rest.cleanupAnnotations
      | _ => none
    none

/-- Prove `tree.length = n` for a balanced `List.append` tree of `≤ 128`-byte canonical leaves
    at depth `≤ 8 + log₂ k` with zero kernel `cons16` unfolding. -/
private partial def proveCanonTreeLen? (bv8 hcObj : Expr) (tree : Expr) : Option (Nat × Expr) := do
  let tc := tree.cleanupAnnotations
  match tc.getAppFnArgs with
  | (``List.append, #[_, a, b]) =>
    let (na, ha) ← proveCanonTreeLen? bv8 hcObj a
    let (nb, hb) ← proveCanonTreeLen? bv8 hcObj b
    let nab := na + nb
    let nabLit := mkNatLit nab
    let hSum := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Nat) nabLit
    let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_append_step)
      #[bv8, a, b, mkNatLit na, mkNatLit nb, nabLit, ha, hb, hSum]
    return (nab, prf)
  | _ =>
    proveCanonLeafLen? bv8 hcObj tc

/-- Construct a bounded-depth (`O(log k)` balanced append tree, zero kernel `cons16` or
    `List.append` unfolding) kernel proof of `e.length = n` for a concrete `List (BitVec 8)`
    expression `e` (supporting raw `List.cons`, `IncludeBytes.cons16`, `AtomSep.ObjLink.cons16`,
    `*_includeBytes*` chains, `reify_gen_atom%` balanced `List.append` trees, arbitrary `a ++ b`
    appends, transparent defs, and `atom.bytes` projections). Returns `some (n, prf)` where
    `prf : e.length = n`. -/
partial def proveConcreteBytesLen? (env : Environment) (e : Expr) : Option (Nat × Expr) := do
  let bv8 := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (Lean.mkConst ``List [Level.zero]) bv8
  let natTy := Lean.mkConst ``Nat
  let c16Ty := mkCons16FnTy bv8 listBv8
  let hcObj := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) c16Ty (Lean.mkConst `AtomSep.ObjLink.cons16)
  let cons16Name : Name :=
    if env.contains `AtomSep.ObjLink.cons16 then `AtomSep.ObjLink.cons16
    else `AsmCore.IncludeBytes.cons16
  let eCore := unwrapBytesHead env e
  if let some (canonTree, hCore) := sliceSpineToCanon? env cons16Name eCore then
    let (n, hCanonLen) ← proveCanonTreeLen? bv8 hcObj canonTree
    let nLit := mkNatLit n
    if e == canonTree then
      return (n, hCanonLen)
    let hEq :=
      if e == eCore then hCore
      else if eCore == canonTree then mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e
      else
        let hHead := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e
        mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 e eCore canonTree hHead hCore
    let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_of_eq)
      #[bv8, e, canonTree, nLit, hEq, hCanonLen]
    return (n, prf)
  -- Fallback for arbitrary non-canonical `List.append` / `HAppend.hAppend` trees.
  let (a, b, isHAppend) ← match eCore.getAppFnArgs with
    | (``List.append, #[_, a, b]) => some (a, b, false)
    | (``HAppend.hAppend, #[_, _, _, _, a, b]) => some (a, b, true)
    | _ => none
  let (na, ha) ← proveConcreteBytesLen? env a
  let (nb, hb) ← proveConcreteBytesLen? env b
  let nab := na + nb
  let nabLit := mkNatLit nab
  let hSum := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) natTy nabLit
  let appExpr := mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 a b
  let hAppLen := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_append_step)
    #[bv8, a, b, mkNatLit na, mkNatLit nb, nabLit, ha, hb, hSum]
  if e == appExpr && !isHAppend then
    return (nab, hAppLen)
  let hEq := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 e
  let prf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_length_of_eq)
    #[bv8, e, appExpr, nabLit, hEq, hAppLen]
  return (nab, prf)

/-- Return `true` when `e` references any `*_includeBytes*`/`*_reifyBytes*` chunk definition or
    uses `cons16`/`List.append` chunking (as emitted by `include_bytes%` above `4096` bytes). -/
private def bytesExprUsesChunks (e : Expr) : Bool :=
  e.getUsedConstants.any fun nm =>
    nm == `AsmCore.IncludeBytes.cons16 || nm == `AtomSep.ObjLink.cons16 ||
    nm == ``List.append ||
    let s := nm.toString
    (s.splitOn "_includeBytes").length > 1 || (s.splitOn "_reifyBytes").length > 1

/-- Byte-size threshold matching `AsmCore.IncludeBytes.chunkSize` (`4096`): `≤ 4096`-byte raw
    `List.cons` payloads are preserved verbatim so reified atoms stay structurally `Expr.eqv` to
    `Generated/*Atoms.lean` (keeping direct elaborator `isDefEq` and V4/V5 cert applications
    `O(1)` at `recDepth = 0`), whereas `> 4096`-byte or `*_includeBytes*`-chunked payloads are
    re-chunked into balanced `List.append` trees of inline `≤ 128`-byte `cons16` blocks. -/
private def reifyRechunkThreshold : Nat := 4096

/-- Reify a `meta import`ed `CodeAtom` or `ObjDataAtom` definition by its fully qualified name,
    inlining any `*AtomId` and `*_relocs_chunk_*` helper constants, preserving `≤ 4096`-byte
    unchunked `List.cons` payloads verbatim for `O(1)` `Expr.eqv` compatibility with generated
    atom tables, and re-chunking `> 4096`-byte or `*_includeBytes*`-chunked `bytes` payloads into
    balanced `List.append` trees of inline `≤ 128`-byte `cons16` blocks (zero auxiliary
    definitions) so large atoms compile cleanly at default `maxRecDepth` (`512`) and remain
    definitionally (`rfl`) equal to the original generated constant.
    Registered at `(priority := low)` so downstream modules with legacy
    `local elab "reify_gen_atom% "` declarations continue to elaborate without ambiguity. -/
elab (priority := low) "reify_gen_atom% " s:str : term => do
  let env := (← getEnv).setExporting false
  let nm := parseDotName s.getString
  match env.find? nm with
  | none =>
    throwError "reify_gen_atom%: declaration '{nm}' not found in environment \
      (ensure its module is imported via `meta import`)"
  | some (.defnInfo info) =>
    let val := info.value.cleanupAnnotations
    let (fn, args) := val.getAppFnArgs
    if let some bytesIdx := atomBytesArgIdx? fn args.size then
      let rawBytes := args[bytesIdx]!
      if let some bs := extractConcreteBytes? env rawBytes then
        if bytesExprUsesChunks rawBytes || bs.size > reifyRechunkThreshold then
          let chunkedBytes ← elabChunkedReifyBytes bs
          let newArgs := args.mapIdx fun i a =>
            if i == bytesIdx then chunkedBytes else unfoldAtomIds env a
          return mkAppN val.getAppFn newArgs
        else
          let newArgs := args.mapIdx fun i a =>
            if i == bytesIdx then a else unfoldAtomIds env a
          return mkAppN val.getAppFn newArgs
    return unfoldAtomIds env info.value
  | some _ =>
    throwError "reify_gen_atom%: declaration '{nm}' is not a definition"

/-- Replace a leading local `let`-bound `fvar` with its value (without touching large subterms). -/
private def expandHeadLet (e : Expr) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  match ec with
  | .fvar fv =>
    if let some ldecl := (← getLCtx).find? fv then
      if let some val := ldecl.value? then
        return val
    return ec
  | _ => return ec

/-- Tactic core for `prove_bytes_eq`: closes `lhs = rhs` (type `List (BitVec 8)`) at bounded
    `≤ 128 + log₂ k` kernel recursion depth via `proveConcreteBytesEq?`. -/
def proveBytesEqTactic : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (eqTy, lhs, rhs) := tgt.eq?
    | throwError "prove_bytes_eq: expected an equality goal `lhs = rhs`, got {tgt}"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  unless ← withNewMCtxDepth (isDefEq eqTy listBv8) do
    throwError "prove_bytes_eq: expected equality on `List (BitVec 8)`, got `{eqTy}`"
  let env := (← getEnv).setExporting false
  let lhsExp ← expandHeadLet lhs
  let rhsExp ← expandHeadLet rhs
  if lhsExp == rhsExp then
    g.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8 lhs)
    return
  let some prf := proveConcreteBytesEq? env lhsExp rhsExp
    | match extractConcreteBytes? env lhsExp, extractConcreteBytes? env rhsExp with
      | some bs1, some bs2 =>
        if bs1.size != bs2.size then
          throwError "prove_bytes_eq: byte lengths differ ({bs1.size} vs {bs2.size})"
        else
          let mut firstDiff : Option Nat := none
          for i in [0:bs1.size] do
            if bs1.get! i != bs2.get! i then
              firstDiff := some i
              break
          match firstDiff with
          | some i =>
            throwError "prove_bytes_eq: bytes differ at offset {i} ({bs1.get! i} vs {bs2.get! i})"
          | none =>
            throwError "prove_bytes_eq: failed to construct bounded-depth proof (unsupported append/chunk structure)"
      | none, _ =>
        throwError "prove_bytes_eq: LHS is not a concrete byte list: {lhs}"
      | _, none =>
        throwError "prove_bytes_eq: RHS is not a concrete byte list: {rhs}"
  let finalPrf :=
    if lhsExp == lhs && rhsExp == rhs then prf
    else
      let hL := mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8 lhs
      let hR := mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8 rhs
      let h1 := mkApp6 (mkConst ``Eq.trans [Level.one]) listBv8 lhs lhsExp rhsExp hL prf
      mkApp6 (mkConst ``Eq.trans [Level.one]) listBv8 lhs rhsExp rhs h1 hR
  g.assign finalPrf

/-- Tactic core for `prove_bytes_len`: closes `e.length = n` or `n = e.length` (including
    `certBs.length = atom.size` and `atom.bytes.length = atom.size`) at bounded
    `≤ 128 + log₂ k` kernel recursion depth via `proveConcreteBytesLen?`. -/
def proveBytesLenTactic : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (eqTy, lhs, rhs) := tgt.eq?
    | throwError "prove_bytes_len: expected an equality goal `e.length = n` or `n = e.length`, got {tgt}"
  let natTy := Lean.mkConst ``Nat
  unless ← withNewMCtxDepth (isDefEq eqTy natTy) do
    throwError "prove_bytes_len: expected `Nat` equality, got `{eqTy}`"
  let extractLenArg? (e : Expr) : Option Expr :=
    match e.cleanupAnnotations.getAppFnArgs with
    | (``List.length, #[_, xs]) => some xs
    | _ => none
  let (bytesExpr, otherExpr, flipped) ←
    match extractLenArg? lhs, extractLenArg? rhs with
    | some xs, _ => pure (xs, rhs, false)
    | none, some xs => pure (xs, lhs, true)
    | none, none =>
      throwError "prove_bytes_len: neither side is a `List.length` application: {tgt}"
  let env := (← getEnv).setExporting false
  let bytesExp ← expandHeadLet bytesExpr
  let some (n, hLen) := proveConcreteBytesLen? env bytesExp
    | throwError "prove_bytes_len: could not extract concrete byte list from `{bytesExpr}`"
  let nLit := mkNatLit n
  unless ← isDefEq nLit otherExpr do
    throwError "prove_bytes_len: byte list has length {n}, which is not definitionally equal to `{otherExpr}`"
  let lenOrig := mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytesExpr
  let hLenOrig :=
    if bytesExp == bytesExpr then hLen
    else
      let hHead := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy lenOrig
      mkApp6 (mkConst ``Eq.trans [Level.one]) natTy lenOrig
        (mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytesExp)
        nLit hHead hLen
  let hEqOther :=
    if otherExpr == nLit then hLenOrig
    else
      let hTail := mkApp2 (mkConst ``Eq.refl [Level.one]) natTy otherExpr
      mkApp6 (mkConst ``Eq.trans [Level.one]) natTy lenOrig nLit otherExpr hLenOrig hTail
  let finalPrf :=
    if flipped then
      mkApp4 (mkConst ``Eq.symm [Level.one]) natTy lenOrig otherExpr hEqOther
    else
      hEqOther
  g.assign finalPrf

/-- Tactic core for `prove_atom_eq`: closes `a = b` on `CodeAtom` / `ObjDataAtom` / `CodeAtomFor` /
    `ObjDataAtomFor` (by checking metadata fields and proving `.bytes` equality at bounded depth
    via `proveConcreteBytesEq?`), as well as `List (BitVec 8)` projections such as `a.bytes = b`. -/
def proveAtomEqTactic : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let some (eqTy, lhs, rhs) := tgt.eq?
    | throwError "prove_atom_eq: expected an equality goal `a = b`, got {tgt}"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  if ← withNewMCtxDepth (isDefEq eqTy listBv8) then
    proveBytesEqTactic
    return
  let env := (← getEnv).setExporting false
  let lhsExp ← expandHeadLet lhs
  let rhsExp ← expandHeadLet rhs
  if lhsExp == rhsExp then
    g.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) eqTy lhs)
    return
  let aL := unfoldAtomToCtor env lhsExp
  let aR := unfoldAtomToCtor env rhsExp
  let (ctorL, fArgsL) := aL.getAppFnArgs
  let (ctorR, fArgsR) := aR.getAppFnArgs
  if ctorL != ctorR || fArgsL.size != fArgsR.size then
    throwError "prove_atom_eq: mismatched constructors `{ctorL}` vs `{ctorR}`"
  let some bytesIdx := atomBytesArgIdx? ctorL fArgsL.size
    | throwError "prove_atom_eq: `{ctorL}` is not a supported CodeAtom/ObjDataAtom constructor"
  for j in [0:fArgsL.size] do
    if j != bytesIdx then
      unless ← withNewMCtxDepth (isDefEq fArgsL[j]! fArgsR[j]!) do
        throwError "prove_atom_eq: non-bytes field #{j} differs: `{fArgsL[j]!}` vs `{fArgsR[j]!}`"
  let bytesL := fArgsL[bytesIdx]!
  let bytesR := fArgsR[bytesIdx]!
  let hBytesEq ←
    if bytesL == bytesR then
      pure (mkApp2 (mkConst ``Eq.refl [Level.one]) listBv8 bytesL)
    else
      match proveConcreteBytesEq? env bytesL bytesR with
      | some h => pure h
      | none =>
        throwError "prove_atom_eq: failed to prove `.bytes` equality at bounded depth"
  let ctorApp := mkAppN aL.getAppFn (fArgsL.set! bytesIdx (mkBVar 0))
  let fLam := mkLambda `bs .default listBv8 ctorApp
  let hAtomEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
    listBv8 eqTy bytesL bytesR fLam hBytesEq
  g.assign hAtomEq

/-- Prove `lhs = rhs` on concrete `List (BitVec 8)` expressions (raw `List.cons`, `cons16`,
    `include_bytes%` chains, `reify_gen_atom%` balanced trees, transparent defs, or `atom.bytes`
    projections) at bounded `≤ 128 + log₂ k` kernel recursion depth (zero `maxRecDepth` override). -/
elab "prove_bytes_eq" : tactic => proveBytesEqTactic

/-- Prove `e.length = n` (or `n = e.length`) on a concrete `List (BitVec 8)` expression (including
    `certBs.length = atom.size` and `atom.bytes.length = atom.size`) at bounded `≤ 128 + log₂ k`
    kernel recursion depth (zero `maxRecDepth` override). -/
elab "prove_bytes_len" : tactic => proveBytesLenTactic

/-- Prove `a = b` on `CodeAtom` / `ObjDataAtom` / `CodeAtomFor` / `ObjDataAtomFor` (or `.bytes`
    projections like `a.bytes = b`) by checking metadata fields and discharging `.bytes` at bounded
    `≤ 128 + log₂ k` kernel recursion depth (zero `maxRecDepth` override). -/
elab "prove_atom_eq" : tactic => proveAtomEqTactic

end AtomSep.ObjLink

end
