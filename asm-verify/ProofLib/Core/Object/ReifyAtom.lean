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

open Lean Elab Term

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

/-- Return the constructor argument index of the `bytes : List (BitVec 8)` field for known
    object-atom constructors (`CodeAtom.mk`, `ObjDataAtom.mk`, `CodeAtomFor.mk`, `ObjDataAtomFor.mk`). -/
def atomBytesArgIdx? (ctorNm : Name) (numArgs : Nat) : Option Nat :=
  if ctorNm == `AtomSep.ObjLink.CodeAtom.mk && numArgs == 5 then some 3
  else if ctorNm == `AtomSep.ObjLink.ObjDataAtom.mk && numArgs == 7 then some 5
  else if ctorNm == `AtomSep.ObjLink.CodeAtomFor.mk && numArgs == 6 then some 4
  else if ctorNm == `AtomSep.ObjLink.ObjDataAtomFor.mk && numArgs == 8 then some 6
  else none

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

/-- Peel a spine-structured concrete `List (BitVec 8)` expression (raw `List.cons`,
    `IncludeBytes.cons16`, `AtomSep.ObjLink.cons16`, and `*_includeBytes*`/`*_reifyBytes*`
    chunk defs) into 128-byte canonical `cons16Name` blocks joined by right-associated `List.append`,
    proving `e = flatCanon` with max kernel `is_def_eq` recursion depth `≤ 128`. -/
private def sliceSpineToCanon? (env : Environment) (cons16Name : Name) (e : Expr) :
    Option (Expr × Expr) := Id.run do
  let bv8 := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (Lean.mkConst ``List [Level.zero]) bv8
  let nilExpr := mkApp (Lean.mkConst ``List.nil [Level.zero]) bv8
  -- If `e` is already a balanced `List.append` tree of canonical 128B blocks, just flatten.
  if isCanonAppendTree bv8 nilExpr cons16Name e then
    return some (flattenAppendTreeAux bv8 listBv8 e none)
  let mut steps : Array (Expr × Expr × Expr) := #[] -- `(cur, canonChunk, nextCur)`
  let mut cur := e.cleanupAnnotations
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
        return some (nilExpr, mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 cur)
      else
        break
    let mut slice := ByteArray.emptyWithCapacity reifyChunkSize
    let mut pos := c
    while slice.size < reifyChunkSize do
      -- Unfold `_includeBytes` / `_reifyBytes` if encountered mid-window.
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
        break
      | (``List.cons, #[_, bExpr, rest]) =>
        match decodeBv8Lit? bExpr with
        | some b =>
          slice := slice.push b
          pos := rest.cleanupAnnotations
        | none => return none
      | (`AsmCore.IncludeBytes.cons16, args) | (`AtomSep.ObjLink.cons16, args) =>
        if args.size != 17 || slice.size + 16 > reifyChunkSize then
          return none
        for j in [0:16] do
          match decodeBv8Lit? args[j]! with
          | some b => slice := slice.push b
          | none => return none
        pos := args[16]!.cleanupAnnotations
      | _ => return none
    if slice.isEmpty then return none
    let canonChunk := toCons16TailExpr (some cons16Name) slice nilExpr
    steps := steps.push (cur, canonChunk, pos)
    if pos.isAppOfArity ``List.nil 1 then
      break
    cur := pos
  if steps.isEmpty then return none
  -- Fold steps right-to-left: last step `cur_last = canon_last` by `rfl`, earlier steps via
  -- `list_append_step (Eq.refl cur_k : cur_k = canon_k ++ nextCur_k) hTail`.
  let (lastCur, lastCanon, _) := steps.back!
  let mut accExpr := lastCanon
  let mut accPrf := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 lastCur
  for i in [1 : steps.size] do
    let idx := steps.size - 1 - i
    let (stepCur, stepCanon, stepNext) := steps[idx]!
    let hStep := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) listBv8 stepCur
    accPrf := mkAppN (Lean.mkConst `AtomSep.ObjLink.list_append_step)
      #[bv8, stepCur, stepCanon, stepNext, accExpr, hStep, accPrf]
    accExpr := mkApp3 (Lean.mkConst ``List.append [Level.zero]) bv8 stepCanon accExpr
  return some (accExpr, accPrf)

/-- Construct a bounded-depth (`≤ 128` kernel recursion depth) kernel proof of `e1 = e2` for two
    concrete `List (BitVec 8)` expressions with identical byte payloads (even when one uses raw
    `List.cons` or `IncludeBytes.cons16` chunks and the other uses balanced `List.append` +
    `AtomSep.ObjLink.cons16` chunks from `reify_gen_atom%`). -/
def proveConcreteBytesEq? (env : Environment) (e1 e2 : Expr) : Option Expr := do
  let bs1 ← extractConcreteBytes? env e1
  let bs2 ← extractConcreteBytes? env e2
  if bs1 != bs2 then none
  let cons16Name : Name :=
    if env.contains `AtomSep.ObjLink.cons16 then `AtomSep.ObjLink.cons16
    else `AsmCore.IncludeBytes.cons16
  let (flat1, h1) ← sliceSpineToCanon? env cons16Name e1
  let (flat2, h2) ← sliceSpineToCanon? env cons16Name e2
  if flat1 != flat2 then none
  let bv8 := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (Lean.mkConst ``List [Level.zero]) bv8
  let h2Symm := mkApp4 (Lean.mkConst ``Eq.symm [Level.one]) listBv8 e2 flat2 h2
  return mkApp6 (Lean.mkConst ``Eq.trans [Level.one]) listBv8 e1 flat1 e2 h1 h2Symm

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

end AtomSep.ObjLink

end
