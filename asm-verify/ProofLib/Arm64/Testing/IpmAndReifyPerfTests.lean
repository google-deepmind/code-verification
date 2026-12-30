/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Object.Types
import ProofLib.Arm64.IPM
import ProofLib.Arm64.Core.ObjUnit
import ProofLib.Arm64.Process.StaticCarve
import ProofLib.Core.Object.ReifyAtom
meta import Lean
meta import ProofLib.Arm64.IPM
meta import ProofLib.Core.Object.ReifyAtom
meta import ProofLib.Arm64.Testing.ReifyAtomFixture
import ProofLib.Arm64.Testing.ReifyAtomFixture

/-!
# IPM Pure-Obligation, Large-Blob Guard, Batch Framing, & `reify_gen_atom%` Regression Tests

Covers:
1. `solvePureObligation` inside a 229-declaration context with spatial/let/pure noise (verifying
   bounded fast rejection and discharge without `simp at *`).
2. `isLargeBlobConst` recognizing `CodeAtom`, `ObjDataAtom`, `ObjUnit`, and `LinkPlacement`
   constants (and returning `false` on normal definitions).
3. 150-hypothesis `iFrameCore` scaling across in-order, 3-unframed-front + 147-framed, reversed,
   and 150-element `onlyNames?` goals under strict heartbeat and proof-DAG ceilings.
4. `reify_gen_atom%` on 4,000B raw `List.cons`, 5,120B chunked, and 12,288B chunked atoms
   compiling at default `maxRecDepth` (`512`) in both computable and `noncomputable` forms, with
   `rfl` equality and `extract_loaded_ctx` cross-representation matching at default `maxRecDepth`.
-/

set_option autoImplicit false

namespace AtomSep.Testing.IpmAndReifyPerf

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.ObjLink AtomSep.IPM AtomSep.IPM.Engine AtomSep.IPM.CoreOps

/-! ## 1. `solvePureObligation` in a 200+ Declaration Context -/

private def heavySepBlob (base : BitVec 64) (i : Nat) : SepProp :=
  ptsTo (base + BitVec.ofNat 64 (i * 8)) .full
    (Arm64.leBytes64 (base + BitVec.ofNat 64 i) ++ Arm64.leBytes64 (BitVec.ofNat 64 (i + 1)))

private def heavyPurePred (bs : List (BitVec 8)) (k : Nat) : Prop :=
  bs.length = k ∧ k ≤ 4096

meta section

private def withManySpatialHyps {α : Type} (n : Nat) (base : Expr) (k : MetaM α) : MetaM α := do
  let rec go (i : Nat) : MetaM α := do
    if i ≥ n then k
    else
      let ty := mkApp2 (mkConst ``heavySepBlob) base (mkNatLit i)
      let name := Name.mkSimple s!"hSpat_{i}"
      let val := mkApp (mkConst ``Arm64.leBytes64)
        (← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit i]])
      let eqTy ← mkEq ty ty
      withLetDecl (Name.mkSimple s!"letBytes_{i}")
        (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))) val fun _ =>
      withLocalDeclD name eqTy fun _ =>
        go (i + 1)
  go 0

private def withManyPureHyps {α : Type} (n : Nat) (bs : Expr) (k : MetaM α) : MetaM α := do
  let rec go (i : Nat) : MetaM α := do
    if i ≥ n then k
    else
      let ty ← mkAppM ``LE.le #[mkNatLit i, ← mkAppM ``List.length #[bs]]
      withLocalDeclD (Name.mkSimple s!"hPure_{i}") ty fun _ =>
        go (i + 1)
  go 0

private def runSolvePureBench : MetaM Unit := do
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let bytesTy := mkApp (mkConst ``List [Level.zero]) bv8
  let natTy := mkConst ``Nat
  withLocalDeclD `base bv64 fun base =>
  withLocalDeclD `off natTy fun off =>
  withLocalDeclD `x natTy fun x =>
  withLocalDeclD `bs bytesTy fun bs =>
  withLocalDeclD `bs2 bytesTy fun bs2 =>
  withManySpatialHyps 80 base <|
  withManyPureHyps 60 bs <| do
    let hLenTy ← mkEq (← mkAppM ``List.length #[bs]) (mkNatLit 128)
    let hOffTy ← mkAppM ``LE.le #[off, mkNatLit 64]
    let hPredTy := mkApp2 (mkConst ``heavyPurePred) bs2 (mkNatLit 32)
    let hXTy ← mkAppM ``LE.le #[x, mkNatLit 10]
    withLocalDeclD `hLen hLenTy fun _ =>
    withLocalDeclD `hOff hOffTy fun _ =>
    withLocalDeclD `hPred hPredTy fun _ =>
    withLocalDeclD `hX hXTy fun _ => do
      let lctx ← getLCtx
      if lctx.numIndices < 200 then
        throwError "expected ≥ 200 local decls, got {lctx.numIndices}"
      let hb0 ← IO.getNumHeartbeats
      let runOne (label : String) (goalTy : Expr) (expectOk : Bool) : MetaM Unit := do
        let m ← mkFreshExprMVar goalTy .syntheticOpaque `hpure
        let ok ← Term.TermElabM.run'
          ((solvePureObligation m.mvarId!).run
            { elaborator := `benchSolvePure } |>.run' { goals := [m.mvarId!] })
        if ok != expectOk then
          throwError "{label}: expected {expectOk}, got {ok}"
      -- 5 failing side-conditions (including an equality implication exercising the `intro`/`subst` path).
      let fail1 ← mkEq (← mkAppM ``List.length #[bs2]) (mkNatLit 999)
      let fail2 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 100], ← mkAppM ``List.length #[bs2]]
      let fail3 ← mkArrow (← mkEq x (mkNatLit 5)) (← mkEq (← mkAppM ``List.length #[bs2]) (mkNatLit 777))
      let fail4 ← mkEq (← mkAppM ``HAdd.hAdd #[base, ← mkAppM ``BitVec.ofNat #[mkNatLit 64, mkNatLit 8]]) base
      let fail5 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[x, mkNatLit 50], mkNatLit 20]
      runOne "fail_len" fail1 false
      runOne "fail_bound" fail2 false
      runOne "fail_imp_subst" fail3 false
      runOne "fail_bv" fail4 false
      runOne "fail_arith" fail5 false
      -- 5 succeeding side-conditions.
      let ok1 ← mkEq off off
      let ok2 ← mkAppM ``LE.le #[off, mkNatLit 64]
      let ok3 ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 16], ← mkAppM ``List.length #[bs]]
      let takeBs ← mkAppM ``List.take #[mkNatLit 16, bs]
      let ok4 ← mkEq (← mkAppM ``List.length #[takeBs]) (mkNatLit 16)
      let ok5 ← mkArrow (← mkEq x (mkNatLit 5)) (← mkAppM ``LE.le #[x, mkNatLit 10])
      runOne "ok_rfl" ok1 true
      runOne "ok_assumption" ok2 true
      runOne "ok_omega" ok3 true
      runOne "ok_list_len" ok4 true
      runOne "ok_imp_subst" ok5 true
      let hbUsed := (← IO.getNumHeartbeats) - hb0
      if hbUsed / 1000 > 6000 then
        throwError "solvePureObligation regression: used {hbUsed / 1000} khb (limit 6000)"

/-! ## 2. 150-Hypothesis `iFrameCore` Scaling & Proof-DAG Size Regression Tests -/

private def exprDagSize (e : Expr) : Nat :=
  let rec go (e : Expr) (seen : Std.HashSet Expr) : Std.HashSet Expr :=
    if seen.contains e then seen
    else
      let seen := seen.insert e
      match e with
      | .app f a => go a (go f seen)
      | .lam _ t b _ => go b (go t seen)
      | .forallE _ t b _ => go b (go t seen)
      | .letE _ t v b _ => go b (go v (go t seen))
      | .mdata _ b => go b seen
      | .proj _ _ s => go s seen
      | _ => seen
  (go e {}).size

private def mkRightSepConj (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then mkConst ``AtomSep.emp
  else
    let rec go (i : Nat) : Expr :=
      if i + 1 ≥ atoms.size then atoms[i]!
      else mkApp2 (mkConst ``AtomSep.sepConj) atoms[i]! (go (i + 1))
    go 0

private def mkEnvChain (names : Array String) (atoms : Array Expr) : Expr :=
  let sp := mkConst ``AtomSep.SepProp
  if atoms.isEmpty then mkApp (mkConst ``Env.empty) sp
  else
    let rec go (i : Nat) : Expr :=
      let leaf := mkApp3 (mkConst ``Env.leaf) sp (mkStrLit names[i]!) atoms[i]!
      if i + 1 ≥ atoms.size then leaf
      else mkApp3 (mkConst ``Env.node) sp leaf (go (i + 1))
    go 0

private def runFrameBench150 : MetaM Unit := do
  let natTy := mkConst ``Nat
  let sepPropTy := mkConst ``AtomSep.SepProp
  withLocalDeclD `P (← mkArrow natTy sepPropTy) fun pFn =>
  withLocalDeclD `U0 sepPropTy fun u0 =>
  withLocalDeclD `U1 sepPropTy fun u1 =>
  withLocalDeclD `U2 sepPropTy fun u2 => do
    let n := 150
    let mut names : Array String := #[]
    let mut atoms : Array Expr := #[]
    for i in [0:n] do
      names := names.push s!"h{i}"
      atoms := atoms.push (mkApp pFn (mkNatLit i))
    let Δp := mkApp (mkConst ``Env.empty) sepPropTy
    let Δs := mkEnvChain names atoms
    let inst ← synthInstance (mkApp (mkConst ``IpmLogic) sepPropTy)
    let runCase (label : String) (Q : Expr) (onlyNames? : Option (Array String))
        (expectEmpty : Bool) (maxKhb maxDag : Nat) : MetaM Unit := do
      let goalTy := mkApp5 (mkConst ``EnvsEntails) sepPropTy inst Δp Δs Q
      let m ← mkFreshExprMVar goalTy .syntheticOpaque `hframe
      let hb0 ← IO.getNumHeartbeats
      let gs ← Term.TermElabM.run'
        ((iFrameCore m.mvarId! onlyNames? false).run
          { elaborator := `benchFrame150 } |>.run' { goals := [m.mvarId!] })
      let khb := ((← IO.getNumHeartbeats) - hb0) / 1000
      if expectEmpty && !gs.isEmpty then
        throwError "{label}: expected 0 residual goals, got {gs.length}"
      if !expectEmpty && gs.length != 1 then
        throwError "{label}: expected 1 residual goal, got {gs.length}"
      let prf ← instantiateMVars m
      let dag := exprDagSize prf
      if khb > maxKhb then
        throwError "{label}: heartbeat regression ({khb} khb > {maxKhb} khb)"
      if dag > maxDag then
        throwError "{label}: proof DAG regression ({dag} nodes > {maxDag} nodes)"
    runCase "all150_inorder" (mkRightSepConj atoms) none true 250 3500
    let atoms147 := atoms.extract 0 147
    runCase "front3_unframed_147_framed" (mkRightSepConj (#[u0, u1, u2] ++ atoms147)) none false 350 6500
    runCase "all150_reversed" (mkRightSepConj atoms.reverse) none true 300 9500
    runCase "explicit_only150" (mkRightSepConj atoms) (some names) true 250 3500

end

/-! ## 3. `isLargeBlobConst` Unit Tests -/

private def sampleCodeAtom : CodeAtom :=
  { id := ⟨"unit.o", 0⟩, debugName := "f", align := 4, bytes := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8] }

private def sampleDataAtom : ObjDataAtom :=
  { id := ⟨"unit.o", 1⟩, debugName := "d", kind := .rodata, align := 4, size := 4,
    bytes := [1#8, 2#8, 3#8, 4#8] }

private def sampleObjUnit : ObjUnit :=
  { name := "unit.o", code := [sampleCodeAtom], data := [sampleDataAtom] }

private def sampleLinkPlacement : LinkPlacement := {}

private def sampleSmallNat : Nat := 42

meta section

private def runBlobConstTests : MetaM Unit := do
  let env := (← getEnv).setExporting false
  let checkBlob (nm : Name) (expected : Bool) : MetaM Unit := do
    let some info := env.find? nm
      | throwError "isLargeBlobConst test: missing constant {nm}"
    let actual := isLargeBlobConst info
    if actual != expected then
      throwError "isLargeBlobConst {nm}: expected {expected}, got {actual}"
  checkBlob ``sampleCodeAtom true
  checkBlob ``sampleDataAtom true
  checkBlob ``sampleObjUnit true
  checkBlob ``sampleLinkPlacement true
  checkBlob ``sampleSmallNat false

end

run_meta runBlobConstTests

set_option maxHeartbeats 40000 in
run_meta runSolvePureBench

set_option maxHeartbeats 20000 in
run_meta runFrameBench150

/-! ## 4. `reify_gen_atom%` at Default `maxRecDepth` (`512`) & `extract_loaded_ctx` Compatibility -/

public section

@[expose] def reified5120CodeAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLarge5120CodeAtom"

@[expose] def reified4000DataAtom : ObjDataAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extRaw4000DataAtom"

@[expose] def reified12288CodeAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLarge12288CodeAtom"

@[expose] noncomputable def reified12288CodeAtomNc : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLarge12288CodeAtom"

@[expose] def reifiedChunkedRelocsCodeAtom : CodeAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extChunkedRelocsCodeAtom"

@[expose] noncomputable def reifiedLargeRelocsDataAtomNc : ObjDataAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLargeRelocsDataAtom"

end

-- Verify `reify_gen_atom%` emits balanced `List.append` + `cons16` chunks for `> 4096B` /
-- `*_includeBytes*`-chunked atoms, while preserving `≤ 4096B` raw `List.cons` payloads verbatim
-- so direct elaborator `isDefEq` against generated atoms stays `O(1)` at `recDepth = 0`.
run_meta do
  let env ← getEnv
  for nm in #[``reified5120CodeAtom, ``reified12288CodeAtom, ``reified12288CodeAtomNc] do
    let some (.defnInfo info) := env.find? nm | throwError "missing {nm}"
    let (_, args) := info.value.cleanupAnnotations.getAppFnArgs
    if !args[3]!.cleanupAnnotations.isAppOfArity ``List.append 3 then
      throwError "{nm}: expected balanced `List.append` chunks, got {args[3]!.cleanupAnnotations.getAppFn}"
  let some (.defnInfo info4k) := env.find? ``reified4000DataAtom | throwError "missing 4k"
  let (_, args4k) := info4k.value.cleanupAnnotations.getAppFnArgs
  if !args4k[5]!.cleanupAnnotations.isAppOfArity ``List.cons 3 then
    throwError "reified4000DataAtom: expected preserved `List.cons` for ≤ 4096B raw atom, got {args4k[5]!.cleanupAnnotations.getAppFn}"

/-- Direct elaborator `rfl` between a `≤ 4096B` reified atom and its generated raw `List.cons`
    counterpart succeeds at default `maxRecDepth` (`512`) via `O(1)` structural `Expr.eqv`. -/
theorem reified4000_direct_rfl :
    reified4000DataAtom = AtomSep.Testing.ReifyAtomFixture.extRaw4000DataAtom :=
  rfl

/-- Matching re-chunked `reify_gen_atom%` atoms (`4,000B` raw `List.cons`, `5,120B` chunked, and
    `12,288B` chunked) against `include_bytes%`-style atoms through `extract_loaded_ctx` succeeds
    at default `maxRecDepth` (`512`) and verifies kernel-level `rfl` definitional equality. -/
theorem extract_loaded_ctx_reified_cross_repr (pl : LinkPlacement) :
    (CodeAtomLoaded AtomSep.Testing.ReifyAtomFixture.extLarge5120CodeAtom pl ∗
     RODataAtomLoaded AtomSep.Testing.ReifyAtomFixture.extRaw4000DataAtom pl ∗
     CodeAtomLoaded AtomSep.Testing.ReifyAtomFixture.extLarge12288CodeAtom pl ∗
     CodeAtomLoaded AtomSep.Testing.ReifyAtomFixture.extChunkedRelocsCodeAtom pl ∗
     RODataAtomLoaded AtomSep.Testing.ReifyAtomFixture.extLargeRelocsDataAtom pl) ⊢
    (CodeAtomLoaded reified5120CodeAtom pl ∗
     RODataAtomLoaded reified4000DataAtom pl ∗
     CodeAtomLoaded reified12288CodeAtom pl ∗
     CodeAtomLoaded reified12288CodeAtomNc pl ∗
     CodeAtomLoaded reifiedChunkedRelocsCodeAtom pl ∗
     RODataAtomLoaded reifiedLargeRelocsDataAtomNc pl) := by
  extract_loaded_ctx

-- Regression tests for `proveConcreteBytesEq?` on `≤ 128`-byte raw `List.cons` (both `BitVec.ofNat`
-- and `OfNat.ofNat` literals) vs `cons16` chunks, and non-canonical `64B ++ 64B` `List.append` splits.
private def smallRaw32OfNat : List (BitVec 8) :=
  [0#8, 1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8, 9#8, 10#8, 11#8, 12#8, 13#8, 14#8, 15#8,
   16#8, 17#8, 18#8, 19#8, 20#8, 21#8, 22#8, 23#8, 24#8, 25#8, 26#8, 27#8, 28#8, 29#8, 30#8, 31#8]

private def smallRaw4OfNat : List (BitVec 8) :=
  [0#8, 1#8, 2#8, 3#8]

run_meta do
  let env := (← getEnv).setExporting false
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  let consExpr := mkApp (mkConst ``List.cons [Level.zero]) bv8
  let nilExpr := mkApp (mkConst ``List.nil [Level.zero]) bv8
  let mkBv8 (b : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b)
  let mkRaw (lo hi : Nat) : Expr := Id.run do
    let mut acc := nilExpr
    for i in [0 : hi - lo] do
      acc := mkApp2 consExpr (mkBv8 (hi - 1 - i)) acc
    return acc
  let mkCons16 (lo hi : Nat) : Expr := Id.run do
    let c16 := mkConst `AtomSep.ObjLink.cons16
    let mut acc := nilExpr
    let mut pos := hi
    while pos > lo do
      pos := pos - 16
      let mut f := c16
      for j in [0 : 16] do
        f := mkApp f (mkBv8 (pos + j))
      acc := mkApp f acc
    return acc
  let assertProves (label : String) (e1 e2 : Expr) : MetaM Unit := do
    match AtomSep.ObjLink.proveConcreteBytesEq? env e1 e2 with
    | none => throwError "{label}: expected `proveConcreteBytesEq?` to succeed, got `none`"
    | some prf =>
      check prf
      let ty ← inferType prf
      let expected := mkApp3 (mkConst ``Eq [Level.one]) listBv8 e1 e2
      if !(← isDefEq ty expected) then
        throwError "{label}: proof type mismatch: got {ty}, expected {expected}"
  -- 1. 32B raw `List.cons` (`BitVec.ofNat`) vs 32B `cons16`
  assertProves "raw32_vs_cons16_32" (mkRaw 0 32) (mkCons16 0 32)
  -- 2. 32B raw `List.cons` (`OfNat.ofNat`) vs 32B `cons16`
  let some (.defnInfo raw32Info) := env.find? ``smallRaw32OfNat | throwError "missing smallRaw32OfNat"
  assertProves "raw32_ofNat_vs_cons16_32" raw32Info.value (mkCons16 0 32)
  -- 3. 4B raw `List.cons` (`OfNat.ofNat`) vs 4B `List.cons` (`BitVec.ofNat`)
  let some (.defnInfo raw4Info) := env.find? ``smallRaw4OfNat | throwError "missing smallRaw4OfNat"
  assertProves "raw4_ofNat_vs_raw4_bvOfNat" raw4Info.value (mkRaw 0 4)
  -- 4. Non-canonical `64B ++ 64B` split must not be treated as a canonical 128B append tree
  let split64 := mkApp3 (mkConst ``List.append [Level.zero]) bv8 (mkCons16 0 64) (mkCons16 64 128)
  if (AtomSep.ObjLink.proveConcreteBytesEq? env split64 (mkCons16 0 128)).isSome then
    throwError "split64_vs_128: expected `none` on non-canonical 64B ++ 64B append tree"

/-- `ipm frame [...]` right-associates left-nested residual goals `((A ∗ (B ∗ C)) ∗ D)` into
    `B ∗ (C ∗ D)` after framing `A`, matching downstream `ipm goal split` expectations. -/
theorem frame_right_assoc_residual (A B C D : SepProp) :
    (A ∗ B ∗ C ∗ D) ⊢ (((A ∗ (B ∗ C)) ∗ D)) := by
  ipm enter as [hA, [hB, [hC, hD]]]
  ipm frame [hA]
  ipm goal split left [hB]
  · ipm frame [hB]
  · ipm goal split left [hC]
    · ipm frame [hC]
    · ipm frame [hD]

/-- `ipm frame [...]` preserves nested `∗` groupings inside untouched right subtrees
    (e.g. `B ∗ ((C ∗ D) ∗ E)` stays grouped so `ipm goal split left [hC, hD]` splits off `C ∗ D`). -/
theorem frame_preserves_right_subtree_grouping (A B C D E : SepProp) :
    (A ∗ B ∗ C ∗ D ∗ E) ⊢ (A ∗ (B ∗ ((C ∗ D) ∗ E))) := by
  ipm enter as [hA, [hB, [hC, [hD, hE]]]]
  ipm frame [hA]
  ipm goal split left [hB]
  · ipm frame [hB]
  · ipm goal split left [hC, hD]
    · ipm frame [hC, hD]
    · ipm frame [hE]

/-- Framing out an inner atom (`B`) exposes a residual goal matching a compound `∗` hypothesis
    (`hAC : A ∗ C ∗ D`) verbatim on the follow-up batch pass. -/
theorem frame_compound_hyp_after_inner_framing (A B C D : SepProp) :
    (B ∗ (A ∗ C ∗ D)) ⊢ (A ∗ B ∗ C ∗ D) := by
  ipm enter as [hB, hACD]
  ipm frame [hB, hACD]

/-! ## 5. `prove_bytes_eq`, `prove_bytes_len`, & `prove_atom_eq` 38 KiB Perf & Regression Tests -/

public section

@[expose] noncomputable def reified38076DataAtom : ObjDataAtom :=
  reify_gen_atom% "AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom"

end

-- All 38,076-byte tests below run at DEFAULT `maxRecDepth` (`512`) with zero overrides.

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_38k_cert :
    AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes.length = 38076 := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_38k_cert_eq_atom_size :
    AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes.length =
      AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.size := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_38k_atom_bytes :
    AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.bytes.length =
      AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.size := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_38k_reified_flipped :
    38076 = reified38076DataAtom.bytes.length := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_noncanon_append :
    (smallRaw32OfNat ++ smallRaw4OfNat).length = 36 := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_len_empty :
    ([] : List (BitVec 8)).length = 0 := by
  prove_bytes_len

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_eq_38k_atom_vs_cert :
    AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.bytes =
      AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes := by
  prove_bytes_eq

set_option maxHeartbeats 200000 in
theorem test_prove_bytes_eq_38k_reified_vs_include :
    reified38076DataAtom.bytes = AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.bytes := by
  prove_bytes_eq

set_option maxHeartbeats 200000 in
theorem test_prove_atom_eq_38k_data_cross_repr :
    reified38076DataAtom = AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom := by
  prove_atom_eq

set_option maxHeartbeats 200000 in
theorem test_prove_atom_eq_12k_code_cross_repr :
    reified12288CodeAtom = AtomSep.Testing.ReifyAtomFixture.extLarge12288CodeAtom := by
  prove_atom_eq

set_option maxHeartbeats 200000 in
theorem test_prove_atom_eq_38k_bytes_proj :
    reified38076DataAtom.bytes = AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes := by
  prove_atom_eq

/-- error: prove_bytes_len: byte list has length 38076, which is not definitionally equal to `38075` -/
#guard_msgs in
theorem test_prove_bytes_len_mismatch :
    AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes.length = 38075 := by
  prove_bytes_len

/-- error: prove_bytes_eq: bytes differ at offset 0 (53 vs 54) -/
#guard_msgs in
theorem test_prove_bytes_eq_mismatch :
    AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom.bytes =
      AtomSep.Testing.ReifyAtomFixture.extLarge38076MismatchAtom.bytes := by
  prove_bytes_eq

/-- error: prove_atom_eq: failed to prove `.bytes` equality at bounded depth -/
#guard_msgs in
theorem test_prove_atom_eq_mismatch :
    AtomSep.Testing.ReifyAtomFixture.extLarge38076DataAtom =
      AtomSep.Testing.ReifyAtomFixture.extLarge38076MismatchAtom := by
  prove_atom_eq

-- Direct `proveConcreteBytesLen?` MetaM verification at 38,076 bytes (kernel type-check).
run_meta do
  let env := (← getEnv).setExporting false
  let e := mkConst ``AtomSep.Testing.ReifyAtomFixture.extCert38076Bytes
  match AtomSep.ObjLink.proveConcreteBytesLen? env e with
  | none => throwError "proveConcreteBytesLen? failed on 38076B extCert38076Bytes"
  | some (n, prf) =>
    if n != 38076 then
      throwError "proveConcreteBytesLen? returned {n}, expected 38076"
    check prf

end AtomSep.Testing.IpmAndReifyPerf
