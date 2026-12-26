/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64
import ProofLib.Arm64.Testing.CodeWordTreeReuseFixtures
meta import Lean
meta import ProofLib.Arm64.SymExec.Stepper
meta import ProofLib.Arm64.Testing.CodeWordTreeReuseFixtures

/-!
# Regression & Perf Tests: `CodeWordTree`, `BytesPartTree`, `BitVec.ofNat` Peeling, & `omega_only`

Covers:
1. Same-module and cross-module reuse of `#derive_code_word_tree` (`codeWordTreeExt`) and
   naming-convention (`<atom>_wtree` / `<atom>_wtree_ok`) pairs across separate async theorem
   branches, asserting via proof-term inspection that ZERO duplicate `_wtree_ok` auxiliary
   declarations are synthesized.
2. `private #derive_code_word_tree` for privately defined atoms in a `module` file, plus negative
   `#guard_msgs` checks.
3. Unit tests for `decomposeRootOffset`, `matchAddrOffset?`, and `collectBv64AffineTerms` on
   `BitVec.ofNat 64 (e + k)`, `BitVec.ofNat 64 (k + e)`, nested sums, and `(root + c) + sym`.
4. 24-atom `ptsTo (base + BitVec.ofNat 64 (12 * i + k)) .full [b]` 12-byte swap `LDRB`/`STRB`
   symbolic execution benchmark verifying Pass-1 exact matching and fast stepping.
5. Un-derived `4,096`-word `CodeAtom` automatic 256-word chunked stepping, cross-chunk stepping,
   proof-term verification of `codeWordAt_of_chunkLookup`, and positive/negative `ValidChunk`
   unit tests.
6. `BytesPartTree.check` / `matchDropBytes` edge-case leaf length tests (`0`, `1`, `3`, `4`, `63`,
   `64`, `65`, `128` bytes) with `BytesPartTree.slice_of_check` and negative mismatch/length tests.
7. `omega_only` positive unit tests, `#guard_msgs` negative tests, and a `200`-hyp crowded-context
   benchmark under a `50,000`-heartbeat cap.
-/

set_option autoImplicit false

namespace AtomSep.Testing.StepperWtreeAddrPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink
open AtomSep.Testing.CodeWordTreeReuseFixtures

/-! ## 1. Cross-Module & Module-Private `CodeWordTree` Reuse -/

theorem cross_mod_reuse_1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x40#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x50#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x50
  exact Reaches.refl _ _ _

theorem cross_mod_reuse_2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr bigWidgetAtom.id + 0x180#64)
      (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr bigWidgetAtom.id + 0x190#64⌝ ∗
        (CodeAtomLoaded bigWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x190
  exact Reaches.refl _ _ _

theorem cross_mod_non_exposed_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr nonExposedWidgetAtom.id)
      (CodeAtomLoaded nonExposedWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr nonExposedWidgetAtom.id + 12#64⌝ ∗
        (CodeAtomLoaded nonExposedWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 3#64 } ∗ R)) := by
  sym_steps to 0x0c
  exact Reaches.refl _ _ _

theorem cross_mod_alias_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr aliasWidgetAtom.id)
      (CodeAtomLoaded aliasWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr aliasWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded aliasWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem cross_mod_naming_conv_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr namingWidgetAtom.id)
      (CodeAtomLoaded namingWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr namingWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded namingWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem cross_mod_multi_reuse (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr multiAtomB.id)
      (CodeAtomLoaded multiAtomB pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr multiAtomB.id + 8#64⌝ ∗
        (CodeAtomLoaded multiAtomB pl ∗ regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

private def privWidgetAtom : CodeAtom :=
  { id := { unit := "priv_widget.o", idx := 0 }
    align := 4
    bytes := wordsToBytes (List.replicate 16 0x91000400#32 ++ [0xd65f03c0#32]) }

private #derive_code_word_tree privWidgetAtom

theorem priv_reuse_1 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr privWidgetAtom.id)
      (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr privWidgetAtom.id + 8#64⌝ ∗
        (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x08
  exact Reaches.refl _ _ _

theorem priv_reuse_2 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr privWidgetAtom.id + 0x20#64)
      (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr privWidgetAtom.id + 0x28#64⌝ ∗
        (CodeAtomLoaded privWidgetAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x28
  exact Reaches.refl _ _ _

-- Verify that every proof above directly references the pre-derived `*_wtree_ok` theorem and
-- synthesized ZERO per-theorem auxiliary `_wtree_ok` declarations.
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  let assertUsesOnly (thmNm expectedOkNm : Name) : CommandElabM Unit := do
    let some (.thmInfo info) := env.find? thmNm
      | throwError "expected theorem `{thmNm}` in environment"
    let consts := info.value.getUsedConstants
    unless consts.contains expectedOkNm do
      throwError "theorem `{thmNm}` did not reuse expected `{expectedOkNm}`"
    for c in consts do
      let s := c.toString
      if (s.endsWith "_wtree_ok" || (s.splitOn "._wtree_ok").length > 1) && c != expectedOkNm then
        throwError "theorem `{thmNm}` unexpectedly synthesized duplicate `{c}` (expected only `{expectedOkNm}`)"
  assertUsesOnly ``cross_mod_reuse_1 ``bigWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_reuse_2 ``bigWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_non_exposed_reuse ``nonExposedWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_alias_reuse ``customWidgetTree_wtree_ok
  assertUsesOnly ``cross_mod_naming_conv_reuse ``namingWidgetAtom_wtree_ok
  assertUsesOnly ``cross_mod_multi_reuse ``multiAtomB_wtree_ok
  assertUsesOnly ``priv_reuse_1 ``privWidgetAtom_wtree_ok
  assertUsesOnly ``priv_reuse_2 ``privWidgetAtom_wtree_ok

private def notAnAtom : Nat := 42

/--
error: `#derive_code_word_tree`: expected `_private.ProofLib.Arm64.Testing.StepperWtreeAddrPerfTests.0.AtomSep.Testing.StepperWtreeAddrPerf.notAnAtom` to have type `AtomSep.ObjLink.CodeAtom`, got:
  Nat
-/
#guard_msgs in
private #derive_code_word_tree notAnAtom

private def emptyCodeAtom : CodeAtom :=
  { id := { unit := "empty.o", idx := 0 }, align := 4, bytes := [] }

/--
error: `#derive_code_word_tree`: failed to extract a non-empty 4-byte-aligned `CodeWordTree` from `_private.ProofLib.Arm64.Testing.StepperWtreeAddrPerfTests.0.AtomSep.Testing.StepperWtreeAddrPerf.emptyCodeAtom` (check that `bytes` is closed and non-empty, `align` is 4-byte aligned, `relocs` are sorted, and imported atoms are `@[expose]`)
-/
#guard_msgs in
private #derive_code_word_tree emptyCodeAtom

/-! ## 2. Unit Tests: `decomposeRootOffset`, `matchAddrOffset?`, & `collectBv64AffineTerms` -/

open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  liftTermElabM do
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let natTy := mkConst ``Nat
    withLocalDeclD `base bv64 fun base =>
    withLocalDeclD `i natTy fun i =>
    withLocalDeclD `off natTy fun off => do
      let twelveI ← mkAppM ``HMul.hMul #[mkNatLit 12, i]
      let bvTwelveI := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) twelveI
      let basePlusI ← mkAppM ``HAdd.hAdd #[base, bvTwelveI]
      let ea5 ← mkAppM ``HAdd.hAdd #[basePlusI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 5)]
      let iPlus5 ← mkAppM ``HAdd.hAdd #[twelveI, mkNatLit 5]
      let fivePlusI ← mkAppM ``HAdd.hAdd #[mkNatLit 5, twelveI]
      let nested5 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[twelveI, mkNatLit 4], mkNatLit 1]
      let bufRight ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5]
      let bufLeft ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) fivePlusI]
      let bufNested ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nested5]
      -- Pass-1 exact match for right, left, and nested `BitVec.ofNat 64 (e + k)`
      for (label, buf) in #[("right", bufRight), ("left", bufLeft), ("nested", bufNested)] do
        let some (offSlice, hExact?, hSlice) ← SymExecImpl.matchAddrOffset? ea5 buf
          | throwError "Pass-1 matchAddrOffset? missed on `{label}`"
        unless offSlice == 0 && hExact?.isSome do
          throwError "Pass-1 matchAddrOffset? returned off={offSlice}, exact={hExact?.isSome} on `{label}`"
        check hSlice
        check hExact?.get!
      -- Commuted `(base + 16#64) + BitVec.ofNat 64 (12 * i + 5)` vs `(base + BitVec.ofNat 64 (12 * i)) + 21#64`
      let base16 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
      let bufComm ← mkAppM ``HAdd.hAdd #[base16, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5]
      let ea21 ← mkAppM ``HAdd.hAdd #[basePlusI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 21)]
      let some (offC, hExactC?, hSliceC) ← SymExecImpl.matchAddrOffset? ea21 bufComm
        | throwError "Pass-1 matchAddrOffset? missed on commuted `(base + 16#64) + ofNat (12*i + 5)`"
      unless offC == 0 && hExactC?.isSome do
        throwError "expected exact offset 0 on commuted case, got {offC}"
      check hSliceC
      check hExactC?.get!
      -- Bare `BitVec.ofNat 64 (12 * i + 5)` vs `BitVec.ofNat 64 (12 * i) + 5#64`
      let bareEa ← mkAppM ``HAdd.hAdd #[bvTwelveI, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 5)]
      let bareBuf := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) iPlus5
      let some (offB, hExactB?, hSliceB) ← SymExecImpl.matchAddrOffset? bareEa bareBuf
        | throwError "Pass-1 matchAddrOffset? missed on bare `ofNat (12*i + 5)`"
      unless offB == 0 && hExactB?.isSome do
        throwError "expected exact offset 0 on bare case, got {offB}"
      check hSliceB
      check hExactB?.get!
      -- Local `let`-bound base hiding `BitVec.ofNat 64 (896 + 12 * i)` matched against expanded buffer
      let off896 ← mkAppM ``HAdd.hAdd #[mkNatLit 896, twelveI]
      let base896 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) off896]
      let buf896 ← mkAppM ``HAdd.hAdd #[base896, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
      withLetDecl `rTmp bv64 base896 fun rTmp => do
        let eaLet ← mkAppM ``HAdd.hAdd #[rTmp, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 16)]
        let some (offLet, hExactLet?, hSliceLet) ← SymExecImpl.matchAddrOffset? eaLet buf896
          | throwError "Pass-1 matchAddrOffset? missed when `let`-bound temporary hides `ofNat (896 + 12*i)`"
        unless offLet == 0 && hExactLet?.isSome do
          throwError "expected exact offset 0 on `let`-bound case, got {offLet}"
        check hSliceLet
        check hExactLet?.get!
      -- Explicit local `BitVec 64` equality takes precedence over sub-term peeling/commuting
      withLocalDeclD `x20 bv64 fun x20 =>
      withLocalDeclD `x13 bv64 fun x13 => do
        let x20PlusX13 ← mkAppM ``HAdd.hAdd #[x20, x13]
        let posSub1 ← mkAppM ``HSub.hSub #[off, mkNatLit 1]
        let basePosSub1 ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) posSub1]
        let posSub1PlusI ← mkAppM ``HAdd.hAdd #[posSub1, i]
        let targetAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) posSub1PlusI]
        let wrapArg ← mkAppM ``HAdd.hAdd #[off, mkNatLit 18446744073709551615]
        let wrapAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) wrapArg]
        let eqX20 ← mkEq x20 basePosSub1
        let eqAddr ← mkEq x20PlusX13 targetAddr
        let eqWrap ← mkEq wrapAddr basePosSub1
        withLocalDeclD `hx20 eqX20 fun _ =>
        withLocalDeclD `haddr eqAddr fun _ =>
        withLocalDeclD `hwrap eqWrap fun _ => do
          let some (off1, hEx1?, hSl1) ← SymExecImpl.matchAddrOffset? x20PlusX13 targetAddr
            | throwError "Pass-1 matchAddrOffset? failed to honor explicit local `haddr : x20 + x13 = targetAddr`"
          unless off1 == 0 && hEx1?.isSome do
            throwError "expected exact offset 0 on local `haddr`, got {off1}"
          check hSl1; check hEx1?.get!
          let some (off2, hEx2?, hSl2) ← SymExecImpl.matchAddrOffset? wrapAddr basePosSub1
            | throwError "Pass-1 matchAddrOffset? failed to honor explicit local `hwrap`"
          unless off2 == 0 && hEx2?.isSome do
            throwError "expected exact offset 0 on local `hwrap`, got {off2}"
          check hSl2; check hEx2?.get!
      -- `collectBv64AffineTerms` peels both closed and symbolic `Nat` addends inside `BitVec.ofNat 64`
      let (cR, tR) ← SymExecImpl.collectBv64AffineTerms bufRight true
      unless cR == 5#64 && tR.size == 2 do
        throwError "collectBv64AffineTerms right: expected (5#64, 2 terms), got ({cR}, {tR.size})"
      let (cL, tL) ← SymExecImpl.collectBv64AffineTerms bufLeft true
      unless cL == 5#64 && tL.size == 2 do
        throwError "collectBv64AffineTerms left: expected (5#64, 2 terms), got ({cL}, {tL.size})"
      let symPlus5 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[off, mkNatLit 5], twelveI]
      let bufSym ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) symPlus5]
      let (cS, tS) ← SymExecImpl.collectBv64AffineTerms bufSym true
      unless cS == 5#64 && tS.size == 3 do
        throwError "collectBv64AffineTerms sym+5+12*i: expected (5#64, 3 terms), got ({cS}, {tS.size})"

/-! ## 3. 24-Atom `LDRB`/`STRB` 12-Byte Swap Benchmark (`BitVec.ofNat 64 (12 * i + k)`) -/

private def swapByteWords (k : Nat) : List (BitVec 32) :=
  let imm := BitVec.ofNat 32 (k <<< 10)
  [ 0x39400002#32 + imm, -- ldrb w2, [x0, #k]
    0x39400023#32 + imm, -- ldrb w3, [x1, #k]
    0x39000003#32 + imm, -- strb w3, [x0, #k]
    0x39000022#32 + imm  -- strb w2, [x1, #k]
  ]

private def swap12Atom : CodeAtom :=
  { id := { unit := "swap12_bench.o", idx := 0 }
    debugName := "swap12"
    align := 4
    bytes := wordsToBytes ((List.range 12).flatMap swapByteWords ++ [0xd65f03c0#32]) }

private #derive_code_word_tree swap12Atom

/-- 24 single-byte `ptsTo (base + BitVec.ofNat 64 (12 * {i,j} + k)) .full [b]` atoms swapped by
    48 `LDRB`/`STRB` instructions addressing `(base + BitVec.ofNat 64 (12 * {i,j})) + k#64`.
    Every memory op hits Pass-1 exact match in `matchAddrOffset?` without falling back to
    `matchSymAddrFallbackDiff?`. -/
theorem bench_swap12_ofNat_24_atoms
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (base : BitVec 64) (i j : Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : BitVec 8)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : BitVec 8) :
    let rb := { rb0 with
      x0 := base + BitVec.ofNat 64 (12 * i)
      x1 := base + BitVec.ofNat 64 (12 * j) }
    Reaches onExit (pl.atomAddr swap12Atom.id)
      (CodeAtomLoaded swap12Atom pl ∗ regsOwn rb ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 0)) .full [a0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 1)) .full [a1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 2)) .full [a2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 3)) .full [a3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 4)) .full [a4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 5)) .full [a5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 6)) .full [a6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 7)) .full [a7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 8)) .full [a8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 9)) .full [a9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 10)) .full [a10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 11)) .full [a11] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 0)) .full [b0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 1)) .full [b1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 2)) .full [b2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 3)) .full [b3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 4)) .full [b4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 5)) .full [b5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 6)) .full [b6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 7)) .full [b7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 8)) .full [b8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 9)) .full [b9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 10)) .full [b10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 11)) .full [b11])
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded swap12Atom pl ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 0)) .full [b0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 1)) .full [b1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 2)) .full [b2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 3)) .full [b3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 4)) .full [b4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 5)) .full [b5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 6)) .full [b6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 7)) .full [b7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 8)) .full [b8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 9)) .full [b9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 10)) .full [b10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * i + 11)) .full [b11] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 0)) .full [a0] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 1)) .full [a1] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 2)) .full [a2] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 3)) .full [a3] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 4)) .full [a4] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 5)) .full [a5] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 6)) .full [a6] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 7)) .full [a7] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 8)) .full [a8] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 9)) .full [a9] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 10)) .full [a10] ∗
        ptsTo (base + BitVec.ofNat 64 (12 * j + 11)) .full [a11]) := by
  dsimp only
  sym_steps to 0xc0
  sym_ret

/-! ## 4. Un-Derived `4,096`-Word `CodeAtom` Chunked Stepping & `CodeWordTree.ValidChunk` Tests -/

/-- 64-byte (16-word) chunk of `ADD X0, X0, #1` (`0x91000400#32`, little-endian). -/
private def addX0OneBytes64 : List (BitVec 8) :=
  [ 0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8,
    0x00#8, 0x04#8, 0x00#8, 0x91#8, 0x00#8, 0x04#8, 0x00#8, 0x91#8 ]

/-- Strictly right-associated 64-byte chunk concatenation (`n * 64` bytes). -/
private def repAddX0One64 : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => addX0OneBytes64 ++ repAddX0One64 n

/-- Large `4,096`-word (`16,384`-byte) un-derived `CodeAtom` with sorted `.call26` relocations
    and intentionally NO `#derive_code_word_tree`, exercising the automatic `256`-word chunked
    `CodeWordTree.ValidChunk` fallback in `sym_steps`. -/
private def big4096UnderivedAtom : CodeAtom :=
  { id := { unit := "big4096_underived.o", idx := 0 }
    debugName := "big4096_underived"
    align := 4
    bytes := repAddX0One64 256
    relocs :=
      [ { offset := 0x0100, kind := .call26, target := .sym "callee0" false, addend := 0 }
      , { offset := 0x1000, kind := .call26, target := .sym "callee1" false, addend := 0 }
      , { offset := 0x199c, kind := .call26, target := .sym "callee2" false, addend := 0 }
      , { offset := 0x3000, kind := .call26, target := .sym "callee3" false, addend := 0 } ] }

theorem bench_underived_4096_two_steps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr big4096UnderivedAtom.id + 0x1990#64)
      (CodeAtomLoaded big4096UnderivedAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr big4096UnderivedAtom.id + 0x1998#64⌝ ∗
        (CodeAtomLoaded big4096UnderivedAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x1998
  exact Reaches.refl _ _ _

theorem test_underived_4096_cross_chunk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr big4096UnderivedAtom.id + 0x03fc#64)
      (CodeAtomLoaded big4096UnderivedAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr big4096UnderivedAtom.id + 0x0404#64⌝ ∗
        (CodeAtomLoaded big4096UnderivedAtom pl ∗ regsOwn { rb with x0 := rb.x0 + 2#64 } ∗ R)) := by
  sym_steps to 0x0404
  exact Reaches.refl _ _ _

-- Verify that stepping an un-derived 4,096-word atom uses `codeWordAt_of_chunkLookup` and
-- NEVER synthesizes or calls whole-atom `codeWordAt_of_lookup`.
open Lean Meta Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  for thmNm in #[``bench_underived_4096_two_steps, ``test_underived_4096_cross_chunk] do
    let some (.thmInfo info) := env.find? thmNm
      | throwError "expected theorem `{thmNm}` in environment"
    let consts := info.value.getUsedConstants
    unless consts.contains ``CodeWordTree.codeWordAt_of_chunkLookup do
      throwError "theorem `{thmNm}` did not use `CodeWordTree.codeWordAt_of_chunkLookup`"
    if consts.contains ``CodeWordTree.codeWordAt_of_lookup then
      throwError "theorem `{thmNm}` unexpectedly used whole-atom `CodeWordTree.codeWordAt_of_lookup`"

/-- 4-word chunk covering byte offsets `0x1990..0x199c` (`startWord = 1636`), where `0x199c`
    (`localIdx = 3`) is a `.call26` relocation site. -/
private def chunk4At1990 : CodeWordTree :=
  .branch 2
    (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
    (.branch 1 (.leaf (some 0x91000400#32)) (.relocLeaf 0x91000400#32))

theorem test_validChunk_positive :
    chunk4At1990.ValidChunk big4096UnderivedAtom 1636 4 = true := rfl

theorem test_codeWordAt_of_chunkLookup_unit (pl : LinkPlacement) :
    CodeAtomLoaded big4096UnderivedAtom pl ⊢
      CodeWordAt big4096UnderivedAtom.id pl 0x1990 0x91000400#32 :=
  CodeWordTree.codeWordAt_of_chunkLookup test_validChunk_positive (localIdx := 0)

theorem test_chunkLookup_reloc_none :
    chunk4At1990.lookup 3 = none := rfl

theorem test_word32OfBytesLE_of_chunkLookupRaw_reloc :
    Arm64.word32OfBytesLE big4096UnderivedAtom.bytes 0x199c = 0x91000400#32 :=
  CodeWordTree.word32OfBytesLE_of_chunkLookupRaw test_validChunk_positive (localIdx := 3)

theorem test_word32MaskEq_of_chunkLookupRaw_reloc :
    (Arm64.word32OfBytesLE big4096UnderivedAtom.bytes 0x199c) &&& 0xffc003ff#32 = 0x91000000#32 :=
  CodeWordTree.word32MaskEq_of_chunkLookupRaw test_validChunk_positive (localIdx := 3)

theorem test_validChunk_negative_mismatch_word :
    (CodeWordTree.leaf (some 0x91000401#32)).ValidChunk big4096UnderivedAtom 1636 1 = false := rfl

theorem test_validChunk_negative_reloc_as_nonreloc :
    (CodeWordTree.leaf (some 0x91000400#32)).ValidChunk big4096UnderivedAtom 1639 1 = false := rfl

theorem test_validChunk_negative_reloc_mismatch_word :
    (CodeWordTree.relocLeaf 0x91000401#32).ValidChunk big4096UnderivedAtom 1639 1 = false := rfl

theorem test_validChunk_negative_out_of_bounds :
    (CodeWordTree.leaf (some 0x91000400#32)).ValidChunk big4096UnderivedAtom 4096 1 = false := rfl

/-! ## 5. `BytesPartTree.check` / `matchDropBytes` Boundary Edge-Case Tests -/

private def mkTestBytes (start : Nat) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => BitVec.ofNat 8 (start % 256) :: mkTestBytes (start + 1) n

private def flipByteAt : Nat → List (BitVec 8) → List (BitVec 8)
  | _, [] => []
  | 0, b :: bs => (b ^^^ 0xff#8) :: bs
  | n + 1, b :: bs => b :: flipByteAt n bs

private def partSeg0 : List (BitVec 8) := mkTestBytes 0 0
private def partSeg1 : List (BitVec 8) := mkTestBytes 1 1
private def partSeg3 : List (BitVec 8) := mkTestBytes 2 3
private def partSeg4 : List (BitVec 8) := mkTestBytes 5 4
private def partSeg63 : List (BitVec 8) := mkTestBytes 9 63
private def partSeg64 : List (BitVec 8) := mkTestBytes 72 64
private def partSeg65 : List (BitVec 8) := mkTestBytes 136 65
private def partSeg128 : List (BitVec 8) := mkTestBytes 201 128

private def partEdgeBytes : List (BitVec 8) :=
  partSeg0 ++ partSeg1 ++ partSeg3 ++ partSeg4 ++ partSeg63 ++ partSeg64 ++ partSeg65 ++ partSeg128

private def partEdgeTree : BytesPartTree :=
  BytesPartTree.ofSized
    [ (0, partSeg0), (1, partSeg1), (3, partSeg3), (4, partSeg4),
      (63, partSeg63), (64, partSeg64), (65, partSeg65), (128, partSeg128) ]

theorem test_bytesPartTree_empty_leaf :
    (BytesPartTree.leaf []).check [] 0 = true := rfl

theorem test_bytesPartTree_empty_slice :
    ([] : List (BitVec 8)).length = 0 ∧
      (([] : List (BitVec 8)).drop 0).take 0 = [] := by
  have h := BytesPartTree.slice_of_check test_bytesPartTree_empty_leaf
  exact ⟨h.1, h.2 0 [] rfl⟩

theorem test_bytesPartTree_edge_check :
    partEdgeTree.check partEdgeBytes 328 = true := rfl

theorem test_bytesPartTree_edge_slices :
    partEdgeBytes.length = 328 ∧
      (partEdgeBytes.drop 0).take partSeg1.length = partSeg1 ∧
      (partEdgeBytes.drop 1).take partSeg3.length = partSeg3 ∧
      (partEdgeBytes.drop 4).take partSeg4.length = partSeg4 ∧
      (partEdgeBytes.drop 8).take partSeg63.length = partSeg63 ∧
      (partEdgeBytes.drop 71).take partSeg64.length = partSeg64 ∧
      (partEdgeBytes.drop 135).take partSeg65.length = partSeg65 ∧
      (partEdgeBytes.drop 200).take partSeg128.length = partSeg128 := by
  have ⟨hlen, hslice⟩ := BytesPartTree.slice_of_check test_bytesPartTree_edge_check
  refine ⟨hlen,
    hslice 0 partSeg1 rfl,
    hslice 1 partSeg3 rfl,
    hslice 4 partSeg4 rfl,
    hslice 8 partSeg63 rfl,
    hslice 71 partSeg64 rfl,
    hslice 135 partSeg65 rfl,
    hslice 200 partSeg128 rfl⟩

theorem test_bytesPartTree_single_63_64_65_128 :
    ((BytesPartTree.leaf partSeg63).check partSeg63 63 = true) ∧
    ((BytesPartTree.leaf partSeg64).check partSeg64 64 = true) ∧
    ((BytesPartTree.leaf partSeg65).check partSeg65 65 = true) ∧
    ((BytesPartTree.leaf partSeg128).check partSeg128 128 = true) :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Negative checks: byte mismatch at first byte, middle bytes (straddling 64B chunks), last byte,
-- and wrong total length / trailing or truncated input.
theorem test_bytesPartTree_neg_first_byte :
    partEdgeTree.check (flipByteAt 0 partEdgeBytes) 328 = false := rfl

theorem test_bytesPartTree_neg_middle_64_boundary :
    partEdgeTree.check (flipByteAt 199 partEdgeBytes) 328 = false ∧
    partEdgeTree.check (flipByteAt 264 partEdgeBytes) 328 = false :=
  ⟨rfl, rfl⟩

theorem test_bytesPartTree_neg_last_byte :
    partEdgeTree.check (flipByteAt 327 partEdgeBytes) 328 = false := rfl

theorem test_bytesPartTree_neg_wrong_length :
    partEdgeTree.check partEdgeBytes 327 = false ∧
    partEdgeTree.check partEdgeBytes 329 = false ∧
    partEdgeTree.check (partEdgeBytes ++ [0#8]) 329 = false ∧
    partEdgeTree.check (partEdgeBytes.take 327) 327 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 6. `omega_only` Positive, Negative (`#guard_msgs`), & 200-Hyp Crowded-Context Benchmark -/

theorem test_omega_only_bare_const (P Q : Prop) (_hp : P) (_hq : Q) (n : Nat) :
    n + 1 > n ∧ 2 + 3 = 5 := by
  omega_only

theorem test_omega_only_empty_list (P : Prop) (_hp : P) (n : Nat) :
    n + 0 = n := by
  omega_only []

theorem test_omega_only_named_hyps (P : Prop) (_hp : P) (a b c : Nat)
    (h1 : a < b) (h2 : b < c) (_h3 : a + c < 1000) :
    a + 2 ≤ c := by
  omega_only [h1, h2]

theorem test_omega_only_compound_terms (P : Prop) (_hp : P) (a b : Nat)
    (h : a + 3 ≤ b ∧ b < 100) :
    3 ≤ b := by
  omega_only [h.1, Nat.zero_le a]

theorem test_omega_only_let_dep (a b : Nat) (ha : a < 10) (_hb : b < 50) :
    let x := a + 5
    let y := b + 7
    let _z := y + 1
    x < 15 := by
  intro x y _z
  omega_only [x, ha]

theorem test_omega_only_leading_implication (P : Prop) (_hp : P) (a b : Nat) :
    a < b → a + 1 ≤ b := by
  omega_only

/--
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  d ≥ 0
  c ≥ 0
  c - d ≥ 0
where
 c := ↑a
 d := ↑b
-/
#guard_msgs in
theorem test_omega_only_neg_bare_missing_hyp (a b : Nat) (_h : a < b) : a + 1 ≤ b := by
  omega_only

/--
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  f ≥ 0
  e ≥ 0
  e - f ≥ -1
  d ≥ 0
  d - e ≥ 1
where
 d := ↑b
 e := ↑a
 f := ↑c
-/
#guard_msgs in
theorem test_omega_only_neg_missing_h2 (a b c : Nat) (h1 : a < b) (_h2 : b < c) : a + 2 ≤ c := by
  omega_only [h1]

section Crowded200Benchmark

open Lean Meta in
private meta def mkCrowded200Lets (kFvars : Array Expr) (target : Expr) (i : Nat)
    (accFvars : Array Expr) : MetaM Expr := do
  if _ : i < 20 then
    let ki := kFvars[i]!
    let val ← mkAppM ``Nat.max #[ki, mkNatLit (i + 1)]
    withLetDecl (Name.mkSimple s!"d{i}") (mkConst ``Nat) val fun lfv =>
      mkCrowded200Lets kFvars target (i + 1) (accFvars.push lfv)
  else
    mkForallFVars accFvars target (usedLetOnly := false)
termination_by 20 - i

open Lean Meta in
private meta def mkCrowded200Hyps (a b : Expr) (kFvars : Array Expr) (i : Nat)
    (accFvars : Array Expr) : MetaM Expr := do
  if _ : i < 60 then
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let natTy := mkConst ``Nat
    withLocalDeclD (Name.mkSimple s!"v{i}") bv64 fun vi =>
    withLocalDeclD (Name.mkSimple s!"k{i}") natTy fun ki => do
      -- 1. `BitVec 64` arithmetic/conditional hypothesis
      let vNat ← mkAppM ``BitVec.toNat #[vi]
      let c100 := mkNatLit (100 + i)
      let condV ← mkAppM ``LT.lt #[vNat, c100]
      let vPlus1 ← mkAppM ``HAdd.hAdd #[vi, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 1)]
      let vPlus2 ← mkAppM ``HAdd.hAdd #[vi, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 2)]
      let iteV ← mkAppM ``ite #[condV, vPlus1, vPlus2]
      let iteVNat ← mkAppM ``BitVec.toNat #[iteV]
      let bound64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
      let hbvTy ← mkAppM ``LT.lt #[iteVNat, bound64]
      -- 2. `Nat.max` + `if` hypothesis
      let condK ← mkAppM ``LT.lt #[ki, mkNatLit (i + 5)]
      let kPlus3 ← mkAppM ``HAdd.hAdd #[ki, mkNatLit 3]
      let kPlus1 ← mkAppM ``HAdd.hAdd #[ki, mkNatLit 1]
      let iteK ← mkAppM ``ite #[condK, kPlus3, kPlus1]
      let maxK ← mkAppM ``Nat.max #[ki, iteK]
      let kPlus10 ← mkAppM ``HAdd.hAdd #[ki, mkNatLit 10]
      let hmaxTy ← mkAppM ``LE.le #[maxK, kPlus10]
      -- 3. `if`-subtraction hypothesis
      let lim := mkNatLit (50 + i)
      let condS ← mkAppM ``LE.le #[ki, lim]
      let sub1 ← mkAppM ``HSub.hSub #[lim, ki]
      let sub2 ← mkAppM ``HSub.hSub #[ki, lim]
      let iteS ← mkAppM ``ite #[condS, sub1, sub2]
      let hsubTy ← mkAppM ``LE.le #[iteS, mkNatLit (1000 + i)]
      withLocalDeclD (Name.mkSimple s!"hbv{i}") hbvTy fun hbv =>
      withLocalDeclD (Name.mkSimple s!"hmax{i}") hmaxTy fun hmax =>
      withLocalDeclD (Name.mkSimple s!"hsub{i}") hsubTy fun hsub =>
        mkCrowded200Hyps a b (kFvars.push ki) (i + 1)
          (((((accFvars.push vi).push ki).push hbv).push hmax).push hsub)
  else
    let ab ← mkAppM ``HAdd.hAdd #[a, b]
    let target ← mkAppM ``LT.lt #[ab, mkNatLit 30]
    mkCrowded200Lets kFvars target 0 accFvars
termination_by 60 - i

open Lean Meta in
private meta def mkCrowded200Goal : MetaM Expr := do
  let natTy := mkConst ``Nat
  withLocalDeclD `a natTy fun a =>
  withLocalDeclD `b natTy fun b => do
    let haTy ← mkAppM ``LT.lt #[a, mkNatLit 10]
    let hbTy ← mkAppM ``LT.lt #[b, mkNatLit 20]
    withLocalDeclD `ha haTy fun ha =>
    withLocalDeclD `hb hbTy fun hb =>
      mkCrowded200Hyps a b #[] 0 #[a, b, ha, hb]

open Lean Meta Elab Command in
run_cmd
  liftTermElabM do
    let goalExpr ← mkCrowded200Goal
    let declName := mkPrivateName (← getEnv) ((← getCurrNamespace) ++ `Crowded200Goal)
    addDecl (.defnDecl {
      name := declName
      levelParams := []
      type := mkSort Level.zero
      value := goalExpr
      hints := .abbrev
      safety := .safe
    })
    setReducibleAttribute declName
    -- Confirm the generated goal genuinely carries all 180 Prop distractors + 20 `let`-bindings.
    let mut e := goalExpr
    let mut nForall : Nat := 0
    let mut nLet : Nat := 0
    while true do
      match e with
      | .forallE _ _ b _ => nForall := nForall + 1; e := b
      | .letE _ _ _ b _ => nLet := nLet + 1; e := b
      | _ => break
    unless nForall == 304 && nLet == 20 do
      throwError "expected 304 forall binders (4 base + 120 vars + 180 distractor hyps) and 20 let binders, got ({nForall}, {nLet})"

set_option maxHeartbeats 50000 in
theorem bench_crowded_200_omega_only : Crowded200Goal := by
  intro a b ha hb
  intros
  omega_only [ha, hb]

/-- Regression test: `pruneGoalContext` must clear an older unused `let`-binding even when a newer
    unused `Prop` hypothesis depends on it (`MVarId.tryClearMany` iterates right-to-left). -/
theorem test_pruneGoalContext_clears_older_let_with_newer_dep (a : Nat) (ha : a < 10) :
    let bigCtx : Nat := a + 123456
    (_hDep : bigCtx = bigCtx) → a < 20 := by
  intro bigCtx _hDep
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g' ← g.withContext do
      let lctx ← Lean.getLCtx
      let some haDecl := lctx.findFromUserName? `ha | throwError "missing ha"
      AtomSep.BV.Addr.pruneGoalContext g (({} : Lean.FVarIdSet).insert haDecl.fvarId)
    g'.withContext do
      let lctx' ← Lean.getLCtx
      if (lctx'.findFromUserName? `bigCtx).isSome then
        throwError "pruneGoalContext failed to clear older let-binding `bigCtx`"
      if (lctx'.findFromUserName? `_hDep).isSome then
        throwError "pruneGoalContext failed to clear newer dependent hyp `_hDep`"
    Lean.Elab.Tactic.replaceMainGoal [g']
  omega

end Crowded200Benchmark

end AtomSep.Testing.StepperWtreeAddrPerf
