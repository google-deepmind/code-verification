/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.SymExec.Stepper
import VerifiedLibraries.Musl.Generated.F128Fabsf128V4
import VerifiedLibraries.Musl.Generated.F128CopysignlV4
import VerifiedLibraries.Musl.Generated.F128Unordtf2V4

/-!
# IEEE-754 `binary128` Basic Operations & Classification (`VerifiedLibraries.Musl.Proofs.F128.Basic`)

Unrestricted IEEE-754 quadruple-precision (`binary128` / `long double`) proofs for the five
zero-relocation leaf routines:
- `fabsl` / `fabsf128` (`fabsf128CanonAtom`, 11 insns, ProofLib V5)
- `copysignl` (`copysignlCanonAtom`, 12 insns, ProofLib V5)
- `__unordtf2` (`unordtf2CanonAtom`, 18 insns, ProofLib V5)
- `__signbitl` (`signbitlCanonAtom`, 5 insns, direct `sym_*`)
- `__fpclassifyl` (`fpclassifylCanonAtom`, 20 insns, direct `sym_*`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

/-! ## Public `AbiSpec` Contracts & Frame Instances -/

public section

/-- Unrestricted IEEE-754 `binary128` specification for `fabsl` / `fabsf128`:
    clears bit 127 of `q0` (`rb'.simd.v0 = f128Abs rb.simd.v0`). -/
@[expose] def fabsf128Spec : AbiSpec where
  stackNeed := 32
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Abs rb.simd.v0⌝

/-- Unrestricted IEEE-754 `binary128` specification for `copysignl`:
    combines magnitude of `q0` with sign bit of `q1` (`rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1`). -/
@[expose] def copysignlSpec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f128Copysign rb.simd.v0 rb.simd.v1⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__unordtf2`:
    returns `1#64` in `x0` iff either `q0` or `q1` is NaN, else `0#64`. -/
@[expose] def unordtf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = f128Unord rb.simd.v0 rb.simd.v1⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__signbitl`:
    returns `1#64` in `x0` iff bit 127 of `q0` is set, else `0#64`. -/
@[expose] def signbitlSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = if f128Sign rb.simd.v0 then 1#64 else 0#64⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__fpclassifyl`:
    returns musl `FP_*` class code (`0..4`, zero-extended to `x0`) for `q0`. -/
@[expose] def fpclassifylSpec : AbiSpec where
  stackNeed := 16
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = f128Classify rb.simd.v0⌝

#derive_abi_frames fabsf128Spec
#derive_abi_frames copysignlSpec
#derive_abi_frames unordtf2Spec
#derive_abi_frames signbitlSpec
#derive_abi_frames fpclassifylSpec

end

/-! ## Shared Pure `leBytes128` / `Val.decodeLE` Helpers -/

private theorem decodeLE_w8_leBytes128_15 (x : BitVec 128) :
    Val.decodeLE .w8 (((leBytes128 x).drop 15).take MemW.w8.bytes) =
      .int .w8 (x.extractLsb' 120 8) := by
  simp only [Val.decodeLE, MemW.bytes, leBytes128, leBytes64, List.drop, List.take,
    List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero, Option.getD_some]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have h1 : 56 + i < 64 := by omega
  simp only [h1, decide_true, Bool.true_and]
  congr 1; omega

private theorem leBytes128_set_15 (x : BitVec 128) (b : BitVec 8) :
    (leBytes128 x).set 15 b =
      leBytes128 (((b.zeroExtend 64 <<< 56) ||| (x.extractLsb' 64 64 &&& 0x00ffffffffffffff#64)) ++
        x.extractLsb' 0 64) := by
  rw [ProofLib.Core.V5.leBytes128_append64]
  simp only [leBytes128, leBytes64, List.cons_append, List.nil_append, List.set]
  have hlo : ∀ k : Nat, k ≤ 48 →
      (x.extractLsb' 64 64).extractLsb' k 8 =
        ((b.zeroExtend 64 <<< 56) ||| (x.extractLsb' 64 64 &&& 0x00ffffffffffffff#64)).extractLsb' k 8 := by
    intro k hk
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, hi, decide_true, Bool.true_and]
    have hlt56 : k + i < 56 := by omega
    have hlt64 : k + i < 64 := by omega
    have hmask : (0x00ffffffffffffff#64).getLsbD (k + i) = true := by
      have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hlt56
    simp [hlt56, hlt64, hmask]
  have hhi : ((b.zeroExtend 64 <<< 56) ||| (x.extractLsb' 64 64 &&& 0x00ffffffffffffff#64)).extractLsb' 56 8 = b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    have hlt64 : 56 + i < 64 := by omega
    have hlt64' : i < 64 := by omega
    have hnot56 : ¬ (56 + i < 56) := by omega
    have hsub : 56 + i - 56 = i := by omega
    have hmask : (0x00ffffffffffffff#64).getLsbD (56 + i) = false := by
      have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_false (by omega)
    rw [hmask]
    simp [hlt64, hlt64', hnot56, hsub]
  refine congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _)
    (congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _) ?_)))))))
  rw [hlo 0 (by omega), hlo 8 (by omega), hlo 16 (by omega), hlo 24 (by omega),
    hlo 32 (by omega), hlo 40 (by omega), hlo 48 (by omega), hhi]

private theorem fabsf128_hi_eq (x : BitVec 128) :
    ((((((x.extractLsb' 120 8).zeroExtend 32 &&& 127#32).truncate 8).zeroExtend 64 <<< 56) |||
      (x.extractLsb' 64 64 &&& 0x00ffffffffffffff#64)) ++ x.extractLsb' 0 64) = f128Abs x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [f128Abs, BitVec.getLsbD_append, BitVec.getLsbD_and, BitVec.getLsbD_extractLsb']
  by_cases h64 : i < 64
  · simp only [h64, decide_true, ↓reduceIte, Bool.true_and, Nat.zero_add]
    have hmask : (0x7fffffffffffffffffffffffffffffff#128).getLsbD i = true := by
      have : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
      rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by omega)
    rw [hmask, Bool.and_true]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases h120 : i < 120
    · have hlt56 : i - 64 < 56 := by omega
      have hsub : 64 + (i - 64) = i := by omega
      have hlt64 : i - 64 < 64 := by omega
      have hmask64 : (0x00ffffffffffffff#64).getLsbD (i - 64) = true := by
        have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hmask128 : (0x7fffffffffffffffffffffffffffffff#128).getLsbD i = true := by
        have : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hlt56, hlt64, hsub, hmask64, hmask128]
    · have hnot56 : ¬ (i - 64 < 56) := by omega
      have hlt64 : i - 64 < 64 := by omega
      have hlt64' : i - 64 - 56 < 64 := by omega
      have hlt8 : i - 64 - 56 < 8 := by omega
      have hlt32 : i - 64 - 56 < 32 := by omega
      have hsub120 : 120 + (i - 64 - 56) = i := by omega
      have hmask64 : (0x00ffffffffffffff#64).getLsbD (i - 64) = false := by
        have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false (by omega)
      simp only [hlt64, hlt64', hnot56, hlt8, hlt32, hsub120, hmask64, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
      have h127 : (127#32).getLsbD (i - 64 - 56) =
          (0x7fffffffffffffffffffffffffffffff#128).getLsbD i := by
        have hi' : i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
        rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h127]

private theorem decodeLE_w128_leBytes128 (x : BitVec 128) :
    Val.decodeLE .w128 (leBytes128 x) = .v128 x := by
  simp [Val.decodeLE]

/-! ## 1. `fabsl` / `fabsf128` (ProofLib V5) -/

private theorem fabsf128_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fabsf128CanonAtom.id)
      (CodeAtomLoaded fabsf128CanonAtom pl) fabsf128Spec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => ∃ₛ x : BitVec 128, ⌜args = [.v128 x]⌝
    post := fun args rets =>
      ∃ₛ x : BitVec 128, ⌜args = [.v128 x] ∧ rets = [.v128 (f128Abs x)]⌝
  }
  have hLower := VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_lowerSound
    onExit pl (CodeAtomLoaded fabsf128CanonAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_ccTable)
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame!)
  have hOk : AbiCallOk onExit (pl.atomAddr fabsf128CanonAtom.id)
      (CodeAtomLoaded fabsf128CanonAtom pl)
      (V4CallSpec.toAbiSpec VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_cc
        (VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_hints.frameSize +
         VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    dsimp only [v4Spec]
    ipm enter as [[exists x, pure harg], hAlloca]
    subst harg
    ipm exit
    prog_enter
    prog_alloca_split (ab 0) into [16]
    prog_steps
    dsimp only [Val.encodeLE, Val.as128]
    apply wpOps_load_slice_erased (A := arm64V4Arch) (off := 15) rfl (by simp [MemW.bytes])
    rw [decodeLE_w8_leBytes128_15]
    prog_steps
    apply wpOps_store_slice_u8_erased (A := arm64V4Arch) (off := 15)
      (b := ((x.extractLsb' 120 8).zeroExtend 32 &&& 127#32).truncate 8) rfl rfl (by simp)
    rw [leBytes128_set_15, fabsf128_hi_eq]
    prog_steps
    prog_reclaim
    ipm enter
    ipm goal exists x
    ipm goal pure
    exact ⟨rfl, rfl⟩
  refine AbiCallOk.conseq
    (by decide)
    (fun rb => by
      dsimp only [fabsf128Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
        VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter
      ipm goal exists rb.simd.v0
      ipm goal pure
      rfl)
    (fun rb rb' => by
      dsimp only [fabsf128Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.Musl.Generated.F128Fabsf128V4.fabsf128_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter as [exists x, pure h]
      rcases h with ⟨harg, hret⟩
      simp only [List.cons.injEq, Val.v128.injEq, and_true] at harg hret
      change rb.simd.v0 = x at harg
      change rb'.simd.v0 = f128Abs x at hret
      ipm goal pure
      rw [hret, ← harg])
    hOk

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching
    `fabsf128CanonAtom` (`fabsl` / `fabsf128`). -/
theorem fabsf128_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fabsf128CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fabsf128Spec := by
  have hcanon := fabsf128_canon_ok onExit (constAtomAddrPlacement atom.id pl)
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded fabsf128CanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for `fabsl` / `fabsf128`. -/
theorem fabsf128_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fabsf128AtomOf id) pl) fabsf128Spec :=
  fabsf128_codeAtom_ok onExit (fabsf128AtomOf id) pl
    (by simp [matchesNoRelocAtom, fabsf128AtomOf, fabsf128CanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `fabsf128CanonAtom`
    (works for both `"fabsl"` and `"fabsf128"`). -/
theorem fabsf128_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fabsf128CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx fabsf128Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fabsf128_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-addressed verification for `fabsf128AtomOf id`. -/
theorem fabsf128_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fabsf128AtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx fabsf128Spec :=
  fabsf128_codeAtom_sym_ok hsym hcode
    (by simp [matchesNoRelocAtom, fabsf128AtomOf, fabsf128CanonAtom])

end

/-! ## 2. `copysignl` (ProofLib V5) -/

private theorem decodeLE_w64_leBytes128_0 (x : BitVec 128) :
    Val.decodeLE .w64 (((leBytes128 x).drop 0).take MemW.w64.bytes) =
      .int .w64 (x.extractLsb' 0 64) := by
  simp only [Val.decodeLE, MemW.bytes, leBytes128, List.drop_zero,
    List.take_left' (leBytes64_len _)]
  simp [word64OfBytesLE_leBytes64]

private theorem decodeLE_w64_leBytes128_8 (x : BitVec 128) :
    Val.decodeLE .w64 (((leBytes128 x).drop 8).take MemW.w64.bytes) =
      .int .w64 (x.extractLsb' 64 64) := by
  simp only [Val.decodeLE, MemW.bytes, leBytes128,
    List.drop_left' (leBytes64_len _), List.take_of_length_le (Nat.le_of_eq (leBytes64_len _))]
  simp [word64OfBytesLE_leBytes64]

private theorem copysignl_hi_eq (x y : BitVec 128) :
    (((((bvInsertBits 0 7 ((y.extractLsb' 120 8).zeroExtend 32) ((x.extractLsb' 120 8).zeroExtend 32)).truncate 8).zeroExtend 64 <<< 56) |||
      (x.extractLsb' 64 64 &&& 0x00ffffffffffffff#64)) ++ x.extractLsb' 0 64) = f128Copysign x y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [f128Copysign, f128Abs, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb']
  have hSignMask : ∀ j < 128, (0x80000000000000000000000000000000#128).getLsbD j = decide (j = 127) := by
    intro j hj
    have : (0x80000000000000000000000000000000#128).toNat = 2 ^ 127 := by decide
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow]
    by_cases h127 : j = 127 <;> simp [h127, eq_comm]
  have hAbsMask : ∀ j < 128, (0x7fffffffffffffffffffffffffffffff#128).getLsbD j = decide (j < 127) := by
    intro j hj
    have : (0x7fffffffffffffffffffffffffffffff#128).toNat = 2 ^ 127 - 1 := by decide
    rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
  rw [hSignMask i hi, hAbsMask i hi]
  by_cases h64 : i < 64
  · have hlt127 : i < 127 := by omega
    have hne127 : i ≠ 127 := by omega
    simp [h64, hlt127, hne127]
  · simp only [h64, ↓reduceIte, BitVec.getLsbD_shiftLeft, 
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases h120 : i < 120
    · have hlt56 : i - 64 < 56 := by omega
      have hsub : 64 + (i - 64) = i := by omega
      have hlt64 : i - 64 < 64 := by omega
      have hlt127 : i < 127 := by omega
      have hne127 : i ≠ 127 := by omega
      have hmask64 : (0x00ffffffffffffff#64).getLsbD (i - 64) = true := by
        have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      simp [hlt56, hlt64, hsub, hmask64, hlt127, hne127]
    · have hnot56 : ¬ (i - 64 < 56) := by omega
      have hlt64 : i - 64 < 64 := by omega
      have hlt64' : i - 64 - 56 < 64 := by omega
      have hlt8 : i - 64 - 56 < 8 := by omega
      have hmask64 : (0x00ffffffffffffff#64).getLsbD (i - 64) = false := by
        have : (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 := by decide
        rw [BitVec.getLsbD, this, Nat.testBit_two_pow_sub_one]
        exact decide_eq_false (by omega)
      rw [hmask64]
      simp only [hlt64, hlt64', hnot56, hlt8, decide_true, decide_false, Bool.not_false,
        Bool.true_and, Bool.and_false, Bool.or_false]
      unfold bvInsertBits
      have hlt32 : i - 64 - 56 < 32 := by omega
      have hsub120 : 120 + (i - 64 - 56) = i := by omega
      by_cases h127 : i = 127
      · subst h127
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
        simp
      · have hj : i - 64 - 56 = 0 ∨ i - 64 - 56 = 1 ∨ i - 64 - 56 = 2 ∨ i - 64 - 56 = 3 ∨
            i - 64 - 56 = 4 ∨ i - 64 - 56 = 5 ∨ i - 64 - 56 = 6 := by omega
        have hlt127 : i < 127 := by omega
        simp only [hlt127, h127, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.or_false]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
          hlt32, hlt8, hsub120, decide_true, Bool.true_and, Nat.sub_zero, Nat.not_lt_zero,
          ]
        rcases hj with h | h | h | h | h | h | h <;> rw [h] <;> simp

private theorem copysignl_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr copysignlCanonAtom.id)
      (CodeAtomLoaded copysignlCanonAtom pl) copysignlSpec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128, ⌜args = [.v128 x, .v128 y]⌝
    post := fun args rets =>
      ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128,
        ⌜args = [.v128 x, .v128 y] ∧ rets = [.v128 (f128Copysign x y)]⌝
  }
  have hLower := VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_lowerSound
    onExit pl (CodeAtomLoaded copysignlCanonAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_ccTable)
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame!)
  have hOk : AbiCallOk onExit (pl.atomAddr copysignlCanonAtom.id)
      (CodeAtomLoaded copysignlCanonAtom pl)
      (V4CallSpec.toAbiSpec VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_cc
        (VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_hints.frameSize +
         VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    dsimp only [v4Spec]
    ipm enter as [[exists x, exists y, pure harg], hAlloca]
    subst harg
    ipm exit
    prog_enter
    prog_alloca_split (ab 0) into [16, 16]
    prog_steps
    dsimp only [Val.encodeLE, Val.as128]
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 15)
      (by change _ = ptsTo (ab 0) .full (leBytes128 x) ∗ _; sep_perm)
      rfl (by simp [MemW.bytes])
    rw [decodeLE_w8_leBytes128_15]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 15)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 y) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w8_leBytes128_15]
    prog_steps
    apply wpOps_store_slice_u8_pulled_erased (A := arm64V4Arch) (off := 15)
      (b := (bvInsertBits 0 7 ((y.extractLsb' 120 8).zeroExtend 32) ((x.extractLsb' 120 8).zeroExtend 32)).truncate 8)
      (by change _ = ptsTo (ab 0) .full (leBytes128 x) ∗ _; sep_perm)
      rfl rfl (by simp)
    rw [leBytes128_set_15, copysignl_hi_eq]
    prog_steps
    prog_reclaim
    ipm enter
    ipm goal exists x, y
    ipm goal pure
    exact ⟨rfl, rfl⟩
  refine AbiCallOk.conseq
    (by decide)
    (fun rb => by
      dsimp only [copysignlSpec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
        VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter
      ipm goal exists rb.simd.v0, rb.simd.v1
      ipm goal pure
      rfl)
    (fun rb rb' => by
      dsimp only [copysignlSpec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.Musl.Generated.F128CopysignlV4.copysignl_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter as [exists x, exists y, pure h]
      rcases h with ⟨harg, hret⟩
      simp only [List.cons.injEq, Val.v128.injEq, and_true] at harg hret
      rcases harg with ⟨hx, hy⟩
      change rb.simd.v0 = x at hx
      change rb.simd.v1 = y at hy
      change rb'.simd.v0 = f128Copysign x y at hret
      ipm goal pure
      rw [hret, ← hx, ← hy])
    hOk

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching
    `copysignlCanonAtom`. -/
theorem copysignl_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom copysignlCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) copysignlSpec := by
  have hcanon := copysignl_canon_ok onExit (constAtomAddrPlacement atom.id pl)
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded copysignlCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for `copysignl`. -/
theorem copysignl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (copysignlAtomOf id) pl) copysignlSpec :=
  copysignl_codeAtom_ok onExit (copysignlAtomOf id) pl
    (by simp [matchesNoRelocAtom, copysignlAtomOf, copysignlCanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `copysignlCanonAtom`. -/
theorem copysignl_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "copysignl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom copysignlCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "copysignl") ctx copysignlSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (copysignl_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-addressed verification for `copysignlAtomOf id`. -/
theorem copysignl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "copysignl" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (copysignlAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "copysignl") ctx copysignlSpec :=
  copysignl_codeAtom_sym_ok hsym hcode
    (by simp [matchesNoRelocAtom, copysignlAtomOf, copysignlCanonAtom])

end

/-! ## 3. `__unordtf2` (ProofLib V5) -/

private theorem evalSbbBorrow_isNaN (x : BitVec 128) :
    evalSbbBorrow .w64 0x7fff000000000000#64 (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
      ((0#64).ult (x.extractLsb' 0 64)) = f128IsNaN x := by
  simp only [evalSbbBorrow, f128IsNaN, f128Exp, f128Mant, BitVec.ult]
  have hLo : (x.extractLsb' 0 64).toNat = x.toNat % 2 ^ 64 := by
    simp [BitVec.extractLsb']
  have hHi : (x.extractLsb' 64 64).toNat = x.toNat / 2 ^ 64 := by
    have hx := x.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  have hAbsHi : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat =
      (x.toNat / 2 ^ 64) % 2 ^ 63 := by
    have hmask : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := by decide
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hHi]
  have hExp : (x.extractLsb' 112 15).toNat = ((x.toNat / 2 ^ 64) % 2 ^ 63) / 2 ^ 48 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 128 := x.isLt
    omega
  have hMant : (x.extractLsb' 0 112).toNat =
      (((x.toNat / 2 ^ 64) % 2 ^ 63) % 2 ^ 48) * 2 ^ 64 + x.toNat % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 128 := x.isLt
    omega
  have hExpEq : (x.extractLsb' 112 15 == 0x7fff#15) =
      decide (((x.toNat / 2 ^ 64) % 2 ^ 63) / 2 ^ 48 = 0x7fff) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [← hExp, h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hExp]; exact h
  have hMantNe : (x.extractLsb' 0 112 != 0#112) =
      decide ((((x.toNat / 2 ^ 64) % 2 ^ 63) % 2 ^ 48) * 2 ^ 64 + x.toNat % 2 ^ 64 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]
    constructor
    · intro h hm; apply h; apply BitVec.eq_of_toNat_eq; rw [hMant]; exact hm
    · intro hm h; apply hm; rw [← hMant, h]; rfl
  have hC : (0x7fff000000000000#64 : BitVec 64).toNat = 0x7fff * 2 ^ 48 := by decide
  have h0_toNat : (0#64 : BitVec 64).toNat = 0 := rfl
  simp only [hLo, hAbsHi, hExpEq, hMantNe, hC, h0_toNat]
  have hBound : (x.toNat / 2 ^ 64) % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  by_cases h0 : 0 < x.toNat % 2 ^ 64 <;> simp [h0] <;> omega

private theorem unordtf2_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr unordtf2CanonAtom.id)
      (CodeAtomLoaded unordtf2CanonAtom pl) unordtf2Spec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args => ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128, ⌜args = [.v128 x, .v128 y]⌝
    post := fun args rets =>
      ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128,
        ⌜args = [.v128 x, .v128 y] ∧ rets = [.int .w64 (f128Unord x y)]⌝
  }
  have hLower := VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_lowerSound
    onExit pl (CodeAtomLoaded unordtf2CanonAtom pl)
    (Arm64EnvCtx.empty (fun _ => 0#64) VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_ccTable)
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noRelocs rfl; ipm frame!)
  have hOk : AbiCallOk onExit (pl.atomAddr unordtf2CanonAtom.id)
      (CodeAtomLoaded unordtf2CanonAtom pl)
      (V4CallSpec.toAbiSpec VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_cc
        (VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_hints.frameSize +
         VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    dsimp only [v4Spec]
    ipm enter as [[exists x, exists y, pure harg], hAlloca]
    subst harg
    ipm exit
    prog_enter
    prog_alloca_split (ab 0) into [16, 16]
    prog_steps
    dsimp only [Val.encodeLE, Val.as128]
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_0]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_8]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
      (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_0]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
      (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
      rfl
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_8]
    prog_steps
    prog_reclaim
    ipm enter
    ipm goal exists x, y
    ipm goal pure
    refine ⟨rfl, ?_⟩
    congr 1; congr 1
    rw [evalSbbBorrow_isNaN x, evalSbbBorrow_isNaN y]
    unfold f128Unord
    cases f128IsNaN x <;> cases f128IsNaN y <;> rfl
  refine AbiCallOk.conseq
    (by decide)
    (fun rb => by
      dsimp only [unordtf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
        VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter
      ipm goal exists rb.simd.v0, rb.simd.v1
      ipm goal pure
      rfl)
    (fun rb rb' => by
      dsimp only [unordtf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.Musl.Generated.F128Unordtf2V4.unordtf2_cc, List.map, Arm64Loc.readMachineRegs]
      ipm enter as [exists x, exists y, pure h]
      rcases h with ⟨harg, hret⟩
      simp only [List.cons.injEq, Val.v128.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at harg hret
      rcases harg with ⟨hx, hy⟩
      change rb.simd.v0 = x at hx
      change rb.simd.v1 = y at hy
      change rb'.x0 = f128Unord x y at hret
      ipm goal pure
      rw [hret, ← hx, ← hy])
    hOk

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching
    `unordtf2CanonAtom`. -/
theorem unordtf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom unordtf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) unordtf2Spec := by
  have hcanon := unordtf2_canon_ok onExit (constAtomAddrPlacement atom.id pl)
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded unordtf2CanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for `__unordtf2`. -/
theorem unordtf2_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (unordtf2AtomOf id) pl) unordtf2Spec :=
  unordtf2_codeAtom_ok onExit (unordtf2AtomOf id) pl
    (by simp [matchesNoRelocAtom, unordtf2AtomOf, unordtf2CanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `unordtf2CanonAtom`. -/
theorem unordtf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__unordtf2" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom unordtf2CanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__unordtf2") ctx unordtf2Spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (unordtf2_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-addressed verification for `unordtf2AtomOf id`. -/
theorem unordtf2_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__unordtf2" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (unordtf2AtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__unordtf2") ctx unordtf2Spec :=
  unordtf2_codeAtom_sym_ok hsym hcode
    (by simp [matchesNoRelocAtom, unordtf2AtomOf, unordtf2CanonAtom])

end

/-! ## 4. `__signbitl` (Direct `sym_*`) -/

private theorem signbitl_x0_eq (x : BitVec 128) :
    (x.extractLsb' 64 64) >>> 63 = if f128Sign x then 1#64 else 0#64 := by
  unfold f128Sign
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 128 := x.isLt
  have h1 : ((x.extractLsb' 64 64) >>> 63).toNat = x.toNat / 2 ^ 127 := by
    simp only [BitVec.toNat_ushiftRight, BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  rw [h1]
  by_cases h : x.toNat ≥ 2 ^ 127
  · simp only [h, decide_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    omega

private theorem signbitl_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr signbitlCanonAtom.id)
      (CodeAtomLoaded signbitlCanonAtom pl) signbitlSpec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  dsimp only [signbitlSpec]
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret
  change (rb.simd.v0.extractLsb' 64 64) >>> 63 = _
  exact signbitl_x0_eq rb.simd.v0

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching
    `signbitlCanonAtom` (`__signbitl`). -/
theorem signbitl_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom signbitlCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) signbitlSpec := by
  have hcanon := signbitl_canon_ok onExit (constAtomAddrPlacement atom.id pl)
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded signbitlCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for `__signbitl`. -/
theorem signbitl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (signbitlAtomOf id) pl) signbitlSpec :=
  signbitl_codeAtom_ok onExit (signbitlAtomOf id) pl
    (by simp [matchesNoRelocAtom, signbitlAtomOf, signbitlCanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `signbitlCanonAtom`. -/
theorem signbitl_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__signbitl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom signbitlCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__signbitl") ctx signbitlSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (signbitl_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-addressed verification for `signbitlAtomOf id`. -/
theorem signbitl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__signbitl" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (signbitlAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__signbitl") ctx signbitlSpec :=
  signbitl_codeAtom_sym_ok hsym hcode
    (by simp [matchesNoRelocAtom, signbitlAtomOf, signbitlCanonAtom])

end

/-! ## 5. `__fpclassifyl` (Direct `sym_*`) -/

private theorem fpclassifyl_exp_eq (x : BitVec 128) :
    ((word64OfBytesLE (leBytes128 x) 8 >>> 48 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1)).truncate 32) =
      (f128Exp x).zeroExtend 32 := by
  rw [AtomSep.Pure.word64OfBytesLE_leBytes128_hi]
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 128 := x.isLt
  have hmask : (BitVec.ofNat 64 (Nat.shiftLeft 1 15 - 1)).toNat = 2 ^ 15 - 1 := by decide
  simp only [f128Exp, BitVec.truncate_eq_setWidth, 
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.extractLsb', BitVec.toNat_ofNat, hmask, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem fpclassifyl_mant_zero_iff (x : BitVec 128) :
    (x.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 ∧ x.extractLsb' 0 64 = 0#64) ↔
      (f128Mant x = 0#112) := by
  have hx : x.toNat < 2 ^ 128 := x.isLt
  have hmask : (281474976710655#64 : BitVec 64).toNat = 2 ^ 48 - 1 := by decide
  constructor
  · intro ⟨hhi, hlo⟩
    have hloN : x.toNat % 2 ^ 64 = 0 := by
      have := congrArg BitVec.toNat hlo
      simpa [BitVec.extractLsb'] using this
    have hhiN : (x.toNat / 2 ^ 64) % 2 ^ 48 = 0 := by
      have := congrArg BitVec.toNat hhi
      simp only [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.extractLsb', BitVec.toNat_ofNat] at this
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [f128Mant, BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  · intro h
    have hmN : x.toNat % 2 ^ 112 = 0 := by
      have := congrArg BitVec.toNat h
      simpa [f128Mant, BitVec.extractLsb'] using this
    refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.extractLsb', BitVec.toNat_ofNat]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
      omega

private theorem fpclassifyl_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr fpclassifylCanonAtom.id)
      (CodeAtomLoaded fpclassifylCanonAtom pl) fpclassifylSpec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  dsimp only [fpclassifylSpec]
  sym_stack_alloc 16
  sym_steps
  sym_branch
  · -- exp == 0x7fff (NaN or Inf)
    sym_steps
    sym_stack_free
    sym_ret
    rw [fpclassifyl_exp_eq] at hbr
    have hExpEq : f128Exp rb.simd.v0 = 0x7fff#15 := by
      have h32 : (f128Exp rb.simd.v0).zeroExtend 32 = 0x7fff#32 := beq_iff_eq.mp hbr
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h32
      have hlt : (f128Exp rb.simd.v0).toNat < 2 ^ 32 := Nat.lt_trans (f128Exp rb.simd.v0).isLt (by decide)
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
      omega
    have hExpNe0 : (f128Exp rb.simd.v0 == 0#15) = false := by rw [hExpEq]; decide
    have hExpEq7 : (f128Exp rb.simd.v0 == 0x7fff#15) = true := by rw [hExpEq]; decide
    unfold f128Classify
    rw [hExpNe0, hExpEq7]
    by_cases hm : f128Mant rb.simd.v0 = 0#112
    · have ⟨hhi, hlo⟩ := (fpclassifyl_mant_zero_iff rb.simd.v0).mpr hm
      simp [hm, hhi, hlo]
    · have hnot : ¬ (rb.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 ∧
          rb.simd.v0.extractLsb' 0 64 = 0#64) := fun h => hm ((fpclassifyl_mant_zero_iff _).mp h)
      have himp : rb.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 →
          ¬ rb.simd.v0.extractLsb' 0 64 = 0#64 := fun h1 h2 => hnot ⟨h1, h2⟩
      have hmF : (f128Mant rb.simd.v0 == 0#112) = false := beq_false_of_ne hm
      rw [hmF]
      simp only [↓reduceIte, Bool.false_eq_true]
      split
      · rfl
      · contradiction
  · -- exp != 0x7fff
    have hNe7 := hbr
    clear hbr
    sym_branch
    · -- exp != 0 (Normal -> 4)
      sym_steps
      sym_stack_free
      sym_ret
      rw [fpclassifyl_exp_eq] at hNe7 hbr
      have hExpNe7 : (f128Exp rb.simd.v0 == 0x7fff#15) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h' : f128Exp rb.simd.v0 = 0x7fff#15 := beq_iff_eq.mp h
        rw [h'] at hNe7
        exact Bool.noConfusion hNe7
      have hExpNe0 : (f128Exp rb.simd.v0 == 0#15) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have h' : f128Exp rb.simd.v0 = 0#15 := beq_iff_eq.mp h
        rw [h'] at hbr
        exact Bool.noConfusion hbr
      unfold f128Classify
      rw [hExpNe0, hExpNe7]
      rfl
    · -- exp == 0 (Zero or Subnormal -> 2 or 3)
      sym_steps
      sym_stack_free
      sym_ret
      rw [fpclassifyl_exp_eq] at hbr
      have hExpEq0 : f128Exp rb.simd.v0 = 0#15 := by
        have h32 : (f128Exp rb.simd.v0).zeroExtend 32 = 0#32 := by
          apply Classical.byContradiction
          intro hne
          have : ((f128Exp rb.simd.v0).zeroExtend 32 != 0#32) = true := bne_iff_ne.mpr hne
          rw [this] at hbr
          exact Bool.noConfusion hbr
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h32
        have hlt : (f128Exp rb.simd.v0).toNat < 2 ^ 32 := Nat.lt_trans (f128Exp rb.simd.v0).isLt (by decide)
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
        omega
      have hExpEq0b : (f128Exp rb.simd.v0 == 0#15) = true := by rw [hExpEq0]; decide
      unfold f128Classify
      rw [hExpEq0b]
      by_cases hm : f128Mant rb.simd.v0 = 0#112
      · have ⟨hhi, hlo⟩ := (fpclassifyl_mant_zero_iff rb.simd.v0).mpr hm
        simp [hm, hhi, hlo]
      · have hnot : ¬ (rb.simd.v0.extractLsb' 64 64 &&& 281474976710655#64 = 0#64 ∧
            rb.simd.v0.extractLsb' 0 64 = 0#64) := fun h => hm ((fpclassifyl_mant_zero_iff _).mp h)
        have hmF : (f128Mant rb.simd.v0 == 0#112) = false := beq_false_of_ne hm
        rw [hmF]
        simp only [hnot, ↓reduceIte, Bool.false_eq_true]
        rfl

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching
    `fpclassifylCanonAtom` (`__fpclassifyl`). -/
theorem fpclassifyl_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement)
    (hMatch : matchesNoRelocAtom fpclassifylCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl) fpclassifylSpec := by
  have hcanon := fpclassifyl_canon_ok onExit (constAtomAddrPlacement atom.id pl)
  have hctx : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded fpclassifylCanonAtom (constAtomAddrPlacement atom.id pl) :=
    codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch
  simpa [constAtomAddrPlacement] using AbiCallOk.mono_ctx hctx hcanon

/-- `AtomId`-parametric canonical verification for `__fpclassifyl`. -/
theorem fpclassifyl_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (fpclassifylAtomOf id) pl) fpclassifylSpec :=
  fpclassifyl_codeAtom_ok onExit (fpclassifylAtomOf id) pl
    (by simp [matchesNoRelocAtom, fpclassifylAtomOf, fpclassifylCanonAtom])

/-- Symbol-addressed verification for any `CodeAtom` matching `fpclassifylCanonAtom`. -/
theorem fpclassifyl_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "__fpclassifyl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hMatch : matchesNoRelocAtom fpclassifylCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "__fpclassifyl") ctx fpclassifylSpec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (fpclassifyl_codeAtom_ok onExit atom pl hMatch)

/-- Symbol-addressed verification for `fpclassifylAtomOf id`. -/
theorem fpclassifyl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "__fpclassifyl" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (fpclassifylAtomOf id) pl) :
    AbiCallOk onExit (pl.symAddr "__fpclassifyl") ctx fpclassifylSpec :=
  fpclassifyl_codeAtom_sym_ok hsym hcode
    (by simp [matchesNoRelocAtom, fpclassifylAtomOf, fpclassifylCanonAtom])

end

end VerifiedLibraries.Musl.F128
