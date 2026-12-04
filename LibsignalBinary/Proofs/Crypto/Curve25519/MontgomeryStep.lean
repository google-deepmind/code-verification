/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field

/-!
# Verification of `ProjectivePoint::as_affine` & `differential_add_and_double` (`MontgomeryStep`)

Proves `0-sorry` `AbiCallOk` contracts for projective-to-affine Kummer-line conversion and the
combined differential-addition-and-doubling ladder step in `curve25519-dalek` (`LibsignalBinary`):
1. `montgomery::ProjectivePoint::as_affine` (`mont_projective_as_affine_atom_ok`), and
2. `montgomery::differential_add_and_double` (`mont_diff_add_and_double_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac SimdRegs MachineRegs AbiSpec AbiCallOk Reaches Entails
  CalleeSavedPreserved regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepConj sepExists
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists_mono sepExists_intro
  pure_sepConj_intro_left pers_dup
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul fpSq fpPow fpInv natToLeBytes
)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_k fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Tight Fe51Wide
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props
  fe51Quot packLimbs51ToBytes32 fe51ToBytesPure fe51ToBytesPure_eq_natToLeBytes
  fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  iterFpSq fpInv_of_pow22501
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51Pow22501Spec fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30
  a24 montDiffAddAndDoublePure
  MontProj51 montProj51Bytes MontProj51Tight MontProj51Wide MontProj51Valid
  ptsTo_montProj51Bytes_split
  fe51A24Plus1 fe51A24Plus1_tight fe51ToFp_a24Plus1 roData_fe51A24Plus1
  asAffineCallOffsets diffAddAndDoubleCallOffsets
  montProjectiveAsAffineSpec montDiffAddAndDoubleSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  ptsToBytes32 ptsTo_bytes32_eq
  umaddl_ushr51_19 zext64_trunc32_19
  hwByte0_mask51 hwByte_shift_mask51
  hwByte6_bfi_sym_eq hwByte12_ubfx_sym_eq hwByte19_ubfx_sym_eq
  hwByte25_ubfx_sym_eq hwByte31_ubfx_sym_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  fpSub_mod_p fpSq_mod_p fpAdd_mod_right
  fpAdd_comm fpAdd_assoc fpSub_fpAdd_cancel
  fpMul_comm one_fpMul fpAdd_fpMul
)

attribute [local simp]
  fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30
  fe51Pow22501Spec_frameX16 fe51Pow22501Spec_frameX30

/-! ## 1. Shared Layout, Persistent-Context, & Field Helpers -/

private theorem ptsTo_pair64_split (p : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo p dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) =
      (ptsToU64 p dq a ∗ ptsToU64 (p + 8#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes64]),
      show (Arm64.leBytes64 a).length = 8 by simp [Arm64.leBytes64]]
  rfl

private theorem ptsTo_pair128_split (p : BitVec 64) (dq : Dfrac) (a b : BitVec 128) :
    ptsTo p dq (Arm64.leBytes128 a ++ Arm64.leBytes128 b) =
      (ptsToU128 p dq a ∗ ptsToU128 (p + 16#64) dq b) := by
  rw [Carbon.ptsTo_append (by simp [Arm64.leBytes128, Arm64.leBytes64]),
      show (Arm64.leBytes128 a).length = 16 by simp [Arm64.leBytes128, Arm64.leBytes64]]
  rfl

private theorem ptsToU64_add_off (p a b : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 (p + a + b) dq v = ptsToU64 (p + (a + b)) dq v := by
  rw [BitVec.add_assoc]

private theorem ptsToU128_add_off (p a b : BitVec 64) (dq : Dfrac) (v : BitVec 128) :
    ptsToU128 (p + a + b) dq v = ptsToU128 (p + (a + b)) dq v := by
  rw [BitVec.add_assoc]

private theorem fe51Bytes_ptsToU128_eq (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
       ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
       ptsToU64 (ptr + 32#64) dq fe.l4) := by
  have hex0 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 0 64 (hi ++ lo)).getLsbD i = lo.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi64]
  have hex64 : ∀ hi lo : BitVec 64, (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    intro hi lo; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    change (BitVec.extractLsb' 64 64 (hi ++ lo)).getLsbD i = hi.getLsbD i
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi64, show ¬(64 + i < 64) by omega]
  rw [ptsTo_fe51Bytes_eq, Carbon.ptsToU128_split64 ptr, Carbon.ptsToU128_split64 (ptr + 16#64),
      hex0, hex64, hex0, hex64]
  dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]; sep_perm

private theorem fold_fe51_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51)
    {R : SepProp}
    (heq : P = (fe51PtsTo ptr dq fe ∗ R))
    (hk : Reaches onExit pc (ptsTo ptr dq (fe51Bytes fe) ∗ R) post) :
    Reaches onExit pc P post := by
  rw [heq, ← ptsTo_fe51Bytes_eq]; exact hk

private theorem fold_fe51_u128_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51)
    {R : SepProp}
    (heq : P =
      ((ptsToU128 ptr dq (fe.l1 ++ fe.l0) ∗
        ptsToU128 (ptr + 16#64) dq (fe.l3 ++ fe.l2) ∗
        ptsToU64 (ptr + 32#64) dq fe.l4) ∗ R))
    (hk : Reaches onExit pc (ptsTo ptr dq (fe51Bytes fe) ∗ R) post) :
    Reaches onExit pc P post := by
  rw [heq, ← fe51Bytes_ptsToU128_eq]; exact hk

private theorem with_code_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    {atom : CodeAtom} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hk : Reaches onExit pc (ctx ∗ CodeAtomLoaded atom pl ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
  rw [sepConj_assoc]
  exact sepConj_mono_right ctx (sepConj_mono_left R hcode)

private theorem with_roData_a24Plus1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (hk :
      (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 64 →
      Reaches onExit pc
        (ctx ∗
          ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded
            (fe51Bytes fe51A24Plus1) ∗ R)
        post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup : (ctx ∗ R) ⊢
      (ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ∗ R) := by
    refine Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup ctx))) ?_
    rw [sepConj_assoc]; exact sepConj_mono_right ctx (sepConj_mono_left R hro)
  refine Reaches.mono_pre hdup ?_
  refine Reaches.mono_pre (sepConj_mono_right ctx (sepConj_mono_left R (roData_fe51A24Plus1 pl))) ?_
  have hperm :
      (ctx ∗
        (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat % 8 = 0 ∧
          (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
          ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded
            (fe51Bytes fe51A24Plus1)) ∗ R) ⊢
      (⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
        (ctx ∗
          ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded
            (fe51Bytes fe51A24Plus1) ∗ R)) := by
    sep_perm
  refine Reaches.mono_pre hperm ?_
  apply Reaches.pure_left
  rintro ⟨_, hbnd⟩
  exact hk (by omega)

private theorem sub_add_bias16_k (a b : BitVec 64) :
    (a - b) + 0x007ffffffffffff0#64 = (a + bias16_k) - b := by
  change (a - b) + bias16_k = (a + bias16_k) - b
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) bias16_k]

private theorem sp_as_affine_144 (sp : BitVec 64) :
    sp - 272#64 + 224#64 - 80#64 = sp - 272#64 + 144#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_base (sp : BitVec 64) : sp - 96#64 - 736#64 = sp - 832#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_488 (sp : BitVec 64) : sp - 96#64 - 248#64 = sp - 832#64 + 488#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_528 (sp : BitVec 64) : sp - 96#64 - 208#64 = sp - 832#64 + 528#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_568 (sp : BitVec 64) : sp - 96#64 - 168#64 = sp - 832#64 + 568#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_608 (sp : BitVec 64) : sp - 96#64 - 128#64 = sp - 832#64 + 608#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_648 (sp : BitVec 64) : sp - 96#64 - 88#64 = sp - 832#64 + 648#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_688 (sp : BitVec 64) : sp - 96#64 - 48#64 = sp - 832#64 + 688#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
private theorem sp_dad_cancel (sp : BitVec 64) : ((sp - 832#64) + 736#64) + 96#64 = sp := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [show (-832#64 + (736#64 + 96#64) : BitVec 64) = 0#64 from rfl, BitVec.add_zero]

private theorem slot_as_affine_bnd40 {sp : BitVec 64} (hsp : 272 ≤ sp.toNat) (off : BitVec 64)
    (hoff : off.toNat + 40 ≤ 272) : (sp - 272#64 + off).toNat + 40 ≤ 2 ^ 64 := by
  have := sp.isLt; have := off.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem slot_as_affine_bnd80 {sp : BitVec 64} (hsp : 272 ≤ sp.toNat) (off : BitVec 64)
    (hoff : off.toNat + 80 ≤ 272) : (sp - 272#64 + off).toNat + 80 ≤ 2 ^ 64 := by
  have := sp.isLt; have := off.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem slot_dad_bnd {sp : BitVec 64} (hsp : 832 ≤ sp.toNat) (off : BitVec 64)
    (hoff : off.toNat + 40 ≤ 832) : (sp - 832#64 + off).toNat + 40 ≤ 2 ^ 64 := by
  have := sp.isLt; have := off.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

private theorem iterFpSq_one (x : Nat) : iterFpSq 1 x = fpSq x :=
  fpSq_mod_p x

private theorem w2_inner_eq (AA BB : Nat) :
    fpAdd (fpMul 121666 (fpSub AA BB)) BB = fpAdd AA (fpMul a24 (fpSub AA BB)) := by
  have hc : (121666 : Nat) = fpAdd a24 1 := by decide
  rw [hc, fpAdd_fpMul, one_fpMul, fpSub_mod_p, fpAdd_assoc, fpSub_fpAdd_cancel,
      fpAdd_mod_right, fpAdd_comm]

/-! ## 2. `ProjectivePoint::as_affine` (`mont_projective_as_affine_atom_ok`) -/

private def SameCalleeSimd (a b : SimdRegs) : Prop :=
  a.v8.truncate 64 = b.v8.truncate 64 ∧ a.v9.truncate 64 = b.v9.truncate 64 ∧
  a.v10.truncate 64 = b.v10.truncate 64 ∧ a.v11.truncate 64 = b.v11.truncate 64 ∧
  a.v12.truncate 64 = b.v12.truncate 64 ∧ a.v13.truncate 64 = b.v13.truncate 64 ∧
  a.v14.truncate 64 = b.v14.truncate 64 ∧ a.v15.truncate 64 = b.v15.truncate 64

private theorem SameCalleeSimd.refl (s : SimdRegs) : SameCalleeSimd s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem step_callee_simd {pre post : MachineRegs} {mid orig : SimdRegs}
    (hcs : CalleeSavedPreserved pre post) (hm : SameCalleeSimd pre.simd mid)
    (hp : SameCalleeSimd mid orig) : SameCalleeSimd post.simd orig :=
  ⟨hcs.d8_eq.trans (hm.1.trans hp.1), hcs.d9_eq.trans (hm.2.1.trans hp.2.1),
   hcs.d10_eq.trans (hm.2.2.1.trans hp.2.2.1), hcs.d11_eq.trans (hm.2.2.2.1.trans hp.2.2.2.1),
   hcs.d12_eq.trans (hm.2.2.2.2.1.trans hp.2.2.2.2.1),
   hcs.d13_eq.trans (hm.2.2.2.2.2.1.trans hp.2.2.2.2.2.1),
   hcs.d14_eq.trans (hm.2.2.2.2.2.2.1.trans hp.2.2.2.2.2.2.1),
   hcs.d15_eq.trans (hm.2.2.2.2.2.2.2.trans hp.2.2.2.2.2.2.2)⟩

private theorem reaches_bind_regs6 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 C3 C4 C5 C6 R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp →
      Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ C3 ∗ C4 ∗ C5 ∗ C6 ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

set_option maxHeartbeats 800000 in
private theorem as_affine_tail_from_d8_reaches
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (outPtr spOrig : BitVec 64) (rbOrig rbMid : MachineRegs) (R R_locals : SepProp)
    (u0 r1 r2 r3 r4 : BitVec 64)
    (_hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64) (_hsp_align : spOrig.toNat % 16 = 0)
    (_hsp_bound : 272 ≤ spOrig.toNat) (hsp : rbOrig.sp = spOrig)
    (hfree : R_locals ⊢ ptsToUninit (spOrig - 272#64) 224)
    (hx19 : rbMid.x19 = outPtr) (hx12 : rbMid.x12 = u0) (hx11 : rbMid.x11 = r1)
    (hx10 : rbMid.x10 = r2) (hx9 : rbMid.x9 = r3) (hx8 : rbMid.x8 = r4)
    (hmid_sp : rbMid.sp = spOrig - 272#64)
    (hmid_gpr : rbMid.x22 = rbOrig.x22 ∧ rbMid.x23 = rbOrig.x23 ∧ rbMid.x24 = rbOrig.x24 ∧
      rbMid.x25 = rbOrig.x25 ∧ rbMid.x26 = rbOrig.x26 ∧ rbMid.x27 = rbOrig.x27)
    (hmid_simd : SameCalleeSimd rbMid.simd rbOrig.simd) :
    let u1 := r1 + (u0 >>> 51); let u2 := r2 + (u1 >>> 51)
    let u3 := r3 + (u2 >>> 51); let u4 := r4 + (u3 >>> 51)
    let c : Fe51 := ⟨u0 &&& mask51, u1 &&& mask51, u2 &&& mask51, u3 &&& mask51, u4 &&& mask51⟩
    let sp' := spOrig - 272#64
    Reaches onExit
      (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id + 216#64)
      (CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl ∗
        regsOwn rbMid ∗ StackBelow sp' 1040 ∗ R_locals ∗
        ptsTo (sp' + 224#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
        ptsTo (sp' + 240#64) .full (Arm64.leBytes64 rbOrig.x28 ++ Arm64.leBytes64 rbOrig.x21) ∗
        ptsTo (sp' + 256#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
        ptsToUninit outPtr 32 ∗ ctx ∗ R)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 1312 ∗
        ptsTo outPtr .full (packLimbs51ToBytes32 c) ∗ R) := by
  dsimp only
  rcases hmid_gpr with ⟨hx22, hx23, hx24, hx25, hx26, hx27⟩
  rcases hmid_simd with ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hfree)))) ?_
  let u1 := r1 + (u0 >>> 51); let u2 := r2 + (u1 >>> 51)
  let u3 := r3 + (u2 >>> 51); let u4 := r4 + (u3 >>> 51)
  have hmid : rbMid =
      { rbMid with x8 := r4, x9 := r3, x10 := r2, x11 := r1, x12 := u0, x19 := outPtr, sp := spOrig - 272#64 } := by
    cases rbMid; dsimp only at hx8 hx9 hx10 hx11 hx12 hx19 hmid_sp
    subst hx8 hx9 hx10 hx11 hx12 hx19 hmid_sp; rfl
  rw [hmid, hsp]
  stack_frame split outPtr
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  sym_block
  sym_stack_free
  conv => arg 4; intro pc'; dsimp only [packLimbs51ToBytes32]; rw [ptsTo_bytes32_eq]; dsimp only [ptsToBytes32]
  conv =>
    arg 3
    rw [hwByte0_mask51 u0, hwByte_shift_mask51 u0 8 (by decide),
        hwByte_shift_mask51 u0 16 (by decide), hwByte_shift_mask51 u0 24 (by decide),
        hwByte_shift_mask51 u0 32 (by decide), hwByte_shift_mask51 u0 40 (by decide),
        hwByte6_bfi_sym_eq u0 u1, hwByte_shift_mask51 u1 5 (by decide),
        hwByte_shift_mask51 u1 13 (by decide), hwByte_shift_mask51 u1 21 (by decide),
        hwByte_shift_mask51 u1 29 (by decide), hwByte_shift_mask51 u1 37 (by decide),
        hwByte12_ubfx_sym_eq u1 u2, hwByte_shift_mask51 u2 2 (by decide),
        hwByte_shift_mask51 u2 10 (by decide), hwByte_shift_mask51 u2 18 (by decide),
        hwByte_shift_mask51 u2 26 (by decide), hwByte_shift_mask51 u2 34 (by decide),
        hwByte_shift_mask51 u2 42 (by decide), hwByte19_ubfx_sym_eq u2 u3,
        hwByte_shift_mask51 u3 7 (by decide), hwByte_shift_mask51 u3 15 (by decide),
        hwByte_shift_mask51 u3 23 (by decide), hwByte_shift_mask51 u3 31 (by decide),
        hwByte_shift_mask51 u3 39 (by decide), hwByte25_ubfx_sym_eq u3 u4,
        hwByte_shift_mask51 u4 4 (by decide), hwByte_shift_mask51 u4 12 (by decide),
        hwByte_shift_mask51 u4 20 (by decide), hwByte_shift_mask51 u4 28 (by decide),
        hwByte_shift_mask51 u4 36 (by decide), hwByte31_ubfx_sym_eq u4]
  sym_ret

set_option maxHeartbeats 800000 in
theorem mont_projective_as_affine_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl)
    (hven : ∀ off ∈ asAffineCallOffsets,
      pl.veneerAt rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id)
      ctx
      (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt) := by
  have h22501 (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id
          0x28
          (.atom LibsignalBinary.Generated.Crypto.rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId 0))
        ctx (fe51Pow22501Spec dst src dIn fe) := by
    have hv := hven 0x28 (by decide)
    have hid :
        LibsignalBinary.Generated.Crypto.rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501AtomId =
          rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id :=
      rfl
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, hid] using hpow22501_ok dst src dIn fe
  have hpow (off : Nat) (hm : off ∈ asAffineCallOffsets)
      (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id
          off
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dIn fe k) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51Pow2kSym] using
      hpow2k_ok dst src dIn fe k
  have hmul (off : Nat) (hm : off ∈ asAffineCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id
          off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51MulSym] using
      hmul_ok dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  apply with_code_ctx hcode
  dsimp only [montProjectiveAsAffineSpec]
  sym_open_inv as ⟨hx8, hx0, hwide, hout_bnd, hself_bnd⟩
  rcases hwide with ⟨hwide_u, hwide_w⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hsp ⊢
  subst x8 x0
  have hself_lit : selfPtr.toNat + 40 ≤ 2 ^ 64 := by omega
  have hself40_lit : (selfPtr + 40#64).toNat + 40 ≤ 2 ^ 64 := by
    have := selfPtr.isLt; have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  conv => arg 3; rw [ptsTo_montProj51Bytes_split]
  sym_stack_alloc 272
  have ba144_80 := slot_as_affine_bnd80 hsp_bound 144#64 (by decide)
  have ba8 := slot_as_affine_bnd40 hsp_bound 8#64 (by decide); have ba48 := slot_as_affine_bnd40 hsp_bound 48#64 (by decide)
  have ba96 := slot_as_affine_bnd40 hsp_bound 96#64 (by decide); have ba144 := slot_as_affine_bnd40 hsp_bound 144#64 (by decide)
  stack_frame split (sp - 272#64) [8, 40, 32, 8, 8, 32, 8, 8, 80, 16, 16, 16]
  -- 1. 0x28: pow22501(x29 - 0x50 = sp - 272 + 144, selfPtr + 40)
  sym_block
  (conv in (regsOwn _) => simp only [sp_as_affine_144])
  sym_call (h22501 (sp - 272#64 + 144#64) (selfPtr + 40#64) dqSelf pt.w)
  have hs1 := step_callee_simd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (SameCalleeSimd.refl simd)
  sym_open_inv as ⟨t19, t3, ht19_t, ht3_t, ht19_fp, ht3_fp⟩
  have ht19_w := ht19_t.toWide; have ht3_w := ht3_t.toWide
  -- 2. 0x2c..0x58: copy t19 -> sp'+48 and t3 -> sp'+96, then 0x5c: pow2k(sp'+144, sp'+48, 5)
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (sp - 272#64 + 144#64) .full t19,
        fe51Bytes_ptsToU128_eq (sp - 272#64 + 184#64) .full t3]
    simp only [ptsToU128_add_off, ptsToU64_add_off]
  sym_block
  (conv => arg 3; simp only [ptsTo_pair128_split, ptsToU128_add_off])
  (conv in (regsOwn _) => simp only [sp_as_affine_144])
  apply fold_fe51_u128_pre (sp - 272#64 + 48#64) .full t19
    (by (conv => rhs; arg 1; simp only [ptsToU128_add_off, ptsToU64_add_off]); sep_perm)
  apply fold_fe51_u128_pre (sp - 272#64 + 96#64) .full t3
    (by (conv => rhs; arg 1; simp only [ptsToU128_add_off, ptsToU64_add_off]); sep_perm)
  apply fold_fe51_u128_pre (sp - 272#64 + 144#64) .full t19
    (by (conv => rhs; arg 1; simp only [ptsToU128_add_off, ptsToU64_add_off]); sep_perm)
  apply fold_fe51_u128_pre (sp - 272#64 + 184#64) .full t3
    (by (conv => rhs; arg 1; simp only [ptsToU128_add_off, ptsToU64_add_off]); sep_perm)
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 144#64) (length_fe51Bytes t19))
  sym_call (hpow 0x5c (by decide) (sp - 272#64 + 144#64) (sp - 272#64 + 48#64) .full t19 5)
  have hs2 := step_callee_simd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs1
  sym_open_inv as ⟨t20, ht20_t, ht20_fp⟩
  have ht20_w := ht20_t.toWide
  -- 3. 0x6c: invW = mul(sp'+8, sp'+144, sp'+96)
  sym_block
  (conv in (regsOwn _) => simp only [sp_as_affine_144])
  sym_call (hmul 0x6c (by decide) (sp - 272#64 + 8#64) (sp - 272#64 + 144#64) (sp - 272#64 + 96#64) .full .full t20 t3)
  have hs3 := step_callee_simd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs2
  sym_open_inv as ⟨invW, hinvW_t, hinvW_fp⟩
  have hinvW_w := hinvW_t.toWide
  -- 4. 0x7c: resFe = mul(sp'+144, selfPtr, sp'+8)
  sym_block
  (conv in (regsOwn _) => simp only [sp_as_affine_144])
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 144#64) (length_fe51Bytes t20))
  sym_call (hmul 0x7c (by decide) (sp - 272#64 + 144#64) selfPtr (sp - 272#64 + 8#64) dqSelf .full pt.u invW)
  have hs4 := step_callee_simd hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hs3
  sym_open_inv as ⟨resFe, hres_t, hres_fp⟩
  -- 5. 0x80..0xd8: inlined FieldElement51::to_bytes prefix + tail lemma
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp - 272#64 + 144#64) .full resFe]
    dsimp only [fe51PtsTo]
    simp only [ptsToU64_add_off]
  sym_block to 0xd8
  (conv in (regsOwn _) => simp only [zext64_trunc32_19, umaddl_ushr51_19])
  apply fold_fe51_pre (sp - 272#64 + 144#64) .full resFe
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 144#64) (length_fe51Bytes resFe))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 8#64) (length_fe51Bytes invW))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 48#64) (length_fe51Bytes t19))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 96#64) (length_fe51Bytes t3))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 272#64 + 184#64) (length_fe51Bytes t3))
  apply reaches_bind_regs6; intro rbMid hmid
  let r := fe51WeakReduce resFe.l0 resFe.l1 resFe.l2 resFe.l3 resFe.l4
  let u0 := r.l0 + fe51Quot r * 19#64
  let rbOrig : MachineRegs :=
    { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
      x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
      x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
      x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
      x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
  let R_locals : SepProp :=
    ptsToUninit (sp - 272#64) 8 ∗ ptsToUninit (sp - 272#64 + 8#64) 40 ∗
    ptsToUninit (sp - 272#64 + 48#64) 40 ∗ ptsToUninit (sp - 272#64 + 88#64) 8 ∗
    ptsToUninit (sp - 272#64 + 96#64) 40 ∗ ptsToUninit (sp - 272#64 + 136#64) 8 ∗
    ptsToUninit (sp - 272#64 + 144#64) 40 ∗ ptsToUninit (sp - 272#64 + 184#64) 40
  have hfree : R_locals ⊢ ptsToUninit (sp - 272#64) 224 := by
    dsimp only [R_locals]; stack_frame join (sp - 272#64); exact Entails.rfl
  have hres_val : fe51ToFp resFe = fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)) := by
    rw [hres_fp, hinvW_fp, ht20_fp, ht19_fp, ht3_fp, fpInv_of_pow22501]
  have hbytes : fe51ToBytesPure resFe =
      natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w))) := by
    rw [fe51ToBytesPure_eq_natToLeBytes hres_t.toWide, hres_val]
  rw [← hbytes]
  conv => arg 4; intro pc'; rw [ptsTo_montProj51Bytes_split selfPtr dqSelf pt]
  have htail := as_affine_tail_from_d8_reaches (onExit := onExit) (pl := pl) (ctx := ctx)
    outPtr sp rbOrig rbMid
    (ptsTo selfPtr dqSelf (fe51Bytes pt.u) ∗ ptsTo (selfPtr + 40#64) dqSelf (fe51Bytes pt.w))
    R_locals u0 r.l1 r.l2 r.l3 r.l4
    hout_bnd hsp hsp_bound rfl hfree
    (by rw [hmid])
    (by rw [hmid]; rfl) (by rw [hmid]; rfl) (by rw [hmid]; rfl) (by rw [hmid]; rfl) (by rw [hmid]; rfl)
    (by rw [hmid])
    (by rw [hmid]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [hmid]; exact ⟨hs4.1, hs4.2.1, hs4.2.2.1, hs4.2.2.2.1,
      hs4.2.2.2.2.1, hs4.2.2.2.2.2.1, hs4.2.2.2.2.2.2.1, hs4.2.2.2.2.2.2.2⟩)
  refine Reaches.mono_pre ?_ htail
  dsimp only [R_locals]; sep_perm

/-! ## 3. `differential_add_and_double` (`mont_diff_add_and_double_atom_ok`) -/

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem mont_diff_add_and_double_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (hven : ∀ off ∈ diffAddAndDoubleCallOffsets,
      pl.veneerAt rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id)
      ctx
      (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1) := by
  have hpow (off : Nat) (hm : off ∈ diffAddAndDoubleCallOffsets)
      (dst src : BitVec 64) (dIn : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit
        (pl.callTarget
          rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id
          off
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctx (fe51Pow2kSpec dst src dIn fe k) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51Pow2kSym] using
      hpow2k_ok dst src dIn fe k
  have hmul (off : Nat) (hm : off ∈ diffAddAndDoubleCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget
          rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id
          off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51MulSym] using
      hmul_ok dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  apply with_roData_a24Plus1 hro
  intro hro_bnd
  apply with_code_ctx hcode
  dsimp only [montDiffAddAndDoubleSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hP_val, hQ_val, hu1_w, hp_bnd, hq_bnd, hu1_bnd⟩
  rcases hP_val with ⟨⟨hPu_t, hPw_t⟩, hP_eq⟩
  rcases hQ_val with ⟨⟨hQu_t, hQw_t⟩, hQ_eq⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx0 hx1 hx2 hsp ⊢
  subst x0 x1 x2
  conv =>
    arg 3
    rw [ptsTo_montProj51Bytes_split pPtr .full ptP,
        ptsTo_montProj51Bytes_split qPtr .full ptQ,
        ptsTo_fe51Bytes_eq pPtr .full ptP.u,
        ptsTo_fe51Bytes_eq (pPtr + 40#64) .full ptP.w,
        ptsTo_fe51Bytes_eq qPtr .full ptQ.u,
        ptsTo_fe51Bytes_eq (qPtr + 40#64) .full ptQ.w]
    dsimp only [fe51PtsTo]
    simp only [ptsToU64_add_off]
  sym_stack_alloc 832
  have bs8 := slot_dad_bnd hsp_bound 8#64 (by decide); have bs48 := slot_dad_bnd hsp_bound 48#64 (by decide)
  have bs88 := slot_dad_bnd hsp_bound 88#64 (by decide); have bs128 := slot_dad_bnd hsp_bound 128#64 (by decide)
  have bs168 := slot_dad_bnd hsp_bound 168#64 (by decide); have bs208 := slot_dad_bnd hsp_bound 208#64 (by decide)
  have bs248 := slot_dad_bnd hsp_bound 248#64 (by decide); have bs288 := slot_dad_bnd hsp_bound 288#64 (by decide)
  have bs328 := slot_dad_bnd hsp_bound 328#64 (by decide); have bs368 := slot_dad_bnd hsp_bound 368#64 (by decide)
  have bs408 := slot_dad_bnd hsp_bound 408#64 (by decide); have bs448 := slot_dad_bnd hsp_bound 448#64 (by decide)
  have bs488 := slot_dad_bnd hsp_bound 488#64 (by decide); have bs528 := slot_dad_bnd hsp_bound 528#64 (by decide)
  have bs568 := slot_dad_bnd hsp_bound 568#64 (by decide); have bs608 := slot_dad_bnd hsp_bound 608#64 (by decide)
  have bs648 := slot_dad_bnd hsp_bound 648#64 (by decide); have bs688 := slot_dad_bnd hsp_bound 688#64 (by decide)
  stack_frame split (sp - 832#64)
    [16, 16, 16, 16, 16, 8, 16, 16, 8, 16, 16, 8, 40, 40, 488, 16, 16, 16, 16, 16, 16]
  obtain ⟨feA, hA_def⟩ : ∃ x, x = fe51Add ptP.w ptP.u := ⟨_, rfl⟩
  obtain ⟨feB, hB_def⟩ : ∃ x, x = fe51Sub ptP.u ptP.w := ⟨_, rfl⟩
  obtain ⟨feC, hC_def⟩ : ∃ x, x = fe51Add ptQ.w ptQ.u := ⟨_, rfl⟩
  obtain ⟨feD, hD_def⟩ : ∃ x, x = fe51Sub ptQ.u ptQ.w := ⟨_, rfl⟩
  have ⟨hA_w, hA_fp⟩ : Fe51Wide feA ∧ fe51ToFp feA = fpAdd (fe51ToFp ptP.w) (fe51ToFp ptP.u) :=
    hA_def.symm ▸ fe51Add_wide_of_tight hPw_t hPu_t
  have ⟨hB_t, hB_fp⟩ : Fe51Tight feB ∧ fe51ToFp feB = fpSub (fe51ToFp ptP.u) (fe51ToFp ptP.w) :=
    hB_def.symm ▸ fe51Sub_props hPu_t.toWide hPw_t.toWide
  have hB_w : Fe51Wide feB := hB_t.toWide
  have ⟨hC_w, hC_fp⟩ : Fe51Wide feC ∧ fe51ToFp feC = fpAdd (fe51ToFp ptQ.w) (fe51ToFp ptQ.u) :=
    hC_def.symm ▸ fe51Add_wide_of_tight hQw_t hQu_t
  have ⟨hD_t, hD_fp⟩ : Fe51Tight feD ∧ fe51ToFp feD = fpSub (fe51ToFp ptQ.u) (fe51ToFp ptQ.w) :=
    hD_def.symm ▸ fe51Sub_props hQu_t.toWide hQw_t.toWide
  have hD_w : Fe51Wide feD := hD_t.toWide
  have hA24P1_w : Fe51Wide fe51A24Plus1 := fe51A24Plus1_tight.toWide
  -- 1. 0x00..0x16c: compute feA (sp'+8), feB (sp'+48), feC (sp'+88), feD (sp'+128); call pow2k for feAA
  sym_block
  (conv => arg 3; simp only [ptsTo_pair64_split, ptsToU64_add_off,
                             zext64_trunc32_19, umaddl_ushr51_19, sub_add_bias16_k])
  apply fold_fe51_pre (sp - 832#64 + 8#64) .full feA
    (by (conv => rhs; arg 1; rw [hA_def]; dsimp only [fe51PtsTo, fe51Add]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 48#64) .full feB
    (by (conv => rhs; arg 1; rw [hB_def]; dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 88#64) .full feC
    (by (conv => rhs; arg 1; rw [hC_def]; dsimp only [fe51PtsTo, fe51Add]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 128#64) .full feD
    (by (conv => rhs; arg 1; rw [hD_def]; dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre pPtr .full ptP.u
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]); sep_perm)
  apply fold_fe51_pre (pPtr + 40#64) .full ptP.w
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre qPtr .full ptQ.u
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]); sep_perm)
  apply fold_fe51_pre (qPtr + 40#64) .full ptQ.w
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  (conv in (regsOwn _) => simp only [sp_dad_base])
  sym_call (hpow 0x16c (by decide) (sp - 832#64 + 168#64) (sp - 832#64 + 8#64) .full feA 1)
  sym_open_inv as ⟨feAA, hAA_t, hAA_fp⟩
  have hAA_w : Fe51Wide feAA := hAA_t.toWide
  -- 2. 0x170..0x17c: call pow2k for feBB (sp'+208)
  sym_block
  (conv in (regsOwn _) => simp only [sp_dad_base])
  sym_call (hpow 0x17c (by decide) (sp - 832#64 + 208#64) (sp - 832#64 + 48#64) .full feB 1)
  sym_open_inv as ⟨feBB, hBB_t, hBB_fp⟩
  have hBB_w : Fe51Wide feBB := hBB_t.toWide
  -- 3. 0x180..0x200: compute feE = AA - BB (sp'+248), stash BB in x23/x21/x28/x27/x26, call mul for feDA
  stack_frame split (sp - 832#64 + 248#64) [16, 16, 8, 40, 40, 368]
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp - 832#64 + 168#64) .full feAA,
        ptsTo_fe51Bytes_eq (sp - 832#64 + 208#64) .full feBB]
    dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]
  sym_block
  (conv => arg 3; simp only [ptsTo_pair64_split, ptsToU64_add_off,
                             zext64_trunc32_19, umaddl_ushr51_19, sub_add_bias16_k])
  obtain ⟨feE, hE_def⟩ : ∃ x, x = fe51Sub feAA feBB := ⟨_, rfl⟩
  have ⟨hE_t, hE_fp⟩ : Fe51Tight feE ∧ fe51ToFp feE = fpSub (fe51ToFp feAA) (fe51ToFp feBB) :=
    hE_def.symm ▸ fe51Sub_props hAA_w hBB_w
  have hE_w : Fe51Wide feE := hE_t.toWide
  apply fold_fe51_pre (sp - 832#64 + 248#64) .full feE
    (by (conv => rhs; arg 1; rw [hE_def]; dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 168#64) .full feAA
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 208#64) .full feBB
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  (conv in (regsOwn _) => simp only [sp_dad_base])
  sym_call (hmul 0x200 (by decide) (sp - 832#64 + 288#64) (sp - 832#64 + 8#64) (sp - 832#64 + 128#64) .full .full feA feD)
  sym_open_inv as ⟨feDA, hDA_t, hDA_fp⟩
  -- 4. 0x204..0x210: call mul for feCB (sp'+328)
  sym_block
  (conv in (regsOwn _) => simp only [sp_dad_base])
  sym_call (hmul 0x210 (by decide) (sp - 832#64 + 328#64) (sp - 832#64 + 48#64) (sp - 832#64 + 88#64) .full .full feB feC)
  sym_open_inv as ⟨feCB, hCB_t, hCB_fp⟩
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 8#64) (length_fe51Bytes feA))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 48#64) (length_fe51Bytes feB))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 88#64) (length_fe51Bytes feC))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 128#64) (length_fe51Bytes feD))
  -- 5. 0x214..0x2b8: compute feSumDC (sp'+368) and feDiffDC (sp'+408); call pow2k for feU3 (sp'+448)
  stack_frame split (sp - 832#64 + 368#64)
    [16, 16, 8, 16, 16, 8, 40, 40, 40, 40, 16, 16, 8, 40, 40, 8]
  conv =>
    arg 3
    rw [ptsTo_fe51Bytes_eq (sp - 832#64 + 288#64) .full feDA,
        ptsTo_fe51Bytes_eq (sp - 832#64 + 328#64) .full feCB]
    dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]
  sym_block
  (conv => arg 3; simp only [ptsTo_pair64_split, ptsToU64_add_off,
                             zext64_trunc32_19, umaddl_ushr51_19, sub_add_bias16_k])
  obtain ⟨feSumDC, hSum_def⟩ : ∃ x, x = fe51Add feCB feDA := ⟨_, rfl⟩
  obtain ⟨feDiffDC, hDiff_def⟩ : ∃ x, x = fe51Sub feDA feCB := ⟨_, rfl⟩
  have ⟨hSumDC_w, hSumDC_fp⟩ :
      Fe51Wide feSumDC ∧ fe51ToFp feSumDC = fpAdd (fe51ToFp feCB) (fe51ToFp feDA) :=
    hSum_def.symm ▸ fe51Add_wide_of_tight hCB_t hDA_t
  have ⟨hDiffDC_t, hDiffDC_fp⟩ :
      Fe51Tight feDiffDC ∧ fe51ToFp feDiffDC = fpSub (fe51ToFp feDA) (fe51ToFp feCB) :=
    hDiff_def.symm ▸ fe51Sub_props hDA_t.toWide hCB_t.toWide
  have hDiffDC_w : Fe51Wide feDiffDC := hDiffDC_t.toWide
  apply fold_fe51_pre (sp - 832#64 + 368#64) .full feSumDC
    (by (conv => rhs; arg 1; rw [hSum_def]; dsimp only [fe51PtsTo, fe51Add]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 408#64) .full feDiffDC
    (by (conv => rhs; arg 1; rw [hDiff_def]; dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 288#64) .full feDA
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 328#64) .full feCB
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  (conv in (regsOwn _) => simp only [sp_dad_base])
  sym_call (hpow 0x2b8 (by decide) (sp - 832#64 + 448#64) (sp - 832#64 + 368#64) .full feSumDC 1)
  sym_open_inv as ⟨feU3, hU3_t, hU3_fp⟩
  -- 6. 0x2bc..0x2c8: call pow2k for feDiffSq (x29 - 0xf8 = sp'+488)
  sym_block
  (conv in (regsOwn _) => simp only [sp_dad_base, sp_dad_488])
  sym_call (hpow 0x2c8 (by decide) (sp - 832#64 + 488#64) (sp - 832#64 + 408#64) .full feDiffDC 1)
  sym_open_inv as ⟨feDiffSq, hDiffSq_t, hDiffSq_fp⟩
  have hDiffSq_w : Fe51Wide feDiffSq := hDiffSq_t.toWide
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 288#64) (length_fe51Bytes feDA))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 328#64) (length_fe51Bytes feCB))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 368#64) (length_fe51Bytes feSumDC))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 408#64) (length_fe51Bytes feDiffDC))
  -- 7. 0x2cc..0x2dc: call mul for feA24E = 121666 * E (x29 - 0xd0 = sp'+528)
  sym_block
  (conv in (regsOwn _) =>
    simp only [sp_dad_base, sp_dad_528]
    try rw [Carbon.ObjLink.LinkPlacement.resolveTarget_zero]
    try rw [Carbon.ObjLink.LinkPlacement.targetBase_atom_zero])
  sym_call (hmul 0x2dc (by decide) (sp - 832#64 + 528#64)
    (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id)
    (sp - 832#64 + 248#64) .discarded .full fe51A24Plus1 feE)
  sym_open_inv as ⟨feA24E, hA24E_t, hA24E_fp⟩
  -- 8. 0x2e0..0x2ec: call mul for feU2 = AA * BB (x29 - 0xa8 = sp'+568)
  sym_block
  (conv in (regsOwn _) => simp only [sp_dad_base, sp_dad_568])
  sym_call (hmul 0x2ec (by decide) (sp - 832#64 + 568#64) (sp - 832#64 + 168#64) (sp - 832#64 + 208#64) .full .full feAA feBB)
  sym_open_inv as ⟨feU2, hU2_t, hU2_fp⟩
  -- 9. 0x2f0..0x328: compute feInner = feA24E + feBB (x29 - 0x80 = sp'+608); call mul for feW2 (x29 - 0x58 = sp'+648)
  conv =>
    arg 3; rw [ptsTo_fe51Bytes_eq (sp - 832#64 + 528#64) .full feA24E]
    dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]
  sym_block
  (conv => arg 3; simp only [ptsTo_pair64_split, ptsToU64_add_off])
  obtain ⟨feInner, hIn_def⟩ : ∃ x, x = fe51Add feA24E feBB := ⟨_, rfl⟩
  have ⟨hInner_w, hInner_fp⟩ :
      Fe51Wide feInner ∧ fe51ToFp feInner = fpAdd (fe51ToFp feA24E) (fe51ToFp feBB) :=
    hIn_def.symm ▸ fe51Add_wide_of_tight hA24E_t hBB_t
  apply fold_fe51_pre (sp - 832#64 + 608#64) .full feInner
    (by (conv => rhs; arg 1; rw [hIn_def]; dsimp only [fe51PtsTo, fe51Add]; simp only [ptsToU64_add_off]); sep_perm)
  apply fold_fe51_pre (sp - 832#64 + 528#64) .full feA24E
    (by (conv => rhs; arg 1; dsimp only [fe51PtsTo]; simp only [ptsToU64_add_off]); sep_perm)
  (conv in (regsOwn _) => simp only [sp_dad_base, sp_dad_608, sp_dad_648])
  sym_call (hmul 0x328 (by decide) (sp - 832#64 + 648#64) (sp - 832#64 + 248#64) (sp - 832#64 + 608#64) .full .full feE feInner)
  sym_open_inv as ⟨feW2, hW2_t, hW2_fp⟩
  -- 10. 0x32c..0x338: call mul for feW3 = u1 * feDiffSq (x29 - 0x30 = sp'+688)
  sym_block
  (conv in (regsOwn _) => simp only [sp_dad_488, sp_dad_688])
  sym_call (hmul 0x338 (by decide) (sp - 832#64 + 688#64) u1Ptr (sp - 832#64 + 488#64) dqU1 .full u1 feDiffSq)
  sym_open_inv as ⟨feW3, hW3_t, hW3_fp⟩
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 168#64) (length_fe51Bytes feAA))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 208#64) (length_fe51Bytes feBB))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 248#64) (length_fe51Bytes feE))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 488#64) (length_fe51Bytes feDiffSq))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 528#64) (length_fe51Bytes feA24E))
  sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp - 832#64 + 608#64) (length_fe51Bytes feInner))
  -- 11. 0x33c..0x3b4: SIMD epilogue copy to pPtr (ptP') and qPtr (ptQ')
  let ptP' : MontProj51 := ⟨feU2, feW2⟩; let ptQ' : MontProj51 := ⟨feU3, feW3⟩
  have hvalid :
      MontProj51Valid ptP' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).1 ∧
      MontProj51Valid ptQ' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).2 := by
    rcases P with ⟨p1, p2⟩; rcases Q with ⟨q1, q2⟩
    dsimp only [MontgomeryDefs.montProj51ToPure] at hP_eq hQ_eq
    injection hP_eq with hp1 hp2; injection hQ_eq with hq1 hq2; subst hp1 hp2 hq1 hq2
    have hA_eq : fe51ToFp feA = fpAdd (fe51ToFp ptP.u) (fe51ToFp ptP.w) := by rw [hA_fp, fpAdd_comm]
    have hC_eq : fe51ToFp feC = fpAdd (fe51ToFp ptQ.u) (fe51ToFp ptQ.w) := by rw [hC_fp, fpAdd_comm]
    have hAA_eq : fe51ToFp feAA = fpSq (fpAdd (fe51ToFp ptP.u) (fe51ToFp ptP.w)) := by
      rw [hAA_fp, iterFpSq_one, hA_eq]
    have hBB_eq : fe51ToFp feBB = fpSq (fpSub (fe51ToFp ptP.u) (fe51ToFp ptP.w)) := by
      rw [hBB_fp, iterFpSq_one, hB_fp]
    have hE_eq : fe51ToFp feE =
        fpSub (fpSq (fpAdd (fe51ToFp ptP.u) (fe51ToFp ptP.w)))
              (fpSq (fpSub (fe51ToFp ptP.u) (fe51ToFp ptP.w))) := by rw [hE_fp, hAA_eq, hBB_eq]
    have hDA_eq : fe51ToFp feDA =
        fpMul (fpSub (fe51ToFp ptQ.u) (fe51ToFp ptQ.w))
              (fpAdd (fe51ToFp ptP.u) (fe51ToFp ptP.w)) := by rw [hDA_fp, hA_eq, hD_fp, fpMul_comm]
    have hCB_eq : fe51ToFp feCB =
        fpMul (fpAdd (fe51ToFp ptQ.u) (fe51ToFp ptQ.w))
              (fpSub (fe51ToFp ptP.u) (fe51ToFp ptP.w)) := by rw [hCB_fp, hB_fp, hC_eq, fpMul_comm]
    refine ⟨⟨⟨hU2_t, hW2_t⟩, ?_⟩, ⟨⟨hU3_t, hW3_t⟩, ?_⟩⟩
    · dsimp only [MontgomeryDefs.montProj51ToPure, montDiffAddAndDoublePure, ptP']
      rw [hU2_fp, hW2_fp, hInner_fp, hA24E_fp, fe51ToFp_a24Plus1, hAA_eq, hBB_eq, hE_eq, w2_inner_eq]
    · dsimp only [MontgomeryDefs.montProj51ToPure, montDiffAddAndDoublePure, ptQ']
      rw [hU3_fp, hW3_fp, iterFpSq_one, hSumDC_fp, fpAdd_comm (fe51ToFp feCB),
          hDiffSq_fp, iterFpSq_one, hDiffDC_fp, hDA_eq, hCB_eq]
  conv =>
    arg 3
    rw [fe51Bytes_ptsToU128_eq (sp - 832#64 + 568#64) .full feU2,
        fe51Bytes_ptsToU128_eq (sp - 832#64 + 648#64) .full feW2,
        fe51Bytes_ptsToU128_eq (sp - 832#64 + 448#64) .full feU3,
        fe51Bytes_ptsToU128_eq (sp - 832#64 + 688#64) .full feW3,
        fe51Bytes_ptsToU128_eq pPtr .full ptP.u,
        fe51Bytes_ptsToU128_eq (pPtr + 40#64) .full ptP.w,
        fe51Bytes_ptsToU128_eq qPtr .full ptQ.u,
        fe51Bytes_ptsToU128_eq (qPtr + 40#64) .full ptQ.w]
    simp only [ptsToU128_add_off, ptsToU64_add_off]
  sym_block
  (conv => arg 3; simp only [ptsTo_pair128_split])
  (conv in (regsOwn _) => try rw [sp_dad_cancel])
  stack_frame join (sp - 832#64)
  sym_stack_free
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved
          { x0 := pPtr, x1 := qPtr, x2 := u1Ptr, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
            x8 := x8, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
            x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
            x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
            x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd } rb'⌝ ∗
        regsOwn rb' ∗ StackBelow sp 1056 ∗
        (ptsTo pPtr .full (montProj51Bytes ptP') ∗
         ptsTo qPtr .full (montProj51Bytes ptQ')) ∗
        ptsTo u1Ptr dqU1 (fe51Bytes u1))
    ?hpost ?hreach
  case hreach =>
    conv =>
      arg 4; intro pc'
      rw [ptsTo_montProj51Bytes_split pPtr .full ptP',
          ptsTo_montProj51Bytes_split qPtr .full ptQ',
          fe51Bytes_ptsToU128_eq pPtr .full feU2,
          fe51Bytes_ptsToU128_eq (pPtr + 40#64) .full feW2,
          fe51Bytes_ptsToU128_eq qPtr .full feU3,
          fe51Bytes_ptsToU128_eq (qPtr + 40#64) .full feW3]
      simp only [ptsToU128_add_off, ptsToU64_add_off]
    sym_ret
  case hpost =>
    intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
    let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
    refine Entails.trans ?_
      (sepExists_intro (fun yP => sepExists fun yQ =>
        ⌜MontProj51Valid yP res.1 ∧ MontProj51Valid yQ res.2⌝ ∗
        ptsTo pPtr .full (montProj51Bytes yP) ∗ ptsTo qPtr .full (montProj51Bytes yQ)) ptP')
    exact Entails.trans (pure_sepConj_intro_left hvalid Entails.rfl)
      (sepExists_intro (fun yQ =>
        ⌜MontProj51Valid ptP' res.1 ∧ MontProj51Valid yQ res.2⌝ ∗
        ptsTo pPtr .full (montProj51Bytes ptP') ∗ ptsTo qPtr .full (montProj51Bytes yQ)) ptQ')

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
