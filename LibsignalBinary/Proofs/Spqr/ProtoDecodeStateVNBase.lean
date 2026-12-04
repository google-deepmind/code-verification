/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeLoop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::decode_state` Tag 1 (`VersionNegotiation`) Base Helpers (`ProtoDecodeStateVNBase`)

Spatial layout, niche-initialization, register-preservation, heap-budget, and shared error-exit
lemmas (`0x6fc`, `0x944`, `0x94c -> 0x974`) for the inlined `VersionNegotiationPB::merge` loop
inside `spqr::decode_state` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches regsOwn
  StackBelow bupd_mono bupd_frame_r emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step ptsToUninit_remerge_eq
  length_leBytes32 length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (ChainParamsPB VersionNegotiationPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT
  decodeKey mergeMessage mergeOptMessage)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn OptChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word OptPqRatchetInnerPBOwn
  PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom ChainParamsPBOwn
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono
  mergePhysNeed mergeSlotsNeed mergePhysNeed_le_linear mergeMessage_suffix)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all SpqrProtoCodecDeps
  LoopBudget loopBudget_step_err mergeLoopBin_limit_le_of_some
  err_from_uninit_ok err_push_wrap_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (spFrame_align16 spqrByteVecOwn_empty_of_hdr)
open LibsignalBinary.Proofs.Spqr.ProtoMergeLoop (spFrame_errOff mergeOptMessage_err
  mergeOptMessage_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode mergeLoopCanon mergeMsgCanon
  msgPhysNeedU msgSlotsNeedU MaybeZeroCapByteVecOwn maybeZeroCapByteVec_of_words
  maybeZeroCapByteVec_to_spqrByteVecOwn err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (vnStepCanon pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDeps SpqrDecodeStateDepsU
  TopLoopBudgetU topLoopBudgetU_step_peel DecodeStateCoreRegs)

/-! ## 1. Core Register Bundle (`VnCoreRegs`), Stack Bounds, & Scratch Forget -/

/-- `DecodeStateCoreRegs` together with `rb.x25 = 8#64` preserved across Tag 1. -/
@[expose] def VnCoreRegs (rb0 rb : MachineRegs) (sretPtr : BitVec 64) : Prop :=
  DecodeStateCoreRegs rb0 rb sretPtr ∧ rb.x25 = 8#64

theorem VnCoreRegs.of_step {rb0 rb1 : MachineRegs} {sretPtr : BitVec 64}
    (h : VnCoreRegs rb0 rb1 sretPtr) (rb2 : MachineRegs)
    (hsp : rb2.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rb2.x29 = rb1.x29 := by rfl) (hx19 : rb2.x19 = rb1.x19 := by rfl)
    (hx21 : rb2.x21 = rb1.x21 := by rfl) (hx22 : rb2.x22 = rb1.x22 := by rfl)
    (hx23 : rb2.x23 = rb1.x23 := by rfl) (hx24 : rb2.x24 = rb1.x24 := by rfl)
    (hx25 : rb2.x25 = rb1.x25 := by rfl) (hx26 : rb2.x26 = rb1.x26 := by rfl)
    (hx28 : rb2.x28 = rb1.x28 := by rfl)
    (hv8 : rb2.simd.v8.truncate 64 = rb1.simd.v8.truncate 64 := by rfl)
    (hv9 : rb2.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (hv10 : rb2.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (hv11 : rb2.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (hv12 : rb2.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (hv13 : rb2.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (hv14 : rb2.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (hv15 : rb2.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl) :
    VnCoreRegs rb0 rb2 sretPtr := by
  rcases h with ⟨⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, d9, d10, d11, d12, d13, d14, d15⟩, hx25_0⟩
  exact ⟨⟨hsp, hx29.trans h2, hx19.trans h3, hx21.trans h4, hx22.trans h5,
    hx23.trans h6, hx24.trans h7, hx26.trans h8, hx28.trans h9,
    hv8.trans h10, hv9.trans d9, hv10.trans d10, hv11.trans d11,
    hv12.trans d12, hv13.trans d13, hv14.trans d14, hv15.trans d15⟩, hx25.trans hx25_0⟩

theorem VnCoreRegs.of_sym_call {rb0 rb1 rb_call rb_ret : MachineRegs}
    {sretPtr : BitVec 64} (h : VnCoreRegs rb0 rb1 sretPtr)
    (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hsp : rbCur.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29 : rbCur.x29 = rb1.x29 := by rfl) (hx19 : rbCur.x19 = rb1.x19 := by rfl)
    (hx21 : rbCur.x21 = rb1.x21 := by rfl) (hx22 : rbCur.x22 = rb1.x22 := by rfl)
    (hx23 : rbCur.x23 = rb1.x23 := by rfl) (hx24 : rbCur.x24 = rb1.x24 := by rfl)
    (hx25 : rbCur.x25 = rb1.x25 := by rfl) (hx26 : rbCur.x26 = rb1.x26 := by rfl)
    (hx28 : rbCur.x28 = rb1.x28 := by rfl)
    (hc8 : rb_call.simd.v8.truncate 64 = rb1.simd.v8.truncate 64 := by rfl)
    (hc9 : rb_call.simd.v9.truncate 64 = rb1.simd.v9.truncate 64 := by rfl)
    (hc10 : rb_call.simd.v10.truncate 64 = rb1.simd.v10.truncate 64 := by rfl)
    (hc11 : rb_call.simd.v11.truncate 64 = rb1.simd.v11.truncate 64 := by rfl)
    (hc12 : rb_call.simd.v12.truncate 64 = rb1.simd.v12.truncate 64 := by rfl)
    (hc13 : rb_call.simd.v13.truncate 64 = rb1.simd.v13.truncate 64 := by rfl)
    (hc14 : rb_call.simd.v14.truncate 64 = rb1.simd.v14.truncate 64 := by rfl)
    (hc15 : rb_call.simd.v15.truncate 64 = rb1.simd.v15.truncate 64 := by rfl)
    (hr8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hr9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hr10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hr11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hr12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hr13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hr14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hr15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    VnCoreRegs rb0 rbCur sretPtr :=
  h.of_step rbCur hsp hx29 hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx28
    ((congrArg (BitVec.truncate 64) hr8).trans (hcs.d8_eq.trans hc8))
    ((congrArg (BitVec.truncate 64) hr9).trans (hcs.d9_eq.trans hc9))
    ((congrArg (BitVec.truncate 64) hr10).trans (hcs.d10_eq.trans hc10))
    ((congrArg (BitVec.truncate 64) hr11).trans (hcs.d11_eq.trans hc11))
    ((congrArg (BitVec.truncate 64) hr12).trans (hcs.d12_eq.trans hc12))
    ((congrArg (BitVec.truncate 64) hr13).trans (hcs.d13_eq.trans hc13))
    ((congrArg (BitVec.truncate 64) hr14).trans (hcs.d14_eq.trans hc14))
    ((congrArg (BitVec.truncate 64) hr15).trans (hcs.d15_eq.trans hc15))

theorem x29_sub_8_eq (sp0 : BitVec 64) :
    (sp0 - 0x60#64) - 8#64 = (sp0 - 0x580#64) + 0x518#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem ds_sp_bounds {sp0 : BitVec 64} (hsp0 : sp0.toNat % 16 = 0) (hsp_b : 0x580 ≤ sp0.toNat) :
    let sp := sp0 - 0x580#64
    sp.toNat % 16 = 0 ∧
    (sp + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 ∧
    (sp + 0x2c0#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp + 0x2c0#64).toNat + 10 ≤ 2 ^ 64 ∧
    (sp + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 ∧
    (sp + 0x160#64).toNat + 0x30 ≤ 2 ^ 64 ∧
    (sp + 0x178#64).toNat + 12 ≤ 2 ^ 64 ∧
    (sp + 0x17c#64).toNat + 8 ≤ 2 ^ 64 := by
  intro sp
  have ⟨hal, _, _, _⟩ := spFrame_align16 0x580 hsp0 hsp_b
  have ⟨_, he48, he16, he10⟩ := spFrame_errOff 0x580 0x2c0 hsp0 hsp_b
  have hlt := sp0.isLt
  have hsub : sp.toNat = sp0.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ sp0.toNat; exact hsp_b)]; rfl
  have h160 : (sp + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h160_30 : (sp + 0x160#64).toNat + 0x30 ≤ 2 ^ 64 := by omega
  have h178 : (sp + 0x178#64).toNat + 12 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have h17c : (sp + 0x17c#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨hal, he48, he16, he10, h160, h160_30, h178, h17c⟩

theorem split_uninit_2c0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x160 =
      (ptsToUninit (sp + 0x2c0#64) 48 ∗ ptsToUninit (sp + 0x2f0#64) 304) := by
  have hm := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 304) (by decide)).symm
  rw [show (sp + 0x2c0#64) + BitVec.ofNat 64 48 = sp + 0x2f0#64 by rw [BitVec.add_assoc]; rfl] at hm
  exact hm

theorem split_uninit_8_40 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 40) :=
  (ptsToUninit_merge_step (base := p) (m := 8) (n := 40) (by decide)).symm

theorem split_uninit_8_1_1 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗
       ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  have h1 := (ptsToUninit_merge_step (base := p) (m := 8) (n := 40) (by decide)).symm
  have h2 := (ptsToUninit_merge_step (base := p + 8#64) (m := 1) (n := 39) (by decide)).symm
  rw [show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 by rw [BitVec.add_assoc]; rfl] at h2
  have h3 := (ptsToUninit_merge_step (base := p + 9#64) (m := 1) (n := 38) (by decide)).symm
  rw [show (p + 9#64) + BitVec.ofNat 64 1 = p + 10#64 by rw [BitVec.add_assoc]; rfl] at h3
  rw [h1, h2, h3, ← sepConj_assoc, ← sepConj_assoc]

theorem split_uninit_8_8 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  have h1 := (ptsToUninit_merge_step (base := p) (m := 8) (n := 40) (by decide)).symm
  have h2 := (ptsToUninit_merge_step (base := p + 8#64) (m := 8) (n := 32) (by decide)).symm
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [h1, h2, ← sepConj_assoc]

private theorem forget_sp_bytes (p w : BitVec 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsToUninit (p + 8#64) 40) ⊢ |==> ptsToUninit p 48 := by
  have h1 : ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 := by
    simpa [length_leBytes64] using ptsTo_uninit_of_full p (leBytes64 w)
  rw [← ptsToUninit_remerge_eq (by decide : 48 ≤ 2 ^ 64) rfl (by decide : 8 + 40 = 48)]
  exact Entails.trans (sepConj_mono_left _ h1) (bupd_frame_r _ _)

theorem reaches_forget_sp_u64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (p w : BitVec 64)
    (hsplit : P ⊢ (ptsTo p .full (leBytes64 w) ∗ ptsToUninit (p + 8#64) 40) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 48 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hsplit
    (Entails.trans (sepConj_mono_left _ (forget_sp_bytes p w)) (bupd_frame_r _ _))) hk

/-! ## 2. `VersionNegotiationPBOwn` & `OptChainParamsPBOwn` Niche / Field Helpers -/

theorem vnOwn_intro (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) (pad : List (BitVec 8))
    (hb : p.toNat + 0x30 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (SpqrByteVecOwn block p .full vn.authKey ∗
     OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
     ptsToU32 (p + 0x24#64) .full vn.direction ∗
     ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
     ptsTo (p + 0x2c#64) .full pad) ⊢
      VersionNegotiationPBOwn block p .full vn := by
  unfold VersionNegotiationPBOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hpad⟩ Entails.rfl

private theorem split_pts_at (p : BitVec 64) (k : Nat) (bs : List (BitVec 8))
    (hk : k ≤ bs.length) (hb : p.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take k) ∗
       ptsTo (p + BitVec.ofNat 64 k) .full (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take k) (bs2 := bs.drop k)
    (by rw [List.length_take, List.length_drop]; omega)
  rw [hlen] at h
  exact h

theorem vn_niche40_split (p : BitVec 64) (tail : List (BitVec 8))
    (hb : p.toNat + 0x30 ≤ 2 ^ 64) (htail : tail.length = 40) :
    ptsTo (p + 8#64) .full tail =
      (ptsTo (p + 8#64) .full (tail.take 8) ∗
       ptsTo (p + 0x10#64) .full ((tail.drop 8).take 8) ∗
       ptsTo (p + 0x18#64) .full ((tail.drop 16).take 4) ∗
       ptsTo (p + 0x1c#64) .full ((tail.drop 20).take 8) ∗
       ptsTo (p + 0x24#64) .full ((tail.drop 28).take 4) ∗
       ptsTo (p + 0x28#64) .full ((tail.drop 32).take 4) ∗
       ptsTo (p + 0x2c#64) .full (tail.drop 36)) := by
  have hp8 : (p + 8#64).toNat = p.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 := split_pts_at (p + 8#64) 8 tail (by omega) (by omega)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 0x10#64 by rw [BitVec.add_assoc]; rfl] at h1
  have hp10 : (p + 0x10#64).toNat = p.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 := split_pts_at (p + 0x10#64) 8 (tail.drop 8) (by simp [htail]) (by simp [hp10, htail]; omega)
  rw [show (p + 0x10#64) + BitVec.ofNat 64 8 = p + 0x18#64 by rw [BitVec.add_assoc]; rfl,
      List.drop_drop] at h2
  have hp18 : (p + 0x18#64).toNat = p.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h3 := split_pts_at (p + 0x18#64) 4 (tail.drop 16) (by simp [htail]) (by simp [hp18, htail]; omega)
  rw [show (p + 0x18#64) + BitVec.ofNat 64 4 = p + 0x1c#64 by rw [BitVec.add_assoc]; rfl,
      List.drop_drop] at h3
  have hp1c : (p + 0x1c#64).toNat = p.toNat + 28 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h4 := split_pts_at (p + 0x1c#64) 8 (tail.drop 20) (by simp [htail]) (by simp [hp1c, htail]; omega)
  rw [show (p + 0x1c#64) + BitVec.ofNat 64 8 = p + 0x24#64 by rw [BitVec.add_assoc]; rfl,
      List.drop_drop] at h4
  have hp24 : (p + 0x24#64).toNat = p.toNat + 36 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h5 := split_pts_at (p + 0x24#64) 4 (tail.drop 28) (by simp [htail]) (by simp [hp24, htail]; omega)
  rw [show (p + 0x24#64) + BitVec.ofNat 64 4 = p + 0x28#64 by rw [BitVec.add_assoc]; rfl,
      List.drop_drop] at h5
  have hp28 : (p + 0x28#64).toNat = p.toNat + 40 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h6 := split_pts_at (p + 0x28#64) 4 (tail.drop 32) (by simp [htail]) (by simp [hp28, htail]; omega)
  rw [show (p + 0x28#64) + BitVec.ofNat 64 4 = p + 0x2c#64 by rw [BitVec.add_assoc]; rfl,
      List.drop_drop] at h6
  rw [h1, h2, h3, h4, h5, h6]

theorem vnOwn_default_of_strs (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (cpTail pad : List (BitVec 8)) (hb : p.toNat + 0x30 ≤ 2 ^ 64)
    (hcp : cpTail.length = 8) (hpad : pad.length = 4) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
     ptsToU64 (p + 0x10#64) .full 0#64 ∗ ptsToU32 (p + 0x18#64) .full 0#32 ∗
     ptsTo (p + 0x1c#64) .full cpTail ∗ ptsToU32 (p + 0x24#64) .full 0#32 ∗
     ptsToU32 (p + 0x28#64) .full 0#32 ∗ ptsTo (p + 0x2c#64) .full pad) ⊢
      VersionNegotiationPBOwn block p .full default := by
  have hp18 : (p + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hvec := spqrByteVecOwn_empty_of_hdr block p (by omega)
  have hopt : (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsTo (p + 0x1c#64) .full cpTail) ⊢
      OptChainParamsPBOwn (p + 0x18#64) .full none := by
    unfold OptChainParamsPBOwn
    rw [show (p + 0x18#64) + 4#64 = p + 0x1c#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ cpTail)
    exact pure_sepConj_intro_left ⟨hp18, hcp⟩ Entails.rfl
  sep_rw [hvec]
  sep_rw [hopt]
  refine Entails.trans ?_ (vnOwn_intro block p default pad hb hpad)
  change (OptChainParamsPBOwn (p + 0x18#64) .full none ∗
      SpqrByteVecOwn block p .full [] ∗
      ptsToU32 (p + 0x24#64) .full 0#32 ∗
      ptsToU32 (p + 0x28#64) .full 0#32 ∗
      ptsTo (p + 0x2c#64) .full pad) ⊢
    (SpqrByteVecOwn block p .full [] ∗
      OptChainParamsPBOwn (p + 0x18#64) .full none ∗
      ptsToU32 (p + 0x24#64) .full 0#32 ∗
      ptsToU32 (p + 0x28#64) .full 0#32 ∗
      ptsTo (p + 0x2c#64) .full pad)
  sep_perm

/-- Flex ownership for `VersionNegotiationPB` tracking `authKey` zero-cap freshness (`fr`).
Definitionally (`rfl`) equal to `VersionNegotiationPBOwn` when `fr = false`. -/
@[expose] def VersionNegotiationFlexOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp)
    (p : BitVec 64) (vn : VersionNegotiationPB) : SepProp :=
  ∃ₛ pad : List (BitVec 8),
    ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    MaybeZeroCapByteVecOwn fr block p vn.authKey ∗
    OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
    ptsToU32 (p + 0x24#64) .full vn.direction ∗
    ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
    ptsTo (p + 0x2c#64) .full pad

theorem vnFlexOwn_false (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn false block p vn = VersionNegotiationPBOwn block p .full vn := rfl

theorem vnFlexOwn_intro (fr : Bool) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) (pad : List (BitVec 8))
    (hb : p.toNat + 0x30 ≤ 2 ^ 64) (hpad : pad.length = 4) :
    (MaybeZeroCapByteVecOwn fr block p vn.authKey ∗
     OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
     ptsToU32 (p + 0x24#64) .full vn.direction ∗
     ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
     ptsTo (p + 0x2c#64) .full pad) ⊢
      VersionNegotiationFlexOwn fr block p vn := by
  unfold VersionNegotiationFlexOwn
  refine Entails.trans ?_ (sepExists_intro _ pad)
  exact pure_sepConj_intro_left ⟨hb, hpad⟩ Entails.rfl

theorem vnFlexOwn_to_vnOwn (fr : Bool) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationFlexOwn fr block p vn ⊢ VersionNegotiationPBOwn block p .full vn := by
  unfold VersionNegotiationFlexOwn VersionNegotiationPBOwn
  refine sepExists_elim fun pad => ?_
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_elim_left fun hp => pure_sepConj_intro_left hp ?_
  exact sepConj_mono_left _ (maybeZeroCapByteVec_to_spqrByteVecOwn fr block p vn.authKey)

theorem vnFlexOwn_default_of_strs (fr : Bool) (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (cpTail pad : List (BitVec 8)) (hb : p.toNat + 0x30 ≤ 2 ^ 64)
    (hcp : cpTail.length = 8) (hpad : pad.length = 4) :
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗
     ptsToU64 (p + 0x10#64) .full 0#64 ∗ ptsToU32 (p + 0x18#64) .full 0#32 ∗
     ptsTo (p + 0x1c#64) .full cpTail ∗ ptsToU32 (p + 0x24#64) .full 0#32 ∗
     ptsToU32 (p + 0x28#64) .full 0#32 ∗ ptsTo (p + 0x2c#64) .full pad) ⊢
      VersionNegotiationFlexOwn fr block p default := by
  have hp18 : (p + 0x18#64).toNat + 12 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hvec := maybeZeroCapByteVec_of_words fr block p 1#64 (by omega) (by decide)
  have hopt : (ptsToU32 (p + 0x18#64) .full 0#32 ∗ ptsTo (p + 0x1c#64) .full cpTail) ⊢
      OptChainParamsPBOwn (p + 0x18#64) .full none := by
    unfold OptChainParamsPBOwn
    rw [show (p + 0x18#64) + 4#64 = p + 0x1c#64 by rw [BitVec.add_assoc]; rfl]
    refine Entails.trans ?_ (sepExists_intro _ cpTail)
    exact pure_sepConj_intro_left ⟨hp18, hcp⟩ Entails.rfl
  sep_rw [hvec]
  sep_rw [hopt]
  refine Entails.trans ?_ (vnFlexOwn_intro fr block p default pad hb hpad)
  change (OptChainParamsPBOwn (p + 0x18#64) .full none ∗
      MaybeZeroCapByteVecOwn fr block p [] ∗
      ptsToU32 (p + 0x24#64) .full 0#32 ∗
      ptsToU32 (p + 0x28#64) .full 0#32 ∗
      ptsTo (p + 0x2c#64) .full pad) ⊢
    (MaybeZeroCapByteVecOwn fr block p [] ∗
      OptChainParamsPBOwn (p + 0x18#64) .full none ∗
      ptsToU32 (p + 0x24#64) .full 0#32 ∗
      ptsToU32 (p + 0x28#64) .full 0#32 ∗
      ptsTo (p + 0x2c#64) .full pad)
  sep_perm

@[expose] def VnCapRest (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) (cap : Nat) (bufPtr : BitVec 64) (pad : List (BitVec 8)) :
    SepProp :=
  ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
    vn.authKey.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  ptsToU64 (p + 8#64) .full bufPtr ∗
  ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
  (if cap = 0 then emp
   else ptsTo bufPtr .full vn.authKey ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗
     block bufPtr cap) ∗
  OptChainParamsPBOwn (p + 0x18#64) .full vn.chainParams ∗
  ptsToU32 (p + 0x24#64) .full vn.direction ∗
  ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
  ptsTo (p + 0x2c#64) .full pad

theorem vnOwn_open_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) :
    VersionNegotiationPBOwn block p .full vn ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64, ∃ₛ pad : List (BitVec 8),
        ⌜cap < 2 ^ 63⌝ ∗
        ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ VnCapRest block p vn cap bufPtr pad := by
  unfold VersionNegotiationPBOwn VnCapRest
  refine sepExists_elim fun pad => ?_
  refine pure_sepConj_elim_left fun ⟨hb, hpad⟩ => ?_
  conv => lhs; lhs; unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  simp only [sepConj_assoc, ↓reduceIte]
  refine pure_sepConj_elim_left fun ⟨_, hlen, hcap, hne, hbuf⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left hcap ?_
  have hp : p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
      vn.authKey.length ≤ cap ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
    ⟨hb, hpad, hlen, hne, hbuf⟩
  sep_frame

theorem vnOwn_close_cap (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (vn : VersionNegotiationPB) (cap : Nat) (bufPtr : BitVec 64) (pad : List (BitVec 8))
    (hcap : cap < 2 ^ 63) :
    (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ VnCapRest block p vn cap bufPtr pad) ⊢
      VersionNegotiationPBOwn block p .full vn := by
  unfold VnCapRest VersionNegotiationPBOwn
  sym_open_inv as ⟨hb, hpad, hlen, hne, hbuf⟩
  refine Entails.trans ?_ (sepExists_intro _ pad)
  refine pure_sepConj_intro_left ⟨hb, hpad⟩ ?_
  conv => rhs; lhs; unfold SpqrByteVecOwn
  rw [sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ cap)
  rw [sepExists_sepConj_left]; refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  simp only [sepConj_assoc, ↓reduceIte]
  have hp2 : p.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ cap ∧ cap < 2 ^ 63 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64 := ⟨by omega, hlen, hcap, hne, hbuf⟩
  sep_frame

theorem optChainParams_none_prep (p : BitVec 64) (tail : List (BitVec 8))
    (hb : p.toNat + 12 ≤ 2 ^ 64) (htail : tail.length = 8) :
    (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) =
      (ptsTo p .full (leBytes32 0#32 ++ tail.take 4) ∗
       ptsTo (p + 8#64) .full (tail.drop 4)) := by
  have hp4 : (p + 4#64).toNat = p.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hs := split_pts_at (p + 4#64) 4 tail (by omega) (by omega)
  rw [show (p + 4#64) + BitVec.ofNat 64 4 = p + 8#64 by rw [BitVec.add_assoc]; rfl] at hs
  have hj := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tail.take 4)
    (by rw [length_leBytes32, List.length_take_of_le (by omega)]; omega)).symm
  rw [length_leBytes32] at hj
  unfold ptsToU32
  rw [hs, ← sepConj_assoc, hj]

theorem chainParams_default_of_d8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (hb : p.toNat + 12 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 1#64) ∗ ptsToU32 (p + 8#64) .full 0#32) ⊢
      (ptsToU32 p .full 1#32 ∗ ChainParamsPBOwn block (p + 4#64) .full default) := by
  have hp4 : (p + 4#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hle : leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 := rfl
  have hsp := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 0#32)
    (by rw [length_leBytes32, length_leBytes32]; omega)
  rw [← hle] at hsp
  rw [hsp]
  unfold ChainParamsPBOwn ptsToU32
  rw [show (p + 4#64) + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl]
  change (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) ∗
      ptsTo (p + 8#64) .full (leBytes32 0#32) ⊢
    ptsTo p .full (leBytes32 1#32) ∗
      (⌜(p + 4#64).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
       ptsTo (p + 8#64) .full (leBytes32 0#32))
  sep_frame

/-! ## 3. Pure Budget & Sub-Message `ChainParams` Accounting -/

theorem top_step_budget_bounds {topC subC E bsLen curLen restLen avail curB : Nat}
    (hsub_le : subC ≤ topC) (hr_lt : restLen < curLen) (hc_le : curLen ≤ bsLen)
    (htop : topC * bsLen + 6 * E ≤ avail)
    (hcur : avail - topC * (bsLen - curLen) ≤ curB) :
    (subC * restLen + 4 * E ≤ curB) ∧
    (∀ pa', curB - (subC * restLen + 4 * E) ≤ pa' → avail - (topC * bsLen + 6 * E) ≤ pa') ∧
    (∀ restLen' pa', restLen' ≤ restLen → curB - subC * (restLen - restLen') ≤ pa' →
      avail - topC * (bsLen - restLen') ≤ pa') := by
  have hsplit_bs : topC * bsLen = topC * (bsLen - curLen) + topC * curLen := by
    conv_lhs => rw [show bsLen = (bsLen - curLen) + curLen by omega, Nat.mul_add]
  have hcur_min : topC * curLen + 6 * E ≤ curB := by omega
  have hsub_rest : subC * restLen ≤ topC * curLen :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by omega)) (Nat.mul_le_mul_right curLen hsub_le)
  refine ⟨by omega, fun pa' hpa' => by omega, fun restLen' pa' hle' hpa' => ?_⟩
  have hsplit' : topC * (bsLen - restLen') = topC * (bsLen - curLen) + topC * (curLen - restLen') := by
    conv_lhs => rw [show bsLen - restLen' = (bsLen - curLen) + (curLen - restLen') by omega, Nat.mul_add]
  have hsub' : subC * (restLen - restLen') ≤ topC * (curLen - restLen') :=
    Nat.le_trans (Nat.mul_le_mul_left subC (by omega)) (Nat.mul_le_mul_right (curLen - restLen') hsub_le)
  omega

theorem loopBudget_err4 {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E pa : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)} {limit depth depth' curPhys : Nat}
    (hnone : mergeLoopBin mf (cur.length - limit) curM cur limit depth' = none)
    (hb : LoopBudget mf C E 3 pa m0 bs0 depth curM cur limit depth' curPhys) :
    4 * E ≤ curPhys ∧ pa - mergePhysNeed mf C E 3 .lengthDelimited m0 bs0 depth ≤ curPhys - 4 * E := by
  unfold LoopBudget at hb; rw [hnone] at hb; dsimp only at hb
  exact ⟨by omega, by omega⟩

theorem sub_cp_need_le
    {C E pa curPhys limit : Nat}
    {m0 curM : VersionNegotiationPB} {cpInit : ChainParamsPB}
    {bs0 cur rest : List (BitVec 8)} {wt_f : WireType}
    (hgt : limit < cur.length) (hlt_dv : rest.length < cur.length)
    (hdk : decodeKey cur = .ok ((4#32, wt_f), rest))
    (hcp_init : cpInit = curM.chainParams.getD default)
    (hb : LoopBudget VersionNegotiationPB.mergeField C E 3 pa m0 bs0 100 curM cur limit 99 curPhys) :
    mergePhysNeed ChainParamsPB.mergeField C E 1 wt_f cpInit rest 99 ≤ curPhys := by
  unfold mergePhysNeed
  rcases hsub : mergeMessage ChainParamsPB.mergeField wt_f cpInit rest 99 with esub | ⟨cp', rest'⟩
  · dsimp only
    have hmf_err : VersionNegotiationPB.mergeField curM 4#32 wt_f rest 99 = .error esub := by
      subst hcp_init
      simp only [VersionNegotiationPB.mergeField,
        show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
        show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl, ↓reduceIte,
        mergeOptMessage_err hsub, Bind.bind, Except.bind]; rfl
    have hstep := loopBudget_step_err hgt hdk hmf_err hb
    omega
  · dsimp only
    have hmf_ok : VersionNegotiationPB.mergeField curM 4#32 wt_f rest 99 =
        .ok ({ curM with chainParams := some cp' }, rest') := by
      subst hcp_init
      simp only [VersionNegotiationPB.mergeField,
        show (4#32 == 1#32) = false from rfl, show (4#32 == 2#32) = false from rfl,
        show (4#32 == 3#32) = false from rfl, show (4#32 == 4#32) = true from rfl, ↓reduceIte,
        mergeOptMessage_ok hsub, Bind.bind, Except.bind]; rfl
    obtain ⟨_, _⟩ := mergeMessage_suffix hsub
    unfold LoopBudget at hb
    have hle_not : ¬ (cur.length ≤ limit) := by omega
    obtain ⟨fuel', hfuel_eq⟩ : ∃ fuel', cur.length - limit = fuel' + 1 := ⟨cur.length - limit - 1, by omega⟩
    have hbin : mergeLoopBin VersionNegotiationPB.mergeField (cur.length - limit) curM cur limit 99 =
        mergeLoopBin VersionNegotiationPB.mergeField fuel' { curM with chainParams := some cp' } rest' limit 99 := by
      rw [hfuel_eq]
      conv => lhs; unfold mergeLoopBin
      simp only [hle_not, ↓reduceIte, hdk, Except.toOption, hmf_ok]
    rw [hbin] at hb
    rcases hrem : mergeLoopBin VersionNegotiationPB.mergeField fuel' { curM with chainParams := some cp' } rest' limit 99 with _ | mFinal
    · rw [hrem] at hb; dsimp only at hb
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length by omega); omega
    · rw [hrem] at hb; dsimp only at hb
      have hlim_le := mergeLoopBin_limit_le_of_some hrem
      have := Nat.mul_le_mul_left C (show rest.length - rest'.length ≤ cur.length - limit by omega); omega

theorem top_vn_canon_peel {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx .canon heap block}
    {bs cur rest : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots : Nat}
    {curM : PqRatchetState} {wt : WireType}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, wt), rest))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots) :
    curM.versionNegotiation = none ∧
    ∃ totP totS subP subS rp rs finF vn' rest',
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon bs.length () default bs 0 100 =
        some ((), totP, totS) ∧
      mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 =
        some (finF, subP, subS) ∧
      mergeMessage VersionNegotiationPB.mergeField wt default rest 100 = .ok (vn', rest') ∧
      mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon rest'.length ()
          { curM with versionNegotiation := some vn' } rest' 0 100 = some ((), rp, rs) ∧
      totP ≤ physAvail ∧ totS ≤ slotsAvail ∧
      physAvail - totP + (subP + rp) ≤ curPhys ∧ slotsAvail - totS + (subS + rs) ≤ curSlots := by
  obtain ⟨totP, totS, cp, cs, rp, rs, nextM, rest', htot, hsc, hmf, hnext, htP, htS, hcp, hcs⟩ :=
    topLoopBudgetU_step_peel hne hdk hb
  unfold pqRatchetStepCanon at hsc
  simp only [beq_self_eq_true, Bool.true_and] at hsc
  rcases hvn : curM.versionNegotiation with _ | vn
  · simp only [hvn, Option.isNone_none, ↓reduceIte] at hsc
    rcases hmc : mergeMsgCanon VersionNegotiationPB.mergeField vnStepCanon wt true default rest 100 with
      _ | ⟨finF, sp, ss⟩
    · simp [hmc] at hsc
    · simp only [hmc, Option.some.injEq, Prod.mk.injEq] at hsc
      rcases hsc with ⟨_, rfl, rfl⟩
      simp only [PqRatchetState.mergeField, beq_self_eq_true, ↓reduceIte, hvn,
        CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD_none,
        Bind.bind, Except.bind] at hmf
      rcases hmm : mergeMessage VersionNegotiationPB.mergeField wt default rest 100 with _ | ⟨vn', r'⟩
      · simp [hmm] at hmf
      · simp only [hmm, Except.ok.injEq, Prod.mk.injEq] at hmf
        rcases hmf with ⟨rfl, rfl⟩
        exact ⟨rfl, totP, totS, sp, ss, rp, rs, finF, vn', r', htot, rfl, rfl, hnext, htP, htS, hcp, hcs⟩
  · simp [hvn] at hsc

theorem top_vn_exit_u {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    {mode : BudgetMode} {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {d : SpqrDecodeStateDepsU onExit pl ctx mode heap block}
    {bs cur rest rest' : List (BitVec 8)} {physAvail slotsAvail curPhys curSlots pa' sa' : Nat}
    {curM : PqRatchetState} {vn' : VersionNegotiationPB}
    (hne : cur ≠ []) (hdk : decodeKey cur = .ok ((1#32, .lengthDelimited), rest))
    (hrest_lt : rest.length < cur.length) (hcur_le : cur.length ≤ bs.length)
    (hle' : rest'.length ≤ rest.length)
    (hmm : mergeMessage VersionNegotiationPB.mergeField .lengthDelimited
      (curM.versionNegotiation.getD default) rest 100 = .ok (vn', rest'))
    (hb : TopLoopBudgetU d bs physAvail slotsAvail curM cur curPhys curSlots)
    (hpa_sub : curPhys - msgPhysNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepPhys d.codec.errPhys 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ pa')
    (hsa_sub : curSlots - msgSlotsNeedU mode VersionNegotiationPB.mergeField vnStepCanon
      d.codec.stepSlots d.codec.errSlots 3 .lengthDelimited (mode == .canon)
      (curM.versionNegotiation.getD default) rest 100 ≤ sa') :
    TopLoopBudgetU d bs physAvail slotsAvail { curM with versionNegotiation := some vn' } rest' pa' sa' := by
  cases mode with
  | linear =>
    rcases hb with ⟨hp_need, hs_need, hp_cur, hs_cur⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU, mergePhysNeed, mergeSlotsNeed] at hpa_sub hsa_sub
    rw [hmm] at hpa_sub hsa_sub; dsimp only at hpa_sub hsa_sub
    have ⟨_, _, hp_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hp_need hp_cur
    have ⟨_, _, hs_ok_b⟩ := top_step_budget_bounds (Nat.le_add_right _ _) hrest_lt hcur_le hs_need hs_cur
    exact ⟨hp_need, hs_need, hp_ok_b rest'.length pa' hle' hpa_sub, hs_ok_b rest'.length sa' hle' hsa_sub⟩
  | canon =>
    obtain ⟨hvn0, totP, totS, subP, subS, rp, rs, finF, vn1, r1, htot, hmc, hmm1, hnext, htP, htS, hcp, hcs⟩ :=
      top_vn_canon_peel hne hdk hb
    rw [hvn0, Option.getD_none] at hmm hpa_sub hsa_sub
    rw [hmm] at hmm1; simp only [Except.ok.injEq, Prod.mk.injEq] at hmm1
    rcases hmm1 with ⟨rfl, rfl⟩
    dsimp only [msgPhysNeedU, msgSlotsNeedU] at hpa_sub hsa_sub
    rw [show (BudgetMode.canon == BudgetMode.canon) = true from rfl, hmc] at hpa_sub hsa_sub
    dsimp only at hpa_sub hsa_sub
    exact ⟨totP, totS, rp, rs, htot, hnext, htP, htS, by omega, by omega⟩

/-! ## 4. Shared Error Exits (`0x94c`, `0x6fc`, `0x944 -> 0x974`) -/

section ErrorExits

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac)
  (bs rest : List (BitVec 8)) (wt : WireType) (curM : PqRatchetState)
  (physAvail slotsAvail : Nat) (R : SepProp) (post : BitVec 64 → SepProp)

abbrev VnErrCont (rb0 : MachineRegs) : Prop :=
  let sp := rb0.sp - 0x580#64
  mode = .linear →
  ∀ (stErr : PqRatchetState) (e : DecodeErr) (pa' sa' : Nat) (rb' : MachineRegs),
    PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .error e →
    DecodeStateCoreRegs rb0 rb' sretPtr →
    rb'.x25 = 8#64 →
    physAvail - deps.physNeedU bs ≤ pa' →
    slotsAvail - deps.slotsNeedU bs ≤ sa' →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x974#64)
      (ctx ∗ regsOwn rb' ∗ StackBelow sp deps.calleeStackU ∗
        ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
        ptsToUninit (sp + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
        ptsToUninit (sp + 0x2c0#64) 0x160 ∗
        ProstDecodeErrOwn block rb'.x20 3 ∗
        heap pa' sa' ∗ R)
      post

/-- Common outer error push `0x94c..0x970 -> 0x974` (`DecodeError::push("PqRatchetState",
"version_negotiation")`, lifting `ProstDecodeErrOwn` from `2` to `3`). -/
theorem vn_err94c (rb0 rb : MachineRegs) (vnErr : VersionNegotiationPB) (e : DecodeErr)
    (pa sa : Nat) (hlin : mode = .linear)
    (herr_cont : VnErrCont deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post rb0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hcore : VnCoreRegs rb0 rb sretPtr)
    (hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 = .error e)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x94c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
        ptsToUninit (sp + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗
        VersionNegotiationPBOwn block (sp + 0x160#64) .full vnErr ∗
        OptChainPBOwn block ((sp + 0x160#64) + 0x30#64) .full curM.chain ∗
        OptPqRatchetInnerPBOwn block ((sp + 0x160#64) + 0x80#64) .full curM.inner ∗
        ptsToUninit (sp + 0x2c0#64) 48 ∗
        ptsToUninit (sp + 0x2f0#64) 304 ∗
        ProstDecodeErrOwn block rb.x1 2 ∗
        heap pa sa ∗ R)
      post := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hv96c := veneerAt_of_all deps.h_ven_ds (off := 0x96c)
  have hstk := deps.calleeStackU_bounds
  have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, h160, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU :=
    Nat.le_trans hbstk.2.2.2.2.2.2.2 (hstk.2.2.2.2.2.2.1 rfl)
  have hmf : PqRatchetState.mergeField curM 1#32 wt rest RECURSION_LIMIT = .error e := by
    simp only [PqRatchetState.mergeField, RECURSION_LIMIT,
      show (1#32 == 1#32) = true from rfl, ↓reduceIte, mergeOptMessage_err hmm, Bind.bind, Except.bind]
  let boxPtr := rb.x1
  have hrb_sp := hcore.1.1
  have hrb_eq : rb = { rb with sp := sp, x1 := boxPtr } := by
    cases rb; dsimp only [sp, boxPtr] at hrb_sp ⊢; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x96c; sym_bind_regs rbPush
  let entry : ProstStackEntry := ⟨rbPush.x1, rbPush.x2, rbPush.x3, rbPush.x4⟩
  have hpure_push : rbPush.x0 = sp + 0x2c0#64 ∧ rbPush.x1 = entry.msgPtr ∧ rbPush.x2 = entry.msgLen ∧
      rbPush.x3 = entry.fieldPtr ∧ rbPush.x4 = entry.fieldLen ∧ (2 : Nat) ≤ 5 ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨rfl, rfl, rfl, rfl, rfl, by decide, hp_step, hs_step⟩
  sym_call (err_push_wrap_u_ok deps.codec rfl (sp + 0x2c0#64) boxPtr entry 2 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  sym_steps to 0x974; sym_bind_regs rb974
  have hcore974 : VnCoreRegs rb0 rb974 sretPtr := hcore.of_sym_call rb974 hcs
  refine reaches_forget_sp_u64 (sp + 0x2c0#64) boxPtr
    (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (herr_cont rfl { curM with versionNegotiation := some vnErr } e pa' sa' rb974
      hmf hcore974.1 hcore974.2 (by omega) (by omega))
  rw [split_uninit_2c0 sp]
  dsimp only [PqRatchetStatePBOwn, OptVersionNegotiationPBOwn]
  sep_frame

/-- Error constructor exit `0x6fc..0x708 -> 0x94c` (`DecodeError::from` at `sp + 0x2c0`). -/
theorem vn_err6fc (rb0 rb : MachineRegs) (vnErr : VersionNegotiationPB)
    (initBytes : List (BitVec 8)) (e : DecodeErr) (pa sa : Nat) (hlin : mode = .linear)
    (herr_cont : VnErrCont deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post rb0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hcore : VnCoreRegs rb0 rb sretPtr)
    (hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 = .error e)
    (hinit : initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
      ∃ k : Nat, k < 11 ∧ initBytes.take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x6fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
        ptsToUninit (sp + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗
        VersionNegotiationPBOwn block (sp + 0x160#64) .full vnErr ∗
        OptChainPBOwn block ((sp + 0x160#64) + 0x30#64) .full curM.chain ∗
        OptPqRatchetInnerPBOwn block ((sp + 0x160#64) + 0x80#64) .full curM.inner ∗
        ptsTo (sp + 0x2c0#64) .full initBytes ∗
        ptsToUninit ((sp + 0x2c0#64) + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
        ptsToUninit (sp + 0x2f0#64) 304 ∗
        heap pa sa ∗ R)
      post := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hv700 := veneerAt_of_all deps.h_ven_ds (off := 0x700)
  have hstk := deps.calleeStackU_bounds
  have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, he48_raw, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have he48 : (sp + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := he48_raw
  obtain ⟨hl48, hl8, hkind⟩ := hinit
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU :=
    Nat.le_trans hbstk.2.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  have hrb_sp := hcore.1.1
  have hrb_eq : rb = { rb with sp := sp } := by
    cases rb; dsimp only [sp] at hrb_sp ⊢; subst hrb_sp; rfl
  have hoff : (sp + 0x2c0#64) + BitVec.ofNat 64 initBytes.length =
      sp + BitVec.ofNat 64 (704 + initBytes.length) := by
    rw [BitVec.add_assoc]; congr 1
    rw [← BitVec.ofNat_add]
  rw [hoff]
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x700
  sym_call (err_from_uninit_u_ok deps.codec rfl (sp + 0x2c0#64) initBytes 2 pa sa)
  sym_steps to 0x94c; sym_bind_regs rb94c
  have hcore94c : VnCoreRegs rb0 rb94c sretPtr := hcore.of_sym_call rb94c hcs
  exact Reaches.mono_pre (by sep_perm)
    (vn_err94c deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post
      rb0 rb94c vnErr e (pa - prostErrStepPhys) (sa - prostErrStepSlots) rfl
      herr_cont hsp0 hsp_b hcore94c hmm (by omega) (by omega) (by omega) (by omega))

/-- Field-level `VersionNegotiation` error push `0x944..0x948 -> 0x94c` (`1 -> 2 -> 3`). -/
theorem vn_err944 (rb0 rb : MachineRegs) (vnErr : VersionNegotiationPB)
    (boxPtr : BitVec 64) (e : DecodeErr) (pa sa : Nat) (hlin : mode = .linear)
    (herr_cont : VnErrCont deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post rb0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_b : 0x580 ≤ rb0.sp.toNat)
    (hcore : VnCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = (rb0.sp - 0x580#64) + 0x2c0#64)
    (hmm : mergeMessage VersionNegotiationPB.mergeField wt (curM.versionNegotiation.getD default) rest 100 = .error e)
    (hp_step : 2 * prostErrStepPhys ≤ pa) (hs_step : 2 * prostErrStepSlots ≤ sa)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x944#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToU64 (sp + 0x518#64) .full (sp + 0x150#64) ∗
        ptsToUninit (sp + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗
        VersionNegotiationPBOwn block (sp + 0x160#64) .full vnErr ∗
        OptChainPBOwn block ((sp + 0x160#64) + 0x30#64) .full curM.chain ∗
        OptPqRatchetInnerPBOwn block ((sp + 0x160#64) + 0x80#64) .full curM.inner ∗
        ptsToU64 (sp + 0x2c0#64) .full boxPtr ∗
        ptsToUninit ((sp + 0x2c0#64) + 8#64) 40 ∗
        ptsToUninit (sp + 0x2f0#64) 304 ∗
        ProstDecodeErrOwn block boxPtr 1 ∗
        heap pa sa ∗ R)
      post := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hv944 := veneerAt_of_all deps.h_ven_ds (off := 0x944)
  have hstk := deps.calleeStackU_bounds
  have hbstk := deps.codec.baseCalleeStack_bounds
  have ⟨hsp_al, _, _, _, _, _, _, _⟩ := ds_sp_bounds hsp0 hsp_b
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU :=
    Nat.le_trans hbstk.2.2.2.2.2.2.2 (hstk.2.2.2.2.2.2.1 rfl)
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  have hpure_push : rb.x0 = sp + 0x2c0#64 ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ (1 : Nat) ≤ 5 ∧
      prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa :=
    ⟨hx0, rfl, rfl, rfl, rfl, by decide, by omega, by omega⟩
  have hrb_sp := hcore.1.1
  have hrb_eq : rb = { rb with sp := sp } := by
    cases rb; dsimp only [sp] at hrb_sp ⊢; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_call (err_push_wrap_u_ok deps.codec rfl (sp + 0x2c0#64) boxPtr entry 1 pa sa)
  sym_open_inv as ⟨pa', sa', hpa_sub, hsa_sub⟩
  sym_steps to 0x94c; sym_bind_regs rb94c
  have hcore94c : VnCoreRegs rb0 rb94c sretPtr := hcore.of_sym_call rb94c hcs
  refine reaches_forget_sp_u64 (sp + 0x2c0#64) boxPtr
    (by unfold ptsToU64 at *; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (vn_err94c deps sretPtr dataPtr dq bs rest wt curM physAvail slotsAvail R post
      rb0 rb94c vnErr e pa' sa' rfl herr_cont hsp0 hsp_b hcore94c hmm
      (by omega) (by omega) (by omega) (by omega))

end ErrorExits

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateVNBase
