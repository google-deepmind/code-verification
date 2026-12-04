/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateUnpack -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `spqr::decode_state` Return & Error Epilogues (`ProtoDecodeStateEpilogue`)

Proves `0-sorry` unified symbolic execution lemmas for all exit paths of
`_RNvCs9vWyNfiRYgx_4spqr12decode_state`:
- `0x9e0..0xa00`: callee-saved frame restore (`d8`, `x19..x30`) and `0x580`-byte stack teardown;
- `0x660..0x674`: empty-slice fast path (`bs = []`);
- `0x6a8..0x6d8`: non-empty `.ok` two-stage `memcpy` (`336` B) + `stp` (`16` B) epilogue;
- `0x974..0x9dc`: `.error` `PqRatchetState` drop + non-owning `DecodeError` dealloc epilogue;
- `0x694..0x6a4` and `0x740..0x754 -> 0x870 -> 0x96c..0x970`: top-level `decodeKey` and `V1State`
  error wrappers in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_assoc sepConj_mono_left sepExists_intro
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_merge_step
  bupd_mono bupd_frame_r length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (spqrDecodeState)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry ProstStackBufOwn ProstDecodeErrorInnerOwn
  prostStackBytes prostStackBytes_length)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (PqRatchetStatePBOwn PqRatchetStateResultOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstKindNonOwning ProstDecodeErrOwn
  spqrDecodeStateSpec)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom prostErrStepPhys
  prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (relocatable_pqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  reaches_pqRatchetStatePBOwn_default_of_niche_strs reaches_pqRatchetStateResultOwn_err_stateDecode
  SpqrDecodeStateDepsU SavedFrameDecodeState CsAboveD9 DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateUnpack (pqRatchetStatePBOwn_unpack_head16_tail336)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_84Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_86Atom)

private abbrev trunc64 := @BitVec.truncate 128 64

private theorem csAboveD9_step {rb0 rb : MachineRegs} (h : CsAboveD9 rb0 rb) (rb' : MachineRegs)
    (hd9 : trunc64 rb'.simd.v9 = trunc64 rb.simd.v9 := by rfl)
    (hd10 : trunc64 rb'.simd.v10 = trunc64 rb.simd.v10 := by rfl)
    (hd11 : trunc64 rb'.simd.v11 = trunc64 rb.simd.v11 := by rfl)
    (hd12 : trunc64 rb'.simd.v12 = trunc64 rb.simd.v12 := by rfl)
    (hd13 : trunc64 rb'.simd.v13 = trunc64 rb.simd.v13 := by rfl)
    (hd14 : trunc64 rb'.simd.v14 = trunc64 rb.simd.v14 := by rfl)
    (hd15 : trunc64 rb'.simd.v15 = trunc64 rb.simd.v15 := by rfl) :
    CsAboveD9 rb0 rb' :=
  ⟨hd9.trans h.1, hd10.trans h.2.1, hd11.trans h.2.2.1, hd12.trans h.2.2.2.1,
   hd13.trans h.2.2.2.2.1, hd14.trans h.2.2.2.2.2.1, hd15.trans h.2.2.2.2.2.2⟩

private theorem csAboveD9_call {rb0 rb rb_call rb_ret : MachineRegs}
    (h : CsAboveD9 rb0 rb) (rbCur : MachineRegs) (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre : CsAboveD9 rb rb_call := by exact csAboveD9_step (CsAboveD9.refl _) _)
    (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    CsAboveD9 rb0 rbCur :=
  let hc := csAboveD9_step (csAboveD9_step h rb_call hpre.1 hpre.2.1 hpre.2.2.1 hpre.2.2.2.1
    hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hpre.2.2.2.2.2.2) rb_ret
    hcs.d9_eq hcs.d10_eq hcs.d11_eq hcs.d12_eq hcs.d13_eq hcs.d14_eq hcs.d15_eq
  csAboveD9_step hc rbCur (congrArg trunc64 hd9) (congrArg trunc64 hd10) (congrArg trunc64 hd11)
    (congrArg trunc64 hd12) (congrArg trunc64 hd13) (congrArg trunc64 hd14) (congrArg trunc64 hd15)

private theorem decodeCore_call {rb0 rb rb_call rb_ret : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) (rbCur : MachineRegs)
    (hcs : CalleeSavedPreserved rb_call rb_ret)
    (hpre_d9 : CsAboveD9 rb rb_call := by exact csAboveD9_step (CsAboveD9.refl _) _)
    (hsp : rbCur.sp = rb.sp := by rfl) (hx29 : rbCur.x29 = rb.x29 := by rfl)
    (hx19 : rbCur.x19 = rb.x19 := by rfl) (hx21 : rbCur.x21 = rb.x21 := by rfl)
    (hx22 : rbCur.x22 = rb.x22 := by rfl) (hx23 : rbCur.x23 = rb.x23 := by rfl)
    (hx24 : rbCur.x24 = rb.x24 := by rfl) (hx26 : rbCur.x26 = rb.x26 := by rfl)
    (hx28 : rbCur.x28 = rb.x28 := by rfl)
    (hv8_pre : trunc64 rb_call.simd.v8 = trunc64 rb.simd.v8 := by rfl)
    (hv8 : rbCur.simd.v8 = rb_ret.simd.v8 := by rfl)
    (hd9 : rbCur.simd.v9 = rb_ret.simd.v9 := by rfl)
    (hd10 : rbCur.simd.v10 = rb_ret.simd.v10 := by rfl)
    (hd11 : rbCur.simd.v11 = rb_ret.simd.v11 := by rfl)
    (hd12 : rbCur.simd.v12 = rb_ret.simd.v12 := by rfl)
    (hd13 : rbCur.simd.v13 = rb_ret.simd.v13 := by rfl)
    (hd14 : rbCur.simd.v14 = rb_ret.simd.v14 := by rfl)
    (hd15 : rbCur.simd.v15 = rb_ret.simd.v15 := by rfl) :
    DecodeStateCoreRegs rb0 rbCur sretPtr := by
  have hd9_cur := csAboveD9_call h.2.2.2.2.2.2.2.2.2.2 rbCur hcs hpre_d9 hd9 hd10 hd11 hd12 hd13 hd14 hd15
  rcases h with ⟨hsp0, hx290, hx190, hx210, hx220, hx230, hx240, hx260, hx280, hv80, _⟩
  exact ⟨hsp.trans hsp0, hx29.trans hx290, hx19.trans hx190, hx21.trans hx210,
    hx22.trans hx220, hx23.trans hx230, hx24.trans hx240, hx26.trans hx260,
    hx28.trans hx280, (congrArg trunc64 hv8).trans (hcs.d8_eq.trans (hv8_pre.trans hv80)), hd9_cur⟩

section Epilogues

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat)

abbrev dsPost (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp deps.stackNeedU ∗
      (spqrDecodeStateSpec heap block vecHdrPtr sretPtr dq bs
        physAvail slotsAvail (deps.physNeedU bs) (deps.slotsNeedU bs)
        deps.stackNeedU).post rb0 rb'

/-- Common `0x9e0..0xa00` callee-saved restore and `0x580`-byte stack teardown. -/
theorem decode_state_ret9e0 (rb0 rb : MachineRegs) (pa' sa' : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x580#64) (hd9 : CsAboveD9 rb0 rb)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa')
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x9e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x580#64) 0x510 ∗
        SavedFrameDecodeState (rb0.sp - 0x580#64) rb0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x518#64) 8 ∗
        PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa' sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  have _hcode := deps.h_code_ds
  have hlt := rb0.sp.isLt
  have hsub : (rb0.sp - 0x580#64).toNat = rb0.sp.toNat - 0x580 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := by omega
  rcases hd9 with ⟨_, _, _, _, _, _, _⟩
  unfold dsPost spqrDecodeStateSpec
  dsimp only [SavedFrameDecodeState, SpqrDecodeStateDepsU.stackNeedU]
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x580#64 } := by cases rb; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0xa00
  sym_stack_free
  sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ pa'))
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ sa'))
  have hp := And.intro hpa' hsa'; sep_frame

/-- Empty-slice fast path `0x660..0x674 -> 0x9e0..0xa00` (`bs = []`). -/
theorem decode_state_empty660 (rb0 rb : MachineRegs)
    (hbs : bs = []) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x580#64) (hrb_x19 : rb.x19 = sretPtr)
    (hd9 : CsAboveD9 rb0 rb) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x660#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToUninit (rb0.sp - 0x580#64) 0x510 ∗
        SavedFrameDecodeState (rb0.sp - 0x580#64) rb0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x518#64) 8 ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap physAvail slotsAvail)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  have _hcode := deps.h_code_ds
  have hrb_eq : rb = { rb with sp := rb0.sp - 0x580#64, x19 := sretPtr } := by
    cases rb; subst hrb_sp hrb_x19; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x9e0
  sym_bind_regs rb9e0
  have hdec_empty : spqrDecodeState bs = .ok { versionNegotiation := none, chain := none, inner := none } := by
    subst hbs; rfl
  refine reaches_pqRatchetStatePBOwn_default_of_niche_strs block sretPtr hsret_b
    (by sep_frame; exact Entails.rfl) ?_
  rw [← show PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) =
      PqRatchetStatePBOwn block sretPtr .full { versionNegotiation := none, chain := none, inner := none } by
    rw [hdec_empty]; rfl]
  exact Reaches.mono_pre (by sep_perm)
    (decode_state_ret9e0 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9e0
      physAvail slotsAvail hsp0 hsp_bound rfl hd9 (by omega) (by omega))

/-- Non-empty `.ok` epilogue `0x6a8..0x6d8 -> 0x9e0..0xa00`. -/
theorem decode_state_ok6a8 (rb0 rb : MachineRegs) (st : PqRatchetState) (pa' sa' : Nat)
    (hdec : spqrDecodeState bs = .ok st)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa')
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x6a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x150 ∗
        ptsToUninit (sp + 0x150#64) 16 ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full st ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa' sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  intro sp
  have _hcode := deps.h_code_ds
  have hv6b8 := veneerAt_of_all deps.h_ven_ds (off := 0x6b8)
  have hv6d0 := veneerAt_of_all deps.h_ven_ds (off := 0x6d0)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsp_b : sp.toNat + 0x580 ≤ 2 ^ 64 := by omega
  rcases hcore with ⟨hrb_sp, _, hrb_x19, _, hrb_x22, _, _, _, _, _, hd9⟩
  sep_rw [pqRatchetStatePBOwn_unpack_head16_tail336 block (sp + 0x160#64) st]
  sym_open_inv as ⟨w0, w1, tail336, H, hw0_ne, htail_len, hrebuild⟩
  have hrb_eq : rb = { rb with sp := sp, x19 := sretPtr, x22 := sp + 0x160#64 } := by
    cases rb; dsimp only [sp] at hrb_sp hrb_x22 ⊢; subst hrb_sp hrb_x19 hrb_x22; rfl
  conv in regsOwn _ => rw [hrb_eq]
  have hpq10 : (sp + 0x160#64) + 0x10#64 = sp + 0x170#64 := by rw [BitVec.add_assoc]; rfl
  have hpq10_b : (sp + 0x170#64).toNat + 0x150 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsret10_b : (sretPtr + 0x10#64).toNat + 0x150 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [hpq10]
  sym_steps to 0x6b8
  have hadd170 : sp + BitVec.ofNat 64 (352 + 16) = sp + 0x170#64 := rfl
  conv in regsOwn _ => rw [hadd170]
  sym_call (deps.memcpy_ok .full tail336)
  sym_open_inv as ⟨_⟩
  sym_steps to 0x6c0
  sym_bind_regs rb6c0
  have hd9_a : CsAboveD9 rb0 rb6c0 := csAboveD9_call hd9 rb6c0 hcs
  sym_branch hcmn
  · exfalso
    have heq0 : w0 + 2#64 = 0#64 := by simpa using hcmn
    exact hw0_ne heq0
  · have hsret_split : ptsToUninit sretPtr 0x160 =
        (ptsToUninit sretPtr 0x10 ∗ ptsToUninit (sretPtr + 0x10#64) 0x150) := by
      simpa using (ptsToUninit_merge_step (base := sretPtr) (m := 0x10) (n := 0x150) (by decide)).symm
    sep_rw [Entails.of_eq hsret_split]
    sym_steps to 0x6d0
    sym_call (deps.memcpy_ok .full tail336)
    sym_open_inv as ⟨_⟩
    sym_steps to 0x9e0
    sym_bind_regs rb9e0
    have hd9' : CsAboveD9 rb0 rb9e0 := csAboveD9_call hd9_a rb9e0 hcs
    have hsret_own := hrebuild sretPtr hsret_b
    rw [← show PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) =
        PqRatchetStatePBOwn block sretPtr .full st by rw [hdec]; rfl] at hsret_own
    sep_rw [hsret_own]
    have hu0 : ptsTo sp .full tail336 ⊢ |==> ptsToUninit sp 0x150 := by
      simpa [htail_len] using ptsTo_uninit_of_full sp tail336
    have hu160 : ptsTo (sp + 0x160#64) .full (leBytes64 w0 ++ leBytes64 w1) ⊢
        |==> ptsToUninit (sp + 0x160#64) 0x10 := by
      simpa [length_leBytes64] using ptsTo_uninit_of_full (sp + 0x160#64) (leBytes64 w0 ++ leBytes64 w1)
    have hu170 : ptsTo (sp + 0x170#64) .full tail336 ⊢ |==> ptsToUninit (sp + 0x170#64) 0x150 := by
      simpa [htail_len] using ptsTo_uninit_of_full (sp + 0x170#64) tail336
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu0) (bupd_frame_r _ _))) ?_
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu160) (bupd_frame_r _ _))) ?_
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu170) (bupd_frame_r _ _))) ?_
    have hm1 := ptsToUninit_merge_step (base := sp) (m := 0x150) (n := 16) (by decide)
    have hm2 := ptsToUninit_merge_step (base := sp) (m := 0x160) (n := 0x10) (by decide)
    have hm3 := ptsToUninit_merge_step (base := sp) (m := 0x170) (n := 0x150) (by decide)
    have hm4 := ptsToUninit_merge_step (base := sp) (m := 0x2c0) (n := 0x250) (by decide)
    refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
      ((((ptsToUninit sp 0x150 ∗ ptsToUninit (sp + 0x150#64) 16) ∗
         ptsToUninit (sp + 0x160#64) 0x10) ∗ ptsToUninit (sp + 0x170#64) 0x150) ∗
       ptsToUninit (sp + 0x2c0#64) 0x250) ∗
      (ctx ∗ regsOwn rb9e0 ∗ StackBelow sp deps.calleeStackU ∗ SavedFrameDecodeState sp rb0 ∗
       ptsToUninit (sp + 0x518#64) 8 ∗ PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
       SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa' sa')) ?_)
      (decode_state_ret9e0 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9e0
        pa' sa' hsp0 hsp_bound rfl hd9' hpa' hsa')
    rw [hm1, hm2, hm3, hm4]; sep_perm

/-- Shared tail `0x9c4..0x9dc -> 0x9e0..0xa00` of the `.error` epilogue. -/
private theorem decode_state_err9c4 (rb0 rb : MachineRegs)
    (errPtr stackPtr kw : BitVec 64) (stackCap esLen : Nat)
    (rawPq kindTail : List (BitVec 8)) (pa1 sa' : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x580#64) (hrb_x19 : rb.x19 = sretPtr) (hrb_x20 : rb.x20 = errPtr)
    (hd9 : CsAboveD9 rb0 rb)
    (herr_ne : errPtr ≠ 0#64) (_herr_b : errPtr.toNat + 72 ≤ 2 ^ 64)
    (hrawPq_len : rawPq.length = 0x160) (hktail_len : kindTail.length = 40)
    (hpa1 : physAvail - deps.physNeedU bs ≤ pa1)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x9c4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x160 ∗
        ptsTo (sp + 0x160#64) .full rawPq ∗
        ptsToUninit (sp + 0x2c0#64) 0x160 ∗
        ptsToUninit (sp + 0x420#64) 0xf0 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        ptsToU64 errPtr .full (BitVec.ofNat 64 stackCap) ∗
        ptsToU64 (errPtr + 8#64) .full stackPtr ∗
        ptsToU64 (errPtr + 16#64) .full (BitVec.ofNat 64 esLen) ∗
        ptsToU64 (errPtr + 24#64) .full kw ∗
        ptsTo (errPtr + 32#64) .full kindTail ∗
        block errPtr 72 ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa1 sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv9d0 := veneerAt_of_all deps.h_ven_ds (off := 0x9d0)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU :=
    Nat.le_trans deps.codec.baseCalleeStack_bounds.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
  let boxBs := leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr ++
    leBytes64 (BitVec.ofNat 64 esLen) ++ leBytes64 kw ++ kindTail
  have hbox_len : boxBs.length = 72 := by simp [boxBs, hktail_len]
  have hbox_join :
      (ptsToU64 errPtr .full (BitVec.ofNat 64 stackCap) ∗
       ptsToU64 (errPtr + 8#64) .full stackPtr ∗
       ptsToU64 (errPtr + 16#64) .full (BitVec.ofNat 64 esLen) ∗
       ptsToU64 (errPtr + 24#64) .full kw ∗
       ptsTo (errPtr + 32#64) .full kindTail) =
      ptsTo errPtr .full boxBs := by
    have j1 := (ptsTo_append (addr := errPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 stackCap)) (bs2 := leBytes64 stackPtr)
      (by rw [length_leBytes64, length_leBytes64]; decide)).symm
    rw [length_leBytes64] at j1
    have j2 := (ptsTo_append (addr := errPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr)
      (bs2 := leBytes64 (BitVec.ofNat 64 esLen)) (by simp)).symm
    rw [show (leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr).length = 16 by simp] at j2
    have j3 := (ptsTo_append (addr := errPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr ++ leBytes64 (BitVec.ofNat 64 esLen))
      (bs2 := leBytes64 kw) (by simp)).symm
    rw [show (leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr ++ leBytes64 (BitVec.ofNat 64 esLen)).length = 24 by simp] at j3
    have j4 := (ptsTo_append (addr := errPtr) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr ++ leBytes64 (BitVec.ofNat 64 esLen) ++ leBytes64 kw)
      (bs2 := kindTail) (by simp [hktail_len])).symm
    rw [show (leBytes64 (BitVec.ofNat 64 stackCap) ++ leBytes64 stackPtr ++ leBytes64 (BitVec.ofNat 64 esLen) ++ leBytes64 kw).length = 32 by simp] at j4
    change (ptsTo errPtr .full _ ∗ ptsTo (errPtr + 8#64) .full _ ∗ ptsTo (errPtr + 16#64) .full _ ∗
      ptsTo (errPtr + 24#64) .full _ ∗ ptsTo (errPtr + 32#64) .full _) = _
    simp only [← sepConj_assoc]
    rw [j1, j2, j3, j4]
  have hubox : (ptsToU64 errPtr .full (BitVec.ofNat 64 stackCap) ∗
      ptsToU64 (errPtr + 8#64) .full stackPtr ∗
      ptsToU64 (errPtr + 16#64) .full (BitVec.ofNat 64 esLen) ∗
      ptsToU64 (errPtr + 24#64) .full kw ∗
      ptsTo (errPtr + 32#64) .full kindTail) ⊢ |==> ptsToUninit errPtr 72 := by
    rw [hbox_join, ← hbox_len]; exact ptsTo_uninit_of_full errPtr boxBs
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hubox) (bupd_frame_r _ _))) ?_
  have hrb_eq : rb = { rb with sp := sp, x19 := sretPtr, x20 := errPtr } := by
    cases rb; dsimp only [sp] at hrb_sp ⊢; subst hrb_sp hrb_x19 hrb_x20; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x9d0
  sym_call (deps.codec.dealloc_ok rfl errPtr 72 pa1 sa')
  sym_steps to 0x9e0
  sym_bind_regs rb9e0
  have hd9' : CsAboveD9 rb0 rb9e0 := csAboveD9_call hd9 rb9e0 hcs
  refine reaches_pqRatchetStateResultOwn_err_stateDecode block sretPtr hsret_b
    (by sep_frame; exact Entails.rfl) ?_
  rw [← show PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) =
      PqRatchetStateResultOwn block sretPtr .full (.error .stateDecode) by rw [hdec]]
  have hupq : ptsTo (sp + 0x160#64) .full rawPq ⊢ |==> ptsToUninit (sp + 0x160#64) 0x160 := by
    simpa [hrawPq_len] using ptsTo_uninit_of_full (sp + 0x160#64) rawPq
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hupq) (bupd_frame_r _ _))) ?_
  have hm1 := ptsToUninit_merge_step (base := sp) (m := 0x160) (n := 0x160) (by decide)
  have hm2 := ptsToUninit_merge_step (base := sp) (m := 0x2c0) (n := 0x160) (by decide)
  have hm3 := ptsToUninit_merge_step (base := sp) (m := 0x420) (n := 0xf0) (by decide)
  refine Reaches.mono_pre (Entails.trans (by sep_perm : _ ⊢
    (((ptsToUninit sp 0x160 ∗ ptsToUninit (sp + 0x160#64) 0x160) ∗
       ptsToUninit (sp + 0x2c0#64) 0x160) ∗ ptsToUninit (sp + 0x420#64) 0xf0) ∗
    (ctx ∗ regsOwn rb9e0 ∗ StackBelow sp deps.calleeStackU ∗ SavedFrameDecodeState sp rb0 ∗
     ptsToUninit (sp + 0x518#64) 8 ∗ PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa1 sa')) ?_)
    (decode_state_ret9e0 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9e0
      pa1 sa' hsp0 hsp_bound rfl hd9' hpa1 hsa')
  rw [hm1, hm2, hm3]; sep_perm

/-- Error stack-buffer dealloc helper `0x9ac..0x9c0 -> 0x9c4`. -/
private theorem decode_state_err9ac (rb0 rb : MachineRegs)
    (errPtr stackPtr : BitVec 64) (k stackCap : Nat) (es : List ProstStackEntry)
    (rawPq kindTail : List (BitVec 8)) (pa1 sa' : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hrb_sp : rb.sp = rb0.sp - 0x580#64) (hrb_x19 : rb.x19 = sretPtr) (hrb_x20 : rb.x20 = errPtr)
    (hd9 : CsAboveD9 rb0 rb)
    (herr_ne : errPtr ≠ 0#64) (herr_b : errPtr.toNat + 72 ≤ 2 ^ 64)
    (hrawPq_len : rawPq.length = 0x160) (hkt_len : kindTail.length = 40)
    (hpa1 : physAvail - deps.physNeedU bs ≤ pa1)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    let sp := rb0.sp - 0x580#64
    let kw := 0x8000000000000000#64 + BitVec.ofNat 64 k
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x9ac#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x160 ∗
        ptsTo (sp + 0x160#64) .full rawPq ∗
        ptsToUninit (sp + 0x2c0#64) 0x160 ∗
        ptsToUninit (sp + 0x420#64) 0xf0 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        block errPtr 72 ∗
        ptsToU64 errPtr .full (BitVec.ofNat 64 stackCap) ∗
        ptsToU64 (errPtr + 8#64) .full stackPtr ∗
        ptsToU64 (errPtr + 16#64) .full (BitVec.ofNat 64 es.length) ∗
        ptsToU64 (errPtr + 24#64) .full kw ∗
        ptsTo (errPtr + 32#64) .full kindTail ∗
        ProstStackBufOwn block stackCap stackPtr es ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa1 sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  subst hlin
  intro sp kw
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv9c0 := veneerAt_of_all deps.h_ven_ds (off := 0x9c0)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hrb_eq : rb = { rb with sp := sp, x19 := sretPtr, x20 := errPtr } := by
    cases rb; dsimp only [sp] at hrb_sp ⊢; subst hrb_sp hrb_x19 hrb_x20; rfl
  conv in regsOwn _ => rw [hrb_eq]
  by_cases hcap0 : stackCap = 0
  · subst hcap0
    have hbuf0 : ProstStackBufOwn block 0 stackPtr es = ⌜es = [] ∧ stackPtr ≠ 0#64⌝ := rfl
    sep_rw [Entails.of_eq hbuf0]
    sym_open_inv as ⟨_, _⟩
    sym_steps to 0x9b0
    sym_branch hcbz_cap
    sym_bind_regs rb9c4
    exact Reaches.mono_pre (by sep_perm)
      (decode_state_err9c4 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9c4
        errPtr stackPtr kw 0 es.length rawPq kindTail pa1 sa' rfl
        hdec hsret_b hsret_al hsp0 hsp_bound rfl rfl rfl
        (csAboveD9_step hd9 rb9c4) herr_ne herr_b
        hrawPq_len hkt_len hpa1 hsa')
  · have hcap_pos : 0 < stackCap := Nat.pos_of_ne_zero hcap0
    conv in ProstStackBufOwn _ _ _ _ => unfold ProstStackBufOwn; simp only [hcap_pos, ↓reduceIte]
    sym_open_inv as ⟨hes_cap, hreq_max, hstack_ne, _hstack_al, _hstack_va, _hstack_b⟩
    have hcap_ne_bv : BitVec.ofNat 64 stackCap ≠ 0#64 := by
      intro heq; have h := congrArg BitVec.toNat heq
      have hmx : MAX_MALLOC_REQ < 2 ^ 64 := by decide
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_ofNat, h0, Nat.mod_eq_of_lt (by omega)] at h; omega
    have hustack : (ptsTo stackPtr .full (prostStackBytes es) ∗
        ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * stackCap - 32 * es.length)) ⊢
        |==> ptsToUninit stackPtr (32 * stackCap) := by
      have hu := ptsTo_uninit_of_full stackPtr (prostStackBytes es)
      rw [prostStackBytes_length] at hu
      have hmx : MAX_MALLOC_REQ < 2 ^ 64 := by decide
      have hm := ptsToUninit_merge_step (base := stackPtr)
        (m := 32 * es.length) (n := 32 * stackCap - 32 * es.length) (by omega)
      rw [show 32 * es.length + (32 * stackCap - 32 * es.length) = 32 * stackCap by omega] at hm
      exact Entails.trans (Entails.trans (sepConj_mono_left _ hu) (bupd_frame_r _ _))
        (bupd_mono (Entails.of_eq hm))
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hustack) (bupd_frame_r _ _))) ?_
    sym_steps to 0x9b0
    sym_branch hcbz_cap
    · exfalso; exact hcap_ne_bv (eq_of_beq hcbz_cap)
    · sym_steps to 0x9c0
      have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU :=
        Nat.le_trans deps.codec.baseCalleeStack_bounds.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
      sym_call (deps.codec.dealloc_ok rfl stackPtr (32 * stackCap) pa1 sa')
      sym_bind_regs rb9c4
      have hd9_2 : CsAboveD9 rb0 rb9c4 := csAboveD9_call hd9 rb9c4 hcs
      exact Reaches.mono_pre (by sep_perm)
        (decode_state_err9c4 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9c4
          errPtr stackPtr kw stackCap es.length rawPq kindTail pa1 sa' rfl
          hdec hsret_b hsret_al hsp0 hsp_bound rfl rfl rfl
          hd9_2 herr_ne herr_b hrawPq_len hkt_len hpa1 hsa')

/-- Error epilogue `0x974..0x9dc -> 0x9e0..0xa00`. -/
theorem decode_state_err974 (rb0 rb : MachineRegs) (stErr : PqRatchetState) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa')
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x974#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x160 ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        ProstDecodeErrOwn block rb.x20 maxStack ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa' sa')
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv980 := veneerAt_of_all deps.h_ven_ds (off := 0x980)
  have hv988 := veneerAt_of_all deps.h_ven_ds (off := 0x988)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsp2c0 : (sp + 0x2c0#64).toNat + 0x160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsp160 : (sp + 0x160#64).toNat + 0x160 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hsplit250 : ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 0x160 ∗ ptsToUninit (sp + 0x420#64) 0xf0) := by
    have hm := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 0x160) (n := 0xf0) (by decide)).symm
    rw [show (sp + 0x2c0#64) + BitVec.ofNat 64 0x160 = sp + 0x420#64 by rw [BitVec.add_assoc]; rfl] at hm
    exact hm
  sep_rw [Entails.of_eq hsplit250]
  sep_rw [relocatable_pqRatchetStatePBOwn block stErr (sp + 0x160#64) hsp160]
  sym_open_inv as ⟨rawPq, Hpq, hrawPq_len, hrawPq_rebuild⟩
  let errPtr := rb.x20
  rcases hcore with ⟨hrb_sp, _, hrb_x19, _, _, _, _, _, _, _, hd9⟩
  have hrb_eq : rb = { rb with sp := sp, x19 := sretPtr, x20 := errPtr } := by
    cases rb; dsimp only [sp, errPtr] at hrb_sp ⊢; subst hrb_sp hrb_x19; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x980
  sym_call (deps.memcpy_ok .full rawPq)
  sym_open_inv as ⟨_⟩
  sep_rw [hrawPq_rebuild (sp + 0x2c0#64) hsp2c0]
  sym_steps to 0x988
  sym_bind_regs rb988
  have hd9_a : CsAboveD9 rb0 rb988 := csAboveD9_call hd9 rb988 hcs
  have hneed_drop : deps.dropPqStack ≤ deps.calleeStackU := hstk.2.2.2.2.2.2.2.1 rfl
  sym_call (deps.drop_pq_ok rfl (sp + 0x2c0#64) stErr pa' sa')
  sym_open_inv as ⟨pa1, hpa1⟩
  sym_open_inv [ProstDecodeErrOwn, ProstDecodeErrorInnerOwn] as
    ⟨kindBytes, stackCap, es, stackPtr, herr_ne, hnonown, _hes_le, _hcap_le,
     _, _herr_al, _herr_va, herr_b, hkind_len⟩
  obtain ⟨k, hk_lt, hkind_take⟩ := hnonown
  let kw := 0x8000000000000000#64 + BitVec.ofNat 64 k
  have hkind_eq : kindBytes = leBytes64 kw ++ kindBytes.drop 8 := by
    rw [← hkind_take]; exact (List.take_append_drop 8 kindBytes).symm
  have hkind_pts : ptsTo (errPtr + 24#64) .full kindBytes =
      (ptsToU64 (errPtr + 24#64) .full kw ∗ ptsTo (errPtr + 32#64) .full (kindBytes.drop 8)) := by
    conv_lhs => rw [hkind_eq]
    have h := ptsTo_append (addr := errPtr + 24#64) (dq := .full)
      (bs1 := leBytes64 kw) (bs2 := kindBytes.drop 8)
      (by rw [length_leBytes64, List.length_drop]; omega)
    rw [length_leBytes64, show (errPtr + 24#64) + BitVec.ofNat 64 8 = errPtr + 32#64 by
      rw [BitVec.add_assoc]; rfl] at h
    exact h
  sep_rw [Entails.of_eq hkind_pts]
  sym_steps to 0x9a8
  sym_branch hhs_kind
  · exfalso
    revert hhs_kind
    dsimp only [kw]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · sym_bind_regs rb9ac
    have hd9_1 : CsAboveD9 rb0 rb9ac := csAboveD9_call hd9_a rb9ac hcs
    exact Reaches.mono_pre (by sep_perm)
      (decode_state_err9ac deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb9ac
        errPtr stackPtr k stackCap es rawPq (kindBytes.drop 8) pa1 sa' rfl
        hdec hsret_b hsret_al hsp0 hsp_bound rfl rfl rfl
        hd9_1 herr_ne herr_b hrawPq_len (by rw [List.length_drop]; omega) (by omega) hsa')

/-- Top-level `decodeKey` error wrapper `0x694..0x6a4 -> 0x974`. -/
theorem decode_state_err694 (rb0 rb : MachineRegs) (stErr : PqRatchetState)
    (initAfter8 : List (BitVec 8)) (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (htail_len : initAfter8.length ≤ 40)
    (hk_kind : ∃ k : Nat, k < 11 ∧ rb.x8 = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_from : prostErrStepPhys ≤ pa) (hs_from : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x694#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x160 ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
        ptsToUninit (sp + 0x2c0#64) 8 ∗
        ptsTo (sp + 0x2c8#64) .full initAfter8 ∗
        ptsToUninit (sp + 0x2c8#64 + BitVec.ofNat 64 initAfter8.length) (40 - initAfter8.length) ∗
        ptsToUninit (sp + 0x2f0#64) 0x220 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa sa)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv69c := veneerAt_of_all deps.h_ven_ds (off := 0x69c)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have h2c0_48 : (sp + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hrb_sp := hcore.1
  have hrb_eq : rb = { rb with sp := sp } := by cases rb; dsimp only [sp] at hrb_sp ⊢; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x69c
  have hj : (ptsTo (sp + 0x2c0#64) .full (leBytes64 rb.x8) ∗ ptsTo (sp + 0x2c8#64) .full initAfter8) =
      ptsTo (sp + 0x2c0#64) .full (leBytes64 rb.x8 ++ initAfter8) := by
    have h := (ptsTo_append (addr := sp + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 rb.x8) (bs2 := initAfter8) (by rw [length_leBytes64]; omega)).symm
    rw [length_leBytes64, show (sp + 0x2c0#64) + BitVec.ofNat 64 8 = sp + 0x2c8#64 by
      rw [BitVec.add_assoc]; rfl] at h
    exact h
  have hu : ptsToUninit (sp + 0x2c8#64 + BitVec.ofNat 64 initAfter8.length) (40 - initAfter8.length) =
      ptsToUninit (sp + BitVec.ofNat 64 (704 + (8 + initAfter8.length)))
        (48 - (8 + initAfter8.length)) := by
    have ha : sp + 0x2c8#64 + BitVec.ofNat 64 initAfter8.length =
        sp + BitVec.ofNat 64 (704 + (8 + initAfter8.length)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ha]; congr 1; omega
  sep_rw [Entails.of_eq hj, Entails.of_eq hu]
  rcases hk_kind with ⟨k, hk_lt, hkx8⟩
  have hl48 : (leBytes64 rb.x8 ++ initAfter8).length ≤ 48 := by rw [List.length_append, length_leBytes64]; omega
  have hl8 : 8 ≤ (leBytes64 rb.x8 ++ initAfter8).length := by rw [List.length_append, length_leBytes64]; omega
  have hkind : ∃ j : Nat, j < 11 ∧
      (leBytes64 rb.x8 ++ initAfter8).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 j) :=
    ⟨k, hk_lt, by rw [List.take_append_of_le_length (by rw [length_leBytes64]), hkx8,
      List.take_of_length_le (by rw [length_leBytes64])]⟩
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU :=
    Nat.le_trans deps.codec.baseCalleeStack_bounds.2.2.2.2.1 (hstk.2.2.2.2.2.2.1 rfl)
  sym_call (err_from_uninit_u_ok deps.codec rfl (sp + 0x2c0#64) (leBytes64 rb.x8 ++ initAfter8) 0 pa sa)
  sym_steps to 0x974
  sym_bind_regs rb974
  have hcore' : DecodeStateCoreRegs rb0 rb974 sretPtr :=
    decodeCore_call hcore rb974 hcs (hsp := hrb_sp.symm)
  have hm250 : (ptsToUninit (sp + 0x2c0#64) 48 ∗ ptsToUninit (sp + 0x2f0#64) 0x220) =
      ptsToUninit (sp + 0x2c0#64) 0x250 := by
    have hm := ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x220) (by decide)
    rw [show (sp + 0x2c0#64) + BitVec.ofNat 64 48 = sp + 0x2f0#64 by rw [BitVec.add_assoc]; rfl] at hm
    exact hm
  sep_rw [Entails.of_eq hm250]
  exact Reaches.mono_pre (by sep_perm)
    (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb974
      stErr 0 (pa - prostErrStepPhys) (sa - prostErrStepSlots) rfl
      hdec hsret_b hsret_al hsp0 hsp_bound hcore' hpa' hsa')

/-- Tag 3 (`V1State::merge`) error push wrapper `0x740..0x754 -> 0x870..0x87c -> 0x96c..0x970 -> 0x974`. -/
theorem decode_state_err740 (rb0 rb : MachineRegs) (stErr : PqRatchetState)
    (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hp_push : prostErrStepPhys ≤ pa) (hs_push : prostErrStepSlots ≤ sa)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    let sp := rb0.sp - 0x580#64
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x740#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp deps.calleeStackU ∗
        ptsToUninit sp 0x160 ∗
        PqRatchetStatePBOwn block (sp + 0x160#64) .full stErr ∗
        ptsToUninit (sp + 0x2c0#64) 0x250 ∗
        SavedFrameDecodeState sp rb0 ∗
        ptsToUninit (sp + 0x518#64) 8 ∗
        ProstDecodeErrOwn block rb.x0 4 ∗
        ptsToUninit sretPtr 0x160 ∗
        SpqrByteVecOwn block vecHdrPtr dq bs ∗
        heap pa sa)
      (dsPost deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0) := by
  subst hlin
  intro sp
  have _hcode := deps.h_code_ds
  have hstk := deps.calleeStackU_bounds
  have hv96c := veneerAt_of_all deps.h_ven_ds (off := 0x96c)
  have hlt := rb0.sp.isLt
  have hsub : sp.toNat = rb0.sp.toNat - 0x580 := by
    dsimp only [sp]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 0x580 ≤ rb0.sp.toNat; exact hsp_bound)]; rfl
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsplit250 : ptsToUninit (sp + 0x2c0#64) 0x250 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 0x248) := by
    have hm := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 0x248) (by decide)).symm
    rw [show (sp + 0x2c0#64) + BitVec.ofNat 64 8 = sp + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hm
    exact hm
  sep_rw [Entails.of_eq hsplit250]
  let errPtr := rb.x0
  have hrb_sp := hcore.1
  have hrb_eq : rb = { rb with sp := sp, x0 := errPtr } := by
    cases rb; dsimp only [sp, errPtr] at hrb_sp ⊢; subst hrb_sp; rfl
  conv in regsOwn _ => rw [hrb_eq]
  sym_steps to 0x96c
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU :=
    Nat.le_trans deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2 (hstk.2.2.2.2.2.2.1 rfl)
  let entry : ProstStackEntry :=
    { msgPtr := pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_84Atom.id
      msgLen := 14#64
      fieldPtr := pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_86Atom.id
      fieldLen := 5#64 }
  sym_call (err_push_wrap_u_ok deps.codec rfl (sp + 0x2c0#64) errPtr entry 4 pa sa)
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  sym_steps to 0x974
  sym_bind_regs rb974
  have hcore' : DecodeStateCoreRegs rb0 rb974 sretPtr :=
    decodeCore_call hcore rb974 hcs (hsp := hrb_sp.symm)
  have hu2c0 : ptsToU64 (sp + 0x2c0#64) .full errPtr ⊢ |==> ptsToUninit (sp + 0x2c0#64) 8 := by
    simpa [ptsToU64, length_leBytes64] using ptsTo_uninit_of_full (sp + 0x2c0#64) (leBytes64 errPtr)
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _ hu2c0) (bupd_frame_r _ _))) ?_
  sep_rw [Entails.of_eq hsplit250.symm]
  exact Reaches.mono_pre (by sep_perm)
    (decode_state_err974 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail rb0 rb974
      stErr 5 pa2 sa2 rfl hdec hsret_b hsret_al hsp0 hsp_bound hcore' (by omega) (by omega))

end Epilogues

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
