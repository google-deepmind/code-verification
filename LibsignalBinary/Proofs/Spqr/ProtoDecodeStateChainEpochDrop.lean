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
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeFrame -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Inline `ChainEpochPB` Drop & Error Exits (`ProtoDecodeStateChainEpochDrop`)

Proves `0-sorry` symbolic execution lemmas for all inline `ChainEpochPB` error-drop and
`DecodeError::{from, push}` paths (`0x76c..0x844`, `0xab4..0xad0`, `0xb58..0xbc0`) inside Tag 2
(`ChainPB`, tag 3 `links`) of `_RNvCs9vWyNfiRYgx_4spqr12decode_state`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches emp ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalSpqrV1 (EpochDirectionPB ChainEpochPB ChainPB)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord EpochDirectionPBOwn
  OptEpochDirectionPBOwn ChainEpochPBOwn ChainPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (nicheMinus2Word)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  prostErrStepPhys prostErrStepSlots prostDecodeErrOwn_mono)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (join_pts_8_1_1 nonown_init_append
  cap_add_one_ne_zero)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU CsAboveD9 DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm regs_set_x1_x20
  regs_set_x8_x1_x20 decodeCore_step decodeCore_call fp_sub_offsets ds_sp_bounds
  reaches_bupd_head reaches_forget_u64_slot epochDirection_drop_bupd
  epochDirection_hdrs_to_uninit optEpochDirection_none_to_uninit
  cap_eq_zero_of_cbz cap_ne_zero_of_not_cbz)
open LibsignalBinary.Generated.Spqr (lanon_ee2a7c9dd87421076c4efda6f1cccc03_55Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_57Atom)

theorem decodeCore_of_call {rb0 rb rb_call rb_ret : MachineRegs} {sretPtr : BitVec 64}
    (h : DecodeStateCoreRegs rb0 rb sretPtr) (hcs : Carbon.CalleeSavedPreserved rb_call rb_ret)
    (hsp_c : rb_call.sp = rb0.sp - 0x580#64 := by rfl)
    (hx29_c : rb_call.x29 = rb0.sp - 0x60#64 := by rfl)
    (hx19_c : rb_call.x19 = sretPtr := by rfl)
    (hx21_c : rb_call.x21 = 0x8000000000000006#64 := by rfl)
    (hx22_c : rb_call.x22 = (rb0.sp - 0x580#64) + 0x160#64 := by rfl)
    (hx23_c : rb_call.x23 = vecNoneNicheWord := by rfl)
    (hx24_c : rb_call.x24 = (rb0.sp - 0x580#64) + 0x1e0#64 := by rfl)
    (hx26_c : rb_call.x26 = nicheMinus2Word := by rfl)
    (hx28_c : rb_call.x28 = 1#64 := by rfl)
    (hv8_c : BitVec.truncate 64 rb_call.simd.v8 = BitVec.truncate 64 rb.simd.v8 := by rfl)
    (hd9_c : CsAboveD9 rb rb_call := by refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    DecodeStateCoreRegs rb0 rb_ret sretPtr :=
  decodeCore_call h rb_ret hcs
    (hsp := hcs.sp_eq.trans hsp_c) (hx29 := hcs.x29_eq.trans hx29_c) (hx19 := hcs.x19_eq.trans hx19_c)
    (hx21 := hcs.x21_eq.trans hx21_c) (hx22 := hcs.x22_eq.trans hx22_c) (hx23 := hcs.x23_eq.trans hx23_c)
    (hx24 := hcs.x24_eq.trans hx24_c) (hx26 := hcs.x26_eq.trans hx26_c) (hx28 := hcs.x28_eq.trans hx28_c)
    (hv8_pre := hv8_c) (hd9_pre := hd9_c)

abbrev dsSp (rb0 : MachineRegs) : BitVec 64 := rb0.sp - 0x580#64

section ChainEpochDrop

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R_ch : SepProp) (post : BitVec 64 → SepProp)

abbrev ChainErr85cAt (curCh : ChainPB) (rb0 : MachineRegs) : Prop :=
  mode = .linear →
  ∀ (pa1 sa1 : Nat) (rb85c : MachineRegs),
    DecodeStateCoreRegs rb0 rb85c sretPtr →
    prostErrStepPhys ≤ pa1 → prostErrStepSlots ≤ sa1 →
    physAvail - deps.physNeedU bs ≤ pa1 - prostErrStepPhys →
    slotsAvail - deps.slotsNeedU bs ≤ sa1 - prostErrStepSlots →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x85c#64)
      (ctx ∗ regsOwn rb85c ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block rb85c.x1 4 ∗ heap pa1 sa1 ∗ R_ch)
      post

theorem ep_err81c (curCh : ChainPB) (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x81c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block rb.x1 3 ∗ heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv83c := veneerAt_of_all deps.h_ven_ds (off := 0x83c)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by omega
  have hsplit2c0 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 =
      (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 8 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64) 0x158) := by
    have h := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 8) (n := 0x158) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at h
  sep_rw [Entails.of_eq hsplit2c0]
  let boxPtr := rb.x1
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0x83c
  let entry : ProstStackEntry :=
    { msgPtr := pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_55Atom.id
      msgLen := 5#64
      fieldPtr := pl.atomAddr lanon_ee2a7c9dd87421076c4efda6f1cccc03_57Atom.id
      fieldLen := 5#64 }
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_push_wrap_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr entry 3 pa sa)
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sym_steps to 0x85c; sym_bind_regs rb85c
  have hcore' : DecodeStateCoreRegs rb0 rb85c sretPtr := decodeCore_call hcore rb85c hcs
  refine reaches_forget_u64_slot ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr 0x158 (by decide)
    (by rw [BitVec.add_assoc, show (0x2c0#64 + 8#64 : BitVec 64) = 0x2c8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (herr85c rfl pa1 sa1 rb85c hcore' (by omega) (by omega) (by omega) (by omega))

theorem ep_err_ab4 (curCh : ChainPB) (wtByte : BitVec 8) (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0_b : rb.x0.truncate 8 = wtByte)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xab4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hvac8 := veneerAt_of_all deps.h_ven_ds (off := 0xac8)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := hsp_b.1
  have hb428 := hsp_b.2.2.2.2.2.2.2.2.2.2.1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  have hfp := fp_sub_offsets rb0.sp
  have hsplit428 : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 =
      (ptsToUninit ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) 8 ∗
       ptsToUninit ((rb0.sp - 0x60#64) + (-0xf0#64 : BitVec 64)) 1 ∗
       ptsToUninit ((rb0.sp - 0x60#64) + (-0xef#64 : BitVec 64)) 1 ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x432#64) 38) := by
    have m0 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64) (m := 8) (n := 40) (by decide)).symm
    have m1 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64 + 8#64) (m := 1) (n := 39) (by decide)).symm
    have m2 := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x428#64 + 9#64) (m := 1) (n := 38) (by decide)).symm
    rw [show (rb0.sp - 0x580#64) + 0x428#64 + 8#64 + 1#64 = (rb0.sp - 0x580#64) + 0x428#64 + 9#64 by rw [BitVec.add_assoc]; rfl] at m1
    rw [show (rb0.sp - 0x580#64) + 0x428#64 + 9#64 + 1#64 = (rb0.sp - 0x580#64) + 0x432#64 by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl] at m2
    rw [hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2]
    rw [m0, m1, m2]
  sep_rw [Entails.of_eq hsplit428]
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0xac8
  rw [hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2, hx0_b,
      show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 from rfl]
  sep_rw [Entails.of_eq (join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x428#64) 0x8000000000000006#64 wtByte 2#8 (by omega))]
  obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [wtByte, 2#8] 6 (by simp)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x428#64)
    (leBytes64 0x8000000000000006#64 ++ [wtByte, 2#8]) 3 pa sa)
  sym_steps to 0x81c; sym_bind_regs rb81c
  exact Reaches.mono_pre (by sep_perm)
    (ep_err81c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb0 rb81c rfl hsp0 hsp_bound
      (decodeCore_call hcore rb81c hcs) (by omega) (by omega) (by omega) (by omega) herr85c)

set_option linter.unusedSectionVars false in
theorem ep_drop_recv7dc (curCh : ChainPB) (recv : Option EpochDirectionPB)
    (errPtr : BitVec 64) (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx1 : rb.x1 = errPtr) (hx20 : rb.x20 = errPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x7dc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x38 ∗
        OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recv ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv7f8 := veneerAt_of_all deps.h_ven_ds (off := 0x7f8)
  have hv814 := veneerAt_of_all deps.h_ven_ds (off := 0x814)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := by omega
  conv in regsOwn _ =>
    rw [regs_set_x1_x20 hx1 hx20, regs_ds_norm (rb := { rb with x1 := errPtr, x20 := errPtr }) hcore]
  have hm2f8_eq : (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x38 ∗
      ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 0x38 ∗
      ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0) =
      ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 := by
    have a1 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x38 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64) 0x38 =
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x70 := by
      have h := ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 0x38) (n := 0x38) (by decide)
      rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 0x38) = 0x2f8#64 from rfl] at h
    have a2 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x70 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 =
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 := by
      have h := ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 0x70) (n := 0xf0) (by decide)
      rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 0x70) = 0x330#64 from rfl] at h
    rw [← Carbon.sepConj_assoc, a1, a2]
  rcases recv with _ | pb
  · dsimp only [OptEpochDirectionPBOwn]; sym_open_inv [ptsToU64] as ⟨tail, _, htail⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x81c; sym_bind_regs rb81c
    have hu := optEpochDirection_none_to_uninit ((rb0.sp - 0x580#64) + 0x2f8#64) htail
    dsimp only [ptsToU64] at hu
    rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl] at hu
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hu ?_
    sep_rw [Entails.of_eq hm2f8_eq]
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
      (ep_err81c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh pa sa rb0 rb81c rfl
        hsp0 hsp_bound (decodeCore_step hcore rb81c) hp2 hs2 hpa_rem hsa_rem herr85c)
  · dsimp only [OptEpochDirectionPBOwn]
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl)
      (epochDirection_drop_bupd block ((rb0.sp - 0x580#64) + 0x2f8#64) pb) ?_
    sym_open_inv as ⟨cap1, buf1, cap2, buf2, hcap1, hnz1, hcap2, hnz2⟩
    have hstep800 : ∀ (wCap1 : BitVec 64) (rb800 : MachineRegs), DecodeStateCoreRegs rb0 rb800 sretPtr →
        rb800.x1 = errPtr → rb800.x20 = errPtr →
        Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x800#64)
          (ptsToU64 ((rb0.sp - 0x580#64) + 0x2f8#64) .full wCap1 ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x300#64) .full buf1 ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x308#64) .full (BitVec.ofNat 64 pb.next.length) ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x310#64) .full (BitVec.ofNat 64 cap2) ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x318#64) .full buf2 ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x320#64) .full (BitVec.ofNat 64 pb.prev.length) ∗
           (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x2f8#64 + 0x30#64) 8 ∗
           ctx ∗ regsOwn rb800 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
           ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
           ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x38 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
           ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ ProstDecodeErrOwn block errPtr 3 ∗
           heap pa sa ∗ R_ch) post := by
      intro wCap1 rb800 hc800 hx1_800 hx20_800
      conv in regsOwn _ =>
        rw [regs_set_x1_x20 hx1_800 hx20_800,
            regs_ds_norm (rb := { rb800 with x1 := errPtr, x20 := errPtr }) hc800]
      dsimp only [ptsToU64]
      sym_steps to 0x804; sym_branch hcbz2
      · simp only [cap_eq_zero_of_cbz hcap2 (by simpa using hcbz2), ↓reduceIte, Carbon.emp_sepConj]; sym_bind_regs rb81c
        have hh56 := epochDirection_hdrs_to_uninit ((rb0.sp - 0x580#64) + 0x2f8#64) wCap1 buf1
          (BitVec.ofNat 64 pb.next.length) 0#64 buf2 (BitVec.ofNat 64 pb.prev.length)
        dsimp only [ptsToU64] at hh56
        rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 16#64 = (rb0.sp - 0x580#64) + 0x308#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x310#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x318#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl] at hh56
        refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hh56 ?_
        sep_rw [Entails.of_eq hm2f8_eq]
        exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
          (ep_err81c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh pa sa rb0 rb81c rfl
            hsp0 hsp_bound (decodeCore_step hc800 rb81c) hp2 hs2 hpa_rem hsa_rem herr85c)
      · simp only [cap_ne_zero_of_not_cbz (by simpa using hcbz2), ↓reduceIte]
        sym_steps to 0x814; sym_call (deps.codec.dealloc_ok rfl buf2 cap2 pa sa)
        have hc_ret := decodeCore_of_call hc800 hcs
        have hx20_ret : rb_ret.x20 = errPtr := hcs.x20_eq
        conv in regsOwn _ =>
          rw [show rb_ret = { rb_ret with x20 := errPtr } by cases rb_ret; dsimp only at hx20_ret; rw [hx20_ret],
              regs_ds_norm (rb := { rb_ret with x20 := errPtr }) hc_ret]
        sym_steps to 0x81c; sym_bind_regs rb81c
        have hh56 := epochDirection_hdrs_to_uninit ((rb0.sp - 0x580#64) + 0x2f8#64) wCap1 buf1
          (BitVec.ofNat 64 pb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 pb.prev.length)
        dsimp only [ptsToU64] at hh56
        rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 16#64 = (rb0.sp - 0x580#64) + 0x308#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x310#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x318#64 by rw [BitVec.add_assoc]; rfl,
            show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl] at hh56
        refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hh56 ?_
        sep_rw [Entails.of_eq hm2f8_eq]
        exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
          (ep_err81c deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh pa sa rb0 rb81c rfl
            hsp0 hsp_bound (decodeCore_step hc_ret rb81c) hp2 hs2 hpa_rem hsa_rem herr85c)
    rw [show ((rb0.sp - 0x580#64) + 0x2f8#64) + 8#64 = (rb0.sp - 0x580#64) + 0x300#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2f8#64) + 16#64 = (rb0.sp - 0x580#64) + 0x308#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x310#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x318#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2f8#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x320#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]
    sym_steps to 0x7e4; sym_branch hcmn
    · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn)
    · sym_branch hcbz1
      · simp only [cap_eq_zero_of_cbz hcap1 (by simpa using hcbz1), ↓reduceIte, Carbon.emp_sepConj]; sym_bind_regs rb800
        exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
          (hstep800 0#64 rb800 (decodeCore_step hcore rb800) rfl rfl)
      · simp only [cap_ne_zero_of_not_cbz (by simpa using hcbz1), ↓reduceIte]
        sym_steps to 0x7f8; sym_call (deps.codec.dealloc_ok rfl buf1 cap1 pa sa)
        have hc_ret := decodeCore_of_call hcore hcs
        have hx20_ret : rb_ret.x20 = errPtr := hcs.x20_eq
        conv in regsOwn _ =>
          rw [show rb_ret = { rb_ret with x20 := errPtr } by cases rb_ret; dsimp only at hx20_ret; rw [hx20_ret],
              regs_ds_norm (rb := { rb_ret with x20 := errPtr }) hc_ret]
        sym_steps to 0x800; sym_bind_regs rb800
        exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
          (hstep800 (BitVec.ofNat 64 cap1) rb800 (decodeCore_step hc_ret rb800) rfl rfl)

set_option linter.unusedSectionVars false in
theorem ep_drop_send7a8 (curCh : ChainPB) (sendPb : EpochDirectionPB)
    (recv : Option EpochDirectionPB) (cap1 cap2 : Nat) (buf1 buf2 errPtr : BitVec 64)
    (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx8 : rb.x8 = BitVec.ofNat 64 cap1) (hx1 : rb.x1 = errPtr) (hx20 : rb.x20 = errPtr)
    (hcap1 : cap1 < 2 ^ 63) (hnz1 : buf1 ≠ 0#64) (hcap2 : cap2 < 2 ^ 63) (hnz2 : buf2 ≠ 0#64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x7a8#64)
      (ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full (BitVec.ofNat 64 cap1) ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x2c8#64) .full buf1 ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x2d0#64) .full (BitVec.ofNat 64 sendPb.next.length) ∗
       (if cap1 = 0 then emp else ptsToUninit buf1 cap1 ∗ block buf1 cap1) ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x2d8#64) .full (BitVec.ofNat 64 cap2) ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x2e0#64) .full buf2 ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x2e8#64) .full (BitVec.ofNat 64 sendPb.prev.length) ∗
       (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64 + 0x30#64) 8 ∗
       ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
       ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
       ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
       OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recv ∗
       ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
       ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv7b8 := veneerAt_of_all deps.h_ven_ds (off := 0x7b8)
  have hv7d4 := veneerAt_of_all deps.h_ven_ds (off := 0x7d4)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_free : deps.codec.freeStack ≤ deps.calleeStackU := by omega
  conv in regsOwn _ =>
    rw [regs_set_x8_x1_x20 hx8 hx1 hx20,
        regs_ds_norm (rb := { rb with x8 := BitVec.ofNat 64 cap1, x1 := errPtr, x20 := errPtr }) hcore]
  have hstep7c0 : ∀ (wCap1 : BitVec 64) (rb7c0 : MachineRegs), DecodeStateCoreRegs rb0 rb7c0 sretPtr →
      rb7c0.x1 = errPtr → rb7c0.x20 = errPtr →
      Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x7c0#64)
        (ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full wCap1 ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x2c8#64) .full buf1 ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x2d0#64) .full (BitVec.ofNat 64 sendPb.next.length) ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x2d8#64) .full (BitVec.ofNat 64 cap2) ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x2e0#64) .full buf2 ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x2e8#64) .full (BitVec.ofNat 64 sendPb.prev.length) ∗
         (if cap2 = 0 then emp else ptsToUninit buf2 cap2 ∗ block buf2 cap2) ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64 + 0x30#64) 8 ∗
         ctx ∗ regsOwn rb7c0 ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
         ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
         ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
         OptEpochDirectionPBOwn block ((rb0.sp - 0x580#64) + 0x2f8#64) .full recv ∗
         ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
         ProstDecodeErrOwn block errPtr 3 ∗ heap pa sa ∗ R_ch) post := by
    intro wCap1 rb7c0 hc7c0 hx1_7c0 hx20_7c0
    conv in regsOwn _ =>
      rw [regs_set_x1_x20 hx1_7c0 hx20_7c0,
          regs_ds_norm (rb := { rb7c0 with x1 := errPtr, x20 := errPtr }) hc7c0]
    dsimp only [ptsToU64]
    sym_steps to 0x7c4; sym_branch hcbz2
    · simp only [cap_eq_zero_of_cbz hcap2 (by simpa using hcbz2), ↓reduceIte, Carbon.emp_sepConj]; sym_bind_regs rb7dc
      have hh56 := epochDirection_hdrs_to_uninit ((rb0.sp - 0x580#64) + 0x2c0#64) wCap1 buf1
        (BitVec.ofNat 64 sendPb.next.length) 0#64 buf2 (BitVec.ofNat 64 sendPb.prev.length)
      dsimp only [ptsToU64] at hh56
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl] at hh56
      refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hh56 ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
        (ep_drop_recv7dc deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh recv errPtr
          pa sa rb0 rb7dc rfl hsp0 hsp_bound (decodeCore_step hc7c0 rb7dc) rfl rfl hp2 hs2 hpa_rem hsa_rem herr85c)
    · simp only [cap_ne_zero_of_not_cbz (by simpa using hcbz2), ↓reduceIte]
      sym_steps to 0x7d4; sym_call (deps.codec.dealloc_ok rfl buf2 cap2 pa sa)
      have hc_ret := decodeCore_of_call hc7c0 hcs
      have hx20_ret : rb_ret.x20 = errPtr := hcs.x20_eq
      conv in regsOwn _ =>
        rw [show rb_ret = { rb_ret with x20 := errPtr } by cases rb_ret; dsimp only at hx20_ret; rw [hx20_ret],
            regs_ds_norm (rb := { rb_ret with x20 := errPtr }) hc_ret]
      sym_steps to 0x7dc; sym_bind_regs rb7dc
      have hh56 := epochDirection_hdrs_to_uninit ((rb0.sp - 0x580#64) + 0x2c0#64) wCap1 buf1
        (BitVec.ofNat 64 sendPb.next.length) (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 sendPb.prev.length)
      dsimp only [ptsToU64] at hh56
      rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
          show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl] at hh56
      refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hh56 ?_
      exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
        (ep_drop_recv7dc deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh recv errPtr
          pa sa rb0 rb7dc rfl hsp0 hsp_bound (decodeCore_step hc_ret rb7dc) rfl rfl hp2 hs2 hpa_rem hsa_rem herr85c)
  dsimp only [ptsToU64]
  sym_branch hcbz1
  · simp only [cap_eq_zero_of_cbz hcap1 (by simpa using hcbz1), ↓reduceIte, Carbon.emp_sepConj]; sym_bind_regs rb7c0
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
      (hstep7c0 0#64 rb7c0 (decodeCore_step hcore rb7c0) rfl rfl)
  · simp only [cap_ne_zero_of_not_cbz (by simpa using hcbz1), ↓reduceIte]
    sym_steps to 0x7b8; sym_call (deps.codec.dealloc_ok rfl buf1 cap1 pa sa)
    have hc_ret := decodeCore_of_call hcore hcs
    have hx20_ret : rb_ret.x20 = errPtr := hcs.x20_eq
    conv in regsOwn _ =>
      rw [show rb_ret = { rb_ret with x20 := errPtr } by cases rb_ret; dsimp only at hx20_ret; rw [hx20_ret],
          regs_ds_norm (rb := { rb_ret with x20 := errPtr }) hc_ret]
    sym_steps to 0x7c0; sym_bind_regs rb7c0
    exact Reaches.mono_pre (by dsimp only [ptsToU64]; sep_perm)
      (hstep7c0 (BitVec.ofNat 64 cap1) rb7c0 (decodeCore_step hc_ret rb7c0) rfl rfl)

set_option linter.unusedSectionVars false in
theorem ep_drop798 (curCh : ChainPB) (epErr : ChainEpochPB) (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x798#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full epErr ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block rb.x1 3 ∗ heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  rcases epErr with ⟨sendOpt, recvOpt⟩
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  dsimp only [ChainEpochPBOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  rcases sendOpt with _ | sendPb
  · dsimp only [OptEpochDirectionPBOwn]; sym_open_inv [ptsToU64] as ⟨tail, _, htail⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x7dc; sym_bind_regs rb7dc
    have hu := optEpochDirection_none_to_uninit ((rb0.sp - 0x580#64) + 0x2c0#64) htail
    dsimp only [ptsToU64] at hu
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hu
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hu ?_
    exact Reaches.mono_pre (by dsimp only [OptEpochDirectionPBOwn, ptsToU64]; sep_perm)
      (ep_drop_recv7dc deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh recvOpt
        rb.x1 pa sa rb0 rb7dc rfl hsp0 hsp_bound (decodeCore_step hcore rb7dc)
        rfl rfl hp2 hs2 hpa_rem hsa_rem herr85c)
  · dsimp only [OptEpochDirectionPBOwn]
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl)
      (epochDirection_drop_bupd block ((rb0.sp - 0x580#64) + 0x2c0#64) sendPb) ?_
    sym_open_inv as ⟨cap1, buf1, cap2, buf2, hcap1, hnz1, hcap2, hnz2⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]
    sym_steps to 0x7a4; sym_branch hcmn
    · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn)
    · sym_bind_regs rb7a8
      exact Reaches.mono_pre (by dsimp only [OptEpochDirectionPBOwn, ptsToU64]; sep_perm)
        (ep_drop_send7a8 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh sendPb
          recvOpt cap1 cap2 buf1 buf2 rb.x1 pa sa rb0 rb7a8 rfl hsp0 hsp_bound
          (decodeCore_step hcore rb7a8) rfl rfl rfl hcap1 hnz1 hcap2 hnz2 hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ep_err788 (curCh : ChainPB) (epErr : ChainEpochPB) (tailBytes : List (BitVec 8))
    (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hinit : (leBytes64 rb.x8 ++ tailBytes).length ≤ 48 ∧ 8 ≤ (leBytes64 rb.x8 ++ tailBytes).length ∧
      ∃ k : Nat, k < 11 ∧ (leBytes64 rb.x8 ++ tailBytes).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x788#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full epErr ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 8 ∗ ptsTo ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) .full tailBytes ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64 + BitVec.ofNat 64 tailBytes.length) (40 - tailBytes.length) ∗
        heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv790 := veneerAt_of_all deps.h_ven_ds (off := 0x790)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := hsp_b.1
  have hb428 := hsp_b.2.2.2.2.2.2.2.2.2.2.1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  have hfp := fp_sub_offsets rb0.sp
  let w8 := rb.x8
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  obtain ⟨hl48, hl8, hkind⟩ := hinit
  have htl40 : tailBytes.length ≤ 40 := by rw [List.length_append, length_leBytes64] at hl48; omega
  conv in ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 8 => rw [← hfp.2.2.1]
  sym_steps to 0x790
  rw [hfp.2.1, hfp.2.2.1]
  have hjoin : (ptsTo ((rb0.sp - 0x580#64) + 0x428#64) .full (leBytes64 w8) ∗ ptsTo ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) .full tailBytes) =
      ptsTo ((rb0.sp - 0x580#64) + 0x428#64) .full (leBytes64 w8 ++ tailBytes) := by
    have h := (ptsTo_append (addr := (rb0.sp - 0x580#64) + 0x428#64) (dq := .full)
      (bs1 := leBytes64 w8) (bs2 := tailBytes) (by rw [length_leBytes64]; omega)).symm
    rw [length_leBytes64] at h; exact h
  have huninit_eq : ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64 + BitVec.ofNat 64 tailBytes.length) (40 - tailBytes.length) =
      ptsToUninit ((rb0.sp - 0x580#64) + BitVec.ofNat 64 (1064 + (8 + tailBytes.length)))
        (48 - (8 + tailBytes.length)) := by
    have hconst : (0x428#64 : BitVec 64) + (8#64 + BitVec.ofNat 64 tailBytes.length) =
        BitVec.ofNat 64 (1064 + (8 + tailBytes.length)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have haddr : (rb0.sp - 0x580#64) + 0x428#64 + 8#64 + BitVec.ofNat 64 tailBytes.length =
        (rb0.sp - 0x580#64) + BitVec.ofNat 64 (1064 + (8 + tailBytes.length)) := by
      rw [BitVec.add_assoc ((rb0.sp - 0x580#64) + 0x428#64), BitVec.add_assoc (rb0.sp - 0x580#64), hconst]
    rw [haddr]; congr 1; omega
  sep_rw [Entails.of_eq hjoin, Entails.of_eq huninit_eq]
  have hp_from : prostErrStepPhys ≤ pa := by omega
  have hs_from : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x428#64) (leBytes64 w8 ++ tailBytes) 3 pa sa)
  have hcore_ret : DecodeStateCoreRegs rb0 rb_ret sretPtr :=
    decodeCore_call hcore rb_ret hcs
      (hsp := hcs.sp_eq) (hx29 := hcs.x29_eq) (hx19 := hcs.x19_eq)
      (hx21 := hcs.x21_eq) (hx22 := hcs.x22_eq) (hx23 := hcs.x23_eq)
      (hx24 := hcs.x24_eq) (hx26 := hcs.x26_eq) (hx28 := hcs.x28_eq)
  conv in regsOwn _ => rw [regs_ds_norm hcore_ret]
  sym_steps to 0x798; sym_bind_regs rb798
  exact Reaches.mono_pre (by sep_perm)
    (ep_drop798 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh epErr
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb0 rb798 rfl hsp0 hsp_bound
      (decodeCore_step hcore_ret rb798) (by omega) (by omega) (by omega) (by omega) herr85c)

theorem ep_err_b84 (curCh : ChainPB) (epErr : ChainEpochPB) (boxPtr : BitVec 64)
    (pa sa : Nat) (rb0 rb : MachineRegs)
    (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xb84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ChainEpochPBOwn block ((rb0.sp - 0x580#64) + 0x2c0#64) .full epErr ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x330#64) 0xf0 ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x428#64) .full boxPtr ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64 + 8#64) 40 ∗
        ProstDecodeErrOwn block boxPtr 1 ∗ heap pa sa ∗ R_ch)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hvb90 := veneerAt_of_all deps.h_ven_ds (off := 0xb90)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by omega
  have hfp := fp_sub_offsets rb0.sp
  let entry : ProstStackEntry := ⟨rb.x1, 5#64, rb.x3, 4#64⟩
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0xb90
  rw [hfp.2.1]
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_push_wrap_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x428#64) boxPtr entry 1 pa sa)
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  sep_rw [prostDecodeErrOwn_mono block boxPtr (by decide : 2 ≤ 3)]
  have hcore_ret : DecodeStateCoreRegs rb0 rb_ret sretPtr :=
    decodeCore_call hcore rb_ret hcs
      (hsp := hcs.sp_eq) (hx29 := hcs.x29_eq) (hx19 := hcs.x19_eq)
      (hx21 := hcs.x21_eq) (hx22 := hcs.x22_eq) (hx23 := hcs.x23_eq)
      (hx24 := hcs.x24_eq) (hx26 := hcs.x26_eq) (hx28 := hcs.x28_eq)
  conv in regsOwn _ => rw [regs_ds_norm hcore_ret]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x428#64) .full boxPtr => rw [← hfp.2.2.1]; dsimp only [ptsToU64]
  sym_steps to 0xb98
  have hback : ptsTo ((rb0.sp - 0x60#64) + (-0xf8#64 : BitVec 64)) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x428#64) .full boxPtr := by rw [hfp.2.2.1]; rfl
  rw [hback]
  refine reaches_forget_u64_slot ((rb0.sp - 0x580#64) + 0x428#64) boxPtr 40 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  change Reaches _ _ (ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗ _) _
  rcases epErr with ⟨sendOpt, recvOpt⟩
  dsimp only [ChainEpochPBOwn]; sym_open_inv as ⟨_⟩
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x38#64 = (rb0.sp - 0x580#64) + 0x2f8#64 by rw [BitVec.add_assoc]; rfl]
  rcases sendOpt with _ | sendPb
  · dsimp only [OptEpochDirectionPBOwn]; sym_open_inv [ptsToU64] as ⟨tail, _, htail⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl]
    sym_steps to 0x7dc; sym_bind_regs rb7dc
    have hu := optEpochDirection_none_to_uninit ((rb0.sp - 0x580#64) + 0x2c0#64) htail
    dsimp only [ptsToU64] at hu
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at hu
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl) hu ?_
    exact Reaches.mono_pre (by dsimp only [OptEpochDirectionPBOwn, ptsToU64]; sep_perm)
      (ep_drop_recv7dc deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh recvOpt
        boxPtr pa1 sa1 rb0 rb7dc rfl hsp0 hsp_bound (decodeCore_step hcore_ret rb7dc)
        rfl rfl (by omega) (by omega) (by omega) (by omega) herr85c)
  · dsimp only [OptEpochDirectionPBOwn]
    refine reaches_bupd_head (by sep_frame; exact Entails.rfl)
      (epochDirection_drop_bupd block ((rb0.sp - 0x580#64) + 0x2c0#64) sendPb) ?_
    sym_open_inv as ⟨cap1, buf1, cap2, buf2, hcap1, hnz1, hcap2, hnz2⟩
    rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 16#64 = (rb0.sp - 0x580#64) + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x18#64 = (rb0.sp - 0x580#64) + 0x2d8#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x20#64 = (rb0.sp - 0x580#64) + 0x2e0#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x2c0#64) + 0x28#64 = (rb0.sp - 0x580#64) + 0x2e8#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [ptsToU64]
    sym_steps to 0xba4; sym_branch hcmn_ne
    · sym_bind_regs rb7a8
      exact Reaches.mono_pre (by dsimp only [OptEpochDirectionPBOwn, ptsToU64]; sep_perm)
        (ep_drop_send7a8 deps sretPtr dataPtr dq bs physAvail slotsAvail R_ch post curCh sendPb
          recvOpt cap1 cap2 buf1 buf2 boxPtr pa1 sa1 rb0 rb7a8 rfl hsp0 hsp_bound
          (decodeCore_step hcore_ret rb7a8)
          rfl rfl rfl hcap1 hnz1 hcap2 hnz2 (by omega) (by omega) (by omega) (by omega) herr85c)
    · exfalso; exact cap_add_one_ne_zero hcap1 (by simpa using hcmn_ne)

end ChainEpochDrop

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop
