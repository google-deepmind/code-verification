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
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Outer `ChainPB` Error Exits (`ProtoDecodeStateChainBase`)

Proves `0-sorry` symbolic execution lemmas for all outer `ChainPB` error-exit paths
(`0x72c..0x73c`, `0x83c..0x87c`, `0x96c..0x974`, `0xa48..0xb54`) in Tag 2 of
`_RNvCs9vWyNfiRYgx_4spqr12decode_state`, for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs
  StackBelow Reaches ptsTo ptsToU64 ptsToUninit regsOwn
  sepConj_assoc pure_sepConj_intro_left
  ptsTo_append ptsToUninit_merge_step length_leBytes64)
open Carbon.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalSpqrV1 (ChainPB PqRatchetState)
open CryptoVerification.LibsignalSpqrV1.Proto (WireType DecodeErr RECURSION_LIMIT)
open LibsignalBinary.Proofs.Wire.Prost (ProstStackEntry)
open LibsignalBinary.Proofs.Spqr.Defs (ChainPBOwn OptChainPBOwn OptVersionNegotiationPBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptPqRatchetInnerPBOwn PqRatchetStatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (spqrDecodeStateAtom
  prostErrStepPhys prostErrStepSlots)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (veneerAt_of_all)
open LibsignalBinary.Proofs.Spqr.ProtoMergeFrame (join_pts_8_1_1 nonown_init_append)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (BudgetMode err_from_uninit_u_ok err_push_wrap_u_ok)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (SpqrDecodeStateDepsU DecodeStateCoreRegs)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochBase (regs_ds_norm decodeCore_step
  ds_sp_bounds reaches_forget_u64_slot)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainEpochDrop (decodeCore_of_call ChainErr85cAt)

section ChainOuterErrors

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (R : SepProp) (post : BitVec 64 → SepProp)

abbrev ChainErr974Cont (curM : PqRatchetState) (wt : WireType) (rest : List (BitVec 8))
    (rb0 : MachineRegs) : Prop :=
  mode = .linear →
  ∀ (stErr : PqRatchetState) (e : DecodeErr) (pa' sa' : Nat) (rb' : MachineRegs),
    PqRatchetState.mergeField curM 2#32 wt rest RECURSION_LIMIT = .error e →
    DecodeStateCoreRegs rb0 rb' sretPtr →
    physAvail - deps.physNeedU bs ≤ pa' →
    slotsAvail - deps.slotsNeedU bs ≤ sa' →
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x974#64)
      (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗
        PqRatchetStatePBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full stErr ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block rb'.x20 5 ∗
        heap pa' sa' ∗ R)
      post

theorem ch_err85c (curM : PqRatchetState) (wt : WireType) (rest : List (BitVec 8))
    (curCh : ChainPB) (e : DecodeErr) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hmf_err : PqRatchetState.mergeField curM 2#32 wt rest RECURSION_LIMIT = .error e)
    (herr974 : ChainErr974Cont deps sretPtr dataPtr dq bs physAvail slotsAvail R post curM wt rest rb0) :
    ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail
      (OptVersionNegotiationPBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM.versionNegotiation ∗
       OptPqRatchetInnerPBOwn block ((rb0.sp - 0x580#64) + 0x1e0#64) .full curM.inner ∗ R)
      post curCh rb0 := by
  intro hlin pa1 sa1 rb85c hcore hp1 hs1 hpa_rem hsa_rem
  subst hlin
  have _hcode := deps.h_code_ds
  have hv96c := veneerAt_of_all deps.h_ven_ds (off := 0x96c)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb160 := hsp_b.2.2.2.1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by omega
  have hsplit2c0 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 =
      (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 8 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64) 0x158) := by
    have h := (ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 8) (n := 0x158) (by decide)).symm
    rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at h
  sep_rw [Entails.of_eq hsplit2c0]
  let boxPtr := rb85c.x1
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0x96c; sym_bind_regs rb96c
  let entry : ProstStackEntry := ⟨rb96c.x1, rb96c.x2, rb96c.x3, rb96c.x4⟩
  have hcore96c := decodeCore_step hcore rb96c
  conv in regsOwn _ => rw [regs_ds_norm hcore96c]
  have hback2c0 : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback2c0]
  sym_call (err_push_wrap_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr entry 4 pa1 sa1)
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hc_ret := decodeCore_of_call hcore96c hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr => dsimp only [ptsToU64]
  sym_steps to 0x974; sym_bind_regs rb974
  rw [hback2c0]
  refine reaches_forget_u64_slot ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr 0x158 (by decide)
    (by rw [BitVec.add_assoc, show (0x2c0#64 + 8#64 : BitVec 64) = 0x2c8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
  change Reaches _ _ (ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗ _) _
  have hpq_fold : (OptVersionNegotiationPBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full curM.versionNegotiation ∗
      ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
      OptPqRatchetInnerPBOwn block ((rb0.sp - 0x580#64) + 0x1e0#64) .full curM.inner) ⊢
      PqRatchetStatePBOwn block ((rb0.sp - 0x580#64) + 0x160#64) .full { curM with chain := some curCh } := by
    unfold PqRatchetStatePBOwn OptChainPBOwn
    rw [show ((rb0.sp - 0x580#64) + 0x160#64) + 0x30#64 = (rb0.sp - 0x580#64) + 0x190#64 by rw [BitVec.add_assoc]; rfl,
        show ((rb0.sp - 0x580#64) + 0x160#64) + 0x80#64 = (rb0.sp - 0x580#64) + 0x1e0#64 by rw [BitVec.add_assoc]; rfl]
    exact pure_sepConj_intro_left hb160 Entails.rfl
  sep_rw [hpq_fold]
  exact Reaches.mono_pre (by sep_perm)
    (herr974 rfl { curM with chain := some curCh } e pa2 sa2 rb974 hmf_err
      (decodeCore_step hc_ret rb974) (by omega) (by omega))

theorem ch_err83c (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hx0 : rb.x0 = (rb0.sp - 0x580#64) + 0x2c0#64)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x83c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64) 0x158 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv83c := veneerAt_of_all deps.h_ven_ds (off := 0x83c)
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_push : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by omega
  let entry : ProstStackEntry := ⟨rb.x1, rb.x2, rb.x3, rb.x4⟩
  conv in regsOwn _ => rw [regs_ds_norm hcore, hx0]
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_push_wrap_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr entry 3 pa sa)
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  conv in ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr => dsimp only [ptsToU64]
  sym_steps to 0x85c; sym_bind_regs rb85c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  refine reaches_forget_u64_slot ((rb0.sp - 0x580#64) + 0x2c0#64) boxPtr 0x158 (by decide)
    (by rw [BitVec.add_assoc, show (0x2c0#64 + 8#64 : BitVec 64) = 0x2c8#64 from rfl]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_perm)
    (herr85c rfl pa1 sa1 rb85c (decodeCore_step hc_ret rb85c) (by omega) (by omega) (by omega) (by omega))

theorem ch_err84c (curCh : ChainPB) (tailBytes : List (BitVec 8))
    (pa sa : Nat) (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr)
    (hinit : (leBytes64 rb.x8 ++ tailBytes).length ≤ 48 ∧ 8 ≤ (leBytes64 rb.x8 ++ tailBytes).length ∧
      ∃ k : Nat, k < 11 ∧ (leBytes64 rb.x8 ++ tailBytes).take 8 = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k))
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x84c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 8 ∗
        ptsTo ((rb0.sp - 0x580#64) + 0x2c8#64) .full tailBytes ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64 + BitVec.ofNat 64 tailBytes.length) (40 - tailBytes.length) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2f0#64) 0x130 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R)
      post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv854 := veneerAt_of_all deps.h_ven_ds (off := 0x854)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0_48 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  let w8 := rb.x8
  obtain ⟨hl48, hl8, hkind⟩ := hinit
  have htl40 : tailBytes.length ≤ 40 := by rw [List.length_append, length_leBytes64] at hl48; omega
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0x854
  have hjoin : (ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 w8) ∗
      ptsTo ((rb0.sp - 0x580#64) + 0x2c8#64) .full tailBytes) =
      ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 w8 ++ tailBytes) := by
    have h := (ptsTo_append (addr := (rb0.sp - 0x580#64) + 0x2c0#64) (dq := .full)
      (bs1 := leBytes64 w8) (bs2 := tailBytes) (by rw [length_leBytes64]; omega)).symm
    rwa [length_leBytes64, show ((rb0.sp - 0x580#64) + 0x2c0#64) + BitVec.ofNat 64 8 =
      (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl] at h
  have huninit_eq : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c8#64 + BitVec.ofNat 64 tailBytes.length) (40 - tailBytes.length) =
      ptsToUninit ((rb0.sp - 0x580#64) + BitVec.ofNat 64 (704 + (8 + tailBytes.length)))
        (48 - (8 + tailBytes.length)) := by
    have hconst : (0x2c8#64 : BitVec 64) + BitVec.ofNat 64 tailBytes.length =
        BitVec.ofNat 64 (704 + (8 + tailBytes.length)) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [BitVec.add_assoc (rb0.sp - 0x580#64), hconst]; congr 1; omega
  sep_rw [Entails.of_eq hjoin, Entails.of_eq huninit_eq]
  have hp_from : prostErrStepPhys ≤ pa := by omega
  have hs_from : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64) (leBytes64 w8 ++ tailBytes) 4 pa sa)
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  sym_steps to 0x85c; sym_bind_regs rb85c
  have hm160 : ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 48 ∗ ptsToUninit ((rb0.sp - 0x580#64) + 0x2f0#64) 0x130 =
      ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 := by
    have h := ptsToUninit_merge_step (base := (rb0.sp - 0x580#64) + 0x2c0#64) (m := 48) (n := 0x130) (by decide)
    rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at h
  sep_rw [Entails.of_eq hm160]
  exact Reaches.mono_pre (by sep_perm)
    (herr85c rfl (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb85c
      (decodeCore_step hc_ret rb85c) (by omega) (by omega) (by omega) (by omega))

private theorem split2c0_wt (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x160 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 1 ∗
       ptsToUninit (sp + 0x2c9#64) 1 ∗ ptsToUninit (sp + 0x2ca#64) 38 ∗
       ptsToUninit (sp + 0x2f0#64) 0x130) := by
  have m0 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x130) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at m0
  have m1 := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 40) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at m1
  have m2 := (ptsToUninit_merge_step (base := sp + 0x2c8#64) (m := 1) (n := 39) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c8#64 + BitVec.ofNat 64 1) = 0x2c9#64 from rfl] at m2
  have m3 := (ptsToUninit_merge_step (base := sp + 0x2c9#64) (m := 1) (n := 38) (by decide)).symm
  rw [BitVec.add_assoc, show (0x2c9#64 + BitVec.ofNat 64 1) = 0x2ca#64 from rfl] at m3
  rw [m0, m1, m2, m3]; simp only [sepConj_assoc]

private theorem split2c0_box (sp : BitVec 64) :
    ptsToUninit (sp + 0x2c0#64) 0x160 =
      (ptsToUninit (sp + 0x2c0#64) 8 ∗ ptsToUninit (sp + 0x2c8#64) 0x158) := by
  have h := (ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 8) (n := 0x158) (by decide)).symm
  rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 8) = 0x2c8#64 from rfl] at h

private theorem merge2c0_48 (sp : BitVec 64) :
    (ptsToUninit (sp + 0x2c0#64) 48 ∗ ptsToUninit (sp + 0x2f0#64) 0x130) =
      ptsToUninit (sp + 0x2c0#64) 0x160 := by
  have h := ptsToUninit_merge_step (base := sp + 0x2c0#64) (m := 48) (n := 0x130) (by decide)
  rwa [BitVec.add_assoc, show (0x2c0#64 + BitVec.ofNat 64 48) = 0x2f0#64 from rfl] at h

theorem ch_err72c (curCh : ChainPB) (wtByte : BitVec 8) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0_b : rb.x0.truncate 8 = wtByte)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0x72c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hv854 := veneerAt_of_all deps.h_ven_ds (off := 0x854)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0_48 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  sep_rw [Entails.of_eq (split2c0_wt (rb0.sp - 0x580#64))]
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0x854
  rw [hx0_b, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64)) = 2#8 from rfl]
  have hj10 := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 wtByte 2#8 (by omega)
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj10
  sep_rw [Entails.of_eq hj10]
  obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [wtByte, 2#8] 6 (by simp)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
    (leBytes64 0x8000000000000006#64 ++ [wtByte, 2#8]) 4 pa sa)
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  sym_steps to 0x85c; sym_bind_regs rb85c
  sep_rw [Entails.of_eq (merge2c0_48 (rb0.sp - 0x580#64))]
  exact Reaches.mono_pre (by sep_perm)
    (herr85c rfl (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb85c
      (decodeCore_step hc_ret rb85c) (by omega) (by omega) (by omega) (by omega))

theorem ch_err_a60 (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx8 : rb.x8 = boxPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xa60#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  sep_rw [Entails.of_eq (split2c0_box (rb0.sp - 0x580#64))]
  conv in regsOwn _ =>
    rw [show rb = { rb with x8 := boxPtr } by cases rb; dsimp only at hx8; rw [hx8],
        regs_ds_norm (rb0 := rb0) (rb := { rb with x8 := boxPtr }) hcore]
  sym_steps to 0x83c; sym_bind_regs rb83c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  exact Reaches.mono_pre (by sep_perm)
    (ch_err83c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh boxPtr
      pa sa rb0 rb83c rfl hsp0 hsp_bound (decodeCore_step hcore rb83c) rfl hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ch_err_a9c (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx8 : rb.x8 = boxPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xa9c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  sep_rw [Entails.of_eq (split2c0_box (rb0.sp - 0x580#64))]
  conv in regsOwn _ =>
    rw [show rb = { rb with x8 := boxPtr } by cases rb; dsimp only at hx8; rw [hx8],
        regs_ds_norm (rb0 := rb0) (rb := { rb with x8 := boxPtr }) hcore]
  sym_steps to 0x83c; sym_bind_regs rb83c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  exact Reaches.mono_pre (by sep_perm)
    (ch_err83c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh boxPtr
      pa sa rb0 rb83c rfl hsp0 hsp_bound (decodeCore_step hcore rb83c) rfl hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ch_err_aec (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx8 : rb.x8 = boxPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xaec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  sep_rw [Entails.of_eq (split2c0_box (rb0.sp - 0x580#64))]
  conv in regsOwn _ =>
    rw [show rb = { rb with x8 := boxPtr } by cases rb; dsimp only at hx8; rw [hx8],
        regs_ds_norm (rb0 := rb0) (rb := { rb with x8 := boxPtr }) hcore]
  sym_steps to 0x83c; sym_bind_regs rb83c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  exact Reaches.mono_pre (by sep_perm)
    (ch_err83c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh boxPtr
      pa sa rb0 rb83c rfl hsp0 hsp_bound (decodeCore_step hcore rb83c) rfl hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ch_err_b10 (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = boxPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xb10#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  sep_rw [Entails.of_eq (split2c0_box (rb0.sp - 0x580#64))]
  conv in regsOwn _ =>
    rw [show rb = { rb with x0 := boxPtr } by cases rb; dsimp only at hx0; rw [hx0],
        regs_ds_norm (rb0 := rb0) (rb := { rb with x0 := boxPtr }) hcore]
  sym_steps to 0x83c; sym_bind_regs rb83c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  exact Reaches.mono_pre (by sep_perm)
    (ch_err83c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh boxPtr
      pa sa rb0 rb83c rfl hsp0 hsp_bound (decodeCore_step hcore rb83c) rfl hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ch_err_b34 (curCh : ChainPB) (boxPtr : BitVec 64) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0 : rb.x0 = boxPtr)
    (hp2 : 2 * prostErrStepPhys ≤ pa) (hs2 : 2 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 2 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 2 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xb34#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        ProstDecodeErrOwn block boxPtr 3 ∗ heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hsp_al : (rb0.sp - 0x580#64).toNat % 16 = 0 := (ds_sp_bounds hsp0 hsp_bound).1
  sep_rw [Entails.of_eq (split2c0_box (rb0.sp - 0x580#64))]
  conv in regsOwn _ =>
    rw [show rb = { rb with x0 := boxPtr } by cases rb; dsimp only at hx0; rw [hx0],
        regs_ds_norm (rb0 := rb0) (rb := { rb with x0 := boxPtr }) hcore]
  sym_steps to 0x83c; sym_bind_regs rb83c
  have hback : ptsTo ((rb0.sp - 0x580#64) + 0x2c0#64) .full (leBytes64 boxPtr) =
      ptsToU64 ((rb0.sp - 0x580#64) + 0x2c0#64) .full boxPtr := rfl
  rw [hback]
  exact Reaches.mono_pre (by sep_perm)
    (ch_err83c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh boxPtr
      pa sa rb0 rb83c rfl hsp0 hsp_bound (decodeCore_step hcore rb83c) rfl hp2 hs2 hpa_rem hsa_rem herr85c)

theorem ch_err_a48 (curCh : ChainPB) (wtByte : BitVec 8) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0_b : rb.x0.truncate 8 = wtByte)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xa48#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hva58 := veneerAt_of_all deps.h_ven_ds (off := 0xa58)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0_48 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  sep_rw [Entails.of_eq (split2c0_wt (rb0.sp - 0x580#64))]
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0xa58; rw [hx0_b]
  have hj10 := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 wtByte 0#8 (by omega)
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj10
  sep_rw [Entails.of_eq hj10]
  obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [wtByte, 0#8] 6 (by simp)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
    (leBytes64 0x8000000000000006#64 ++ [wtByte, 0#8]) 3 pa sa)
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  sep_rw [Entails.of_eq (merge2c0_48 (rb0.sp - 0x580#64))]
  sym_steps to 0xa60; sym_bind_regs rba60
  exact Reaches.mono_pre (by sep_perm)
    (ch_err_a60 deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb_ret.x0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb0 rba60 rfl hsp0 hsp_bound
      (decodeCore_step hc_ret rba60) rfl (by omega) (by omega) (by omega) (by omega) herr85c)

theorem ch_err_a84 (curCh : ChainPB) (wtByte : BitVec 8) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0_b : rb.x0.truncate 8 = wtByte)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xa84#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hva94 := veneerAt_of_all deps.h_ven_ds (off := 0xa94)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0_48 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  sep_rw [Entails.of_eq (split2c0_wt (rb0.sp - 0x580#64))]
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0xa94; rw [hx0_b]
  have hj10 := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 wtByte 0#8 (by omega)
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj10
  sep_rw [Entails.of_eq hj10]
  obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [wtByte, 0#8] 6 (by simp)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
    (leBytes64 0x8000000000000006#64 ++ [wtByte, 0#8]) 3 pa sa)
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  sep_rw [Entails.of_eq (merge2c0_48 (rb0.sp - 0x580#64))]
  sym_steps to 0xa9c; sym_bind_regs rba9c
  exact Reaches.mono_pre (by sep_perm)
    (ch_err_a9c deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb_ret.x0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb0 rba9c rfl hsp0 hsp_bound
      (decodeCore_step hc_ret rba9c) rfl (by omega) (by omega) (by omega) (by omega) herr85c)

theorem ch_err_ad4 (curCh : ChainPB) (wtByte : BitVec 8) (pa sa : Nat)
    (rb0 rb : MachineRegs) (hlin : mode = .linear)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 0x580 ≤ rb0.sp.toNat)
    (hcore : DecodeStateCoreRegs rb0 rb sretPtr) (hx0_b : rb.x0.truncate 8 = wtByte)
    (hp3 : 3 * prostErrStepPhys ≤ pa) (hs3 : 3 * prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - 3 * prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - 3 * prostErrStepSlots)
    (herr85c : ChainErr85cAt deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb0) :
    Reaches onExit (pl.atomAddr spqrDecodeStateAtom.id + 0xad4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x580#64) deps.calleeStackU ∗
        ptsToU64 ((rb0.sp - 0x580#64) + 0x518#64) .full ((rb0.sp - 0x580#64) + 0x150#64) ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x150#64) 16 ∗
        ptsTo dataPtr dq bs ∗ ChainPBOwn block ((rb0.sp - 0x580#64) + 0x190#64) .full curCh ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x2c0#64) 0x160 ∗
        ptsToUninit ((rb0.sp - 0x580#64) + 0x428#64) 0x30 ∗
        heap pa sa ∗ R) post := by
  subst hlin
  have _hcode := deps.h_code_ds
  have hvae4 := veneerAt_of_all deps.h_ven_ds (off := 0xae4)
  have hsp_b := ds_sp_bounds hsp0 hsp_bound; have hsp_al := hsp_b.1
  have hb2c0_48 : ((rb0.sp - 0x580#64) + 0x2c0#64).toNat + 48 ≤ 2 ^ 64 := by have := hsp_b.2.2.2.2.2.2.2.2.1; omega
  have hstk1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 rfl; have hstk2 := deps.codec.baseCalleeStack_bounds
  have hneed_from : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by omega
  sep_rw [Entails.of_eq (split2c0_wt (rb0.sp - 0x580#64))]
  conv in regsOwn _ => rw [regs_ds_norm hcore]
  sym_steps to 0xae4; rw [hx0_b]
  have hj10 := join_pts_8_1_1 ((rb0.sp - 0x580#64) + 0x2c0#64) 0x8000000000000006#64 wtByte 0#8 (by omega)
  rw [show ((rb0.sp - 0x580#64) + 0x2c0#64) + 8#64 = (rb0.sp - 0x580#64) + 0x2c8#64 by rw [BitVec.add_assoc]; rfl,
      show ((rb0.sp - 0x580#64) + 0x2c0#64) + 9#64 = (rb0.sp - 0x580#64) + 0x2c9#64 by rw [BitVec.add_assoc]; rfl] at hj10
  sep_rw [Entails.of_eq hj10]
  obtain ⟨hl48, hl8, hkind⟩ := nonown_init_append 0x8000000000000006#64 [wtByte, 0#8] 6 (by simp)
  have hp1 : prostErrStepPhys ≤ pa := by omega
  have hs1 : prostErrStepSlots ≤ sa := by omega
  sym_call (err_from_uninit_u_ok deps.codec rfl ((rb0.sp - 0x580#64) + 0x2c0#64)
    (leBytes64 0x8000000000000006#64 ++ [wtByte, 0#8]) 3 pa sa)
  have hc_ret := decodeCore_of_call hcore hcs
  conv in regsOwn _ => rw [regs_ds_norm hc_ret]
  sep_rw [Entails.of_eq (merge2c0_48 (rb0.sp - 0x580#64))]
  sym_steps to 0xaec; sym_bind_regs rbaec
  exact Reaches.mono_pre (by sep_perm)
    (ch_err_aec deps sretPtr dataPtr dq bs physAvail slotsAvail R post curCh rb_ret.x0
      (pa - prostErrStepPhys) (sa - prostErrStepSlots) rb0 rbaec rfl hsp0 hsp_bound
      (decodeCore_step hc_ret rbaec) rfl (by omega) (by omega) (by omega) (by omega) herr85c)

end ChainOuterErrors

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateChainBase
