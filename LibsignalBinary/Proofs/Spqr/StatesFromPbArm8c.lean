/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbEntry -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8 Part C: Post-Auth Error Cleanups (`StatesFromPbArm8c`)

Proves post-auth error cleanups (`0x2b2c..0x2b94`, `0x2a74..0x2ab8`, `0x2cc8`) for jump-table
Arm `8` (`ekReceivedCt1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_merge_uninit_in
  forget_u64 reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero cbnz_zero_of_lt cbnz_ne_zero jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (ClonedVecBuf reclaim_clonedVecBuf)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a (VecProps IteBuf UcRaw UcRawProps Arm8Env
  Arm8Goal arm8_err_1060)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

abbrev PostErrStack (rb0 : MachineRegs) (sretPtr pbPtr epoch dstMk ptrEs ptrEk dstRk : BitVec 64)
    (capCt1 subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0x78 ∗ ptsToU64 (sp0 + 0x78#64) .full (BitVec.ofNat 64 capCt1) ∗
    ptsToUninit (sp0 + 0x80#64) 0x28 ∗ ptsToU64 (sp0 + 0xa8#64) .full epoch ∗
    ptsToUninit (sp0 + 0xb0#64) 0x20 ∗ ptsToU64 (sp0 + 0xd0#64) .full dstMk ∗
    ptsToUninit (sp0 + 0xd8#64) 8 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrEs ∗
    ptsToU64 (sp0 + 0xe8#64) .full ptrEk ∗ ptsToU64 (sp0 + 0xf0#64) .full dstRk ∗
    ptsToUninit (sp0 + 0xf8#64) 0x818 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0

abbrev PStack {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64) : SepProp :=
  PostErrStack rb0 sretPtr pbPtr u.epoch dstMk r.ptrEs r.ptrEk dstRk r.capCt1 (statesSubStackNeed deps)

private theorem iteBuf_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (h0 : cap = 0) : IteBuf m ptr bs cap = emp := by
  simp [IteBuf, h0]

private theorem reclaim_ite_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (vp : VecProps ptr bs cap) (hne : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ |==> (ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  simpa [IteBuf, hne] using reclaim_ite_buf m ptr bs cap vp.hle (by have := vp.hc63; omega)

private theorem open_cloned_in {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {ctx P rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (bs : List (BitVec 8))
    (hsplit : P ⊢ ClonedVecBuf m dst bs ∗ rest)
    (hk : dst ≠ 0#64 → bs.length < 2 ^ 63 →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗
        ((if bs.length = 0 then emp
          else ptsToUninit dst bs.length ∗ m.Block dst bs.length) ∗ rest)) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P) post := by
  refine reaches_bupd_in (reclaim_clonedVecBuf m dst bs) hsplit ?_
  refine Reaches.mono_pre
    (show _ ⊢ ⌜dst ≠ 0#64 ∧ dst.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗ _
      by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun ⟨hdst_ne, _, h63⟩ => ?_)
  exact jump_join (hk hdst_ne h63) (by sep_perm)

private theorem reclaim_postErrStack {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx R : SepProp} {rb rb0 : MachineRegs} {post : BitVec 64 → SepProp}
    (sretPtr pbPtr epoch dstMk ptrEs ptrEk dstRk : BitVec 64) (capCt1 subSN : Nat)
    (hk : Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x980#64) subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit (rb0.sp - 0x980#64) 0x910 ∗ ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗ ptsToUninit pbPtr 0xe0 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ PostErrStack rb0 sretPtr pbPtr epoch dstMk ptrEs ptrEk dstRk capCt1 subSN ∗ R)
      post := by
  dsimp only [PostErrStack]; set sp0 := rb0.sp - 0x980#64
  refine reaches_bupd_in (forget_u64 (sp0 + 0x78#64) (BitVec.ofNat 64 capCt1)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xa8#64) epoch) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xd0#64) dstMk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe0#64) ptrEs) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xe8#64) ptrEk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_in (forget_u64 (sp0 + 0xf0#64) dstRk) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x78 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0x80 0x28 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xb0 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xd8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xe8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in sp0 0xf8 0x818 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join hk (by dsimp only [sp0]; sep_perm)

section Arm8PostErr

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled} {pa0 sa0 : Nat}

private theorem arm8_err_2b7c (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b7c#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h78_bnd : (sp0 + 0x78#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x24 := r.ptrCt1 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx24]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2b80; sym_branch hcond
  · rw [iteBuf_zero m r.ptrCt1 u.ct1 (cbz_zero_of_lt hp.vct1.hc63 hcond)]; simp only [emp_sepConj]
    sym_steps to 0x1060
    refine jump_join (reclaim_postErrStack sretPtr pbPtr u.epoch dstMk r.ptrEs r.ptrEk dstRk r.capCt1
      (statesSubStackNeed deps) (arm8_err_1060 e _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)) ?_
    dsimp only [PostErrStack]; sep_perm
  · have hc_ne : r.capCt1 ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.vct1.hne; have _hven := e.hpl.ven_states_from_pb 0x2b8c (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrCt1 u.ct1 hp.vct1 hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x2b8c; sym_call (dealloc_no_refund_ok deps r.ptrCt1 r.capCt1 pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1060
    refine jump_join (reclaim_postErrStack sretPtr pbPtr u.epoch dstMk r.ptrEs r.ptrEk dstRk r.capCt1
      (statesSubStackNeed deps) (arm8_err_1060 e _ pa sa herr (csStatesFrame_step hcs1 _) rfl rfl rfl hpa hsa)) ?_
    dsimp only [PostErrStack]; sep_perm

private theorem arm8_err_2b70 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r) (hc_ne : r.capEk ≠ 0)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64) (hx0 : rb.x0 = r.ptrEk)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b70#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hp_ne := hp.vek.hne; have _hven := e.hpl.ven_states_from_pb 0x2b78 (by decide)
  refine reaches_bupd_in (reclaim_ite_ne m r.ptrEk u.ek hp.vek hc_ne) (by sep_frame; exact Entails.rfl) ?_
  have hrb : rb =
      { rb with
        sp := rb0.sp - 0x980#64, x0 := r.ptrEk, x19 := sretPtr,
        x24 := r.ptrCt1, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only at *; rw [hsp, hx0, hx19, hx24, hx27]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x2b78; sym_call (dealloc_no_refund_ok deps r.ptrEk r.capEk pa sa)
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  exact jump_join (arm8_err_2b7c e _ u r dstRk dstMk pa sa hp herr hcs1 rfl rfl rfl hpa hsa)
    (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2b68 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b68#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x24 := r.ptrCt1, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx24, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · rw [iteBuf_zero m r.ptrEk u.ek (cbz_zero_of_lt hp.vek.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_2b7c e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · sym_steps to 0x2b70
    exact jump_join (arm8_err_2b70 e _ u r dstRk dstMk pa sa hp (cbz_ne_zero hcond) herr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2b54 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b54#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2b58; sym_branch hcond
  · rw [iteBuf_zero m r.ptrEs u.es (cbz_zero_of_lt hp.ves.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_2b68 e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · have hc_ne : r.capEs ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.ves.hne; have _hven := e.hpl.ven_states_from_pb 0x2b64 (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrEs u.es hp.ves hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x2b64; sym_call (dealloc_no_refund_ok deps r.ptrEs r.capEs pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2b68 e _ u r dstRk dstMk pa sa hp herr hcs1 rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2b40 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator)
    (dstRk dstMk : BitVec 64) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx24 : rb.x24 = r.ptrCt1) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
    (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b40#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine open_cloned_in m dstMk a.macKey (by sep_frame; exact Entails.rfl) fun _hdst_ne hmk63 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x24 := r.ptrCt1, x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · simp only [cbz_zero_of_lt hmk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm8_err_2b54 e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x2b50 (by decide)
    sym_steps to 0x2b50; sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2b54 e _ u r dstRk dstMk pa sa hp herr hcs1 rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

theorem arm8_err_2b2c (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator)
    (dstRk dstMk : BitVec 64) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2b2c#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine open_cloned_in m dstRk a.rootKey (by sep_frame; exact Entails.rfl) fun _hdst_ne hrk63 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx22, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm8_err_2b40 e _ u r a dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [PStack, PostErrStack]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x2b3c (by decide)
    sym_steps to 0x2b3c; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2b40 e _ u r a dstRk dstMk pa sa hp herr hcs1
        rfl rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2ab0 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2ab0#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he8_bnd : (sp0 + 0xe8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x24 := r.ptrCt1, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx24, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2ab4; sym_branch hcond
  · exact jump_join (arm8_err_2b70 e _ u r dstRk dstMk pa sa hp (cbnz_ne_zero hcond) herr
        (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · rw [iteBuf_zero m r.ptrEk u.ek (cbnz_zero_of_lt hp.vek.hc63 hcond)]; simp only [emp_sepConj]
    sym_steps to 0x2b7c
    exact jump_join (arm8_err_2b7c e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2a9c (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (dstRk dstMk : BitVec 64)
    (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a9c#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have he0_bnd : (sp0 + 0xe0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2aa0; sym_branch hcond
  · rw [iteBuf_zero m r.ptrEs u.es (cbz_zero_of_lt hp.ves.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_2ab0 e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · have hc_ne : r.capEs ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.ves.hne; have _hven := e.hpl.ven_states_from_pb 0x2aac (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrEs u.es hp.ves hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x2aac; sym_call (dealloc_no_refund_ok deps r.ptrEs r.capEs pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2ab0 e _ u r dstRk dstMk pa sa hp herr hcs1 rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

private theorem arm8_err_2a88 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator)
    (dstRk dstMk : BitVec 64) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx24 : rb.x24 = r.ptrCt1) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
    (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a88#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hd0_bnd : (sp0 + 0xd0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine open_cloned_in m dstMk a.macKey (by sep_frame; exact Entails.rfl) fun _hdst_ne hmk63 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x24 := r.ptrCt1, x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x2a8c; sym_branch hcond
  · simp only [cbz_zero_of_lt hmk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm8_err_2a9c e _ u r dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x2a98 (by decide)
    sym_steps to 0x2a98; sym_call (dealloc_no_refund_ok deps dstMk a.macKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2a9c e _ u r dstRk dstMk pa sa hp herr hcs1 rfl rfl rfl rfl rfl hpa hsa)
      (by dsimp only [PStack, PostErrStack]; sep_perm)

theorem arm8_err_2a74 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator)
    (dstRk dstMk : BitVec 64) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx21 : rb.x21 = BitVec.ofNat 64 a.macKey.length)
    (hx22 : rb.x22 = BitVec.ofNat 64 a.rootKey.length) (hx24 : rb.x24 = r.ptrCt1)
    (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs) (hx27 : rb.x27 = BitVec.ofNat 64 r.capEk)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2a74#64)
      (ctx ∗ regsOwn rb ∗ PStack deps rb0 pbPtr sretPtr u r dstRk dstMk ∗ ClonedVecBuf m dstRk a.rootKey ∗
        ClonedVecBuf m dstMk a.macKey ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PStack, PostErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hf0_bnd : (sp0 + 0xf0#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  refine open_cloned_in m dstRk a.rootKey (by sep_frame; exact Entails.rfl) fun _hdst_ne hrk63 => ?_
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x21 := BitVec.ofNat 64 a.macKey.length,
        x22 := BitVec.ofNat 64 a.rootKey.length, x24 := r.ptrCt1,
        x26 := BitVec.ofNat 64 r.capEs, x27 := BitVec.ofNat 64 r.capEk } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx21, hx22, hx24, hx26, hx27]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_branch hcond
  · simp only [cbz_zero_of_lt hrk63 hcond, ↓reduceIte, emp_sepConj]
    exact jump_join (arm8_err_2a88 e _ u r a dstRk dstMk pa sa hp herr (csStatesFrame_step hcsF _)
        rfl rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [PStack, PostErrStack]; sep_perm)
  · simp only [cbz_ne_zero hcond, ↓reduceIte]
    have _hven := e.hpl.ven_states_from_pb 0x2a84 (by decide)
    sym_steps to 0x2a84; sym_call (dealloc_no_refund_ok deps dstRk a.rootKey.length pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_2a88 e _ u r a dstRk dstMk pa sa hp herr hcs1
        rfl rfl rfl rfl rfl rfl hpa hsa) (by dsimp only [PStack, PostErrStack]; sep_perm)

end Arm8PostErr

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8c
