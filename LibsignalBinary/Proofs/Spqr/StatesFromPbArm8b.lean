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
import LibsignalBinary.Proofs.Spqr.StatesFromPbReloc
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 8 Part B: Pre-Auth Error Cleanups (`StatesFromPbArm8b`)

Proves `0x1048`/`0x1044`/`0x0878` and pre-auth error cleanups (`0x2908`, `0x080c..0x0878`) for
jump-table Arm `8` (`ekReceivedCt1Sampled`) in `LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm8b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepConj_mono_right sepExists_intro
  sepExists_sepConj_left sepExists_sepConj_right pure_sepConj_intro_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State States pbToProtoPolyEncoder
  spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoPolyEncoderOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec_frameX16 dropGlueSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (reaches_bupd_in reaches_rw_in
  reaches_merge_uninit_in forget_optNiche_none reclaim_ite_buf cbz_zero_of_lt cbz_ne_zero
  cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesFromPbPhysNeed statesFromPbSlotsNeed
  statesSubStackNeed CsStatesFrame StatesCalleeSavedSlots csStatesFrame_step
  csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (ProtoPolyEncHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm8a (OptEncHeap repack_optPolyEnc_some VecProps
  IteBuf OptAuthHeap UcRaw UcRawProps forget_ucSlots repack_ucSlots_none Arm8Env Arm8Goal
  arm8_err_1060)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpec_frameX16 dropGlueSpec_frameX30

abbrev PreErrStack (rb0 : MachineRegs) (sretPtr pbPtr wEnc : BitVec 64)
    (src48 : List (BitVec 8)) (subSN : Nat) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 subSN ∗ ptsToUninit sretPtr 0x3a0 ∗
    ptsToUninit sp0 0x390 ∗ ptsToUninit (sp0 + 0x410#64) 0x1f0 ∗
    ptsToU64 (sp0 + 0x600#64) .full wEnc ∗ ptsTo (sp0 + 0x608#64) .full src48 ∗
    ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ ptsToUninit pbPtr 0xe0

abbrev Err600 {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (rb0 : MachineRegs) (pbPtr sretPtr : BitVec 64) (v : V1State.Chunked.EkReceivedCt1Sampled)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) : SepProp :=
  let sp0 := rb0.sp - 0x980#64
  StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit sp0 0x600 ∗
    ptsToU64 (sp0 + 0x600#64) .full wEnc ∗ ptsTo (sp0 + 0x608#64) .full src48 ∗
    ptsToUninit (sp0 + 0x638#64) 0x2d8 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
    StatesCalleeSavedSlots rb0 sp0 ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ ptsToUninit pbPtr 0xe0

private theorem iteBuf_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (h0 : cap = 0) : IteBuf m ptr bs cap = emp := by
  simp [IteBuf, h0]

private theorem reclaim_ite_ne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8)) {cap : Nat}
    (vp : VecProps ptr bs cap) (hne : cap ≠ 0) :
    IteBuf m ptr bs cap ⊢ |==> (ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  simpa [IteBuf, hne] using reclaim_ite_buf m ptr bs cap vp.hle (by have := vp.hc63; omega)

section Arm8PreErr

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop}
  {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
  {pb : V1State} {v : V1State.Chunked.EkReceivedCt1Sampled} {pa0 sa0 : Nat}

/-! ## 1. `0x1048`, `0x1044`, & `0x0878` Shared Error Exits -/

theorem arm8_err_1048 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = 0#64)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1048#64)
      (ctx ∗ regsOwn rb ∗ Err600 deps rb0 pbPtr sretPtr v wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [Err600]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h600_bnd : (sp0 + 0x600#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x20 := 0#64 } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx20]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hsnd : v.sendingCt1 with _ | epb
  · dsimp only [OptEncHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜wEnc = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hwEnc => ?_)
    subst hwEnc; sym_steps to 0x1060
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x600#64) vecNoneNicheWord src48 0x38 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x600 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x638 0x2d8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm8_err_1060 e _ pa sa herr (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa) (by sep_perm)
  · have hpack := repack_optPolyEnc_some m.Block ((rb0.sp - 0x980#64) + 0x600#64) epb wEnc src48 h600_bnd h48
    dsimp only [OptEncHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun cap0 => Reaches.mono_pre
      (show _ ⊢ ⌜cap0 < 2 ^ 63 ∧ wEnc = BitVec.ofNat 64 cap0⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨hc0, hwEnc⟩ => ?_)
    subst hwEnc
    have hsn : deps.dropProtoEncSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
    have _hven := e.hpl.ven_states_from_pb 0x105c (by decide)
    sym_steps to 0x1050; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 hc0 ((cmn_minus1_beq_iff _).mp hcond)
    · have hpack0 : (ptsToU64 ((rb0.sp - 0x980#64) + 0x600#64) .full (BitVec.ofNat 64 cap0) ∗
          ptsTo ((rb0.sp - 0x980#64) + 0x608#64) .full src48 ∗
          ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44)) ⊢
          ProtoPolyEncoderOwn m.Block ((rb0.sp - 0x980#64) + 0x600#64) .full (pbToProtoPolyEncoder epb) := by
        refine Entails.trans ?_ hpack; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        refine sepConj_mono_right _ (sepConj_mono_right _ ?_); dsimp only [OptEncHeap]
        refine Entails.trans ?_ (sepExists_intro _ cap0)
        exact pure_sepConj_intro_left ⟨hc0, rfl⟩ Entails.rfl
      refine reaches_rw_in hpack0 (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x105c
      sym_call (deps.drop_proto_poly_enc_ok ((rb0.sp - 0x980#64) + 0x600#64) (pbToProtoPolyEncoder epb) pa sa)
      have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun physAfter => Reaches.mono_pre
        (show _ ⊢ ⌜pa ≤ physAfter⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x600 0x38 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x638 0x2d8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact jump_join (arm8_err_1060 e _ physAfter sa herr hcs1 rfl rfl rfl (by omega) hsa) (by sep_perm)

theorem arm8_err_1044 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1044#64)
      (ctx ∗ regsOwn rb ∗ Err600 deps rb0 pbPtr sretPtr v wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [Err600]; have hcode := e.hcode
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1048
  exact jump_join (arm8_err_1048 e _ wEnc src48 pa sa herr h48 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
    (by dsimp only [Err600]; sep_perm)

theorem arm8_err_0878 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0878#64)
      (ctx ∗ regsOwn rb ∗ Err600 deps rb0 pbPtr sretPtr v wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [Err600]; have hcode := e.hcode
  have hrb : rb = { rb with sp := rb0.sp - 0x980#64, x19 := sretPtr } := by
    cases rb; dsimp only at *; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  sym_steps to 0x1048
  exact jump_join (arm8_err_1048 e _ wEnc src48 pa sa herr h48 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
    (by dsimp only [Err600]; sep_perm)

/-! ## 2. Pre-Auth Error Cleanups (`0x2908`, `0x080c..0x0878`) -/

theorem arm8_err_2908 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat)
    (hp : UcRawProps u r) (hnone : u.auth = none)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x2908#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h390_bnd : (sp0 + 0x390#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.dropPbCt1EkSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := e.hpl.ven_states_from_pb 0x290c (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by cases rb; dsimp only [sp0] at *; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  dsimp only [UcRaw.Heap, sp0] at *
  conv in OptAuthHeap _ _ _ _ _ _ _ _ => rw [hnone]
  dsimp only [OptAuthHeap]
  refine Reaches.mono_pre (show _ ⊢ ⌜r.w0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun hw0 => ?_)
  have hpack := repack_ucSlots_none m ((rb0.sp - 0x980#64) + 0x390#64) u r h390_bnd hp hnone hw0
  have hpack' : (r.Slots ((rb0.sp - 0x980#64) + 0x390#64) u ∗
      IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
      IteBuf m r.ptrCt1 u.ct1 r.capCt1) ⊢
      ProtoPBDefs.UnchunkedCt1SentEkReceivedPBOwn m.Block ((rb0.sp - 0x980#64) + 0x390#64) .full u := by
    have hp0 : emp ⊢ (⌜r.w0 = vecNoneNicheWord⌝ : SepProp) := Carbon.pure_intro hw0
    refine Entails.trans ?_ hpack; dsimp only [UcRaw.Heap, OptAuthHeap]; rw [hnone]; dsimp only
    sep_rw [← Carbon.sepConj_emp (IteBuf m r.ptrCt1 u.ct1 r.capCt1)]; sep_rw [hp0]; sep_perm
  refine reaches_rw_in hpack' (by sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x290c; sym_call (deps.drop_pb_ct1_ek_ok ((rb0.sp - 0x980#64) + 0x390#64) u pa sa)
  have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun physAfter => Reaches.mono_pre
    (show _ ⊢ ⌜pa ≤ physAfter⌝ ∗ _ by sep_frame; exact Entails.rfl)
    (Reaches.pure_left fun _ => ?_)
  sym_steps to 0x0878
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x410 0x1f0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact jump_join (arm8_err_0878 e _ wEnc src48 physAfter sa herr h48 (csStatesFrame_step hcs1 _)
      rfl rfl (by omega) hsa) (by dsimp only [Err600]; sep_perm)

private theorem arm8_err_0864 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0864#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
        OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h390_bnd : (sp0 + 0x390#64).toNat + 0x80 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have h3c0_bnd : (sp0 + 0x3c0#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by cases rb; dsimp only [sp0] at *; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  have hfg := forget_ucSlots ((rb0.sp - 0x980#64) + 0x390#64) h390_bnd u r
  dsimp only [UcRaw.Slots] at hfg; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hfg
  sym_steps to 0x0868; sym_branch hcond
  · rw [iteBuf_zero m r.ptrCt1 u.ct1 (cbz_zero_of_lt hp.vct1.hc63 hcond)]; simp only [emp_sepConj]
    refine reaches_bupd_in hfg (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x410 0x1f0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm8_err_0878 e _ wEnc src48 pa sa herr h48 (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [Err600]; sep_perm)
  · have hc_ne : r.capCt1 ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.vct1.hne; have _hven := e.hpl.ven_states_from_pb 0x0874 (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrCt1 u.ct1 hp.vct1 hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0874; sym_call (dealloc_no_refund_ok deps r.ptrCt1 r.capCt1 pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    refine reaches_bupd_in hfg (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 0x80 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x410 0x1f0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm8_err_0878 e _ wEnc src48 pa sa herr h48 hcs1 rfl rfl hpa hsa)
      (by dsimp only [Err600]; sep_perm)

private theorem arm8_err_0850 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0850#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h3a8_bnd : (sp0 + 0x3a8#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr } := by cases rb; dsimp only [sp0] at *; rw [hsp, hx19]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x0854; sym_branch hcond
  · rw [iteBuf_zero m r.ptrEk u.ek (cbz_zero_of_lt hp.vek.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_0864 e _ u r wEnc src48 pa sa hp herr h48 (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
  · have hc_ne : r.capEk ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.vek.hne; have _hven := e.hpl.ven_states_from_pb 0x0860 (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrEk u.ek hp.vek hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0860; sym_call (dealloc_no_refund_ok deps r.ptrEk r.capEk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_0864 e _ u r wEnc src48 pa sa hp herr h48 hcs1 rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

private theorem arm8_err_083c (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x083c#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ IteBuf m r.ptrEs u.es r.capEs ∗ IteBuf m r.ptrEk u.ek r.capEk ∗
        IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h398_bnd : (sp0 + 0x398#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x26 := BitVec.ofNat 64 r.capEs } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx26]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x083c; sym_branch hcond
  · rw [iteBuf_zero m r.ptrEs u.es (cbz_zero_of_lt hp.ves.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_0850 e _ u r wEnc src48 pa sa hp herr h48 (csStatesFrame_step hcsF _) rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)
  · have hc_ne : r.capEs ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := hp.ves.hne; have _hven := e.hpl.ven_states_from_pb 0x084c (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.ptrEs u.es hp.ves hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x084c; sym_call (dealloc_no_refund_ok deps r.ptrEs r.capEs pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_0850 e _ u r wEnc src48 pa sa hp herr h48 hcs1 rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_perm)

private theorem arm8_err_0828 (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw) (a : ProtoAuthenticator)
    (capMk : Nat) (vmk : VecProps r.w4 a.macKey capMk) (hw3 : r.w3 = BitVec.ofNat 64 capMk)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0828#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ IteBuf m r.w4 a.macKey capMk ∗ IteBuf m r.ptrEs u.es r.capEs ∗
        IteBuf m r.ptrEk u.ek r.capEk ∗ IteBuf m r.ptrCt1 u.ct1 r.capCt1 ∗
        OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack, UcRaw.Slots]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h3f0_bnd : (sp0 + 0x3f0#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x26 := BitVec.ofNat 64 r.capEs } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx26]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x082c; sym_branch hcond
  · rw [iteBuf_zero m r.w4 a.macKey (cbz_zero_of_lt vmk.hc63 hcond)]; simp only [emp_sepConj]
    exact jump_join (arm8_err_083c e _ u r wEnc src48 pa sa hp herr h48 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]; sep_perm)
  · have hc_ne : capMk ≠ 0 := cbz_ne_zero hcond
    have _hp_ne := vmk.hne; have _hven := e.hpl.ven_states_from_pb 0x0838 (by decide)
    refine reaches_bupd_in (reclaim_ite_ne m r.w4 a.macKey vmk hc_ne) (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x0838; sym_call (dealloc_no_refund_ok deps r.w4 capMk pa sa)
    have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
    exact jump_join (arm8_err_083c e _ u r wEnc src48 pa sa hp herr h48 hcs1 rfl rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw3]; sep_perm)

theorem arm8_err_080c (e : Arm8Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (u : V1State.Unchunked.Ct1SentEkReceived) (r : UcRaw)
    (wEnc : BitVec 64) (src48 : List (BitVec 8)) (pa sa : Nat) (hp : UcRawProps u r)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (h48 : src48.length = 48) (hcsF : CsStatesFrame rb0 rb)
    (hsp : rb.sp = rb0.sp - 0x980#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = BitVec.ofNat 64 r.capEs)
    (hpa : pa0 - statesFromPbPhysNeed deps pb ≤ pa) (hsa : sa0 - statesFromPbSlotsNeed deps pb ≤ sa) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x080c#64)
      (ctx ∗ regsOwn rb ∗ PreErrStack rb0 sretPtr pbPtr wEnc src48 (statesSubStackNeed deps) ∗
        r.Slots (sp0 + 0x390#64) u ∗ r.Heap m u ∗ OptEncHeap m.Block v.sendingCt1 wEnc src48 ∗ m.Heap pa sa)
      (Arm8Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [PreErrStack, UcRaw.Slots, UcRaw.Heap]; let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have h3d8_bnd : (sp0 + 0x3d8#64).toNat + 16 ≤ 2 ^ 64 := add_ofNat_bound e.hb.sp0_bound (by decide)
  have hsn : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hrb : rb =
      { rb with sp := sp0, x19 := sretPtr, x26 := BitVec.ofNat 64 r.capEs } := by
    cases rb; dsimp only [sp0] at *; rw [hsp, hx19, hx26]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases hauth : u.auth with _ | a
  · dsimp only [OptAuthHeap]
    refine Reaches.mono_pre (show _ ⊢ ⌜r.w0 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw0 => ?_)
    rw [hw0]; sym_steps to 0x083c
    exact jump_join (arm8_err_083c e _ u r wEnc src48 pa sa hp herr h48 (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
      (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; sep_perm)
  · dsimp only [OptAuthHeap]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capRk => Reaches.exists_left fun capMk => Reaches.mono_pre
      (show _ ⊢ ⌜VecProps r.w1 a.rootKey capRk ∧ VecProps r.w4 a.macKey capMk ∧
          r.w0 = BitVec.ofNat 64 capRk ∧ r.w2 = BitVec.ofNat 64 a.rootKey.length ∧
          r.w3 = BitVec.ofNat 64 capMk ∧ r.w5 = BitVec.ofNat 64 a.macKey.length⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨vrk, vmk, hw0, _, hw3, _⟩ => ?_)
    rw [hw0]; sym_steps to 0x0814; sym_branch hcond
    · exfalso; exact ofNat64_ne_nicheMinus1 vrk.hc63 ((cmn_minus1_beq_iff _).mp hcond)
    · sym_branch hcond2
      · rw [iteBuf_zero m r.w1 a.rootKey (cbz_zero_of_lt vrk.hc63 hcond2)]; simp only [emp_sepConj]
        exact jump_join (arm8_err_0828 e _ u r a capMk vmk hw3 wEnc src48 pa sa hp herr h48
            (csStatesFrame_step hcsF _) rfl rfl rfl hpa hsa)
          (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; sep_perm)
      · have hc_ne : capRk ≠ 0 := cbz_ne_zero hcond2
        have _hp_ne := vrk.hne; have _hven := e.hpl.ven_states_from_pb 0x0824 (by decide)
        refine reaches_bupd_in (reclaim_ite_ne m r.w1 a.rootKey vrk hc_ne) (by sep_frame; exact Entails.rfl) ?_
        sym_steps to 0x0824; sym_call (dealloc_no_refund_ok deps r.w1 capRk pa sa)
        have hcs1 := csStatesFrame_after_call (csStatesFrame_step hcsF _) ‹CalleeSavedPreserved _ _›
        exact jump_join (arm8_err_0828 e _ u r a capMk vmk hw3 wEnc src48 pa sa hp herr h48 hcs1 rfl rfl rfl hpa hsa)
          (by dsimp only [PreErrStack, UcRaw.Slots]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, hw0]; sep_perm)

end Arm8PreErr

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm8b
