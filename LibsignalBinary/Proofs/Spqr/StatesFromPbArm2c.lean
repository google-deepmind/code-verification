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
public import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `States::from_pb` Arm 2 Part C: Early Error Cleanups (`StatesFromPbArm2c`)

Proves early `msgDecode` cleanup (`0x023c..0x0290 -> 0x1144`) and `EkSent` validation error drops
(`0x11f8..0x1240 -> 0x219c..0x2290 -> 0x1144`) for jump-table Arm `2` (`headerSent`) in
`LibsignalBinary`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbArm2c

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU64
  ptsToUninit regsOwn StackBelow Reaches emp_sepConj sepExists_sepConj_left sepExists_sepConj_right
  ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (ProtoAuthenticator V1State States spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Spqr.Defs (vecNoneNicheWord ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (OptProtoAuthenticatorOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentPBOwn)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (statesFromPbAtom SpqrStatesFromPbDeps
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_ok
  forget_vec_hdr24 spqrByteVecOwn_to_dropVecSlot add_ofNat_bound ofNat64_ne_nicheMinus1)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUtil (pure_sepConj_eq_exists reaches_bupd_in
  reaches_merge_uninit_in open_dropVecSlot_in forget_u64 forget_optNiche_none
  cbz_zero_of_lt cbz_ne_zero cmn_minus1_beq_iff jump_join)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (statesSubStackNeed CsStatesFrame
  StatesCalleeSavedSlots csStatesFrame_step csStatesFrame_after_call)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (materialize_u64_in)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2a (OptEncHeap OptDecHeap Arm2Env Arm2Goal)
open LibsignalBinary.Proofs.Spqr.StatesFromPbArm2b (arm2_err_1144)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. `msgDecode` Error Cleanup (`0x023c..0x0290 -> 0x1144`) -/

private theorem arm2_err_0278 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (ptrDk wLenDk wEnc0 w22 : BitVec 64) (capDk : Nat) (src48 src32 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (hcDk63 : capDk < 2 ^ 63) (hptrDk_ne : ptrDk ≠ 0#64)
    (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 capDk) (hx22 : rb.x22 = w22) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0278#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x390 ∗ ptsToU64 (sp0 + 0x390#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToU64 (sp0 + 0x398#64) .full ptrDk ∗ ptsToU64 (sp0 + 0x3a0#64) .full wLenDk ∗
        ptsToUninit (sp0 + 0x3a8#64) 0x38 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound
  have h390_24 : (sp0 + 0x390#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven := e.hpl.ven_states_from_pb 0x0288 (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x20 := BitVec.ofNat 64 capDk, x22 := w22 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx22 ⊢; rw [hsp, hx19, hx20, hx22]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x0278; sym_branch hbr
  · have hc0 : capDk = 0 := cbz_zero_of_lt hcDk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x1144
    refine reaches_bupd_in (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) 0#64 ptrDk wLenDk h390_24)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 24 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x3a8 0x38 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .msgDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inr ⟨rfl, rfl⟩) h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · have hc_ne : capDk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    sym_steps to 0x0288
    sym_call (dealloc_no_refund_ok deps ptrDk capDk pa0 sa0)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    sym_steps to 0x1144
    refine reaches_bupd_in
      (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x390#64) (BitVec.ofNat 64 capDk) ptrDk wLenDk h390_24)
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 24 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x3a8 0x38 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .msgDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inr ⟨rfl, rfl⟩) h48 h32
        (csStatesFrame_step (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) _)
        rfl rfl rfl (by omega) (by omega))
      (by sep_perm)

theorem arm2_err_023c {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (wEnc0 w22 : BitVec 64) (src48 src32 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode))
    (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x023c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0x390 ∗ OptUnchunkedEkSentPBOwn m.Block (sp0 + 0x390#64) .full v.uc ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only [OptUnchunkedEkSentPBOwn]
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven60 := e.hpl.ven_states_from_pb 0x0260 (by decide)
  have _hven74 := e.hpl.ven_states_from_pb 0x0274 (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := w22 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 ⊢; rw [hsp, hx19, hx22]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases huc : v.uc with _ | u
  · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun tail72 => Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x50 ≤ 2 ^ 64 ∧ tail72.length = 72⌝ ∗ _
        by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun ⟨_, ht72⟩ => ?_)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x1144
    refine reaches_bupd_in
      (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x390#64) vecNoneNicheWord tail72 0x50 (by decide) (by omega))
      (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x390 0x50 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .msgDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inr ⟨rfl, rfl⟩) h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · dsimp only [UnchunkedEkSentPBOwn, OptProtoAuthenticatorOwn]
    refine Reaches.mono_pre
      (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x390#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun _ => ?_)
    refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m ((rb0.sp - 0x980#64) + 0x390#64) u.dk)
      (by sep_frame; exact Entails.rfl) ?_
    refine open_dropVecSlot_in m ((rb0.sp - 0x980#64) + 0x390#64) (by sep_frame; exact Entails.rfl)
      fun capDk ptrDk wLenDk _ hcDk63 hptrDk_ne _ => ?_
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rcases hauth : u.auth with _ | a
    · simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tail40 => Reaches.mono_pre
        (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x3a8#64).toNat + 0x30 ≤ 2 ^ 64 ∧ tail40.length = 40⌝ ∗ _
          by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun ⟨_, ht40⟩ => ?_)
      sym_steps to 0x0244; sym_branch hc1
      · exfalso; exact ofNat64_ne_nicheMinus1 hcDk63 ((cmn_minus1_beq_iff _).mp hc1)
      · sym_steps to 0x0278
        refine reaches_bupd_in
          (forget_optNiche_none ((rb0.sp - 0x980#64) + 0x3a8#64) vecNoneNicheWord tail40 0x30 (by decide) (by omega))
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x3a8#64) 0x30 8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm2_err_0278 e _ ptrDk wLenDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
            h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl rfl)
          (by sep_perm)
    · dsimp only [ProtoAuthenticatorOwn]
      refine Reaches.mono_pre
        (show _ ⊢ ⌜((rb0.sp - 0x980#64) + 0x3a8#64).toNat + 48 ≤ 2 ^ 64⌝ ∗ _ by sep_frame; exact Entails.rfl)
        (Reaches.pure_left fun _ => ?_)
      refine reaches_bupd_in (spqrByteVecOwn_to_dropVecSlot m ((rb0.sp - 0x980#64) + 0x3a8#64) a.rootKey)
        (by sep_frame; exact Entails.rfl) ?_
      refine open_dropVecSlot_in m ((rb0.sp - 0x980#64) + 0x3a8#64) (by sep_frame; exact Entails.rfl)
        fun capRk ptrRk wLenRk h3a8_24 hcRk63 hptrRk_ne _ => ?_
      refine reaches_bupd_in
        (spqrByteVecOwn_to_dropVecSlot m (((rb0.sp - 0x980#64) + 0x3a8#64) + 24#64) a.macKey)
        (by sep_frame; exact Entails.rfl) ?_
      refine open_dropVecSlot_in m (((rb0.sp - 0x980#64) + 0x3a8#64) + 24#64) (by sep_frame; exact Entails.rfl)
        fun capMk ptrMk wLenMk h3c0_24 hcMk63 hptrMk_ne _ => ?_
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h3c0_24 ⊢
      suffices h0264 : ∀ rbM : MachineRegs,
          CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
          rbM.x19 = sretPtr → rbM.x20 = BitVec.ofNat 64 capDk → rbM.x22 = w22 →
          Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x0264#64)
            (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
              ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0x390 ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x390#64) .full (BitVec.ofNat 64 capDk) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x398#64) .full ptrDk ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3a0#64) .full wLenDk ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x3a8#64) 24 ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3c0#64) .full (BitVec.ofNat 64 capMk) ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3c8#64) .full ptrMk ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3d0#64) .full wLenMk ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3d8#64) .full u.epoch ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x3e0#64) .full wEnc0 ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x3e8#64) .full src48 ∗
              ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
              ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x440#64) 0x4d0 ∗
              ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
              StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
              (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
              (if capMk = 0 then emp else ptsToUninit ptrMk capMk ∗ m.Block ptrMk capMk) ∗
              OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
              ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
            (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
        sym_steps to 0x0244; sym_branch hc1
        · exfalso; exact ofNat64_ne_nicheMinus1 hcDk63 ((cmn_minus1_beq_iff _).mp hc1)
        · sym_steps to 0x0250; sym_branch hc2
          · exfalso; exact ofNat64_ne_nicheMinus1 hcRk63 ((cmn_minus1_beq_iff _).mp hc2)
          · sym_branch hc3
            · have hcRk0 : capRk = 0 := cbz_zero_of_lt hcRk63 hc3
              subst hcRk0; simp only [↓reduceIte, emp_sepConj]
              refine reaches_bupd_in
                (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3a8#64) 0#64 ptrRk wLenRk h3a8_24)
                (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
              exact jump_join (h0264 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl) (by sep_perm)
            · have hcRk_ne : capRk ≠ 0 := cbz_ne_zero hc3
              simp only [hcRk_ne, ↓reduceIte]
              sym_steps to 0x0260
              sym_call (dealloc_no_refund_ok deps ptrRk capRk pa0 sa0)
              have hcs_d := ‹CalleeSavedPreserved _ _›
              refine reaches_bupd_in
                (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3a8#64) (BitVec.ofNat 64 capRk) ptrRk wLenRk h3a8_24)
                (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
              exact jump_join (h0264 _ (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d)
                  rfl rfl rfl rfl)
                (by sep_perm)
      intro rbM hcsM hspM hx19M hx20M hx22M
      have hrbM : rbM =
          { rbM with sp := rb0.sp - 0x980#64, x19 := sretPtr, x20 := BitVec.ofNat 64 capDk, x22 := w22 } := by
        cases rbM; subst hspM hx19M hx20M hx22M; rfl
      conv in regsOwn _ => rw [hrbM]
      sym_steps to 0x0268; sym_branch hc4
      · have hcMk0 : capMk = 0 := cbz_zero_of_lt hcMk63 hc4
        subst hcMk0; simp only [↓reduceIte, emp_sepConj]
        refine reaches_bupd_in
          (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3c0#64) 0#64 ptrMk wLenMk h3c0_24)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x3a8#64) 24 24 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x3a8#64) 0x30 8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm2_err_0278 e _ ptrDk wLenDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
            h48 h32 (csStatesFrame_step hcsM _) rfl rfl rfl rfl)
          (by sep_perm)
      · have hcMk_ne : capMk ≠ 0 := cbz_ne_zero hc4
        simp only [hcMk_ne, ↓reduceIte]
        sym_steps to 0x0274
        sym_call (dealloc_no_refund_ok deps ptrMk capMk pa0 sa0)
        have hcs_d := ‹CalleeSavedPreserved _ _›
        refine reaches_bupd_in
          (forget_vec_hdr24 ((rb0.sp - 0x980#64) + 0x3c0#64) (BitVec.ofNat 64 capMk) ptrMk wLenMk h3c0_24)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x3d8#64) u.epoch)
          (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x3a8#64) 24 24 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit_in ((rb0.sp - 0x980#64) + 0x3a8#64) 0x30 8 (by decide)
          (by simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        exact jump_join (arm2_err_0278 e _ ptrDk wLenDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
            h48 h32 (csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_d) rfl rfl rfl rfl)
          (by sep_perm)

/-! ## 2. `EkSent` Validation Error Drops (`0x11f8..0x1240 -> 0x219c..0x2290 -> 0x1144`) -/

theorem arm2_err_1228 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (ptrDk wEnc0 w22 : BitVec 64) (capDk : Nat) (src48 src32 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcDk63 : capDk < 2 ^ 63) (hptrDk_ne : ptrDk ≠ 0#64)
    (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx22 : rb.x22 = w22)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1228#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16; have hsp0_bnd := e.hb.sp0_bound
  have hc8_bnd : (sp0 + 0xc8#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h918_bnd : (sp0 + 0x918#64).toNat + 8 ≤ 2 ^ 64 := add_ofNat_bound hsp0_bnd (by decide)
  have h920_sub : (sp0 + 0x920#64) - 8#64 = sp0 + 0x918#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hvena8 := e.hpl.ven_states_from_pb 0x21a8 (by decide)
  have hrb : rb = { rb with sp := sp0, x19 := sretPtr, x22 := w22, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx22 hx29 ⊢; rw [hsp, hx19, hx22, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  sym_steps to 0x1230; sym_branch hbr
  · have hc0 : capDk = 0 := cbz_zero_of_lt hcDk63 hbr
    subst hc0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x1144
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe0#64) ptrDk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) 0#64)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe0 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 0x10 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x100 0x2e0 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .stateDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inl ⟨rfl, rfl⟩) h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl (by omega) (by omega))
      (by sep_perm)
  · have hc_ne : capDk ≠ 0 := cbz_ne_zero hbr
    simp only [hc_ne, ↓reduceIte]
    rw [ptsToUninit_add (addr := rb0.sp - 0x980#64) (m := 0xc8) (n := 0x18) (by decide),
      ptsToUninit_add (addr := (rb0.sp - 0x980#64) + 0xc8#64) (m := 8) (n := 0x10) (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sym_steps to 0x21a8
    sym_call (dealloc_no_refund_ok deps ptrDk capDk pa0 sa0)
    have hcs_d := ‹CalleeSavedPreserved _ _›
    refine materialize_u64_in ((rb0.sp - 0x980#64) + 0x918#64) (by sep_frame; exact Entails.rfl) fun w918 => ?_
    sym_steps to 0x1144
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0x918#64) w918)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xc8#64) vecNoneNicheWord)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xe0#64) ptrDk)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_bupd_in (forget_u64 ((rb0.sp - 0x980#64) + 0xf8#64) (BitVec.ofNat 64 capDk))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xc8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xd0 0x10 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe0 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xe8 0x10 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0xf8 8 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit_in (rb0.sp - 0x980#64) 0x100 0x2e0 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    exact jump_join (arm2_err_1144 e _ .stateDecode wEnc0 w22 src48 src32 pa0 sa0 herr
        (Or.inl ⟨rfl, rfl⟩) h48 h32
        (csStatesFrame_step (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d) _)
        rfl rfl rfl (by omega) (by omega))
      (by sep_perm)

theorem arm2_err_11f8 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {deps : SpqrStatesFromPbDeps F onExit pl ctx m} {rb0 : MachineRegs} {pbPtr sretPtr : BitVec 64}
    {pb : V1State} {v : V1State.Chunked.HeaderSent} {pa0 sa0 : Nat}
    (e : Arm2Env deps rb0 pbPtr sretPtr pb v pa0 sa0) (rb : MachineRegs)
    (ptrDk w26 w20 w24 w25 wEnc0 w22 : BitVec 64) (capDk : Nat) (src48 src32 : List (BitVec 8))
    (optAuth : Option ProtoAuthenticator)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode))
    (hcDk63 : capDk < 2 ^ 63) (hptrDk_ne : ptrDk ≠ 0#64)
    (h48 : src48.length = 48) (h32 : src32.length = 32)
    (hcsF : CsStatesFrame rb0 rb) (hsp : rb.sp = rb0.sp - 0x980#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = w20) (hx22 : rb.x22 = w22)
    (hx24 : rb.x24 = w24) (hx25 : rb.x25 = w25) (hx26 : rb.x26 = w26)
    (hx29 : rb.x29 = (rb0.sp - 0x980#64) + 0x920#64) :
    let sp0 := rb0.sp - 0x980#64
    Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x11f8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 (statesSubStackNeed deps) ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToUninit sp0 0xe0 ∗ ptsToU64 (sp0 + 0xe0#64) .full ptrDk ∗
        ptsToUninit (sp0 + 0xe8#64) 0x10 ∗ ptsToU64 (sp0 + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
        ptsToUninit (sp0 + 0x100#64) 0x2e0 ∗
        ptsToU64 (sp0 + 0x3e0#64) .full wEnc0 ∗ ptsTo (sp0 + 0x3e8#64) .full src48 ∗
        ptsToU64 (sp0 + 0x418#64) .full w22 ∗ ptsTo (sp0 + 0x420#64) .full src32 ∗
        ptsToUninit (sp0 + 0x440#64) 0x4d0 ∗ ptsToUninit (sp0 + 0x918#64) 8 ∗
        StatesCalleeSavedSlots rb0 sp0 ∗
        (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
        (match optAuth with
         | none => ⌜w26 = vecNoneNicheWord⌝
         | some _ => ∃ₛ capRk capMk : Nat,
             ⌜capRk < 2 ^ 63 ∧ w26 = BitVec.ofNat 64 capRk ∧ w20 ≠ 0#64 ∧
               capMk < 2 ^ 63 ∧ w24 = BitVec.ofNat 64 capMk ∧ w25 ≠ 0#64⌝ ∗
             (if capRk = 0 then emp else ptsToUninit w20 capRk ∗ m.Block w20 capRk) ∗
             (if capMk = 0 then emp else ptsToUninit w25 capMk ∗ m.Block w25 capMk)) ∗
        OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
        ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
      (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) := by
  dsimp only
  let sp0 := rb0.sp - 0x980#64
  have hcode := e.hcode; have hsp0_16 := e.hb.sp0_align16
  have hsub : deps.deallocSN ≤ statesSubStackNeed deps := by unfold statesSubStackNeed; omega
  have _hven10 := e.hpl.ven_states_from_pb 0x1210 (by decide)
  have _hven24 := e.hpl.ven_states_from_pb 0x1224 (by decide)
  have hrb : rb =
      { rb with
        sp := sp0, x19 := sretPtr, x20 := w20, x22 := w22, x24 := w24,
        x25 := w25, x26 := w26, x29 := sp0 + 0x920#64 } := by
    cases rb; dsimp only [sp0] at hsp hx19 hx20 hx22 hx24 hx25 hx26 hx29 ⊢
    rw [hsp, hx19, hx20, hx22, hx24, hx25, hx26, hx29]
  conv in regsOwn _ => rw [hrb]
  dsimp only [sp0] at *
  rcases optAuth with _ | a
  · dsimp only
    refine Reaches.mono_pre (show _ ⊢ ⌜w26 = vecNoneNicheWord⌝ ∗ _ by sep_frame; exact Entails.rfl)
      (Reaches.pure_left fun hw26 => ?_)
    subst hw26; sym_steps to 0x1228
    exact jump_join (arm2_err_1228 e _ ptrDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
        h48 h32 (csStatesFrame_step hcsF _) rfl rfl rfl rfl)
      (by sep_perm)
  · simp only [pure_sepConj_eq_exists, sepExists_sepConj_left, sepExists_sepConj_right]
    refine Reaches.exists_left fun capRk => Reaches.exists_left fun capMk =>
      Reaches.exists_left fun ⟨hcRk63, hw26, hw20_ne, hcMk63, hw24, hw25_ne⟩ => ?_
    subst hw26 hw24
    suffices h1214 : ∀ rbM : MachineRegs,
        CsStatesFrame rb0 rbM → rbM.sp = rb0.sp - 0x980#64 →
        rbM.x19 = sretPtr → rbM.x22 = w22 → rbM.x24 = BitVec.ofNat 64 capMk →
        rbM.x25 = w25 → rbM.x29 = (rb0.sp - 0x980#64) + 0x920#64 →
        Reaches onExit (pl.atomAddr statesFromPbAtom.id + 0x1214#64)
          (ctx ∗ regsOwn rbM ∗ StackBelow (rb0.sp - 0x980#64) (statesSubStackNeed deps) ∗
            ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit (rb0.sp - 0x980#64) 0xe0 ∗
            ptsToU64 ((rb0.sp - 0x980#64) + 0xe0#64) .full ptrDk ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0xe8#64) 0x10 ∗
            ptsToU64 ((rb0.sp - 0x980#64) + 0xf8#64) .full (BitVec.ofNat 64 capDk) ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x100#64) 0x2e0 ∗
            ptsToU64 ((rb0.sp - 0x980#64) + 0x3e0#64) .full wEnc0 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x3e8#64) .full src48 ∗
            ptsToU64 ((rb0.sp - 0x980#64) + 0x418#64) .full w22 ∗
            ptsTo ((rb0.sp - 0x980#64) + 0x420#64) .full src32 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x440#64) 0x4d0 ∗
            ptsToUninit ((rb0.sp - 0x980#64) + 0x918#64) 8 ∗
            StatesCalleeSavedSlots rb0 (rb0.sp - 0x980#64) ∗
            (if capDk = 0 then emp else ptsToUninit ptrDk capDk ∗ m.Block ptrDk capDk) ∗
            (if capMk = 0 then emp else ptsToUninit w25 capMk ∗ m.Block w25 capMk) ∗
            OptEncHeap m.Block v.sendingEk wEnc0 src48 ∗ OptDecHeap m.Block v.receivingCt1 w22 src32 ∗
            ptsToUninit pbPtr 0xe0 ∗ m.Heap pa0 sa0)
          (Arm2Goal deps rb0 pbPtr sretPtr pb pa0 sa0) by
      sym_steps to 0x11fc; sym_branch hc1
      · exfalso; exact ofNat64_ne_nicheMinus1 hcRk63 ((cmn_minus1_beq_iff _).mp hc1)
      · sym_branch hc2
        · have hcRk0 : capRk = 0 := cbz_zero_of_lt hcRk63 hc2
          subst hcRk0; simp only [↓reduceIte, emp_sepConj]
          exact jump_join (h1214 _ (csStatesFrame_step hcsF _) rfl rfl rfl rfl rfl rfl) (by sep_perm)
        · have hcRk_ne : capRk ≠ 0 := cbz_ne_zero hc2
          simp only [hcRk_ne, ↓reduceIte]
          sym_steps to 0x1210
          sym_call (dealloc_no_refund_ok deps w20 capRk pa0 sa0)
          have hcs_d := ‹CalleeSavedPreserved _ _›
          exact jump_join (h1214 _ (csStatesFrame_after_call (csStatesFrame_step hcsF _) hcs_d)
              rfl rfl rfl rfl rfl rfl)
            (by sep_perm)
    intro rbM hcsM hspM hx19M hx22M hx24M hx25M hx29M
    have hrbM : rbM =
        { rbM with
          sp := rb0.sp - 0x980#64, x19 := sretPtr, x22 := w22,
          x24 := BitVec.ofNat 64 capMk, x25 := w25, x29 := (rb0.sp - 0x980#64) + 0x920#64 } := by
      cases rbM; subst hspM hx19M hx22M hx24M hx25M hx29M; rfl
    conv in regsOwn _ => rw [hrbM]
    sym_steps to 0x1214; sym_branch hc3
    · have hcMk0 : capMk = 0 := cbz_zero_of_lt hcMk63 hc3
      subst hcMk0; simp only [↓reduceIte, emp_sepConj]
      exact jump_join (arm2_err_1228 e _ ptrDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
          h48 h32 (csStatesFrame_step hcsM _) rfl rfl rfl rfl)
        (by sep_perm)
    · have hcMk_ne : capMk ≠ 0 := cbz_ne_zero hc3
      simp only [hcMk_ne, ↓reduceIte]
      sym_steps to 0x1224
      sym_call (dealloc_no_refund_ok deps w25 capMk pa0 sa0)
      have hcs_d := ‹CalleeSavedPreserved _ _›
      exact jump_join (arm2_err_1228 e _ ptrDk wEnc0 w22 capDk src48 src32 herr hcDk63 hptrDk_ne
          h48 h32 (csStatesFrame_after_call (csStatesFrame_step hcsM _) hcs_d) rfl rfl rfl rfl)
        (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesFromPbArm2c
