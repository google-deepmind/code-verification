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
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `States::recv` Arm: `keysUnsampled` (`StatesRecvArmSimpleKeysHdr`)

ARM64 separation-logic proof for the `keysUnsampled` (`tagWord = 2`, `0x0088`) arm of
`States::recv` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleKeysHdr

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp Dfrac SepPersistent Entails MachineRegs CalleeSavedPreserved AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_append sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro
)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Message States spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym AuthenticatorOwn MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_authenticatorOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedKeysUnsampledOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff StatesWf
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  leBytes128_word128_exact bs_split bs_words4 ptsTo_merge_off
  epoch_gt_decide DropVecSlot
  reaches_open_exists reaches_pure_focus reaches_reloc_focus reaches_bupd_focus
  bupd_uninit_ptsTo bupd_uninit_u64 bupd_uninit_join_zero bupd_uninit_join_off
  reaches_prep_epochOutOfRange_out pack_tagged_statesOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (
  shiftAtomPl shiftAtomPl_veneer_none checkSubCodeAtom
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (
  FrameSavedOwn SavedRegsOwn EpilogueStageOwn frameSaved_reclaim
  states_recv_apply_ret states_recv_ok_epilogue epilogueStateBytes epilogueStateBytes_length
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleAux (
  codeCtx_statesRecv ven_statesRecv reaches_of_abiCallOk_frame
  reaches_drop_vec_off reaches_subAtom_focus
  stackNeed_ge_frame callee_simple_stack_bounds epoch_le_decide
  savedRegs_align reclaim_prologue_frame merge_epilogue_upper_uninit spF_bounds
  messageOwn_eq pack_recvPostOut_epochErr pack_recvPostOut_ok_none states_recv_arm_enter
)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 1. Sub-Atoms (`0x0088..0x0118` & `0x0a24..0x0a34`) -/

@[expose] def keysUnsampledSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0x88 }, align := 4
    bytes := [
      0x30#8, 0x1c#8, 0x40#8, 0xf9#8, 0xe8#8, 0x02#8, 0x40#8, 0xf9#8, 0x16#8, 0x00#8, 0x80#8, 0x92#8, 0x2f#8, 0xa4#8, 0x40#8, 0xa9#8,
      0x31#8, 0x10#8, 0x40#8, 0xf9#8, 0x1f#8, 0x01#8, 0x10#8, 0xeb#8, 0xe9#8, 0xe7#8, 0x00#8, 0xf9#8, 0x09#8, 0x4c#8, 0x00#8, 0x54#8,
      0x37#8, 0x14#8, 0x40#8, 0xf9#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0x69#8, 0x22#8, 0x00#8, 0x39#8,
      0x76#8, 0x02#8, 0x00#8, 0xf9#8, 0xef#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0xe7#8, 0x40#8, 0xf9#8, 0xe1#8, 0x03#8, 0x0f#8, 0xaa#8,
      0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x11#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf1#8, 0x03#8, 0x13#8, 0xaa#8,
      0x71#8, 0x65#8, 0x01#8, 0xb4#8, 0xe0#8, 0x03#8, 0x17#8, 0xaa#8, 0xe1#8, 0x03#8, 0x11#8, 0xaa#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
      0xff#8, 0x07#8, 0x40#8, 0x91#8, 0xf4#8, 0x4f#8, 0x49#8, 0xa9#8, 0xf6#8, 0x57#8, 0x48#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x47#8, 0xa9#8,
      0xfa#8, 0x67#8, 0x46#8, 0xa9#8, 0xfc#8, 0x6f#8, 0x45#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x44#8, 0xa9#8, 0xe9#8, 0x23#8, 0x43#8, 0x6d#8,
      0xeb#8, 0x2b#8, 0x42#8, 0x6d#8, 0xed#8, 0x33#8, 0x41#8, 0x6d#8, 0xef#8, 0x3b#8, 0xca#8, 0x6c#8, 0x00#8, 0x00#8, 0x00#8, 0x14#8
    ]
    relocs := [
      { offset := 0x48, kind := .call26, target := .sym rustDeallocSym false, addend := 0 },
      { offset := 0x8c, kind := .jump26, target := .sym rustDeallocSym false, addend := 0 }
    ] }

set_option maxRecDepth 80000 in
private theorem keysUnsampledSubAtom_ok :
    checkSubCodeAtom statesRecvAtom keysUnsampledSubAtom 0x88 = true := by decide

@[expose] def keysUnsampledStaleSubAtom : CodeAtom :=
  { id := { unit := "__states_recv_sub", idx := 0xa24 }, align := 4
    bytes := [
      0x2e#8, 0x0c#8, 0x40#8, 0xf9#8, 0x29#8, 0x80#8, 0xc2#8, 0x3c#8,
      0x55#8, 0x00#8, 0x80#8, 0x52#8, 0xa7#8, 0x08#8, 0x00#8, 0x14#8
    ]
    relocs := [] }

set_option maxRecDepth 80000 in
private theorem keysUnsampledStaleSubAtom_ok :
    checkSubCodeAtom statesRecvAtom keysUnsampledStaleSubAtom 0xa24 = true := by decide

theorem spF_pop_eq (sp : BitVec 64) : ((sp - 0x10a0#64) + 0x1000#64) + 0xa0#64 = sp := by
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

@[simp] theorem zeroExtend128_truncate64 (v : BitVec 128) :
    (BitVec.zeroExtend 128 (v.truncate 64)).truncate 64 = v.truncate 64 := by
  ext i hi; simp

private theorem epilogueStateBytes_take64 (r : MachineRegs)
    (w1b0 w1b8 w1c0 w1c8 : BitVec 64) (b1e0 : List (BitVec 8))
    (w200 : BitVec 64) (b210 b390 : List (BitVec 8)) :
    (epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390).take (8 + 56) =
      leBytes64 r.x21 ++
        (((leBytes64 r.x15 ++ (leBytes64 w1c8 ++ (leBytes64 r.x14 ++ leBytes64 r.x17))) ++
          leBytes128 r.simd.v9) ++ leBytes64 r.x16) := by
  let p := leBytes64 r.x21 ++
    (((leBytes64 r.x15 ++ (leBytes64 w1c8 ++ (leBytes64 r.x14 ++ leBytes64 r.x17))) ++
      leBytes128 r.simd.v9) ++ leBytes64 r.x16)
  have hp : p.length = 8 + 56 := by simp [p]
  have hall : epilogueStateBytes r w1b0 w1b8 w1c0 w1c8 b1e0 w200 b210 b390 =
      p ++ (leBytes128 r.simd.v10 ++ (leBytes64 w1b8 ++ (leBytes128 r.simd.v11 ++
      (leBytes64 r.x18 ++ (leBytes128 r.simd.v12 ++ (leBytes64 r.x26 ++ (leBytes128 r.simd.v13 ++
      (leBytes128 r.simd.v14 ++ (leBytes128 r.simd.v15 ++ (leBytes128 r.simd.v8 ++
      (leBytes128 r.simd.v20 ++ (leBytes128 r.simd.v21 ++ (leBytes128 r.simd.v22 ++
      (leBytes128 r.simd.v23 ++ ((leBytes128 r.simd.v26 ++ leBytes128 r.simd.v16) ++
      ((leBytes128 r.simd.v27 ++ leBytes128 r.simd.v17) ++
      ((leBytes128 r.simd.v28 ++ leBytes128 r.simd.v18) ++
      ((leBytes128 r.simd.v29 ++ leBytes128 r.simd.v19) ++
      ((leBytes128 r.simd.v30 ++ leBytes128 r.simd.v2) ++
      ((leBytes128 r.simd.v31 ++ leBytes128 r.simd.v3) ++
      ((leBytes64 w1c0 ++ leBytes64 w1b0) ++
      ((leBytes64 r.x28 ++ leBytes64 r.x20) ++
      (b390 ++ (leBytes64 r.x2 ++ (b210 ++ (b1e0 ++ leBytes64 w200)))))))))))))))))))))))))) := by
    unfold epilogueStateBytes; dsimp only [p]; simp only [List.append_assoc]
  rw [hall, ← hp, List.take_left]

private theorem reclaim_self_keysUnsampled (selfPtr rCap rPtr mCap mPtr ep : BitVec 64)
    (tail : List (BitVec 8)) (htail : tail.length = 864) :
    (ptsToU64 selfPtr .full 2#64 ∗
     ptsToU64 (selfPtr + 8#64) .full rCap ∗ ptsToU64 (selfPtr + 16#64) .full rPtr ∗
     ptsToUninit (selfPtr + 24#64) 8 ∗
     ptsToU64 (selfPtr + 32#64) .full mCap ∗ ptsToU64 (selfPtr + 40#64) .full mPtr ∗
     ptsToUninit (selfPtr + 48#64) 8 ∗
     ptsToU64 (selfPtr + 56#64) .full ep ∗ ptsTo (selfPtr + 64#64) .full tail) ⊢
      |==> ptsToUninit selfPtr 928 := by
  have j1 := bupd_uninit_join_off selfPtr (o1 := 56) (o2 := 64) (n1 := 8) (n2 := 864) (n := 872)
    (bupd_uninit_u64 _ ep) (bupd_uninit_ptsTo _ tail htail)
  have j2 := bupd_uninit_join_off selfPtr (o1 := 48) (o2 := 56) (n1 := 8) (n2 := 872) (n := 880)
    (bupd_intro _) j1
  have j3 := bupd_uninit_join_off selfPtr (o1 := 40) (o2 := 48) (n1 := 8) (n2 := 880) (n := 888)
    (bupd_uninit_u64 _ mPtr) j2
  have j4 := bupd_uninit_join_off selfPtr (o1 := 32) (o2 := 40) (n1 := 8) (n2 := 888) (n := 896)
    (bupd_uninit_u64 _ mCap) j3
  have j5 := bupd_uninit_join_off selfPtr (o1 := 24) (o2 := 32) (n1 := 8) (n2 := 896) (n := 904)
    (bupd_intro _) j4
  have j6 := bupd_uninit_join_off selfPtr (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 904) (n := 912)
    (bupd_uninit_u64 _ rPtr) j5
  have j7 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 912) (n := 920)
    (bupd_uninit_u64 _ rCap) j6
  exact Entails.trans (by sep_perm)
    (bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 2#64) j7)

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : ∀ rCur : MachineRegs, rCur = r → Reaches onExit pc (A ∗ regsOwn rCur ∗ B) post) :
    Reaches onExit pc (A ∗ regsOwn r ∗ B) post :=
  hk r rfl

/-! ## 2. Arm 1: `arm_keysUnsampled_ok` (`tagWord = 2#64`, `0x0088`) -/

theorem arm_keysUnsampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysUnsampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysUnsampled s))
        (statesRecvSlotsNeed deps contracts (.keysUnsampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcode := codeCtx_statesRecv hctx
  have hstk := stackNeed_ge_frame deps contracts
  rcases callee_simple_stack_bounds deps contracts with ⟨hdeal_sub, hdeal_full, _⟩
  refine states_recv_arm_enter deps contracts outPtr selfPtr msgPtr dqLog logVal
    (.keysUnsampled s) msg (MessageOwn msgPtr dqMsg msg)
    (∃ₛ tail : List (BitVec 8), ⌜tail.length = 864⌝ ∗
      UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      ptsTo (selfPtr + 0x40#64) .full tail)
    2#64 0x0088#64 physAvail slotsAvail hctx
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (by
      unfold StatesOwn; apply sepExists_elim; intro tail
      apply pure_sepConj_elim_left; rintro ⟨_, htl⟩
      exact sepConj_mono_right _
        (Entails.trans (pure_sepConj_intro_left htl Entails.rfl)
          (sepExists_intro
            (fun tl => ⌜tl.length = 864⌝ ∗
              UnchunkedKeysUnsampledOwn m.Block (selfPtr + 8#64) .full s.uc ∗
              ptsTo (selfPtr + 0x40#64) .full tl) tail))) ?_
  intro rb hsp16 _ hout_al hout_bnd _ hself_al hself_bnd
    _ hmsg_al hmsg_bnd _ _ _ hlog_le
    w8 w9 w10 w11 ps0 spill424 w1b0 w1b8 w1c0 w1c8 b1d0 b1e0 w200 b210 b390
    hspill hb1d0 hb1e0 hb210 hb390 hsp_bnd
  rcases spF_bounds hsp16 hsp_bnd with ⟨hspF_bnd, hspF16⟩
  refine reaches_open_exists fun tail => ?_
  refine reaches_pure_focus (φ := tail.length = 864) fun htail => ?_
  unfold UnchunkedKeysUnsampledOwn
  refine reaches_pure_focus (φ := (selfPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64) fun _ => ?_
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let msgFull := MessageOwn msgPtr dqMsg msg
  have hmsg_eq := messageOwn_eq msgPtr dqMsg msg
  rw [hmsg_eq]
  refine reaches_pure_focus (φ := msgPtr.toNat + 0x30 ≤ 2 ^ 64) fun hmsg48 => ?_
  by_cases hgt : s.uc.epoch < msg.epoch
  · -- Branch 1: `msg.epoch > s.uc.epoch` -> `EpochOutOfRange(msg.epoch)`
    have hrecv : States.recv K (.keysUnsampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv
      change (if s.uc.epoch < msg.epoch then _ else _) = _
      simp only [hgt, ↓reduceIte]
    have hd_ls : decide (msg.epoch ≤ s.uc.epoch) = false := (epoch_gt_decide hgt).2.2.1
    unfold AuthenticatorOwn
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    refine reaches_drop_vec_off m.Block selfPtr 8 16 24 s.uc.auth.rootKey fun rCap rPtr => ?_
    refine reaches_drop_vec_off m.Block selfPtr 32 40 48 s.uc.auth.macKey fun mCap mPtr => ?_
    refine reaches_prep_epochOutOfRange_out outPtr fun pad7 pad8 tail928 hp7 hp8 ht928 => ?_
    refine reaches_subAtom_focus statesRecvAtom keysUnsampledSubAtom 0x88 0 hcode rfl
      keysUnsampledSubAtom_ok fun hsub liftSym _ => ?_
    have hven48 : (shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88).veneerAt
        keysUnsampledSubAtom.id 0x48 = none :=
      shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0xd0)
    have hven8c : (shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88).veneerAt
        keysUnsampledSubAtom.id 0x8c = none :=
      shiftAtomPl_veneer_none rfl (ven_statesRecv hpl 0x114)
    unfold EpilogueStageOwn
    sym_steps 8
    sym_steps 5
    refine reaches_bupd_focus
      (reclaim_self_keysUnsampled selfPtr rCap rPtr mCap mPtr s.uc.epoch tail htail) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    let outDone := ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
      ptsToU64 (outPtr + 0x10#64) .full msg.epoch ∗
      ptsTo (outPtr + 0x18#64) .full pad8 ∗ ptsTo (outPtr + 0x20#64) .full tail928
    have hm_cont : ∀ rAfter : MachineRegs,
        rAfter.sp = rb.sp - 0x10a0#64 → rAfter.x17 = mCap → rAfter.x23 = mPtr →
        Reaches onExit
          ((shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88).atomAddr
            keysUnsampledSubAtom.id + 0x50#64)
          ((CodeAtomLoaded keysUnsampledSubAtom
              (shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88) ∗ ctx) ∗
           regsOwn rAfter ∗
           ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ∗
           EpilogueStageOwn (rb.sp - 0x10a0#64) w1b0 w1b8 w1c0 rPtr b1d0 b1e0 w200 b210 b390 ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 0x3a0#64) 0x370 ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 0x710#64) 0x380 ∗
           ptsToUninit ((rb.sp - 0x10a0#64) + 0xa90#64) 0x570 ∗
           FrameSavedOwn rb (statesRecvStackNeed deps contracts) ∗
           DropVecSlot m.Block mCap mPtr ∗ outDone ∗ ptsToUninit selfPtr 928 ∗
           ptsToU64 msgPtr dqMsg msg.epoch ∗
           StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
           m.Heap physAvail slotsAvail ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp (statesRecvStackNeed deps contracts) ∗
            StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
              (States.recv K (.keysUnsampled s) msg) msgFull (LogFilterOff pl dqLog logVal)
              physAvail slotsAvail 0 0) := by
      intro rAfter hrspA hx17A hx23A
      refine reaches_bupd_focus
        (reclaim_prologue_frame (rb.sp - 0x10a0#64) spill424 w1b0 w1b8 w1c0 rPtr b1d0 b1e0 w200 b210 b390
          hspill hb1d0 hb1e0 hb210 hb390) ?_
        (hperm := by sep_frame; try exact Entails.rfl)
      have hrA : rAfter = { rAfter with sp := rb.sp - 0x10a0#64, x17 := mCap, x23 := mPtr } := by
        cases rAfter; dsimp only at hrspA hx17A hx23A ⊢; subst hrspA; subst hx17A; subst hx23A; rfl
      rw [hrA]
      have hpost_pack : (outDone ∗ ptsToUninit selfPtr 928 ∗
          ptsToU64 msgPtr dqMsg msg.epoch ∗
          StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
          m.Heap physAvail slotsAvail ∗
          ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) ⊢
          StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.keysUnsampled s) msg) msgFull (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail 0 0 := by
        have h1 := pack_recvPostOut_epochErr (F := F) m.Heap m.Block outPtr selfPtr msg.epoch
          pad7 pad8 tail928 msgFull (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail 0 0 physAvail slotsAvail
          hrecv (Nat.sub_le _ _) (Nat.sub_le _ _) hout_bnd hp7 hp8 ht928
        refine Entails.trans ?_ h1
        dsimp only [outDone, msgFull]; rw [hmsg_eq]; unfold LogFilterOff
        exact Entails.trans (pure_sepConj_intro_left hmsg48
          (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_perm)
      by_cases hm0 : mCap = 0#64
      · subst hm0; unfold DropVecSlot; simp only [↓reduceIte]
        sym_steps 1
        have hpc_ret :
            (shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88).atomAddr
              keysUnsampledSubAtom.id + 0x2cfc#64 =
            pl.atomAddr statesRecvAtom.id + 0x2d84#64 := by
          rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
        rw [hpc_ret]
        exact states_recv_apply_ret rb (statesRecvStackNeed deps contracts)
          hsp16 hsp_bnd hstk hcode
          (postOut := StatesRecvArmSimpleAux.RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.keysUnsampled s) msg) msgFull (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail 0 0)
          (by sep_rw [hpost_pack]; sep_frame) rfl
      · have hbeq_m : (mCap == 0#64) = false := beq_false_of_ne hm0
        unfold DropVecSlot; simp only [hm0, ↓reduceIte]
        refine reaches_pure_focus (φ := mPtr ≠ 0#64) (hperm := by sep_frame; try exact Entails.rfl)
          fun hm_nz => ?_
        rcases savedRegs_align hsp16 hsp_bnd with ⟨hsave8, hsave_bnd, hsave16⟩
        unfold FrameSavedOwn SavedRegsOwn
        sym_steps 1
        sym_steps 14
        sym_step
        refine reaches_bind_regs fun rPop hrPop => ?_
        refine reaches_bupd_focus (frameSaved_reclaim rb (statesRecvStackNeed deps contracts) hsp_bnd hstk) ?_
          (hperm := by unfold FrameSavedOwn SavedRegsOwn; sep_frame; try exact Entails.rfl)
        refine Reaches.mono_pre ?_
          (reaches_of_abiCallOk_frame (rb0 := rb) (rb := rPop)
            (liftSym (deps.dealloc_no_refund_ok mPtr mCap.toNat physAvail slotsAvail))
            (by rw [hrPop]; exact hsp16) (by rw [hrPop]) (by rw [hrPop])
            (by
              rw [hrPop]
              exact CalleeSavedPreserved.mk
                (d8_eq := by simp) (d9_eq := by simp) (d10_eq := by simp) (d11_eq := by simp)
                (d12_eq := by simp) (d13_eq := by simp) (d14_eq := by simp) (d15_eq := by simp))
            hdeal_full
            (F := outDone ∗ ptsToUninit selfPtr 928 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
              StatesRecvArmSimpleAux.MsgPayloadOwn msgPtr dqMsg msg.payload ∗
              ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal)
            Entails.rfl
            (fun _ _ => by
              dsimp only [ChunkedRecvDeps.freeBlockNoRefundSpec]
              exact Entails.trans (by sep_perm) hpost_pack))
        dsimp only [ChunkedRecvDeps.freeBlockNoRefundSpec]
        have hx0 : rPop.x0 = mPtr := by rw [hrPop]
        unfold outDone ptsToU64 ptsToU8 vecNoneNicheWord
        exact Entails.trans (pure_sepConj_intro_left (And.intro hx0 hm_nz) Entails.rfl) (by sep_frame)
    by_cases hr0 : rCap = 0#64
    · subst hr0; unfold DropVecSlot; simp only [↓reduceIte]
      sym_steps 1
      refine reaches_bind_regs fun rCur hrCur => ?_
      refine Reaches.mono_pre ?_
        (hm_cont rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]))
      unfold EpilogueStageOwn DropVecSlot outDone ptsToU64 ptsToU8 vecNoneNicheWord; sep_frame
    · have hbeq_r : (rCap == 0#64) = false := beq_false_of_ne hr0
      unfold DropVecSlot; simp only [hr0, ↓reduceIte]
      refine reaches_pure_focus (φ := rPtr ≠ 0#64) (hperm := by sep_frame; try exact Entails.rfl)
        fun hr_nz => ?_
      sym_steps 1
      sym_steps 4
      unfold FrameSavedOwn
      sym_call (liftSym (deps.dealloc_no_refund_ok rPtr rCap.toNat physAvail slotsAvail))
      sym_steps 1
      refine reaches_bind_regs fun rCur hrCur => ?_
      refine Reaches.mono_pre ?_
        (hm_cont rCur (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur]))
      unfold EpilogueStageOwn FrameSavedOwn DropVecSlot outDone ptsToU64 ptsToU8 vecNoneNicheWord; sep_frame
  · -- Branch 2: `msg.epoch ≤ s.uc.epoch` -> `0xa24 -> 0x2ccc` returning `(.keysUnsampled s, none)`
    have hrecv : States.recv K (.keysUnsampled s) msg =
        .ok { key := none, state := .keysUnsampled s } := by
      unfold States.recv
      change (if s.uc.epoch < msg.epoch then _ else _) = _
      simp only [hgt, ↓reduceIte]
    have hd_ls : decide (msg.epoch ≤ s.uc.epoch) = true := epoch_le_decide hgt
    refine reaches_reloc_focus (ptr := selfPtr + 8#64) (relocatable_authenticatorOwn m.Block s.uc.auth)
      (add_ofNat_bound (n1 := 8) (n2 := 48) (by omega))
      (hperm := by sep_frame; try exact Entails.rfl) fun bs48 Hauth hbs48 hrecAuth => ?_
    rcases bs_split (bs := bs48) (n1 := 32) (n2 := 16) (by omega) with ⟨lo32, hi16, hlo32, hhi16, rfl⟩
    rcases bs_words4 hlo32 with ⟨u0, u8, u16, u24, rfl⟩
    let q32 := word128OfBytesLE hi16 0
    have hhi_eq : hi16 = leBytes128 q32 := (leBytes128_word128_exact hhi16).symm
    rw [hhi_eq] at hrecAuth ⊢
    have hsplit48 :
        ptsTo (selfPtr + 8#64) .full
          ((leBytes64 u0 ++ (leBytes64 u8 ++ (leBytes64 u16 ++ leBytes64 u24))) ++ leBytes128 q32) =
        (ptsTo (selfPtr + 8#64) .full (leBytes64 u0) ∗
         ptsTo (selfPtr + 16#64) .full (leBytes64 u8) ∗
         ptsTo (selfPtr + 24#64) .full (leBytes64 u16) ∗
         ptsTo (selfPtr + 32#64) .full (leBytes64 u24) ∗
         ptsTo (selfPtr + 40#64) .full (leBytes128 q32)) := by
      simp only [List.append_assoc]
      rw [← ptsTo_merge_off selfPtr 8 16 (leBytes64 u0) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 16 24 (leBytes64 u8) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 24 32 (leBytes64 u16) _ rfl (by simp),
          ← ptsTo_merge_off selfPtr 32 40 (leBytes64 u24) _ rfl (by simp)]
    rw [hsplit48]
    refine reaches_subAtom_focus statesRecvAtom keysUnsampledSubAtom 0x88 0 hcode rfl
      keysUnsampledSubAtom_ok fun hsub _ _ => ?_
    unfold EpilogueStageOwn
    sym_steps 8
    have hpc_a24 : (shiftAtomPl pl statesRecvAtom.id keysUnsampledSubAtom.id 0x88).atomAddr
        keysUnsampledSubAtom.id + 0x99c#64 = pl.atomAddr statesRecvAtom.id + 0xa24#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_a24]
    refine reaches_subAtom_focus statesRecvAtom keysUnsampledStaleSubAtom 0xa24 0 hcode rfl
      keysUnsampledStaleSubAtom_ok fun hsub2 _ _ => ?_
    sym_steps 4
    refine reaches_bind_regs fun rCur hrCur => ?_
    have hpc_ep : (shiftAtomPl pl statesRecvAtom.id keysUnsampledStaleSubAtom.id 0xa24).atomAddr
        keysUnsampledStaleSubAtom.id + 0x22a8#64 = pl.atomAddr statesRecvAtom.id + 0x2ccc#64 := by
      rw [StatesRecvArmSubAtom.shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc_ep]
    have hself_reclaim :
        (ptsToU64 selfPtr .full 2#64 ∗
         ptsTo (selfPtr + 8#64) .full (leBytes64 u0) ∗
         ptsTo (selfPtr + 16#64) .full (leBytes64 u8) ∗
         ptsTo (selfPtr + 24#64) .full (leBytes64 u16) ∗
         ptsTo (selfPtr + 32#64) .full (leBytes64 u24) ∗
         ptsTo (selfPtr + 40#64) .full (leBytes128 q32) ∗
         ptsToU64 (selfPtr + 56#64) .full s.uc.epoch ∗
         ptsTo (selfPtr + 64#64) .full tail) ⊢ |==> ptsToUninit selfPtr 928 := by
      have j1 := bupd_uninit_join_off selfPtr (o1 := 56) (o2 := 64) (n1 := 8) (n2 := 864) (n := 872)
        (bupd_uninit_u64 _ s.uc.epoch) (bupd_uninit_ptsTo _ tail htail)
      have j2 := bupd_uninit_join_off selfPtr (o1 := 40) (o2 := 56) (n1 := 16) (n2 := 872) (n := 888)
        (bupd_uninit_ptsTo _ _ (StatesRecvArmHelpers.leBytes128_length q32)) j1
      have j3 := bupd_uninit_join_off selfPtr (o1 := 32) (o2 := 40) (n1 := 8) (n2 := 888) (n := 896)
        (bupd_uninit_u64 _ u24) j2
      have j4 := bupd_uninit_join_off selfPtr (o1 := 24) (o2 := 32) (n1 := 8) (n2 := 896) (n := 904)
        (bupd_uninit_u64 _ u16) j3
      have j5 := bupd_uninit_join_off selfPtr (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 904) (n := 912)
        (bupd_uninit_u64 _ u8) j4
      have j6 := bupd_uninit_join_off selfPtr (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 912) (n := 920)
        (bupd_uninit_u64 _ u0) j5
      exact bupd_uninit_join_zero selfPtr (n1 := 8) (n2 := 920) (n := 928) (bupd_uninit_u64 _ 2#64) j6
    refine reaches_bupd_focus hself_reclaim ?_ (hperm := by sep_frame; try exact Entails.rfl)
    refine reaches_bupd_focus
      (bupd_uninit_ptsTo (rb.sp - 0x10a0#64) (leBytes64 0#64 ++ spill424) (by simp [hspill]) :
        ptsTo (rb.sp - 0x10a0#64) .full (leBytes64 0#64 ++ spill424) ⊢
          |==> ptsToUninit (rb.sp - 0x10a0#64) 0x1b0) ?_
      (hperm := by sep_frame; try exact Entails.rfl)
    refine Reaches.mono_pre ?_
      (states_recv_ok_epilogue deps rb rCur (statesRecvStackNeed deps contracts) outPtr
        w1b0 w1b8 w1c0 u8 b1d0 b1e0 w200 b210 b390
        (rest := Hauth ∗ ptsToUninit selfPtr 928 ∗ msgFull ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
        hsp16 hsp_bnd hstk (by rw [hrCur]) (by rw [hrCur]) (by rw [hrCur])
        hout_al hout_bnd hb1d0 hb1e0 hb210 hb390 hcode
        (ven_statesRecv hpl 0x2d5c)
        (pack_recvPostOut_ok_none m.Heap m.Block outPtr selfPtr rCur
          w1b0 w1b8 w1c0 u8 b1d0 b1e0 w200 b210 b390 (.keysUnsampled s)
          msgFull (LogFilterOff pl dqLog logVal) physAvail slotsAvail 0 0 physAvail slotsAvail
          hrecv (by rw [hrCur]; dsimp only; decide) (Nat.sub_le _ _) (Nat.sub_le _ _) hout_bnd hb1d0 ?_))
    · rw [← merge_epilogue_upper_uninit (rb.sp - 0x10a0#64)]
      unfold EpilogueStageOwn LogFilterOff
      dsimp only [msgFull]; rw [hmsg_eq]
      exact Entails.trans (pure_sepConj_intro_left hmsg48
        (pure_sepConj_intro_left hlog_le Entails.rfl)) (by sep_frame)
    · let bsAuth := (leBytes64 u0 ++ (leBytes64 u8 ++ (leBytes64 u16 ++ leBytes64 u24))) ++ leBytes128 q32
      let pay56 := bsAuth ++ leBytes64 s.uc.epoch
      have hlen_ep := epilogueStateBytes_length rCur w1b0 w1b8 w1c0 u8 b1e0 w200 b210 b390 hb1e0 hb210 hb390
      refine pack_tagged_statesOwn m.Block outPtr 2#64 56 (.keysUnsampled s) _ pay56 Hauth
        hlen_ep (by decide) (by simp [pay56, bsAuth])
        (by rw [epilogueStateBytes_take64, hrCur]; rfl)
        ?_
      unfold StatesOwn UnchunkedKeysUnsampledOwn
      dsimp only [pay56, Nat.reduceAdd]
      rw [ptsTo_append (by simp [bsAuth]), show (bsAuth.length : Nat) = 48 by simp [bsAuth]]
      refine Entails.trans ?_ (sepExists_intro
        (fun tl => ⌜outPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ tl.length = 864⌝ ∗
          ptsToU64 outPtr .full 2#64 ∗
          (⌜(outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
           AuthenticatorOwn m.Block (outPtr + 8#64) .full s.uc.auth ∗
           ptsToU64 ((outPtr + 8#64) + 0x30#64) .full s.uc.epoch) ∗
          ptsTo (outPtr + 0x40#64) .full tl)
        ((epilogueStateBytes rCur w1b0 w1b8 w1c0 u8 b1e0 w200 b210 b390).drop 64))
      refine pure_sepConj_intro_left ⟨by omega, by simp [hlen_ep]⟩ ?_
      have huc : ((ptsTo (outPtr + 8#64) .full bsAuth ∗ Hauth) ∗
          ptsTo ((outPtr + 8#64) + 0x30#64) .full (leBytes64 s.uc.epoch)) ⊢
          (⌜(outPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
           AuthenticatorOwn m.Block (outPtr + 8#64) .full s.uc.auth ∗
           ptsToU64 ((outPtr + 8#64) + 0x30#64) .full s.uc.epoch) :=
        pure_sepConj_intro_left (add_ofNat_bound (n1 := 8) (n2 := 0x38) (by omega))
          (sepConj_mono
            (by dsimp only [bsAuth]; simpa [List.append_assoc] using
              hrecAuth (outPtr + 8#64) (add_ofNat_bound (n1 := 8) (n2 := 48) (by omega)))
            Entails.rfl)
      change (ptsToU64 outPtr .full 2#64 ∗
          ((ptsTo (outPtr + 8#64) .full bsAuth ∗
            ptsTo ((outPtr + 8#64) + 0x30#64) .full (leBytes64 s.uc.epoch)) ∗ Hauth) ∗
          ptsTo (outPtr + 0x40#64) .full
            ((epilogueStateBytes rCur w1b0 w1b8 w1c0 u8 b1e0 w200 b210 b390).drop 64)) ⊢ _
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono huc Entails.rfl))
      sep_perm

end LibsignalBinary.Proofs.Spqr.StatesRecvArmSimpleKeysHdr
