/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a -- proof-setup: allow-public-import
import ProofLib.VDec
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.SignalMsgTryFromDecomp

/-!
# `P035` (`SignalMessage::try_from`) Post-Loop Join via VDec (`Protocol.CodecsWireMsg7c`)

Proves both the `r.x24 ≠ 0` protobuf decode error path `sm_proto_err_at_3b8` (`B70..B78, B81..B83`)
and the `r.x24 = 0` validation, `PublicKey::deserialize`, `SignalMessage` assembly, and cleanup
path `sm_post_ok_at_3b8` / `sm_join_at_3b8` (`B70, B79..B80, B84..B116, B81..B83`) on
`GeneratedLean.VDec.SignalMsgTryFromDecomp` via `VDec.Lift.liftFnBlock_reaches_sp_on`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  Reaches bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (
  PublicKey ProtoSignalMessage SignalMessage SignalProtocolError preKyberVersion currentVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SpeRuntimeVal
  ProstDecodeErrorBoxOwn SignalProtocolErrorValOwn
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn PublicKeyAt
  SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  BoxSliceRetOwn rustBoxSliceOwn_of_ret vecIntoBoxedSliceAtom boxSliceTryCloneAtom boxSliceTryCloneSpec
  boxSliceTryCloneSpec_frameX16 boxSliceTryCloneSpec_frameX30 box_slice_try_clone_ratchet_ok
)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSym publicKeyDeserializeSpec
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30 public_key_deserialize_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  drop_glue_decode_error_box_atom_ok
  dropGlueSpeAtom dropGlueSpeValSpec
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30 drop_glue_spe_val_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (optU32Tag OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (bytesMergeStepPhys)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  RdlReallocShrinkOk max_malloc_req_lt_pow63 vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  freeBlockNoRefundSpec freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx
  vecIntoBoxedSliceBudgetSpec vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30
  vec_into_boxed_slice_budget_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmFieldsBounded smPostPhys smPostSlots reallocPhysCost_le_stepPhys reallocSlotsCost_le_36
  mallocPhysCost_le_stepPhys mallocSlotsCost_le_32
  SmCalleeSavedArea SmProtoFieldsOwn smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs SmLoopJoinAt3b8 add_off_bd
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  ro16SpeTag ro_cst16_4f0_pts ro16_4f0_ok SmNonDupErr smNonDup_invalidProtobuf
  pack_sm_err_copy SmTryFromResOwn sm_tryFrom_of_valid_ver
  OptVecHeapOwn CleanupVecOwn optVecU8_to_words optVecHeapOwn_to_cleanup
  repack_rustVecU8_from_heapOwn pack_rustVecU8_empty
  slt_one_of_zero_or_neg1 slt_one_of_pos_cap
  hi_cmn3_sub1_of_zero_or_neg1 hi_cmn3_sub1_of_pos_cap optVec_capW_ne_neg2
  sm_post_stack_bounds smCalleeSavedArea_to_framePrivate simdCalleePreservedMask_fe_of_eq
)
open LibsignalBinary.Generated.Protocol (cst16_off4f0Atom)
open GeneratedLean.VDec.SignalMsgTryFromDecomp (
  signalMsgTryFromIR signalMsgTryFromMachCFG signalMsgTryFromHints
  signalMsgTryFrom_decompiled signalMsgTryFrom_all64
)
open VDec.IR (
  AllocaId BlockId CalleeEnv IRCallSpec IRReaches Op Val allocasUninit
  wpOps wpOps_conseq wpOps_materialize_uninit_pre
)
open VDec.Lift (
  CalleeAbiEnv FnBlockInHint FnHints FnLiftState FnStateRel FrameLayout GotSlotsOk SymVal
  abiCallSpec abiCallSpecSret allBlockIn64_withMaxCalleeStack allocaBaseOf
  blockStackArgs blockStackArgsAux calleeAbiEnv_ofList calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data calleeEnvOfList
  calleePredAt checkFnDecompiled checkFnDecompiledGotAt checkFnDecompiled_withMaxCalleeStack
  checkFnMachAtom_mono_got gotSlotsOk_of_noGot initFnBlockState liftFnBlock_reaches_sp_on
  stackArgsOwn stackArgsOwnAux
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  publicKeyDeserializeSpec_frameX16 publicKeyDeserializeSpec_frameX30
  vecIntoBoxedSliceBudgetSpec_frameX16 vecIntoBoxedSliceBudgetSpec_frameX30
  boxSliceTryCloneSpec_frameX16 boxSliceTryCloneSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

/-! ## 1. Shared VDec `B70` Harness & Helpers -/

private def smPostHints (mcs : Nat) : FnHints :=
  { signalMsgTryFromHints with layout := { signalMsgTryFromHints.layout with maxCalleeStack := mcs } }

private theorem smDecompGot_ok (mcs : Nat) :
    checkFnDecompiledGotAt smTryFromAtom signalMsgTryFromMachCFG (smPostHints mcs)
      signalMsgTryFromIR .sysv = true := by
  have h := checkFnDecompiled_withMaxCalleeStack mcs signalMsgTryFrom_decompiled
  unfold checkFnDecompiled at h
  obtain ⟨hm, hl⟩ := Bool.and_eq_true _ _ |>.mp h
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hm, hl⟩

private theorem smPostGot_ok {pl : LinkPlacement} {ctx : SepProp} :
    GotSlotsOk signalMsgTryFromMachCFG pl ctx :=
  gotSlotsOk_of_noGot (by decide)

private def smB70Bin : FnBlockInHint :=
  { spOff := -432,
    symLocs := [(.slot 0, .savedD .d8), (.slot 1, .savedCallee .x29),
      (.slot 2, .savedCallee .x30), (.slot 3, .savedCallee .x28),
      (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26),
      (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24),
      (.slot 8, .savedCallee .x23), (.slot 9, .savedCallee .x22),
      (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20),
      (.slot 12, .savedCallee .x19)],
    ssaLocs := [(.gpr 24#5, .i64), (.gpr 19#5, .i64), (.gpr 21#5, .i64),
      (.gpr 20#5, .i64), (.gpr 26#5, .i64)],
    hasFlags := false,
    dSaved := 0xfe#8 }

private def smBaseLayout : FrameLayout :=
  { frameSize := 432, maxCalleeStack := 0,
    regions := [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
      .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
      .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
      .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8] }

private def smB70St0 : FnLiftState :=
  match initFnBlockState smBaseLayout smB70Bin with
  | some (st, _) => st
  | none => { spOff := 0, nextId := 0, gpr := .leaf none, vreg := .leaf none,
              slots := [], flags := none, revOps := [], dSaved := 0xff#8 }

private theorem smB70_mb :
    ∃ mb, signalMsgTryFromMachCFG.blocks[70]? = some mb ∧ mb.startOff = 0x3b8 :=
  ⟨_, rfl, rfl⟩

private theorem smB70_bin_eq : signalMsgTryFromHints.blockIns[70]? = some smB70Bin := rfl

private theorem smB70_init (mcs : Nat) :
    (smPostHints mcs).blockIns[70]? = some smB70Bin ∧
    initFnBlockState (smPostHints mcs).layout smB70Bin =
      some (smB70St0, [.i64, .i64, .i64, .i64, .i64]) ∧
    blockStackArgs (smPostHints mcs).layout smB70Bin = some [] := by
  have hbin : (smPostHints mcs).blockIns[70]? = some smB70Bin := smB70_bin_eq
  have hlay : (smPostHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_, ?_⟩
  · rw [hlay]; rfl
  · rw [hlay]; dsimp only [blockStackArgs, blockStackArgsAux, FrameLayout.numStackArgs, smBaseLayout]; rfl

private theorem smB70_slots_eq :
    smB70St0.slots = [some (.savedD .d8), some (.savedCallee .x29), some (.savedCallee .x30),
      some (.savedCallee .x28), some (.savedCallee .x27), some (.savedCallee .x26),
      some (.savedCallee .x25), some (.savedCallee .x24), some (.savedCallee .x23),
      some (.savedCallee .x22), some (.savedCallee .x21), some (.savedCallee .x20),
      some (.savedCallee .x19)] := rfl

private theorem smB70_depth : smB70St0.gpr.HasDepth 5 ∧ smB70St0.vreg.HasDepth 5 := by
  constructor <;> (dsimp only [smB70St0, smBaseLayout, smB70Bin, initFnBlockState]; repeat constructor)

private theorem smB70_gpr_other :
    ∀ i < 31, i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 24 → i ≠ 26 → smB70St0.gpr.get i = none := by
  intro i hi h19 h20 h21 h24 h26
  interval_cases i <;> first | contradiction | rfl

private theorem smB70_vreg_none : ∀ i < 32, smB70St0.vreg.get i = none := by
  intro i hi; interval_cases i <;> rfl

private theorem smB70_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64)
    (bsLen : Nat) (verByte : BitVec 8)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64)
    (hs : SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte) :
    FnStateRel pl (smPostHints mcs).layout rb0 smB70St0
      ([.i64 r.x24, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
        .i64 (verByte.zeroExtend 64)] : List Val).reverse
      r (pl.atomAddr smTryFromAtom.id) := by
  rcases hs with ⟨hsp, hx19, hx20, hx21, hx26, hsimd⟩
  refine
    { depth := smB70_depth.1
      vdepth := smB70_depth.2
      slots_len := rfl
      len_eq := rfl
      sp_bound := h432_le
      sp_align := hsp0
      sp_eq := by rw [hsp, hspF_def]; change rb0.sp - 432#64 = rb0.sp + BitVec.ofInt 64 (-432); bv_omega
      sp_range := by change -Int.ofNat 432 ≤ -432 ∧ (-432 : Int) ≤ 0; decide
      sp_off_align := by decide
      d_saved := simdCalleePreservedMask_fe_of_eq hsimd
      gpr_ok := by
        intro idx sv hlt hget
        by_cases h19 : idx.toNat = 19
        · have hi : idx = 19#5 := BitVec.eq_of_toNat_eq h19; subst hi
          rw [show (19#5 : BitVec 5).toNat = 19 from rfl, show smB70St0.gpr.get 19 = some (.ssa 1 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 1 < 5; omega, by change Val.i64 sretPtr = Val.i64 r.x19; exact congrArg Val.i64 hx19.symm⟩
        by_cases h20 : idx.toNat = 20
        · have hi : idx = 20#5 := BitVec.eq_of_toNat_eq h20; subst hi
          rw [show (20#5 : BitVec 5).toNat = 20 from rfl, show smB70St0.gpr.get 20 = some (.ssa 3 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 3 < 5; omega, by change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20; exact congrArg Val.i64 hx20.symm⟩
        by_cases h21 : idx.toNat = 21
        · have hi : idx = 21#5 := BitVec.eq_of_toNat_eq h21; subst hi
          rw [show (21#5 : BitVec 5).toNat = 21 from rfl, show smB70St0.gpr.get 21 = some (.ssa 2 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 2 < 5; omega, by change Val.i64 slicePtr = Val.i64 r.x21; exact congrArg Val.i64 hx21.symm⟩
        by_cases h24 : idx.toNat = 24
        · have hi : idx = 24#5 := BitVec.eq_of_toNat_eq h24; subst hi
          rw [show (24#5 : BitVec 5).toNat = 24 from rfl, show smB70St0.gpr.get 24 = some (.ssa 0 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 0 < 5; omega, rfl⟩
        by_cases h26 : idx.toNat = 26
        · have hi : idx = 26#5 := BitVec.eq_of_toNat_eq h26; subst hi
          rw [show (26#5 : BitVec 5).toNat = 26 from rfl, show smB70St0.gpr.get 26 = some (.ssa 4 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 4 < 5; omega, by change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x26; exact congrArg Val.i64 hx26.symm⟩
        rw [smB70_gpr_other idx.toNat hlt h19 h20 h21 h24 h26] at hget; cases hget
      vreg_ok := by intro idx id hget; rw [smB70_vreg_none idx.toNat idx.isLt] at hget; cases hget
      slots_wf := by
        intro id sv hs; rw [smB70_slots_eq] at hs
        have hlt13 : id < 13 := by
          by_contra hge
          have : ([some (.savedD .d8), some (.savedCallee .x29), some (.savedCallee .x30),
            some (.savedCallee .x28), some (.savedCallee .x27), some (.savedCallee .x26),
            some (.savedCallee .x25), some (.savedCallee .x24), some (.savedCallee .x23),
            some (.savedCallee .x22), some (.savedCallee .x21), some (.savedCallee .x20),
            some (.savedCallee .x19)] : List (Option SymVal))[id]? = none :=
            List.getElem?_eq_none (by dsimp only [List.length_cons, List.length_nil]; omega)
          rw [this] at hs; cases hs
        interval_cases id <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.join,
          Option.bind_some, id_eq, Option.some.injEq] at hs <;> subst hs <;> trivial
      flags_ok := by intro _ h; cases h }

private theorem ab_eq_spF (mcs : Nat) (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 432#64) :
    allocaBaseOf (smPostHints mcs).layout rb0.sp 0 = spF ∧
    allocaBaseOf (smPostHints mcs).layout rb0.sp 1 = spF + 0x148#64 := by
  constructor
  · change (rb0.sp - 432#64) + 0#64 = spF; rw [← hspF]; bv_omega
  · change (rb0.sp - 432#64) + 328#64 = spF + 0x148#64; rw [← hspF]

private theorem sm_ret_allocas (mcs : Nat) (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 432#64) :
    allocasUninit (allocaBaseOf (smPostHints mcs).layout rb0.sp) (smPostHints mcs).layout.allocaSizes 0 =
      (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ emp) := by
  have ⟨ha0, ha1⟩ := ab_eq_spF mcs rb0 spF hspF
  change ptsToUninit (allocaBaseOf (smPostHints mcs).layout rb0.sp 0) 320 ∗
      ptsToUninit (allocaBaseOf (smPostHints mcs).layout rb0.sp 1) 8 ∗ emp = _
  rw [ha0, ha1]

private theorem sm_ret_post_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rb' : MachineRegs) (Post roProp : SepProp)
    (hcs : CalleeSavedPreserved rb0 rb') :
    (regsOwn rb' ∗ StackBelow rb0.sp (432 + smSubStackNeed m) ∗
      stackArgsOwn rb0.sp .discarded [] ∗ (Post ∗ roProp)) ⊢
      |==> (⌜rb0.x30 = rb0.x30⌝ ∗ ∃ₛ rb'', ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
        regsOwn rb'' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hsb : StackBelow rb0.sp (432 + smSubStackNeed m) = StackBelow rb0.sp (smTryFromStackNeed m) := by
    unfold smTryFromStackNeed; rfl
  have hdrop : (Post ∗ roProp) ⊢ Post := sepConj_elim_left _ _
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs ?_
  rw [hsb]; dsimp only [stackArgsOwn]; sep_rw [hdrop]; sep_frame

private theorem bupd_pair {A A' B B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono_left B h1)
    (Entails.trans (bupd_frame_r A' B)
      (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right A' h2) (bupd_frame_l A' B')))
        (Entails.of_eq (bupd_trans _))))

private theorem optU32_to_uninit (slot : BitVec 64) (o : Option (BitVec 32)) :
    OptU32WordAt slot .full o ⊢ |==> ptsToUninit slot 8 := by
  cases o with
  | none =>
    dsimp only [OptU32WordAt]
    refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨_, ht4⟩ => ?_
    have h1 : ptsToU32 slot .full 0#32 ⊢ |==> ptsToUninit slot 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full slot (leBytes32 0#32)
    have h2 : ptsTo (slot + 4#64) .full t4 ⊢ |==> ptsToUninit (slot + 4#64) 4 := by
      simpa [ht4] using ptsTo_uninit_of_full (slot + 4#64) t4
    refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := slot) (m := 4) (n := 4) (by decide)]; exact Entails.rfl
  | some v =>
    dsimp only [OptU32WordAt]
    refine pure_sepConj_elim_left fun _ => ?_
    have h1 : ptsToU32 slot .full 1#32 ⊢ |==> ptsToUninit slot 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full slot (leBytes32 1#32)
    have h2 : ptsToU32 (slot + 4#64) .full v ⊢ |==> ptsToUninit (slot + 4#64) 4 := by
      simpa [ptsToU32, leBytes32] using ptsTo_uninit_of_full (slot + 4#64) (leBytes32 v)
    refine Entails.trans (bupd_pair h1 h2) (bupd_mono ?_)
    rw [← ptsToUninit_add (addr := slot) (m := 4) (n := 4) (by decide)]; exact Entails.rfl

private theorem ir_pack_sm_err {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} {P Frame : SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (payloadK : List (BitVec 8)) (err : SignalProtocolError)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hk : payloadK.length ≤ 40)
    (hperm : P ⊢
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 0x10#64) .full payloadK ∗
        ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + payloadK.length)) (104 - payloadK.length)) ∗
      Frame)
    (hcont : IRReaches signalMsgTryFromIR callees ab post bid args
      (SignalMessageResultOwn block sretPtr .full (.error err) ∗ Frame) (tailPost := tailPost)) :
    IRReaches signalMsgTryFromIR callees ab post bid args P (tailPost := tailPost) := by
  let k := payloadK.length
  have h104 : 104 - k = (40 - k) + 64 := by omega
  have haddr38 : (sretPtr + BitVec.ofNat 64 (16 + k)) + BitVec.ofNat 64 (40 - k) = sretPtr + 0x38#64 := by
    have h1 : (sretPtr + BitVec.ofNat 64 (16 + k)) + BitVec.ofNat 64 (40 - k) =
        sretPtr + BitVec.ofNat 64 ((16 + k) + (40 - k)) := by bv_omega
    rw [h1, show (16 + k) + (40 - k) = 56 by omega]
  have hsplit : ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (104 - k) =
      (ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k) ∗ ptsToUninit (sretPtr + 0x38#64) 64) := by
    rw [h104, ptsToUninit_add (by omega), haddr38]
  refine IRReaches.conseq (show P ⊢ ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k) ∗
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
       ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
       ptsTo (sretPtr + 0x10#64) .full payloadK ∗
       ptsToUninit (sretPtr + 0x38#64) 64 ∗ Frame) from Entails.trans hperm (by
    rw [show ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + payloadK.length)) (104 - payloadK.length) =
      ptsToUninit (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k) ∗ ptsToUninit (sretPtr + 0x38#64) 64 from hsplit]
    sep_perm)) ?_
  refine IRReaches.materialize_uninit (sretPtr + BitVec.ofNat 64 (16 + k)) (40 - k) fun pad hpad => ?_
  refine IRReaches.conseq (show _ ⊢ ptsToUninit (sretPtr + 0x38#64) 64 ∗
      (ptsTo (sretPtr + BitVec.ofNat 64 (16 + k)) .full pad ∗
       ptsToU64 sretPtr .full vecNoneNicheWord ∗
       ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
       ptsTo (sretPtr + 0x10#64) .full payloadK ∗ Frame) by sep_perm) ?_
  refine IRReaches.materialize_uninit (sretPtr + 0x38#64) 64 fun tail64 htail64 => ?_
  have hsret16 : (sretPtr + 0x10#64).toNat + 40 ≤ 2 ^ 64 := add_off_bd (off := 16) (by omega)
  have haddr_k : (sretPtr + 0x10#64) + BitVec.ofNat 64 k = sretPtr + BitVec.ofNat 64 (16 + k) := by bv_omega
  have hjoin : (ptsTo (sretPtr + 0x10#64) .full payloadK ∗ ptsTo (sretPtr + BitVec.ofNat 64 (16 + k)) .full pad) =
      ptsTo (sretPtr + 0x10#64) .full (payloadK ++ pad) := by
    have h := (ptsTo_append (addr := sretPtr + 0x10#64) (dq := .full) (bs1 := payloadK) (bs2 := pad)
      (by rw [hpad]; dsimp [k] at *; omega)).symm
    dsimp only [k] at haddr_k; rwa [haddr_k] at h
  have hp40 : (payloadK ++ pad).length = 40 := by rw [List.length_append, hpad]; dsimp [k]; omega
  refine IRReaches.conseq ?_ hcont
  sep_rw [Entails.of_eq hjoin, pack_sm_err_copy (block := block) hsret hcopy hne23 hnd hp40 htail64]; sep_frame

private theorem ir_pack_sm_err_q0 {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} {P Frame : SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (err : SignalProtocolError)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hperm : P ⊢
      (ptsTo sretPtr .full (Arm64.leBytes128 (Arm64.word128OfBytesLE
        (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)) ∗
        ptsToUninit (sretPtr + 0x10#64) 104) ∗ Frame)
    (hcont : IRReaches signalMsgTryFromIR callees ab post bid args
      (SignalMessageResultOwn block sretPtr .full (.error err) ∗ Frame) (tailPost := tailPost)) :
    IRReaches signalMsgTryFromIR callees ab post bid args P (tailPost := tailPost) := by
  let u := leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)
  have hu : u.length = 16 := by simp [u, leBytes64]
  have hq : ptsTo sretPtr .full (Arm64.leBytes128 (Arm64.word128OfBytesLE u 0)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗
       ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag)) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hu]), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hu)]
    dsimp only [u]; rw [ptsTo_append (by dsimp [leBytes64]; omega),
      show (leBytes64 vecNoneNicheWord).length = 8 from rfl]; rfl
  refine ir_pack_sm_err block sretPtr tag [] err hsret hcopy hne23 hnd (by decide) ?_ hcont
  refine Entails.trans hperm ?_
  rw [hq, List.length_nil, ptsTo_nil]; dsimp only [Nat.add_zero, Nat.sub_zero]; sep_frame

private theorem cleanupVecOwn_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    CleanupVecOwn block capW ptrW ⊢
      ∃ₛ allocCap : Nat,
        ⌜(allocCap = 0 ∧ (capW = vecNoneNicheWord ∨ capW = 0#64)) ∨
          (1 ≤ allocCap ∧ allocCap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 allocCap ∧
            ptrW ≠ 0#64 ∧ ptrW.toNat + allocCap ≤ 2 ^ 64)⌝ ∗
        (if allocCap = 0 then emp else ptsToUninit ptrW allocCap ∗ block ptrW allocCap) :=
  Entails.rfl

private theorem optVecHeap_none_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64) :
    OptVecHeapOwn block capW ptrW none ⊢ ⌜capW = vecNoneNicheWord⌝ ∗ emp :=
  Entails.rfl

private theorem optVecHeap_some_open (block : BitVec 64 → Nat → SepProp) (capW ptrW : BitVec 64)
    (bs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some bs) ⊢
      ∃ₛ cap : Nat,
        ⌜capW = BitVec.ofNat 64 cap ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64⌝ ∗
        (if cap = 0 then emp else ptsTo ptrW .full bs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptrW cap) :=
  Entails.rfl

private theorem optVecHeap_none_or_cap (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (opt : Option (List (BitVec 8))) :
    OptVecHeapOwn block capW ptrW opt ⊢
      ⌜capW = vecNoneNicheWord ∨ ∃ cap : Nat, cap < 2 ^ 63 ∧ capW = BitVec.ofNat 64 cap⌝ ∗
      OptVecHeapOwn block capW ptrW opt := by
  cases opt with
  | none =>
    dsimp only [OptVecHeapOwn]
    exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left (Or.inl h) (pure_sepConj_intro_left h Entails.rfl)
  | some bs =>
    dsimp only [OptVecHeapOwn]
    refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
    refine pure_sepConj_intro_left (Or.inr ⟨cap, hc63, hcw⟩) ?_
    exact Entails.trans (pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd⟩ Entails.rfl)
      (sepExists_intro (fun c =>
        ⌜capW = BitVec.ofNat 64 c ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
        (if c = 0 then emp else ptsTo ptrW .full bs ∗
          ptsToUninit (ptrW + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block ptrW c)) cap)

/-! ## 2. Protobuf Decode Error Join (`sm_proto_err_at_3b8`, `B70..B78, B81..B83`) -/

private def smErrCalleeSpecs (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeStack : Nat) : List (IRCallSpec → Prop) :=
  [ fun _ => False,
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr req pa sa freeStack),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun s => ∃ boxPtr pa sa, s = abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec heap block boxPtr 4 pa sa freeStack),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False ]

private def smErrCalleeEnv (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl signalMsgTryFromMachCFG.symSigs (smErrCalleeSpecs heap block freeStack)

private theorem smErrCalleeEnv_symAddr_24 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeStack : Nat) :
    (smErrCalleeEnv pl heap block freeStack).symAddr 24 = pl.atomAddr cst16_off4f0Atom.id := by
  change pl.atomAddr cst16_off4f0Atom.id + 0#64 = _; bv_omega

private theorem smErrCalleeEnv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    CalleeAbiEnv onExit smTryFromAtom pl ctx (smSubStackNeed m)
      signalMsgTryFromMachCFG.symSigs (smErrCalleeEnv pl m.Heap m.Block m.freeStackNeed)
      signalMsgTryFromMachCFG.sretSyms := by
  obtain ⟨hfree_le, hdrop_le, _, _⟩ := sm_post_stack_bounds m
  refine calleeAbiEnv_ofList fun i P hP => ?_; dsimp only [smErrCalleeSpecs] at hP
  match i with
  | 1 =>
    cases hP
    exact calleeEntryOk_abi (symName := rustDeallocSym) (argCount := 3) (retCount := 0)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨ptr, req, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hfree_le, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩)
  | 6 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := dropGlueDecodeErrorAtom.id) (argCount := 1) (retCount := 0)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨boxPtr, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hdrop_le, drop_glue_decode_error_box_atom_ok m boxPtr 4 pa sa hpl hadrop hrt hm⟩)
  | 0 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    cases hP; exact calleeEntryOk_data
  | _ + 25 => cases hP

private theorem sm_err_from_81 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {freeStack : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (spF sretPtr boxPtr : BitVec 64) (pa sa : Nat)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hpost : SignalMessageResultOwn block sretPtr .full (.error .invalidProtobufEncoding) ∗
      heap pa sa ∗ Rest ⊢ Post) :
    let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
    IRReaches signalMsgTryFromIR (smErrCalleeEnv pl heap block freeStack) ab
      (fun _ => ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post ∗ ro4f0) 81
      [.i64 boxPtr, .i64 sretPtr]
      (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗
        heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) := by
  intro ro4f0
  ir_enter
  ir_call (abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec heap block boxPtr 4 pa sa freeStack))
  rotate_left 1; · dsimp only [calleePredAt, smErrCalleeSpecs]; exact ⟨boxPtr, pa, sa, rfl⟩
  ir_steps; rw [smErrCalleeEnv_symAddr_24]
  have hro_len : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))).length = 16 := by
    simp [leBytes64]
  ir_sep_rw [show ro4f0 = ptsToU128 (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (Arm64.word128OfBytesLE (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))) 0) by
    dsimp only [ro4f0]; change ptsTo _ .discarded _ = ptsTo _ .discarded (Arm64.leBytes128 _)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hro_len]), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hro_len)]]
  ir_steps; ir_enter
  ir_sep_rw [show ptsToUninit sretPtr 120 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 104) from
    ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide)]
  ir_steps
  refine ir_pack_sm_err_q0 block sretPtr (ro16SpeTag cst16_off4f0Atom) .invalidProtobufEncoding
    hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf
    (by sep_frame; exact Entails.rfl) ?_
  ir_enter; ir_ret
  sep_rw [hpost]; sep_cancel

private theorem sm_err_ir_70 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {freeStack : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (sretPtr slicePtr boxPtr : BitVec 64) (bsLen pa sa : Nat) (verByte : BitVec 8)
    (pErr : ProtoSignalMessage)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64) (hbox_nz : boxPtr ≠ 0#64)
    (hpost : SignalMessageResultOwn block sretPtr .full (.error .invalidProtobufEncoding) ∗
      heap pa sa ∗ Rest ⊢ Post) :
    let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
    IRReaches signalMsgTryFromIR (smErrCalleeEnv pl heap block freeStack) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 70
      [.i64 boxPtr, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 0x88#64) 16 ∗
        SmProtoFieldsOwn block (ab 0) pErr ∗ ptsToUninit (ab 0 + 0x108#64) 56 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗
        heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) := by
  intro ro4f0
  unfold SmProtoFieldsOwn
  ir_open_inv (optVecU8_to_words block (ab 0 + 0x98#64) pErr.ratchetKey) as ⟨rkCapW, rkPtrW, rkLenW, ⟨_, _⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xb0#64) pErr.ciphertext) as ⟨ctCapW, ctPtrW, ctLenW, ⟨_, _⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xc8#64) pErr.pqRatchet) as ⟨pqCapW, pqPtrW, pqLenW, ⟨_, _⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xe0#64) pErr.addresses) as ⟨addrCapW, addrPtrW, addrLenW, ⟨_, _⟩⟩
  ir_sep_rw [show ptsToUninit (ab 0) 136 =
      (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x40#64) 8 ∗ ptsToUninit (ab 0 + 0x48#64) 8 ∗ ptsToUninit (ab 0 + 0x50#64) 56) by
    rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 72) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 64) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 56) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_enter; ir_steps
  ir_branch hbz; · exact False.elim (hbox_nz (beq_iff_eq.mp hbz))
  refine IRReaches.bupd (by
    sep_rw [optVecHeapOwn_to_cleanup block rkCapW rkPtrW pErr.ratchetKey,
      optVecHeapOwn_to_cleanup block ctCapW ctPtrW pErr.ciphertext,
      optVecHeapOwn_to_cleanup block pqCapW pqPtrW pErr.pqRatchet,
      optVecHeapOwn_to_cleanup block addrCapW addrPtrW pErr.addresses,
      optU32_to_uninit (ab 0 + 0xf8#64) pErr.counter,
      optU32_to_uninit (ab 0 + 0x100#64) pErr.previousCounter]; exact bupd_intro _) ?_
  ir_alloca_reclaim (ab 0 + 0x50#64) 240 [56, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 56]
  suffices h73 : IRReaches signalMsgTryFromIR (smErrCalleeEnv pl heap block freeStack) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 73
      [.i64 ctCapW, .i64 pqCapW, .i64 ctPtrW, .i64 addrCapW, .i64 boxPtr, .i64 sretPtr]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block ctCapW ctPtrW ∗ CleanupVecOwn block pqCapW pqPtrW ∗
        CleanupVecOwn block addrCapW addrPtrW ∗
        ProstDecodeErrorBoxOwn block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗
        heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) by
    ir_open_inv (cleanupVecOwn_open block rkCapW rkPtrW) as ⟨rkC, hrkC⟩
    ir_enter; ir_branch hlt
    · rcases hrkC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
      · simp only [↓reduceIte]; exact IRReaches.conseq (by sep_frame) h73
      · exfalso; change ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 rkC) 1#64) = true at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_pos_cap h1 h63] at hlt; cases hlt
    · rcases hrkC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbnd⟩
      · exfalso; change ConditionHolds .LT (AtomSep.subPState rkCapW 1#64) = false at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_zero_or_neg1 hz] at hlt; cases hlt
      · have hne0 : rkC ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]; ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block rkPtrW rkC pa sa freeStack))
        rotate_left 1; · dsimp only [calleePredAt, smErrCalleeSpecs]; exact ⟨rkPtrW, rkC, pa, sa, rfl⟩
        ir_steps; exact IRReaches.conseq (by sep_frame) h73
  suffices h75 : IRReaches signalMsgTryFromIR (smErrCalleeEnv pl heap block freeStack) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 75
      [.i64 pqCapW, .i64 addrCapW, .i64 boxPtr, .i64 sretPtr]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block pqCapW pqPtrW ∗ CleanupVecOwn block addrCapW addrPtrW ∗
        ProstDecodeErrorBoxOwn block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗
        heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) by
    ir_open_inv (cleanupVecOwn_open block ctCapW ctPtrW) as ⟨ctC, hctC⟩
    ir_enter; ir_branch hlt
    · rcases hctC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
      · simp only [↓reduceIte]; exact IRReaches.conseq (by sep_frame) h75
      · exfalso; change ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 ctC) 1#64) = true at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_pos_cap h1 h63] at hlt; cases hlt
    · rcases hctC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbnd⟩
      · exfalso; change ConditionHolds .LT (AtomSep.subPState ctCapW 1#64) = false at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_zero_or_neg1 hz] at hlt; cases hlt
      · have hne0 : ctC ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]; ir_enter
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ctPtrW ctC pa sa freeStack))
        rotate_left 1; · dsimp only [calleePredAt, smErrCalleeSpecs]; exact ⟨ctPtrW, ctC, pa, sa, rfl⟩
        ir_steps; exact IRReaches.conseq (by sep_frame) h75
  suffices h77 : IRReaches signalMsgTryFromIR (smErrCalleeEnv pl heap block freeStack) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 77
      [.i64 addrCapW, .i64 boxPtr, .i64 sretPtr]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗ CleanupVecOwn block addrCapW addrPtrW ∗
        ProstDecodeErrorBoxOwn block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗
        heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) by
    ir_open_inv (cleanupVecOwn_open block pqCapW pqPtrW) as ⟨pqC, hpqC⟩
    ir_enter; ir_branch hlt
    · rcases hpqC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
      · simp only [↓reduceIte]; exact IRReaches.conseq (by sep_frame) h77
      · exfalso; change ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 pqC) 1#64) = true at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_pos_cap h1 h63] at hlt; cases hlt
    · rcases hpqC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbnd⟩
      · exfalso; change ConditionHolds .LT (AtomSep.subPState pqCapW 1#64) = false at hlt
        rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_zero_or_neg1 hz] at hlt; cases hlt
      · have hne0 : pqC ≠ 0 := by omega
        simp only [hne0, ↓reduceIte]; ir_enter; ir_steps
        ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block pqPtrW pqC pa sa freeStack))
        rotate_left 1; · dsimp only [calleePredAt, smErrCalleeSpecs]; exact ⟨pqPtrW, pqC, pa, sa, rfl⟩
        ir_steps; exact IRReaches.conseq (by sep_frame) h77
  ir_open_inv (cleanupVecOwn_open block addrCapW addrPtrW) as ⟨adC, hadC⟩
  ir_enter; ir_branch hlt
  · rcases hadC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
    · simp only [↓reduceIte]
      ir_alloca_reclaim (ab 0) 320 [64, 8, 8, 240]
      exact IRReaches.conseq (by sep_frame) (sm_err_from_81 (ab 0) sretPtr boxPtr pa sa hsret hpost)
    · exfalso; change ConditionHolds .LT (AtomSep.subPState (BitVec.ofNat 64 adC) 1#64) = true at hlt
      rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_pos_cap h1 h63] at hlt; cases hlt
  · rcases hadC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, hbnd⟩
    · exfalso; change ConditionHolds .LT (AtomSep.subPState addrCapW 1#64) = false at hlt
      rw [AtomSep.conditionHolds_LT_subPState, slt_one_of_zero_or_neg1 hz] at hlt; cases hlt
    · have hne0 : adC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block addrPtrW adC pa sa freeStack))
      rotate_left 1; · dsimp only [calleePredAt, smErrCalleeSpecs]; exact ⟨addrPtrW, adC, pa, sa, rfl⟩
      ir_steps
      ir_alloca_reclaim (ab 0) 320 [64, 8, 8, 240]
      exact IRReaches.conseq (by sep_frame) (sm_err_from_81 (ab 0) sretPtr boxPtr pa sa hsret hpost)

/-- Protobuf decode error join (`+0x3b8..+0x470`, `r.x24 ≠ 0`): drops any partially-decoded
`Vec<u8>` fields, drops `Box<prost::DecodeError>`, writes `Err(InvalidProtobufEncoding)` to
`sretPtr`, and runs the shared epilogue. -/
theorem sm_proto_err_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64)
    (bsLen pa sa : Nat) (verByte : BitVec 8) (pErr : ProtoSignalMessage)
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hs : SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx24 : r.x24 ≠ 0#64)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  obtain ⟨mb, hmb, hoff⟩ := smB70_mb
  obtain ⟨hbin, hinit, hba⟩ := smB70_init (smSubStackNeed m)
  have ⟨ha0, _⟩ := ab_eq_spF (smSubStackNeed m) rb0 spF hspF_def
  let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_4f0_pts hpl hcodecs)
  have hcallees :=
    ((smErrCalleeEnv_ok m hpl hadrop hrt hm).toOn (· ∈ signalMsgTryFromMachCFG.liveCallOffsets)).toTail
      (tailMaxCalleeStack := 432 + smSubStackNeed m) (Nat.le_add_left _ _) |>.toSp (rb0.sp - 432#64) rb0.sp
  have hir := sm_err_ir_70 (pl := pl) (freeStack := m.freeStackNeed)
    (ab := allocaBaseOf (smPostHints (smSubStackNeed m)).layout rb0.sp)
    sretPtr slicePtr r.x24 bsLen pa sa verByte pErr hsret hx24 hpost
  rw [ha0] at hir
  have hlift := liftFnBlock_reaches_sp_on (flavor := .sysv) (m := signalMsgTryFromMachCFG)
    (hints := smPostHints (smSubStackNeed m)) (fn := signalMsgTryFromIR) (dq := .discarded) (stackVals := [])
    (irPost := fun _ => ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post ∗ ro4f0)
    (irTailPost := fun _ => Post ∗ ro4f0) (exitHook := fun _ _ _ => False)
    (finalPost := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post)
    hcode smPostGot_ok (smDecompGot_ok (smSubStackNeed m))
    (allBlockIn64_withMaxCalleeStack (smSubStackNeed m) signalMsgTryFrom_all64) h432_le hcallees
    hir.toExit
    (fun _ => by
      rw [sm_ret_allocas (smSubStackNeed m) rb0 spF hspF_def]
      change _ ⊢ |==> ((ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ emp) ∗ (Post ∗ ro4f0))
      exact Entails.trans (by sep_frame) (bupd_intro _))
    (fun rb' _ hcs _ => by
      change (regsOwn rb' ∗ StackBelow rb0.sp (432 + smSubStackNeed m) ∗
        stackArgsOwn rb0.sp .discarded [] ∗ (Post ∗ ro4f0)) ⊢ _
      exact sm_ret_post_pack m rb0 rb' Post ro4f0 hcs)
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
    hmb hbin hinit hba (smB70_fnStateRel (smSubStackNeed m) rb0 r spF sretPtr slicePtr bsLen verByte hsp0 h432_le hspF_def hs)
    ⟨by dsimp only [smPostHints, FrameLayout.numStackArgs]; rfl, fun _ _ h => by cases h⟩
  rw [hoff] at hlift
  refine Reaches.mono_pre ?_ hlift
  have hfp := smCalleeSavedArea_to_framePrivate pl rb0
    ([.i64 r.x24, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)] : List Val).reverse
    smB70St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB70St0.slots smB70_slots_eq
    (smPostHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
  rw [show (smPostHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
    show (smPostHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
  dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp]; sep_frame

/-! ## 3. Ok-Path Callee Env, Pure Helpers, & Cleanup Chain (`B100..B109`) -/

private def smOkCalleeSpecs (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (freeStack mallocStack vecStack : Nat) : List (IRCallSpec → Prop) :=
  [ fun _ => False,
    fun s => ∃ ptr req pa sa, s = abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ptr req pa sa freeStack),
    fun _ => False,
    fun s => ∃ sretPtr slicePtr dq bs, s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dq bs),
    fun _ => False,
    fun s => ∃ selfPtr rv pa sa, s = abiCallSpec 1 1 (dropGlueSpeValSpec heap block selfPtr rv pa sa freeStack),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun s => ∃ slicePtr dq bs pa sa, s = abiCallSpec 2 2 (boxSliceTryCloneSpec heap block slicePtr dq bs pa sa mallocStack),
    fun s => ∃ selfPtr bs pa sa, s = abiCallSpec 1 2 (vecIntoBoxedSliceBudgetSpec heap block selfPtr bs pa sa vecStack),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False ]

private def smOkCalleeEnv (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (freeStack mallocStack vecStack : Nat) : CalleeEnv :=
  calleeEnvOfList pl signalMsgTryFromMachCFG.symSigs (smOkCalleeSpecs heap block freeStack mallocStack vecStack)

private theorem smOkCalleeEnv_symAddr_24 (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (fs ms vs : Nat) :
    (smOkCalleeEnv pl heap block fs ms vs).symAddr 24 = pl.atomAddr cst16_off4f0Atom.id := by
  change pl.atomAddr cst16_off4f0Atom.id + 0#64 = _; bv_omega

private theorem smOkCalleeEnv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64) :
    CalleeAbiEnv onExit smTryFromAtom pl ctx (smSubStackNeed m)
      signalMsgTryFromMachCFG.symSigs
      (smOkCalleeEnv pl m.Heap m.Block m.freeStackNeed m.mallocStackNeed
        (Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed)))
      signalMsgTryFromMachCFG.sretSyms := by
  obtain ⟨hfree_le, hdrop_le, hvec_le, hbox_le⟩ := sm_post_stack_bounds m
  refine calleeAbiEnv_ofList fun i P hP => ?_; dsimp only [smOkCalleeSpecs] at hP
  match i with
  | 1 =>
    cases hP
    exact calleeEntryOk_abi (symName := rustDeallocSym) (argCount := 3) (retCount := 0)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨ptr, req, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hfree_le, dealloc_no_refund_in_runtime_ctx m ptr req pa sa hpl hrt hm⟩)
  | 3 =>
    cases hP
    exact calleeEntryOk_abi_sret (symName := publicKeyDeserializeSym) (argCount := 2) (retCount := 0)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨sretPtr, slicePtr, dq, bs, rfl⟩
          exact ⟨_, rfl, {}, Nat.zero_le _,
            public_key_deserialize_sym_ok sretPtr slicePtr dq bs hpl hcore hlog hlog_align hlog_bnd⟩)
  | 5 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := dropGlueSpeAtom.id) (argCount := 1) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨selfPtr, rv, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hdrop_le, drop_glue_spe_val_atom_ok m selfPtr rv pa sa hpl hadrop hrt hm⟩)
  | 10 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := boxSliceTryCloneAtom.id) (argCount := 2) (retCount := 2)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨slicePtr, dq, bs, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hbox_le, box_slice_try_clone_ratchet_ok m slicePtr dq bs pa sa hpl hratchet hrt hm⟩)
  | 11 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := vecIntoBoxedSliceAtom.id) (argCount := 1) (retCount := 2)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨selfPtr, bs, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hvec_le, vec_into_boxed_slice_budget_atom_ok m selfPtr bs pa sa hpl hadrop hrt hm hshrink⟩)
  | 0 | 2 | 4 | 6 | 7 | 8 | 9 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    cases hP; exact calleeEntryOk_data
  | _ + 25 => cases hP

private theorem leBytes64_pack_u32 (lo hi : BitVec 32) :
    Arm64.leBytes64 ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) =
      Arm64.leBytes32 lo ++ Arm64.leBytes32 hi := by
  have hlo : ∀ k, 32 ≤ k → lo.getLsbD k = false := fun k hk => by
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) hk))]
  simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i hi'; simp [
      show i < 32 by omega, show i < 64 by omega,
      show 8 + i < 32 by omega, show 8 + i < 64 by omega,
      show 16 + i < 32 by omega, show 16 + i < 64 by omega,
      show 24 + i < 32 by omega, show 24 + i < 64 by omega,
      show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega,
      show 40 + i < 64 by omega, show ¬ (40 + i < 32) by omega, show 40 + i - 32 = 8 + i by omega,
      show 48 + i < 64 by omega, show ¬ (48 + i < 32) by omega, show 48 + i - 32 = 16 + i by omega,
      show 56 + i < 64 by omega, show ¬ (56 + i < 32) by omega, show 56 + i - 32 = 24 + i by omega,
      hlo (40 + i) (by omega), hlo (48 + i) (by omega), hlo (56 + i) (by omega)])

private theorem ptsToU32_pair_eq_u64 (p : BitVec 64) (lo hi : BitVec 32) :
    (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) =
      ptsToU64 p .full ((hi.zeroExtend 64 <<< 32) ||| lo.zeroExtend 64) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [leBytes64_pack_u32, ptsTo_append (by simp [Arm64.leBytes32])]
  simp [Arm64.leBytes32]

private theorem optU32_to_u32_pair (ptr : BitVec 64) (opt : Option (BitVec 32)) :
    OptU32WordAt ptr .full opt ⊢
      ∃ₛ v : BitVec 32,
        ⌜(match opt with | none => True | some x => v = x) ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU32 ptr .full (optU32Tag opt) ∗ ptsToU32 (ptr + 4#64) .full v := by
  cases opt with
  | none =>
    dsimp only [OptU32WordAt, optU32Tag]
    refine sepExists_elim fun pad => pure_sepConj_elim_left fun ⟨h8, hp4⟩ => ?_
    let w := Arm64.word32OfBytesLE pad 0
    have hw : ptsTo (ptr + 4#64) .full pad = ptsToU32 (ptr + 4#64) .full w := by
      dsimp only [ptsToU32, w]
      rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hp4)]
    rw [hw]
    refine Entails.trans (pure_sepConj_intro_left ⟨trivial, h8⟩ Entails.rfl)
      (sepExists_intro (fun v => ⌜True ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr .full 0#32 ∗ ptsToU32 (ptr + 4#64) .full v) w)
  | some x =>
    dsimp only [OptU32WordAt, optU32Tag]
    refine pure_sepConj_elim_left fun h8 => ?_
    refine Entails.trans (pure_sepConj_intro_left ⟨rfl, h8⟩ Entails.rfl)
      (sepExists_intro (fun v => ⌜v = x ∧ ptr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 ptr .full 1#32 ∗ ptsToU32 (ptr + 4#64) .full v) x)

private theorem deserialize_err_cases {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (h : PublicKey.deserialize rkBs = .error err) :
    err = .noKeyTypeIdentifier ∨ (∃ t, err = .badKeyType t) ∨ (∃ n, err = .badKeyLength n) := by
  unfold PublicKey.deserialize at h
  cases rkBs with
  | nil => injection h with he; exact Or.inl he.symm
  | cons t rest =>
    dsimp only at h
    split at h
    · injection h with he; exact Or.inr (Or.inl ⟨t, he.symm⟩)
    · split at h
      · nomatch h
      · injection h with he; exact Or.inr (Or.inr ⟨_, he.symm⟩)

private theorem smNonDup_curve_err {rkBs : List (BitVec 8)} {err : SignalProtocolError}
    (h : PublicKey.deserialize rkBs = .error err) : SmNonDupErr err := by
  rcases deserialize_err_cases h with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩ <;>
    exact ⟨fun _ _ h => SignalProtocolError.noConfusion h,
      fun _ _ h => SignalProtocolError.noConfusion h,
      fun h => SignalProtocolError.noConfusion h⟩

private theorem list_len32_ex : ∀ {bs : List (BitVec 8)}, bs.length = 32 →
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31,
      bs = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
            b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
    b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
    b24 :: b25 :: b26 :: b27 :: b28 :: b29 :: b30 :: b31 :: [], _ =>
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
     b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩

private theorem vecIntoBoxed_cost_bounds {bs : List (BitVec 8)} {bsLen : Nat}
    (hle : bs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32) :
    bs.length ≤ MAX_MALLOC_REQ ∧
    vecIntoBoxedPhysCost bs ≤ bytesMergeStepPhys bsLen ∧
    vecIntoBoxedSlotsCost bs ≤ 36 := by
  refine ⟨by unfold MAX_MALLOC_REQ; omega, ?_, ?_⟩
  · unfold vecIntoBoxedPhysCost; split; · exact Nat.zero_le _
    · exact reallocPhysCost_le_stepPhys hle
  · unfold vecIntoBoxedSlotsCost; split; · exact Nat.zero_le _
    · exact reallocSlotsCost_le_36 bs.length

private theorem add1_eq_of_cap {cap : Nat} (hc63 : cap < 2 ^ 63) :
    ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = false ∧
    ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true := by
  have hne : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega
  simp [ConditionHolds, hne]

private def RkTailOwn (block : BitVec 64 → Nat → SepProp)
    (ptrW : BitVec 64) (cap : Nat) (rkBs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (cap - rkBs.length) ∗ block ptrW cap

private theorem optVecHeap_rk_split (block : BitVec 64 → Nat → SepProp)
    (capW ptrW : BitVec 64) (rkBs : List (BitVec 8)) :
    OptVecHeapOwn block capW ptrW (some rkBs) ⊢
      ∃ₛ cap : Nat,
        ⌜capW = BitVec.ofNat 64 cap ∧ rkBs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          ptrW ≠ 0#64 ∧ ptrW.toNat + cap ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  refine sepExists_elim fun cap => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro (fun c =>
    ⌜capW = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64 ∧ ptrW.toNat + rkBs.length ≤ 2 ^ 64⌝ ∗
    ptsTo ptrW .full rkBs ∗
    (if c = 0 then emp else ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)) cap)
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]
    exact pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd, by omega⟩ (by sep_frame)
  · simp only [hc0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨hcw, hle, hc63, hnz, hbnd, by omega⟩ (by sep_frame)

private theorem ptsToU64_split_u32 (p w : BitVec 64) :
    ptsToU64 p .full w = (ptsToU32 p .full (w.truncate 32) ∗ ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  have hw : w = ((w >>> 32).truncate 32).zeroExtend 64 <<< 32 ||| (w.truncate 32).zeroExtend 64 := by
    ext i hi
    by_cases h32 : i < 32
    · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, h32, BitVec.getLsbD_eq_getElem, hi]
    · simp [BitVec.getElem_or, BitVec.getElem_shiftLeft, h32, BitVec.getLsbD_eq_getElem, hi,
        show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  conv_lhs => rw [hw]
  exact (ptsToU32_pair_eq_u64 p (w.truncate 32) ((w >>> 32).truncate 32)).symm

private theorem optVecHeap_rk_rejoin (block : BitVec 64 → Nat → SepProp)
    {ptrW : BitVec 64} {cap : Nat} {rkBs : List (BitVec 8)}
    (hle : rkBs.length ≤ cap) (hc63 : cap < 2 ^ 63)
    (hnz : ptrW ≠ 0#64) (hbnd : ptrW.toNat + cap ≤ 2 ^ 64) :
    (ptsTo ptrW .full rkBs ∗ RkTailOwn block ptrW cap rkBs) ⊢
      OptVecHeapOwn block (BitVec.ofNat 64 cap) ptrW (some rkBs) := by
  unfold OptVecHeapOwn RkTailOwn; dsimp only
  refine Entails.trans ?_ (sepExists_intro (fun c =>
    ⌜BitVec.ofNat 64 cap = BitVec.ofNat 64 c ∧ rkBs.length ≤ c ∧ c < 2 ^ 63 ∧
      ptrW ≠ 0#64 ∧ ptrW.toNat + c ≤ 2 ^ 64⌝ ∗
    (if c = 0 then emp else ptsTo ptrW .full rkBs ∗
      ptsToUninit (ptrW + BitVec.ofNat 64 rkBs.length) (c - rkBs.length) ∗ block ptrW c)) cap)
  by_cases hc0 : cap = 0
  · have hnil : rkBs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc0 hnil; simp only [↓reduceIte, ptsTo_nil]
    exact pure_sepConj_intro_left ⟨trivial, by omega, hc63, hnz, by omega⟩ (by sep_frame)
  · simp only [hc0, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨trivial, hle, hc63, hnz, hbnd⟩ (by sep_frame)

private def PqReadyOwn (block : BitVec 64 → Nat → SepProp)
    (capW ptrW lenW : BitVec 64) (pqBs : List (BitVec 8)) : SepProp :=
  (⌜capW = 0#64 ∧ ptrW = 1#64 ∧ lenW = 0#64 ∧ pqBs = []⌝ ∗ emp) ∨ₛ
  (⌜lenW = BitVec.ofNat 64 pqBs.length⌝ ∗ OptVecHeapOwn block capW ptrW (some pqBs))

private theorem pack_pqReady_to_vec (block : BitVec 64 → Nat → SepProp)
    {hdr capW ptrW lenW : BitVec 64} {pqBs : List (BitVec 8)}
    (hhdr : hdr.toNat + 24 ≤ 2 ^ 64) :
    (PqReadyOwn block capW ptrW lenW pqBs ∗
      ptsToU64 hdr .full capW ∗ ptsToU64 (hdr + 8#64) .full ptrW ∗
      ptsToU64 (hdr + 16#64) .full lenW) ⊢
      RustVecU8Own block hdr .full pqBs := by
  unfold PqReadyOwn; rw [AtomSep.sepOr_sepConj_left]
  refine AtomSep.sepOr_elim ?_ ?_
  · simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hc, hp, hl, hnil⟩ => ?_
    subst hc hp hl hnil; exact Entails.trans (by sep_frame) (pack_rustVecU8_empty block hhdr)
  · simp only [sepConj_assoc]; refine pure_sepConj_elim_left fun hl => ?_
    subst hl; exact repack_rustVecU8_from_heapOwn block hhdr

private def AddrReadyOwn (block : BitVec 64 → Nat → SepProp)
    (w0 w1 : BitVec 64) (optAddr : Option (List (BitVec 8))) : SepProp :=
  match optAddr with
  | none => ⌜w0 = 0#64⌝ ∗ emp
  | some addrBs => BoxSliceRetOwn block w0 w1 addrBs

private theorem pack_addrReady_to_optBox (block : BitVec 64 → Nat → SepProp)
    {hdr w0 w1 : BitVec 64} {optAddr : Option (List (BitVec 8))}
    (hhdr : hdr.toNat + 16 ≤ 2 ^ 64) :
    (AddrReadyOwn block w0 w1 optAddr ∗
      ptsToU64 hdr .full w0 ∗ ptsToU64 (hdr + 8#64) .full w1) ⊢
      OptBoxSliceOwn block hdr .full optAddr := by
  cases optAddr with
  | none =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]; simp only [sepConj_assoc]
    refine pure_sepConj_elim_left fun hw0 => ?_; subst hw0
    refine Entails.trans ?_ (sepExists_intro (fun tl =>
      ⌜hdr.toNat + 16 ≤ 2 ^ 64 ∧ tl.length = 8⌝ ∗ ptsToU64 hdr .full 0#64 ∗ ptsTo (hdr + 8#64) .full tl)
      (leBytes64 w1))
    dsimp only [ptsToU64]; exact pure_sepConj_intro_left ⟨hhdr, rfl⟩ (by sep_frame)
  | some addrBs =>
    dsimp only [AddrReadyOwn, OptBoxSliceOwn]
    exact Entails.trans (by sep_frame) (rustBoxSliceOwn_of_ret hhdr)

private theorem sm_ok_cleanup_107 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (addrCapW addrPtrW : BitVec 64) (pa sa : Nat)
    (hpost : heap pa sa ∗ Rest ⊢ Post) :
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post) 107
      [.i64 addrCapW]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToUninit (ab 0 + 0x48#64) 248 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block addrCapW addrPtrW ∗ heap pa sa ∗ Rest)
      (tailPost := fun _ => Post) := by
  ir_open_inv (cleanupVecOwn_open block addrCapW addrPtrW) as ⟨adC, hadC⟩
  ir_enter; ir_branch hhi
  · rcases hadC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
    · simp only [↓reduceIte]; ir_alloca_reclaim (ab 0) 320 [64, 8, 248]
      ir_enter; ir_ret; sep_rw [hpost]; sep_frame
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 adC - 1#64) 3#64) = true at hhi
      rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
  · rcases hadC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (addrCapW - 1#64) 3#64) = false at hhi
      rw [hi_cmn3_sub1_of_zero_or_neg1 hz] at hhi; cases hhi
    · have hne0 : adC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter; ir_steps; ir_enter
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block addrPtrW adC pa sa fs))
      rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨addrPtrW, adC, pa, sa, rfl⟩
      ir_steps; ir_alloca_reclaim (ab 0) 320 [64, 8, 248]
      ir_enter; ir_ret; sep_rw [hpost]; sep_frame

private theorem sm_ok_cleanup_105 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (pqCapW pqPtrW addrCapW addrPtrW : BitVec 64) (pa sa : Nat)
    (hpost : heap pa sa ∗ Rest ⊢ Post) :
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post) 105
      [.i64 pqCapW, .i64 addrCapW]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block pqCapW pqPtrW ∗ CleanupVecOwn block addrCapW addrPtrW ∗
        heap pa sa ∗ Rest)
      (tailPost := fun _ => Post) := by
  ir_open_inv (cleanupVecOwn_open block pqCapW pqPtrW) as ⟨pqC, hpqC⟩
  ir_enter; ir_branch hhi
  · rcases hpqC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
    · simp only [↓reduceIte]; ir_alloca_reclaim (ab 0 + 0x48#64) 248 [8, 240]
      exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_107 addrCapW addrPtrW pa sa hpost)
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 pqC - 1#64) 3#64) = true at hhi
      rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
  · rcases hpqC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (pqCapW - 1#64) 3#64) = false at hhi
      rw [hi_cmn3_sub1_of_zero_or_neg1 hz] at hhi; cases hhi
    · have hne0 : pqC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter; ir_steps
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block pqPtrW pqC pa sa fs))
      rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨pqPtrW, pqC, pa, sa, rfl⟩
      ir_steps; ir_alloca_reclaim (ab 0 + 0x48#64) 248 [8, 240]
      exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_107 addrCapW addrPtrW pa sa hpost)

private theorem sm_ok_cleanup_102 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64) (pa sa : Nat)
    (hpost : heap pa sa ∗ Rest ⊢ Post) :
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post) 102
      [.i64 ctCapW, .i64 pqCapW, .i64 ctPtrW, .i64 addrCapW]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block ctCapW ctPtrW ∗ CleanupVecOwn block pqCapW pqPtrW ∗
        CleanupVecOwn block addrCapW addrPtrW ∗ heap pa sa ∗ Rest)
      (tailPost := fun _ => Post) := by
  ir_open_inv (cleanupVecOwn_open block ctCapW ctPtrW) as ⟨ctC, hctC⟩
  ir_enter; ir_branch hhi
  · rcases hctC with ⟨rfl, _⟩ | ⟨h1, h63, rfl, _, _⟩
    · simp only [↓reduceIte]
      exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_105 pqCapW pqPtrW addrCapW addrPtrW pa sa hpost)
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (BitVec.ofNat 64 ctC - 1#64) 3#64) = true at hhi
      rw [hi_cmn3_sub1_of_pos_cap h1 h63] at hhi; cases hhi
  · rcases hctC with ⟨rfl, hz⟩ | ⟨h1, h63, rfl, hnz, _⟩
    · exfalso; change ConditionHolds .HI (AtomSep.addPState (ctCapW - 1#64) 3#64) = false at hhi
      rw [hi_cmn3_sub1_of_zero_or_neg1 hz] at hhi; cases hhi
    · have hne0 : ctC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter; ir_enter
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block ctPtrW ctC pa sa fs))
      rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ctPtrW, ctC, pa, sa, rfl⟩
      ir_steps; exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_105 pqCapW pqPtrW addrCapW addrPtrW pa sa hpost)

private theorem sm_ok_cleanup_100 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (rkCap : Nat) (rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW : BitVec 64)
    (pa sa : Nat) (hrk63 : rkCap < 2 ^ 63)
    (hpost : heap pa sa ∗ Rest ⊢ Post) :
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post) 100
      [.i64 (BitVec.ofNat 64 rkCap), .i64 ctCapW, .i64 rkPtrW, .i64 pqCapW, .i64 ctPtrW, .i64 addrCapW]
      (ptsToUninit (ab 0) 64 ∗ ptsToU64 (ab 0 + 0x40#64) .full addrPtrW ∗
        ptsToU64 (ab 0 + 0x48#64) .full pqPtrW ∗ ptsToUninit (ab 0 + 0x50#64) 240 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        CleanupVecOwn block ctCapW ctPtrW ∗ CleanupVecOwn block pqCapW pqPtrW ∗
        CleanupVecOwn block addrCapW addrPtrW ∗ heap pa sa ∗ Rest)
      (tailPost := fun _ => Post) := by
  ir_open_inv (cleanupVecOwn_open block (BitVec.ofNat 64 rkCap) rkPtrW) as ⟨rkC, hrkC⟩
  ir_enter; ir_branch hbz
  · rcases hrkC with ⟨rfl, _⟩ | ⟨h1, h63, hcw, _, _⟩
    · simp only [↓reduceIte]
      exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_102 ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hpost)
    · exfalso; rw [hcw, beq_iff_eq] at hbz; bv_omega
  · rcases hrkC with ⟨rfl, hz⟩ | ⟨h1, h63, hcw, hnz, _⟩
    · exfalso; rcases hz with hneg1 | h0
      · dsimp only [vecNoneNicheWord] at hneg1; bv_omega
      · simp [h0] at hbz
    · have hne0 : rkC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block rkPtrW rkC pa sa fs))
      rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨rkPtrW, rkC, pa, sa, rfl⟩
      ir_steps; exact IRReaches.conseq (by sep_frame) (sm_ok_cleanup_102 ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hpost)

/-! ## 4. Ok-Path Validation, Assembly, & `sm_post_ok_at_3b8` / `sm_join_at_3b8` (`B70..B116`) -/

private theorem wp_drop_spe_copy2 {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {block : BitVec 64 → Nat → SepProp} {ops : List Op} {env : List Val}
    {P Frame : SepProp} {Q : List Val → SepProp → Prop} (slot : BitVec 64) (hbnd : slot.toNat + 48 ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToU64 slot .full 0x8000000000000002#64 ∗ ptsToUninit (slot + 8#64) 40 ∗ Frame)
    (hcont : ∀ pad40 : List (BitVec 8), pad40.length = 40 →
      wpOps callees ab ops env (SignalProtocolErrorValOwn block slot .full (.copy 2 pad40) ∗ Frame) Q) :
    wpOps callees ab ops env P Q := by
  refine wpOps_materialize_uninit_pre (slot + 8#64) 40
    (Entails.trans hperm (by sep_perm)) fun pad40 hpad40 => ?_
  have hpack : (ptsToU64 slot .full 0x8000000000000002#64 ∗ ptsTo (slot + 8#64) .full pad40) ⊢
      SignalProtocolErrorValOwn block slot .full (.copy 2 pad40) := by
    unfold SignalProtocolErrorValOwn
    have hc : isSpeCopyTag 2 = true := by decide
    have hw : (0x8000000000000002#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 2 := rfl
    rw [hw]; exact pure_sepConj_intro_left ⟨hbnd, hc, hpad40⟩ Entails.rfl
  exact wpOps_conseq (by sep_rw [hpack]; sep_frame) (hcont pad40 hpad40)

private theorem boxSliceRetOwn_open (block : BitVec 64 → Nat → SepProp) (p l : BitVec 64)
    (bs : List (BitVec 8)) :
    BoxSliceRetOwn block p l bs ⊢
      ⌜bs.length < 2 ^ 63 ∧ p ≠ 0#64 ∧ p.toNat + bs.length ≤ 2 ^ 64 ∧ l = BitVec.ofNat 64 bs.length⌝ ∗
      (if bs.length = 0 then emp else ptsTo p .full bs ∗ block p bs.length) := Entails.rfl

private theorem bv64_zext_trunc_u8_pair (p7 p8 : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p7))) |||
     BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p8))) <<< 32) =
    ((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) := by
  ext i hi; simp; by_cases h : i < 32
  · simp [h]
  · simp [h, Bool.or_comm]

private theorem bv8_trunc_zext32 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b) = b := by bv_omega

private theorem bv16_trunc_zext32 (w : BitVec 16) :
    BitVec.truncate 16 (BitVec.zeroExtend 32 w) = w := by bv_omega

set_option maxHeartbeats 1600000 in
private theorem sm_ok_ir_113 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physOut slotsOut : Nat) (verByte : BitVec 8) (pk : PublicKey)
    (cnt prevCnt : BitVec 32) (ctBs pqBs : List (BitVec 8))
    (addrs : Option (List (BitVec 8)))
    (rkCap : Nat) (rkCapW rkPtrW ctBoxPtr ctBoxLen ctLenW pqCap' pqPtr' pqLen' pqLenW addrLenW addrW0 addrW1 : BitVec 64)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
     p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : BitVec 8)
    (pa2 sa2 : Nat)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hrkCapW : rkCapW = BitVec.ofNat 64 rkCap) (hrk63 : rkCap < 2 ^ 63)
    (hpk32 : pk.bytes.toList =
      [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
       p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31])
    (hpa2 : (if bs.length = 0 then 0 else mallocPhysCost bs.length) + physOut ≤ pa2)
    (hsa2 : (if bs.length = 0 then 0 else mallocSlotsCost bs.length) + slotsOut ≤ sa2)
    (htry_eq : SignalMessage.tryFrom protoSignalCodec bs =
      .ok { messageVersion := verByte >>> 4, senderRatchetKey := pk, counter := cnt,
            previousCounter := prevCnt, ciphertext := ctBs, pqRatchet := pqBs,
            addresses := addrs, serialized := bs })
    (hpost : ∀ pa' sa', physOut ≤ pa' → slotsOut ≤ sa' →
      SmTryFromResOwn block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
        ptsTo slicePtr dqSlice bs ∗ heap pa' sa' ∗ Rest ⊢ Post) :
    let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 113
      [.i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sretPtr,
       .i64 pqLen', .i64 ctBoxPtr, .i64 pqCap', .i64 ctBoxLen,
       .i64 addrW0, .i64 (verByte.zeroExtend 64), .i64 rkPtrW]
      (ptsToU64 (ab 0) .full ((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) ∗
        ptsToU64 (ab 0 + 8#64) .full addrLenW ∗ ptsToUninit (ab 0 + 0x10#64) 4 ∗
        ptsToU32 (ab 0 + 0x14#64) .full cnt ∗ ptsToU64 (ab 0 + 0x18#64) .full ctLenW ∗
        ptsToU64 (ab 0 + 0x20#64) .full pqLenW ∗ ptsToUninit (ab 0 + 0x28#64) 4 ∗
        ptsToU32 (ab 0 + 0x2c#64) .full prevCnt ∗
        ptsToU64 (ab 0 + 0x30#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
        ptsToU64 (ab 0 + 0x38#64) .full rkCapW ∗
        ptsToU64 (ab 0 + 0x40#64) .full addrW1 ∗ ptsToU64 (ab 0 + 0x48#64) .full pqPtr' ∗
        ptsToU64 (ab 0 + 0x50#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
        ptsToU8 (ab 0 + 0x58#64) .full p31 ∗ ptsToUninit (ab 0 + 0x59#64) 7 ∗
        ptsToU32 (ab 0 + 0x60#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
        ptsToU16 (ab 0 + 0x64#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
        ptsToUninit (ab 0 + 0x66#64) 2 ∗
        ptsTo (ab 0 + 0x68#64) .full [p0, p1, p2] ∗
        ptsToU32 (ab 0 + 0x6b#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
        ptsToUninit (ab 0 + 0x6f#64) 1 ∗ ptsToUninit (ab 0 + 0x70#64) 24 ∗
        ptsToUninit (ab 0 + 0x88#64) 16 ∗ ptsToUninit (ab 0 + 0x98#64) 48 ∗
        ptsToUninit (ab 0 + 0xc8#64) 120 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗
        CleanupVecOwn block (BitVec.ofNat 64 rkCap) rkPtrW ∗
        BoxSliceRetOwn block ctBoxPtr ctBoxLen ctBs ∗
        PqReadyOwn block pqCap' pqPtr' pqLen' pqBs ∗
        AddrReadyOwn block addrW0 addrW1 addrs ∗
        ptsTo slicePtr dqSlice bs ∗ ptsToUninit sretPtr 120 ∗
        heap pa2 sa2 ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) := by
  intro ro4f0
  have h0_6_overlap : ∀ addr : BitVec 64,
      (ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
       ptsTo (addr + 4#64) .full [p4, p5, p6]) =
      (ptsTo addr .full [p0, p1, p2] ∗
       ptsToU32 (addr + 3#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) := fun addr => by
    have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
    have w3 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) = [p3, p4, p5, p6] :=
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p3, p4, p5, p6]) (off := 0) (by simp)
    dsimp only [ptsToU32]; rw [w0, w3]
    have h1 := ptsTo_append (addr := addr) (dq := .full) (bs1 := [p0, p1, p2, p3]) (bs2 := [p4, p5, p6]) (by simp)
    have h2 := ptsTo_append (addr := addr) (dq := .full) (bs1 := [p0, p1, p2]) (bs2 := [p3, p4, p5, p6]) (by simp)
    exact h1.symm.trans h2
  have htake3_p0 : List.take 3 (Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0)) = [p0, p1, p2] := by
    rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)]; rfl
  ir_enter
  have hbsMax : bs.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
  have hcost_ser : if bs.length = 0 then True else mallocPhysCost bs.length ≤ pa2 ∧ mallocSlotsCost bs.length ≤ sa2 := by
    have hnz : bs.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte] at hpa2 hsa2 ⊢; omega
  ir_call (abiCallSpec 2 2 (boxSliceTryCloneSpec heap block slicePtr dqSlice bs pa2 sa2 ms))
  rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨slicePtr, dqSlice, bs, pa2, sa2, rfl⟩
  ir_open_inv (boxSliceRetOwn_open block r0 r1 bs) as ⟨hser63, hserNz, hserBnd, hserLen⟩
  ir_steps
  ir_branch hser_zero; · exfalso; exact hserNz (beq_iff_eq.mp hser_zero)
  ir_sep_rw [show ptsToUninit sretPtr 120 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 16 ∗
       ptsToUninit (sretPtr + 0x20#64) 16 ∗ ptsToUninit (sretPtr + 0x30#64) 8 ∗
       ptsToUninit (sretPtr + 0x38#64) 4 ∗ ptsToUninit (sretPtr + 0x3c#64) 3 ∗
       ptsToUninit (sretPtr + 0x3f#64) 1 ∗ ptsToUninit (sretPtr + 0x40#64) 1 ∗
       ptsToUninit (sretPtr + 0x41#64) 4 ∗ ptsToUninit (sretPtr + 0x45#64) 2 ∗
       ptsToUninit (sretPtr + 0x47#64) 8 ∗ ptsToUninit (sretPtr + 0x4f#64) 8 ∗
       ptsToUninit (sretPtr + 0x57#64) 1 ∗ ptsToUninit (sretPtr + 0x58#64) 16 ∗
       ptsToUninit (sretPtr + 0x68#64) 8 ∗ ptsToUninit (sretPtr + 0x70#64) 1 ∗
       ptsToUninit (sretPtr + 0x71#64) 7) by
    rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64) (m := 16) (n := 88) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64) (m := 16) (n := 72) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64) (m := 8) (n := 64) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64) (m := 4) (n := 60) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64) (m := 3) (n := 57) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64) (m := 1) (n := 56) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64) (m := 1) (n := 55) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64) (m := 4) (n := 51) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64) (m := 2) (n := 49) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64) (m := 8) (n := 41) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64 + 8#64) (m := 8) (n := 33) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64 + 8#64 + 8#64) (m := 1) (n := 32) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64 + 8#64 + 8#64 + 1#64) (m := 16) (n := 16) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64) (m := 8) (n := 8) (by decide),
      ptsToUninit_add (addr := sretPtr + 16#64 + 16#64 + 16#64 + 8#64 + 4#64 + 3#64 + 1#64 + 1#64 + 4#64 + 2#64 + 8#64 + 8#64 + 1#64 + 16#64 + 8#64) (m := 1) (n := 7) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  refine IRReaches.conseq (show _ ⊢ ptsToUninit (sretPtr + 0x71#64) 7 ∗ _ by sep_perm) ?_
  refine IRReaches.materialize_uninit (sretPtr + 0x71#64) 7 fun pad7_out hpad7_out => ?_
  ir_sep_rw [(h0_6_overlap (ab 0 + 0x68#64)).symm]
  ir_sep_rw [show (ptsToU64 (ab 0 + 0x30#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
      ptsToU64 (ab 0 + 0x38#64) .full rkCapW) =
      ptsTo (ab 0 + 0x30#64) .full (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++ leBytes64 rkCapW) by
    dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0)).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_enter; ir_steps
  ir_sep_rw [h0_6_overlap (ab 0 + 0x68#64)]
  ir_steps
  rw [htake3_p0]
  ir_enter; ir_steps
  let sm : SignalMessage :=
    { messageVersion := verByte >>> 4
      senderRatchetKey := pk
      counter := cnt
      previousCounter := prevCnt
      ciphertext := ctBs
      pqRatchet := pqBs
      addresses := addrs
      serialized := bs }
  have hpk_join :
      (ptsTo (sretPtr + 0x38#64) .full [p0, p1, p2] ∗
       ptsToU32 (sretPtr + 0x3b#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
       ptsToU8 (sretPtr + 0x3f#64) .full p7 ∗ ptsToU8 (sretPtr + 0x40#64) .full p8 ∗
       ptsToU32 (sretPtr + 0x41#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
       ptsToU16 (sretPtr + 0x45#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
       ptsToU64 (sretPtr + 0x47#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
       ptsToU64 (sretPtr + 0x4f#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
       ptsToU8 (sretPtr + 0x57#64) .full p31) ⊢ PublicKeyAt (sretPtr + 0x38#64) .full pk := by
    unfold PublicKeyAt
    refine pure_sepConj_intro_left (add_off_bd (off := 0x38) (by omega)) ?_
    rw [hpk32]
    have w3 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) = [p3, p4, p5, p6] :=
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p3, p4, p5, p6]) (off := 0) (by simp)
    have w9 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) = [p9, p10, p11, p12] :=
      AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p9, p10, p11, p12]) (off := 0) (by simp)
    have w13 : Arm64.leBytes16 (Arm64.word16OfBytesLE [p13, p14] 0) = [p13, p14] :=
      AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [p13, p14]) (off := 0) (by simp)
    have w15 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) =
        [p15, p16, p17, p18, p19, p20, p21, p22] :=
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p15, p16, p17, p18, p19, p20, p21, p22]) (off := 0) (by simp)
    have w23 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) =
        [p23, p24, p25, p26, p27, p28, p29, p30] :=
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p23, p24, p25, p26, p27, p28, p29, p30]) (off := 0) (by simp)
    dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]; rw [w3, w9, w13, w15, w23]
    have hcat : [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
        p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] =
        [p0, p1, p2] ++ [p3, p4, p5, p6] ++ [p7] ++ [p8] ++ [p9, p10, p11, p12] ++ [p13, p14] ++
        [p15, p16, p17, p18, p19, p20, p21, p22] ++ [p23, p24, p25, p26, p27, p28, p29, p30] ++ [p31] := rfl
    rw [hcat]
    repeat (rw [ptsTo_append (by simp)])
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    sep_frame
  have hser_pack : (if bs.length = 0 then emp else ptsTo r0 .full bs ∗ block r0 bs.length) ⊢
      BoxSliceRetOwn block r0 r1 bs :=
    pure_sepConj_intro_left ⟨hser63, hserNz, hserBnd, hserLen⟩ Entails.rfl
  have hver_trunc : BitVec.truncate 8 (BitVec.truncate 32 (verByte.zeroExtend 64) >>> 4) = verByte >>> 4 := by
    clear *- ; revert verByte; decide
  have hsm_pack :
      (PqReadyOwn block pqCap' pqPtr' pqLen' pqBs ∗
       ptsToU64 sretPtr .full pqCap' ∗ ptsToU64 (sretPtr + 8#64) .full pqPtr' ∗
       ptsToU64 (sretPtr + 0x10#64) .full pqLen' ∗ ptsToU64 (sretPtr + 0x18#64) .full ctBoxPtr ∗
       ptsToU64 (sretPtr + 0x20#64) .full ctBoxLen ∗ ptsToU64 (sretPtr + 0x28#64) .full r0 ∗
       ptsToU64 (sretPtr + 0x30#64) .full r1 ∗
       BoxSliceRetOwn block ctBoxPtr ctBoxLen ctBs ∗
       (if bs.length = 0 then emp else ptsTo r0 .full bs ∗ block r0 bs.length) ∗
       PublicKeyAt (sretPtr + 0x38#64) .full pk ∗
       AddrReadyOwn block addrW0 addrW1 addrs ∗
       ptsToU64 (sretPtr + 0x58#64) .full addrW0 ∗ ptsToU64 (sretPtr + 0x60#64) .full addrW1 ∗
       ptsToU32 (sretPtr + 0x68#64) .full cnt ∗ ptsToU32 (sretPtr + 0x6c#64) .full prevCnt ∗
       ptsToU8 (sretPtr + 0x70#64) .full (verByte >>> 4) ∗
       ptsTo (sretPtr + 0x71#64) .full pad7_out) ⊢
      SignalMessageOwn block sretPtr .full sm addrs := by
    have hpq_v := pack_pqReady_to_vec block (hdr := sretPtr) (capW := pqCap') (ptrW := pqPtr') (lenW := pqLen') (pqBs := pqBs) (by omega)
    have hct_b := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := sretPtr + 0x18#64) (retPtr := ctBoxPtr) (retLen := ctBoxLen) (bs := ctBs) (add_off_bd (off := 0x18) (by omega))
    have hser_b := rustBoxSliceOwn_of_ret (block := block) (hdrPtr := sretPtr + 0x28#64) (retPtr := r0) (retLen := r1) (bs := bs) (add_off_bd (off := 0x28) (by omega))
    have had_b := pack_addrReady_to_optBox block (hdr := sretPtr + 0x58#64) (w0 := addrW0) (w1 := addrW1) (optAddr := addrs) (add_off_bd (off := 0x58) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpq_v hct_b hser_b had_b
    unfold SignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro (fun pd =>
      ⌜sretPtr.toNat + 120 ≤ 2 ^ 64 ∧ pd.length = 7⌝ ∗
      RustVecU8Own block sretPtr .full sm.pqRatchet ∗
      RustBoxSliceOwn block (sretPtr + 0x18#64) .full sm.ciphertext ∗
      RustBoxSliceOwn block (sretPtr + 0x28#64) .full sm.serialized ∗
      PublicKeyAt (sretPtr + 0x38#64) .full sm.senderRatchetKey ∗
      OptBoxSliceOwn block (sretPtr + 0x58#64) .full addrs ∗
      ptsToU32 (sretPtr + 0x68#64) .full sm.counter ∗
      ptsToU32 (sretPtr + 0x6c#64) .full sm.previousCounter ∗
      ptsToU8 (sretPtr + 0x70#64) .full sm.messageVersion ∗
      ptsTo (sretPtr + 0x71#64) .full pd) pad7_out)
    refine pure_sepConj_intro_left ⟨hsret, hpad7_out⟩ ?_
    dsimp only [sm]
    sep_rw [hser_pack, hpq_v, hct_b, hser_b, had_b]; sep_frame
  have hpa3 : physOut ≤ (if bs.length = 0 then pa2 else pa2 - mallocPhysCost bs.length) := by
    have hnz : bs.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte] at hpa2 ⊢; omega
  have hsa3 : slotsOut ≤ (if bs.length = 0 then sa2 else sa2 - mallocSlotsCost bs.length) := by
    have hnz : bs.length ≠ 0 := by omega
    simp only [hnz, ↓reduceIte] at hsa2 ⊢; omega
  have hpost_ok := hpost _ _ hpa3 hsa3
  dsimp only [SmTryFromResOwn] at hpost_ok; rw [htry_eq] at hpost_ok; dsimp only at hpost_ok
  have hsm_post : (SignalMessageOwn block sretPtr .full sm addrs ∗
      ptsTo slicePtr dqSlice bs ∗
      heap (if bs.length = 0 then pa2 else pa2 - mallocPhysCost bs.length)
           (if bs.length = 0 then sa2 else sa2 - mallocSlotsCost bs.length) ∗ Rest) ⊢ Post := hpost_ok
  have hver_eq : BitVec.truncate 8 (BitVec.truncate 32 (verByte.zeroExtend 64) >>> (4 % 32)) = verByte >>> 4 := by
    change BitVec.truncate 8 (BitVec.truncate 32 (verByte.zeroExtend 64) >>> 4) = verByte >>> 4
    exact hver_trunc
  have hp7_eq : BitVec.truncate 8 ((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) = p7 := by
    ext i hi; simp
  have hp8_eq : BitVec.truncate 8 (((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) >>> 32) = p8 := by
    ext i hi
    have hge : p7.getLsbD (32 + i) = false := by clear *- hi; revert p7 i hi; decide
    simp [show 32 + i < 64 by omega, show i < 64 by omega, hge]; rfl
  have hw15_0 : Arm64.word64OfBytesLE (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++ leBytes64 rkCapW) 0 =
      Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0 := by simp
  have hrk_8 : Arm64.word64OfBytesLE (leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ++ leBytes64 rkCapW) 8 = rkCapW := by simp
  have hcnt_pair : ptsToU64 (sretPtr + 0x68#64) .full
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 cnt)) ||| BitVec.zeroExtend 64 prevCnt <<< 32) =
      (ptsToU32 (sretPtr + 0x68#64) .full cnt ∗ ptsToU32 (sretPtr + 0x6c#64) .full prevCnt) := by
    have hw : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 cnt)) ||| BitVec.zeroExtend 64 prevCnt <<< 32) =
        ((BitVec.zeroExtend 64 prevCnt <<< 32) ||| BitVec.zeroExtend 64 cnt) := by
      ext i hi; simp; by_cases h : i < 32 <;> simp [h, Bool.or_comm]
    rw [hw, show sretPtr + 0x6c#64 = (sretPtr + 0x68#64) + 4#64 by bv_omega,
      ← ptsToU32_pair_eq_u64 (sretPtr + 0x68#64) cnt prevCnt]
  rw [hver_eq, hp7_eq, hp8_eq, bv8_trunc_zext32, bv16_trunc_zext32, hw15_0, hrk_8]
  constructor
  · intro hbz_rk
    ir_alloca_reclaim (ab 0) 320
      [8, 8, 4, 4, 8, 8, 4, 4, 16, 8, 8, 8, 1, 7, 4, 2, 2, 3, 4, 1, 24, 16, 48, 120]
    ir_open_inv (cleanupVecOwn_open block (BitVec.ofNat 64 rkCap) rkPtrW) as ⟨rkC, hrkC⟩
    rcases hrkC with ⟨rfl, _⟩ | ⟨h1, h63, hcw, _, _⟩
    · simp only [↓reduceIte]
      refine IRReaches.conseq (by
        simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq hcnt_pair, hpk_join, hsm_pack, hsm_post]; exact Entails.rfl) ?_
      ir_enter; ir_ret
    · exfalso; rw [hrkCapW, hcw, beq_iff_eq] at hbz_rk; bv_omega
  · intro hbz_rk
    ir_alloca_reclaim (ab 0) 320
      [8, 8, 4, 4, 8, 8, 4, 4, 16, 8, 8, 8, 1, 7, 4, 2, 2, 3, 4, 1, 24, 16, 48, 120]
    ir_open_inv (cleanupVecOwn_open block (BitVec.ofNat 64 rkCap) rkPtrW) as ⟨rkC, hrkC⟩
    rcases hrkC with ⟨rfl, hz⟩ | ⟨h1, h63, hcw, hnz, _⟩
    · exfalso; rw [hrkCapW] at hbz_rk
      rcases hz with hneg1 | h0
      · dsimp only [vecNoneNicheWord] at hneg1; bv_omega
      · simp [h0] at hbz_rk
    · have hne0 : rkC ≠ 0 := by omega
      simp only [hne0, ↓reduceIte]; ir_enter; ir_enter
      ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block rkPtrW rkC
        (if bs.length = 0 then pa2 else pa2 - mallocPhysCost bs.length)
        (if bs.length = 0 then sa2 else sa2 - mallocSlotsCost bs.length) fs))
      rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨rkPtrW, rkC, _, _, rfl⟩
      ir_steps
      refine IRReaches.conseq (by
        simp only [BitVec.add_assoc]
        sep_rw [Entails.of_eq hcnt_pair, hpk_join, hsm_pack, hsm_post]; exact Entails.rfl) ?_
      ir_enter; ir_ret

set_option maxHeartbeats 2400000 in
private theorem sm_ok_ir_70 {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp} {fs ms vs : Nat}
    {ab : AllocaId → BitVec 64} {Post Rest : SepProp}
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (pa sa physOut slotsOut : Nat) (verByte : BitVec 8) (pOut : ProtoSignalMessage)
    (hab0 : (ab 0).toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hv_eq : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pOut)
    (hbd : SmFieldsBounded bs.length pOut)
    (hpa : smPostPhys bs.length + physOut ≤ pa) (hsa : smPostSlots + slotsOut ≤ sa)
    (hpost : ∀ pa' sa', physOut ≤ pa' → slotsOut ≤ sa' →
      SmTryFromResOwn block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
        ptsTo slicePtr dqSlice bs ∗ heap pa' sa' ∗ Rest ⊢ Post) :
    let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
    IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
      (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 70
      [.i64 0#64, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit (ab 0) 136 ∗ ptsToUninit (ab 0 + 0x88#64) 16 ∗
        SmProtoFieldsOwn block (ab 0) pOut ∗ ptsToUninit (ab 0 + 0x108#64) 56 ∗
        ptsToUninit (ab 0 + 0x148#64) 8 ∗
        ptsTo slicePtr dqSlice bs ∗ ptsToUninit sretPtr 120 ∗ heap pa sa ∗ Rest ∗ ro4f0)
      (tailPost := fun _ => Post ∗ ro4f0) := by
  intro ro4f0
  have hro_len : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))).length = 16 := by
    simp [leBytes64]
  have hro_u128 : ro4f0 = ptsToU128 (pl.atomAddr cst16_off4f0Atom.id) .discarded
      (Arm64.word128OfBytesLE (leBytes64 vecNoneNicheWord ++
        leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom))) 0) := by
    dsimp only [ro4f0]; change ptsTo _ .discarded _ = ptsTo _ .discarded (Arm64.leBytes128 _)
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp [hro_len]), List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hro_len)]
  have htry_eq := sm_tryFrom_of_valid_ver hbs9 hv_eq hv3 hv4
  rw [hdec] at htry_eq; dsimp only at htry_eq
  unfold SmProtoFieldsOwn
  ir_open_inv (optVecU8_to_words block (ab 0 + 0x98#64) pOut.ratchetKey) as ⟨rkCapW, rkPtrW, rkLenW, ⟨_, hrkLen⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xb0#64) pOut.ciphertext) as ⟨ctCapW, ctPtrW, ctLenW, ⟨_, hctLen⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xc8#64) pOut.pqRatchet) as ⟨pqCapW, pqPtrW, pqLenW, ⟨_, hpqLen⟩⟩
  ir_open_inv (optVecU8_to_words block (ab 0 + 0xe0#64) pOut.addresses) as ⟨addrCapW, addrPtrW, addrLenW, ⟨_, hadLen⟩⟩
  ir_open_inv (optU32_to_u32_pair (ab 0 + 0xf8#64) pOut.counter) as ⟨cntVal, hcntVal, _⟩
  ir_open_inv (optU32_to_u32_pair (ab 0 + 0x100#64) pOut.previousCounter) as ⟨prvVal, hprvVal, _⟩
  ir_sep_rw [ptsToU32_pair_eq_u64 (ab 0 + 0xf8#64) (optU32Tag pOut.counter) cntVal]
  ir_sep_rw [show ptsToUninit (ab 0) 136 =
      (ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 0x40#64) 8 ∗ ptsToUninit (ab 0 + 0x48#64) 8 ∗ ptsToUninit (ab 0 + 0x50#64) 56) by
    rw [ptsToUninit_add (addr := ab 0) (m := 64) (n := 72) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 64) (by decide),
      ptsToUninit_add (addr := ab 0 + 64#64 + 8#64) (m := 8) (n := 56) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  ir_enter; ir_steps
  ir_branch hbz; swap; · simp at hbz
  ir_open_inv (optVecHeap_none_or_cap block rkCapW rkPtrW pOut.ratchetKey) as hrk_cap
  have hrk_ne2 := optVec_capW_ne_neg2 hrk_cap
  ir_enter
  ir_branch hne2; swap
  · exfalso; simp at hne2; exact hrk_ne2 hne2
  unfold SmFieldsBounded at hbd
  ir_enter; ir_steps
  ir_branch hrk_none
  · cases hrk : pOut.ratchetKey with
    | none =>
      rw [hrk] at htry_eq
      ir_open_inv (optVecHeap_none_open block rkCapW rkPtrW) as hrk_niche
      subst hrk_niche
      ir_enter; rw [smOkCalleeEnv_symAddr_24]
      ir_sep_rw [hro_u128]; ir_steps
      refine ir_pack_sm_err_q0 block sretPtr (ro16SpeTag cst16_off4f0Atom) .invalidProtobufEncoding
        hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by sep_frame; exact Entails.rfl) ?_
      refine IRReaches.bupd (by
        sep_rw [optVecHeapOwn_to_cleanup block ctCapW ctPtrW pOut.ciphertext,
          optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
          optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
      ir_alloca_reclaim (ab 0 + 0x50#64) 240 [56, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 56]
      refine IRReaches.conseq (by sep_frame; exact Entails.rfl)
        (sm_ok_cleanup_102 ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa ?_)
      have hpa_ok : physOut ≤ pa := by omega
      have hsa_ok : slotsOut ≤ sa := by omega
      have hp := hpost pa sa hpa_ok hsa_ok
      dsimp only [SmTryFromResOwn] at hp; rw [htry_eq] at hp; dsimp only at hp
      sep_rw [hp]; sep_cancel
    | some rkBs =>
      ir_open_inv (optVecHeap_rk_split block rkCapW rkPtrW rkBs) as ⟨rkCap, hrkCapW, _, hrk63, _, _, _⟩
      exfalso; subst hrkCapW
      change ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 rkCap) 1#64) = true at hrk_none
      rw [(add1_eq_of_cap hrk63).1] at hrk_none; cases hrk_none
  cases hrk : pOut.ratchetKey with
  | none =>
    ir_open_inv (optVecHeap_none_open block rkCapW rkPtrW) as hrk_niche
    exfalso; subst hrk_niche; simp [vecNoneNicheWord] at hrk_none
  | some rkBs =>
    rw [hrk] at htry_eq hrkLen hbd; dsimp only at htry_eq
    have hrkLen_eq : rkLenW = BitVec.ofNat 64 rkBs.length := hrkLen rkBs rfl
    ir_open_inv (optVecHeap_rk_split block rkCapW rkPtrW rkBs) as ⟨rkCap, hrkCapW, hrkLe, hrk63, hrkNz, hrkBnd, hrkBsBnd⟩
    -- Block 85 (`ratchetKey = some rkBs`): spill fields, drop copy-tag-2, call PublicKey::deserialize
    ir_sep_rw [show ptsToUninit (ab 0) 64 =
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 0x10#64) 4 ∗
         ptsToUninit (ab 0 + 0x14#64) 4 ∗ ptsToUninit (ab 0 + 0x18#64) 16 ∗
         ptsToUninit (ab 0 + 0x28#64) 4 ∗ ptsToUninit (ab 0 + 0x2c#64) 8 ∗
         ptsToUninit (ab 0 + 0x34#64) 4 ∗ ptsToUninit (ab 0 + 0x38#64) 8) by
      rw [ptsToUninit_add (addr := ab 0) (m := 8) (n := 56) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64) (m := 4) (n := 44) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64) (m := 4) (n := 40) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 4#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 4#64 + 16#64) (m := 4) (n := 20) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 4#64 + 16#64 + 4#64) (m := 8) (n := 12) (by decide),
        ptsToUninit_add (addr := ab 0 + 8#64 + 8#64 + 4#64 + 4#64 + 16#64 + 4#64 + 8#64) (m := 4) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_enter; ir_steps
    ir_alloca_reclaim (ab 0 + 0xa0#64) 40 [8, 8, 8, 8, 8]
    ir_alloca_reclaim (ab 0 + 0xc8#64) 120 [8, 8, 8, 8, 8, 8, 8, 4, 4, 56]
    have h98_48 : (ab 0 + 0x98#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x98) (by omega)
    refine wp_drop_spe_copy2 (block := block) (ab 0 + 0x98#64) h98_48 (by sep_frame; exact Entails.rfl) fun pad40_1 hpad40_1 => ?_
    ir_call (abiCallSpec 1 1 (dropGlueSpeValSpec heap block (ab 0 + 0x98#64) (.copy 2 pad40_1) pa sa fs))
    rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x98#64, .copy 2 pad40_1, pa, sa, rfl⟩
    · rfl
    ir_steps
    ir_sep_rw [show ptsToUninit (ab 0 + 0x98#64) 48 = (ptsToUninit (ab 0 + 0x98#64) 40 ∗ ptsToUninit (ab 0 + 0xc0#64) 8) by
      rw [ptsToUninit_add (addr := ab 0 + 0x98#64) (m := 40) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_call (abiCallSpecSret 2 0 (publicKeyDeserializeSpec (ab 0 + 0x98#64) rkPtrW .full rkBs))
    rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x98#64, rkPtrW, .full, rkBs, rfl⟩
    · exact ⟨rfl, rfl, hrkLen_eq, by omega, add_off_bd (off := 0x98) (by omega), hrkBsBnd⟩
    -- Rejoin `rk` buffer into `CleanupVecOwn` immediately after `PublicKey::deserialize`
    ir_sep_rw [optVecHeap_rk_rejoin block hrkLe hrk63 hrkNz hrkBnd,
      optVecHeapOwn_to_cleanup block (BitVec.ofNat 64 rkCap) rkPtrW (some rkBs)]
    cases hdes : PublicKey.deserialize rkBs with
    | error err =>
      rw [hdes] at htry_eq; dsimp only at htry_eq
      have hnd := smNonDup_curve_err hdes
      -- Case-split on the 3 `CurvePubKeyResultOwn` error variants
      have hpa_ok : physOut ≤ pa := by omega
      have hsa_ok : slotsOut ≤ sa := by omega
      have hpost_err := hpost pa sa hpa_ok hsa_ok
      dsimp only [SmTryFromResOwn] at hpost_err; rw [htry_eq] at hpost_err; dsimp only at hpost_err
      rcases deserialize_err_cases hdes with rfl | ⟨t, rfl⟩ | ⟨n, rfl⟩
      · -- `.noKeyTypeIdentifier` (tag 7, payload `[]`)
        ir_open_inv (show CurvePubKeyResultOwn (ab 0 + 0x98#64) .full (.error .noKeyTypeIdentifier) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail24 : List (BitVec 8),
            ⌜(ab 0 + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail24.length = 24⌝ ∗
            ptsToU8 (ab 0 + 0x98#64) .full 1#8 ∗ ptsTo (ab 0 + 0x98#64 + 1#64) .full pad7 ∗
            ptsToU64 (ab 0 + 0x98#64 + 8#64) .full 0#64 ∗ ptsTo (ab 0 + 0x98#64 + 16#64) .full tail24 from Entails.rfl) as ⟨pad7, tail24, ⟨_, hpad7, htail24⟩⟩
        ir_steps; ir_branch hbz0; · simp at hbz0
        ir_enter
        ir_sep_rw [show ptsToU64 (ab 0 + 0xa0#64) .full 0#64 =
            (ptsToU8 (ab 0 + 0xa0#64) .full 0#8 ∗ ptsTo (ab 0 + 0xa1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) by
          dsimp only [ptsToU64, ptsToU8]
          rw [show leBytes64 0#64 = [0#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
            ptsTo_append (by decide)]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps; ir_branch hgt; · exact absurd hgt (by decide)
        ir_enter; ir_steps; ir_branch hne; · exact absurd hne (by decide)
        ir_enter; ir_undef u; ir_enter
        ir_sep_rw [show ptsToUninit sretPtr 120 =
            (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 96) by
          rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 112) (by decide),
            ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps
        refine ir_pack_sm_err block sretPtr 7 (leBytes64 _) .noKeyTypeIdentifier hsret (by decide) (by decide) hnd
          (by simp [leBytes64]) (by
            have ht7 : (9223372036854775815#64 : BitVec 64) = speTagBaseWord + 7#64 := by decide
            have ha10 : (sretPtr + OfNat.ofNat 8) + 8#64 = sretPtr + 0x10#64 := by bv_omega
            rw [ht7, ha10]
            change _ ⊢ (ptsToU64 sretPtr .full vecNoneNicheWord ∗
              ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 7#64) ∗
              ptsToU64 (sretPtr + 0x10#64) .full _ ∗ ptsToUninit (sretPtr + 0x18#64) 96) ∗ _
            sep_frame; exact Entails.rfl) ?_
        refine IRReaches.bupd (by
          sep_rw [optVecHeapOwn_to_cleanup block ctCapW ctPtrW pOut.ciphertext,
            optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
            optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
        ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 4, 8, 4, 8]
        ir_alloca_reclaim (ab 0 + 0x50#64) 240 [56, 16, 1, 7, 1, 7, 24, 8, 120]
        rw [hrkCapW]
        exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
          (sm_ok_cleanup_100 rkCap rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hrk63
            (by sep_rw [hpost_err]; sep_frame))
      · -- `.badKeyType t` (tag 8, payload `[t]`)
        ir_open_inv (show CurvePubKeyResultOwn (ab 0 + 0x98#64) .full (.error (.badKeyType t)) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail30 : List (BitVec 8),
            ⌜(ab 0 + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail30.length = 30⌝ ∗
            ptsToU8 (ab 0 + 0x98#64) .full 1#8 ∗ ptsTo (ab 0 + 0x98#64 + 1#64) .full pad7 ∗
            ptsTo (ab 0 + 0x98#64 + 8#64) .full [1#8, t] ∗ ptsTo (ab 0 + 0x98#64 + 10#64) .full tail30 from Entails.rfl) as ⟨pad7, tail30, ⟨_, hpad7, htail30⟩⟩
        ir_steps; ir_branch hbz0; · simp at hbz0
        ir_enter
        ir_sep_rw [show ptsTo (ab 0 + 0xa0#64) .full [1#8, t] =
            (ptsToU8 (ab 0 + 0xa0#64) .full 1#8 ∗ ptsToU8 (ab 0 + 0xa1#64) .full t) by
          dsimp only [ptsToU8]; change ptsTo _ .full ([1#8] ++ [t]) = _
          rw [ptsTo_append (by simp)]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps; ir_branch hgt; · exact absurd hgt (by decide)
        ir_enter; ir_steps; ir_branch hne; swap; · exact absurd hne (by decide)
        ir_enter; ir_steps; ir_enter
        ir_sep_rw [show ptsToUninit sretPtr 120 =
            (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 96) by
          rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 112) (by decide),
            ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps
        refine ir_pack_sm_err block sretPtr 8 (leBytes64 _) (.badKeyType t) hsret (by decide) (by decide) hnd
          (by simp [leBytes64]) (by
            have ht8 : ((2#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64) + 6#64) = speTagBaseWord + 8#64 := by decide
            have ha10 : (sretPtr + OfNat.ofNat 8) + 8#64 = sretPtr + 0x10#64 := by bv_omega
            rw [ht8, ha10]
            change _ ⊢ (ptsToU64 sretPtr .full vecNoneNicheWord ∗
              ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 8#64) ∗
              ptsToU64 (sretPtr + 0x10#64) .full _ ∗ ptsToUninit (sretPtr + 0x18#64) 96) ∗ _
            sep_frame; exact Entails.rfl) ?_
        refine IRReaches.bupd (by
          sep_rw [optVecHeapOwn_to_cleanup block ctCapW ctPtrW pOut.ciphertext,
            optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
            optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
        ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 4, 8, 4, 8]
        ir_alloca_reclaim (ab 0 + 0x50#64) 240 [56, 16, 1, 7, 1, 1, 30, 8, 120]
        rw [hrkCapW]
        exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
          (sm_ok_cleanup_100 rkCap rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hrk63
            (by sep_rw [hpost_err]; sep_frame))
      · -- `.badKeyLength n` (tag 9, payload `n`)
        ir_open_inv (show CurvePubKeyResultOwn (ab 0 + 0x98#64) .full (.error (.badKeyLength n)) ⊢
          ∃ₛ pad7 : List (BitVec 8), ∃ₛ tail16 : List (BitVec 8),
            ⌜(ab 0 + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7 ∧ tail16.length = 16⌝ ∗
            ptsToU8 (ab 0 + 0x98#64) .full 1#8 ∗ ptsTo (ab 0 + 0x98#64 + 1#64) .full pad7 ∗
            ptsToU64 (ab 0 + 0x98#64 + 8#64) .full 2#64 ∗ ptsToU64 (ab 0 + 0x98#64 + 16#64) .full (BitVec.ofNat 64 n) ∗
            ptsTo (ab 0 + 0x98#64 + 24#64) .full tail16 from Entails.rfl) as ⟨pad7, tail16, ⟨_, hpad7, htail16⟩⟩
        ir_steps; ir_branch hbz0; · simp at hbz0
        ir_enter
        ir_sep_rw [show ptsToU64 (ab 0 + 0xa0#64) .full 2#64 =
            (ptsToU8 (ab 0 + 0xa0#64) .full 2#8 ∗ ptsTo (ab 0 + 0xa1#64) .full [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]) by
          dsimp only [ptsToU64, ptsToU8]
          rw [show leBytes64 2#64 = [2#8] ++ [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] by decide,
            ptsTo_append (by decide)]; simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps; ir_branch hgt; swap; · exact absurd hgt (by decide)
        ir_enter; ir_steps; ir_branch hne; · exact absurd hne (by decide)
        ir_enter; ir_steps; ir_enter
        ir_sep_rw [show ptsToUninit sretPtr 120 =
            (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16 ∗ ptsToUninit (sretPtr + 0x18#64) 96) by
          rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 112) (by decide),
            ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 96) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps
        refine ir_pack_sm_err block sretPtr 9 (leBytes64 _) (.badKeyLength n) hsret (by decide) (by decide) hnd
          (by simp [leBytes64]) (by
            have ht9 : ((2#64 &&& 0xffffffffffff#64 ||| 0x8000000000000000#64) + 7#64) = speTagBaseWord + 9#64 := by decide
            have ha10 : (sretPtr + OfNat.ofNat 8) + 8#64 = sretPtr + 0x10#64 := by bv_omega
            rw [ht9, ha10]
            change _ ⊢ (ptsToU64 sretPtr .full vecNoneNicheWord ∗
              ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 9#64) ∗
              ptsToU64 (sretPtr + 0x10#64) .full _ ∗ ptsToUninit (sretPtr + 0x18#64) 96) ∗ _
            sep_frame; exact Entails.rfl) ?_
        refine IRReaches.bupd (by
          sep_rw [optVecHeapOwn_to_cleanup block ctCapW ctPtrW pOut.ciphertext,
            optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
            optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
        ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 4, 8, 4, 8]
        ir_alloca_reclaim (ab 0 + 0x50#64) 240 [56, 16, 1, 7, 1, 7, 8, 16, 8, 120]
        rw [hrkCapW]
        exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
          (sm_ok_cleanup_100 rkCap rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hrk63
            (by sep_rw [hpost_err]; sep_frame))
    | ok pk =>
      rw [hdes] at htry_eq; dsimp only at htry_eq
      ir_open_inv (show CurvePubKeyResultOwn (ab 0 + 0x98#64) .full (.ok pk) ⊢
        ∃ₛ pad7 : List (BitVec 8), ⌜(ab 0 + 0x98#64).toNat + 40 ≤ 2 ^ 64 ∧ pad7.length = 7⌝ ∗
          ptsToU8 (ab 0 + 0x98#64) .full 0#8 ∗ PublicKeyAt (ab 0 + 0x98#64 + 1#64) .full pk ∗
          ptsTo (ab 0 + 0x98#64 + 33#64) .full pad7 from Entails.rfl) as ⟨pad7, h40, hpad7⟩
      ir_open_inv (show PublicKeyAt (ab 0 + 0x98#64 + 1#64) .full pk ⊢
        ⌜(ab 0 + 0x98#64 + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0 + 0x98#64 + 1#64) .full pk.bytes.toList from Entails.rfl) as _
      ir_steps; ir_branch hbz0; swap; · simp at hbz0
      -- Block 90: unpack 32 bytes of `pk`, copy to scratch `[0x50..0x6f)` + `0x00` + `0x30`, check `counter`
      obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
              p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, hpk32⟩ :=
        list_len32_ex pk.bytes.toList_length
      have hpk_split : ptsTo (ab 0 + 0x99#64) .full pk.bytes.toList =
          (ptsToU32 (ab 0 + 0x99#64) .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗
           ptsTo (ab 0 + 0x9d#64) .full [p4, p5, p6] ∗
           ptsToU8 (ab 0 + 0xa0#64) .full p7 ∗ ptsToU8 (ab 0 + 0xa1#64) .full p8 ∗
           ptsToU32 (ab 0 + 0xa2#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
           ptsToU16 (ab 0 + 0xa6#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
           ptsToU64 (ab 0 + 0xa8#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
           ptsToU64 (ab 0 + 0xb0#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
           ptsToU8 (ab 0 + 0xb8#64) .full p31) := by
        rw [hpk32]
        have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
          AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
        have w9 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) = [p9, p10, p11, p12] :=
          AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p9, p10, p11, p12]) (off := 0) (by simp)
        have w13 : Arm64.leBytes16 (Arm64.word16OfBytesLE [p13, p14] 0) = [p13, p14] :=
          AtomSep.Pure.leBytes16_word16OfBytesLE (xs := [p13, p14]) (off := 0) (by simp)
        have w15 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) =
            [p15, p16, p17, p18, p19, p20, p21, p22] :=
          AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p15, p16, p17, p18, p19, p20, p21, p22]) (off := 0) (by simp)
        have w23 : Arm64.leBytes64 (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) =
            [p23, p24, p25, p26, p27, p28, p29, p30] :=
          AtomSep.Pure.leBytes64_word64OfBytesLE (xs := [p23, p24, p25, p26, p27, p28, p29, p30]) (off := 0) (by simp)
        dsimp only [ptsToU8, ptsToU16, ptsToU32, ptsToU64]; rw [w0, w9, w13, w15, w23]
        have hcat : [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15,
            p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31] =
            [p0, p1, p2, p3] ++ [p4, p5, p6] ++ [p7] ++ [p8] ++ [p9, p10, p11, p12] ++ [p13, p14] ++
            [p15, p16, p17, p18, p19, p20, p21, p22] ++ [p23, p24, p25, p26, p27, p28, p29, p30] ++ [p31] := rfl
        rw [hcat]
        repeat (rw [ptsTo_append (by simp)])
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
      have h0_6_overlap : ∀ addr : BitVec 64,
          (ptsToU32 addr .full (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) ∗ ptsTo (addr + 4#64) .full [p4, p5, p6]) =
          (ptsTo addr .full [p0, p1, p2] ∗ ptsToU32 (addr + 3#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0)) := fun addr => by
        have w0 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0) = [p0, p1, p2, p3] :=
          AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)
        have w3 : Arm64.leBytes32 (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) = [p3, p4, p5, p6] :=
          AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p3, p4, p5, p6]) (off := 0) (by simp)
        dsimp only [ptsToU32]; rw [w0, w3]
        have h2 : ptsTo addr .full ([p0, p1, p2, p3] ++ [p4, p5, p6]) =
            (ptsTo addr .full [p0, p1, p2, p3] ∗ ptsTo (addr + 4#64) .full [p4, p5, p6]) := by
          rw [ptsTo_append (by simp)]; simp only [List.length_cons, List.length_nil]
        have h3 : ptsTo addr .full ([p0, p1, p2] ++ [p3, p4, p5, p6]) =
            (ptsTo addr .full [p0, p1, p2] ∗ ptsTo (addr + 3#64) .full [p3, p4, p5, p6]) := by
          rw [ptsTo_append (by simp)]; simp only [List.length_cons, List.length_nil]
        exact h2.symm.trans h3
      ir_sep_rw [hpk_split]
      -- Split `ab 0 + 0x2c` (X64) into two W32s so B90 can read `0x30` (cntTag) and B91 can read `0x28` (X64)!
      have h44_split :
          ptsToU64 (ab 0 + 0x2c#64) .full
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 prvVal)) |||
             BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
               (BitVec.truncate 32 (BitVec.zeroExtend 64 cntVal <<< 32 |||
                 BitVec.zeroExtend 64 (optU32Tag pOut.counter))))) <<< 32) =
          (ptsToU32 (ab 0 + 0x2c#64) .full prvVal ∗
           ptsToU32 (ab 0 + 0x30#64) .full (optU32Tag pOut.counter)) := by
        rw [ptsToU64_split_u32, show (ab 0 + 0x2c#64) + 4#64 = ab 0 + 0x30#64 by bv_omega]
        have hlo : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 prvVal)) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 cntVal <<< 32 |||
                BitVec.zeroExtend 64 (optU32Tag pOut.counter))))) <<< 32) = prvVal := by
          ext i hi; simp
        have hhi : BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 prvVal)) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 cntVal <<< 32 |||
                BitVec.zeroExtend 64 (optU32Tag pOut.counter))))) <<< 32) >>> 32) = optU32Tag pOut.counter := by
          ext i hi; simp
        rw [hlo, hhi]
      have h28_simp :
          ptsToU32 (ab 0 + 0x28#64) .full (BitVec.truncate 32 (BitVec.zeroExtend 64 (optU32Tag pOut.previousCounter))) =
          ptsToU32 (ab 0 + 0x28#64) .full (optU32Tag pOut.previousCounter) := by
        congr 1; ext i hi; simp
      have h14_simp :
          ptsToU32 (ab 0 + 0x14#64) .full
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
              ((BitVec.zeroExtend 64 cntVal <<< 32 ||| BitVec.zeroExtend 64 (optU32Tag pOut.counter)) >>> 32)))) =
          ptsToU32 (ab 0 + 0x14#64) .full cntVal := by
        congr 1; ext i hi; simp [BitVec.getLsbD_eq_getElem, hi, show 32 + i < 64 by omega, show i < 64 by omega]
      ir_sep_rw [h44_split, h28_simp, h14_simp]
      ir_sep_rw [show ptsToUninit (ab 0 + 0x50#64) 56 =
          (ptsToUninit (ab 0 + 0x50#64) 8 ∗ ptsToUninit (ab 0 + 0x58#64) 1 ∗ ptsToUninit (ab 0 + 0x59#64) 7 ∗
           ptsToUninit (ab 0 + 0x60#64) 4 ∗ ptsToUninit (ab 0 + 0x64#64) 2 ∗ ptsToUninit (ab 0 + 0x66#64) 2 ∗
           ptsToUninit (ab 0 + 0x68#64) 4 ∗ ptsToUninit (ab 0 + 0x6c#64) 3 ∗ ptsToUninit (ab 0 + 0x6f#64) 1 ∗
           ptsToUninit (ab 0 + 0x70#64) 24) by
        rw [ptsToUninit_add (addr := ab 0 + 0x50#64) (m := 8) (n := 48) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64) (m := 1) (n := 47) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64) (m := 7) (n := 40) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64) (m := 4) (n := 36) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64 + 4#64) (m := 2) (n := 34) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64) (m := 2) (n := 32) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64) (m := 4) (n := 28) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64 + 4#64) (m := 3) (n := 25) (by decide),
          ptsToUninit_add (addr := ab 0 + 0x50#64 + 8#64 + 1#64 + 7#64 + 4#64 + 2#64 + 2#64 + 4#64 + 3#64) (m := 1) (n := 24) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      ir_enter
      -- Step through B90's first load at `0x99`, then re-split `[p0..p6]` for `0x9c`!
      ir_steps
      ir_sep_rw [h0_6_overlap (ab 0 + 0x99#64)]
      ir_steps
      -- `ir_steps` already handled the overlapping store at `0x6b`, leaving `List.take 3 (leBytes32 ...)` at `0x68`!
      have htake3_p0 : List.take 3 (Arm64.leBytes32 (Arm64.word32OfBytesLE [p0, p1, p2, p3] 0)) = [p0, p1, p2] := by
        rw [AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [p0, p1, p2, p3]) (off := 0) (by simp)]; rfl
      rw [htake3_p0]
      -- Reclaim `0x98..0xc0` so `B90` can overwrite `0x98` with `X64` (`0x8000000000000002#64`)
      ir_alloca_reclaim (ab 0 + 0x98#64) 48 [1, 3, 4, 1, 1, 4, 2, 8, 8, 1, 7, 8]
      ir_sep_rw [show ptsToUninit (ab 0 + 0x98#64) 48 = (ptsToUninit (ab 0 + 0x98#64) 8 ∗ ptsToUninit (ab 0 + 0xa0#64) 40) by
        rw [ptsToUninit_add (addr := ab 0 + 0x98#64) (m := 8) (n := 40) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      ir_steps
      cases hcnt : pOut.counter with
      | none =>
        rw [hcnt] at htry_eq
        ir_branch hcnt_ne; swap; · simp [optU32Tag] at hcnt_ne
        -- Block 96 (`counter = none`): write Err(InvalidProtobufEncoding), jump to B100
        ir_enter; ir_steps; rw [smOkCalleeEnv_symAddr_24]
        ir_sep_rw [hro_u128]; ir_steps
        refine ir_pack_sm_err_q0 block sretPtr (ro16SpeTag cst16_off4f0Atom) .invalidProtobufEncoding
          hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by sep_frame; exact Entails.rfl) ?_
        refine IRReaches.bupd (by
          sep_rw [optVecHeapOwn_to_cleanup block ctCapW ctPtrW pOut.ciphertext,
            optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
            optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
        ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 4, 4, 4, 4, 8]
        ir_alloca_reclaim (ab 0 + 0x50#64) 240 [8, 1, 7, 4, 2, 2, 3, 4, 1, 24, 16, 8, 40, 120]
        rw [hrkCapW]
        have hpa_ok : physOut ≤ pa := by omega
        have hsa_ok : slotsOut ≤ sa := by omega
        have hp := hpost pa sa hpa_ok hsa_ok
        dsimp only [SmTryFromResOwn] at hp; rw [htry_eq] at hp; dsimp only at hp
        exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
          (sm_ok_cleanup_100 rkCap rkPtrW ctCapW ctPtrW pqCapW pqPtrW addrCapW addrPtrW pa sa hrk63
            (by sep_rw [hp]; sep_cancel))
      | some cnt =>
        rw [hcnt] at htry_eq hcntVal; dsimp only at htry_eq hcntVal; subst hcntVal
        ir_branch hcnt_ne; · simp [optU32Tag] at hcnt_ne
        -- Block 91: store `p7, p8` at `0x00`, `p15..p22` at `0x30`, drop copy-tag-2, read `0x28`, check `ciphertext`
        ir_alloca_reclaim (ab 0 + 0x30#64) 8 [4, 4]
        ir_sep_rw [show (ptsToU32 (ab 0 + 0x28#64) .full (optU32Tag pOut.previousCounter) ∗
            ptsToU32 (ab 0 + 0x2c#64) .full prvVal) =
            ptsToU64 (ab 0 + 0x28#64) .full ((prvVal.zeroExtend 64 <<< 32) ||| (optU32Tag pOut.previousCounter).zeroExtend 64) by
          rw [show ab 0 + 0x2c#64 = (ab 0 + 0x28#64) + 4#64 by bv_omega]
          exact ptsToU32_pair_eq_u64 (ab 0 + 0x28#64) (optU32Tag pOut.previousCounter) prvVal]
        ir_enter; ir_steps
        refine wp_drop_spe_copy2 (block := block) (ab 0 + 0x98#64) h98_48 (by sep_frame; exact Entails.rfl) fun pad40_2 hpad40_2 => ?_
        ir_call (abiCallSpec 1 1 (dropGlueSpeValSpec heap block (ab 0 + 0x98#64) (.copy 2 pad40_2) pa sa fs))
        rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x98#64, .copy 2 pad40_2, pa, sa, rfl⟩
        · rfl
        ir_steps
        ir_branch hct_none
        · cases hct : pOut.ciphertext with
          | none =>
            rw [hct] at htry_eq
            ir_open_inv (optVecHeap_none_open block ctCapW ctPtrW) as hct_niche
            subst hct_niche
            -- Block 110: write Err(InvalidProtobufEncoding), free `rk` if nonzero (`B111 → B104`), else `B105`
            ir_enter; ir_steps; rw [smOkCalleeEnv_symAddr_24]
            ir_sep_rw [hro_u128]; ir_steps
            have hpa_ok : physOut ≤ pa := by omega
            have hsa_ok : slotsOut ≤ sa := by omega
            have hp := hpost pa sa hpa_ok hsa_ok
            dsimp only [SmTryFromResOwn] at hp; rw [htry_eq] at hp; dsimp only at hp
            constructor
            · intro hbz_rk
              refine ir_pack_sm_err_q0 block sretPtr (ro16SpeTag cst16_off4f0Atom) .invalidProtobufEncoding
                hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by sep_frame; exact Entails.rfl) ?_
              refine IRReaches.bupd (by
                sep_rw [optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
                  optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
              ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 8, 8, 8]
              ir_alloca_reclaim (ab 0 + 0x50#64) 240 [8, 1, 7, 4, 2, 2, 3, 4, 1, 24, 16, 8, 40, 120]
              ir_open_inv (cleanupVecOwn_open block (BitVec.ofNat 64 rkCap) rkPtrW) as ⟨rkC, hrkC⟩
              rcases hrkC with ⟨rfl, _⟩ | ⟨h1, h63, hcw, _, _⟩
              · simp only [↓reduceIte]
                exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
                  (sm_ok_cleanup_105 pqCapW pqPtrW addrCapW addrPtrW pa sa (by sep_rw [hp]; sep_cancel))
              · exfalso; rw [hrkCapW, hcw, beq_iff_eq] at hbz_rk; bv_omega
            · intro hbz_rk
              refine ir_pack_sm_err_q0 block sretPtr (ro16SpeTag cst16_off4f0Atom) .invalidProtobufEncoding
                hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf (by sep_frame; exact Entails.rfl) ?_
              refine IRReaches.bupd (by
                sep_rw [optVecHeapOwn_to_cleanup block pqCapW pqPtrW pOut.pqRatchet,
                  optVecHeapOwn_to_cleanup block addrCapW addrPtrW pOut.addresses]; exact bupd_intro _) ?_
              ir_alloca_reclaim (ab 0) 64 [8, 8, 4, 4, 8, 8, 8, 8, 8]
              ir_alloca_reclaim (ab 0 + 0x50#64) 240 [8, 1, 7, 4, 2, 2, 3, 4, 1, 24, 16, 8, 40, 120]
              ir_open_inv (cleanupVecOwn_open block (BitVec.ofNat 64 rkCap) rkPtrW) as ⟨rkC, hrkC⟩
              rcases hrkC with ⟨rfl, hz⟩ | ⟨h1, h63, hcw, hnz, _⟩
              · exfalso; rw [hrkCapW] at hbz_rk
                rcases hz with hneg1 | h0
                · dsimp only [vecNoneNicheWord] at hneg1; bv_omega
                · simp [h0] at hbz_rk
              · have hne0 : rkC ≠ 0 := by omega
                simp only [hne0, ↓reduceIte]; ir_enter; ir_enter
                ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec heap block rkPtrW rkC pa sa fs))
                rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨rkPtrW, rkC, pa, sa, rfl⟩
                ir_steps
                exact IRReaches.conseq (by sep_frame; exact Entails.rfl)
                  (sm_ok_cleanup_105 pqCapW pqPtrW addrCapW addrPtrW pa sa (by sep_rw [hp]; sep_cancel))
          | some ctBs =>
            ir_open_inv (optVecHeap_some_open block ctCapW ctPtrW ctBs) as ⟨ctCap, hctCapW, _, hct63, _, _⟩
            exfalso; subst hctCapW
            change ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 ctCap) 1#64) = true at hct_none
            rw [(add1_eq_of_cap hct63).1] at hct_none; cases hct_none
        cases hct : pOut.ciphertext with
        | none =>
          ir_open_inv (optVecHeap_none_open block ctCapW ctPtrW) as hct_niche
          exfalso; subst hct_niche; simp [vecNoneNicheWord] at hct_none
        | some ctBs =>
          rw [hct] at htry_eq hctLen hbd; dsimp only at htry_eq
          have hctLen_eq : ctLenW = BitVec.ofNat 64 ctBs.length := hctLen ctBs rfl
          ir_open_inv (optVecHeap_some_open block ctCapW ctPtrW ctBs) as ⟨ctCap, hctCapW, hctLe, hct63, hctNz, hctBnd⟩
          -- Block 92: store `prevCnt` at `0x2c`, drop copy-tag-2, convert `ct` to `Box<[u8]>`, prepare `pq` & `addr`
          let prevCnt : BitVec 32 := pOut.previousCounter.getD 0#32
          have hprev_eq :
              (if ConditionHolds .NE (AtomSep.logicalPState
                  (BitVec.truncate 32 (prvVal.zeroExtend 64 <<< 32 ||| (optU32Tag pOut.previousCounter).zeroExtend 64) &&& 1#32)) = true
                then BitVec.truncate 32 ((prvVal.zeroExtend 64 <<< 32 ||| (optU32Tag pOut.previousCounter).zeroExtend 64) >>> 32)
                else 0#32) = prevCnt := by
            have hlo_p : BitVec.truncate 32 (prvVal.zeroExtend 64 <<< 32 ||| (optU32Tag pOut.previousCounter).zeroExtend 64) =
                optU32Tag pOut.previousCounter := by
              ext i hi; simp
            have hhi_p : BitVec.truncate 32 ((prvVal.zeroExtend 64 <<< 32 ||| (optU32Tag pOut.previousCounter).zeroExtend 64) >>> 32) =
                prvVal := by
              ext i hi; simp [BitVec.getLsbD_eq_getElem, hi, show 32 + i < 64 by omega, show i < 64 by omega]
            rw [hlo_p, hhi_p]
            cases hp : pOut.previousCounter
            · simp [hp, prevCnt, optU32Tag, ConditionHolds, AtomSep.logicalPState]
            · simp only [hp, Option.getD_some, prevCnt, optU32Tag] at hprvVal ⊢
              simp [hprvVal]
          have h0_simp :
              ptsToU64 (ab 0) .full
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p7))) |||
                 BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 p8))) <<< 32) =
              ptsToU64 (ab 0) .full ((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) :=
            congrArg (ptsToU64 (ab 0) .full) (bv64_zext_trunc_u8_pair p7 p8)
          have h58_simp :
              ptsToU8 (ab 0 + 0x58#64) .full (BitVec.truncate 8 (BitVec.zeroExtend 32 p31)) =
              ptsToU8 (ab 0 + 0x58#64) .full p31 :=
            congrArg (ptsToU8 (ab 0 + 0x58#64) .full) (bv8_trunc_zext32 p31)
          have h64_simp :
              ptsToU16 (ab 0 + 0x64#64) .full (BitVec.truncate 16 (BitVec.zeroExtend 32 (Arm64.word16OfBytesLE [p13, p14] 0))) =
              ptsToU16 (ab 0 + 0x64#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) :=
            congrArg (ptsToU16 (ab 0 + 0x64#64) .full) (bv16_trunc_zext32 _)
          have h20_simp :
              ptsToU64 (ab 0 + OfNat.ofNat 24 + OfNat.ofNat 8) .full pqLenW =
              ptsToU64 (ab 0 + 0x20#64) .full pqLenW := by
            rw [show ab 0 + OfNat.ofNat 24 + OfNat.ofNat 8 = ab 0 + 0x20#64 by bv_omega]
          ir_sep_rw [h0_simp, h58_simp, h64_simp, h20_simp]
          ir_alloca_reclaim (ab 0 + 0x28#64) 8 [8]
          ir_sep_rw [show ptsToUninit (ab 0 + 0x28#64) 8 = (ptsToUninit (ab 0 + 0x28#64) 4 ∗ ptsToUninit (ab 0 + 0x2c#64) 4) by
            rw [ptsToUninit_add (addr := ab 0 + 0x28#64) (m := 4) (n := 4) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
          ir_sep_rw [show ptsToUninit (ab 0 + 0x70#64) 24 = (ptsToUninit (ab 0 + 0x70#64) 16 ∗ ptsToUninit (ab 0 + 0x80#64) 8) by
            rw [ptsToUninit_add (addr := ab 0 + 0x70#64) (m := 16) (n := 8) (by decide)]; simp only [BitVec.add_assoc, BitVec.reduceAdd]]
          ir_enter; ir_steps
          refine wp_drop_spe_copy2 (block := block) (ab 0 + 0x98#64) h98_48 (by sep_frame; exact Entails.rfl) fun pad40_3 hpad40_3 => ?_
          ir_call (abiCallSpec 1 1 (dropGlueSpeValSpec heap block (ab 0 + 0x98#64) (.copy 2 pad40_3) pa sa fs))
          rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x98#64, .copy 2 pad40_3, pa, sa, rfl⟩
          · rfl
          ir_steps
          -- Re-pack `ct` `RustVecU8Own` at `ab 0 + 0x70` and call `Vec::into_boxed_slice` (`sym 11`)
          have hct_vec : (ptsToU64 (ab 0 + 0x70#64) .full ctCapW ∗
              ptsToU64 (ab 0 + 0x70#64 + 8#64) .full ctPtrW ∗
              ptsToU64 (ab 0 + 0x80#64) .full ctLenW ∗
              (if ctCap = 0 then emp else ptsTo ctPtrW .full ctBs ∗
                ptsToUninit (ctPtrW + BitVec.ofNat 64 ctBs.length) (ctCap - ctBs.length) ∗ block ctPtrW ctCap)) ⊢
              RustVecU8Own block (ab 0 + 0x70#64) .full ctBs := by
            rw [show (ab 0 + 0x70#64) + 8#64 = ab 0 + 0x78#64 by bv_omega]
            refine Entails.trans ?_ (repack_rustVecU8_from_heapOwn (capW := ctCapW) (ptrW := ctPtrW)
              block (add_off_bd (off := 0x70) (by omega)))
            unfold OptVecHeapOwn; dsimp only
            refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c =>
              ⌜ctCapW = BitVec.ofNat 64 c ∧ ctBs.length ≤ c ∧ c < 2 ^ 63 ∧
                ctPtrW ≠ 0#64 ∧ ctPtrW.toNat + c ≤ 2 ^ 64⌝ ∗
              (if c = 0 then emp else ptsTo ctPtrW .full ctBs ∗
                ptsToUninit (ctPtrW + BitVec.ofNat 64 ctBs.length) (c - ctBs.length) ∗ block ctPtrW c)) ctCap))
            rw [hctLen_eq]
            exact Entails.trans (by sep_frame) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hctCapW, hctLe, hct63, hctNz, hctBnd⟩ Entails.rfl))
          ir_sep_rw [hct_vec]
          obtain ⟨hctMax, hctPhys, hctSlots⟩ := vecIntoBoxed_cost_bounds (hbd.2.1 ctBs rfl) hbs32
          have hpa_ct : vecIntoBoxedPhysCost ctBs ≤ pa := by unfold smPostPhys at hpa; omega
          have hsa_ct : vecIntoBoxedSlotsCost ctBs ≤ sa := by unfold smPostSlots at hsa; omega
          ir_call (abiCallSpec 1 2 (vecIntoBoxedSliceBudgetSpec heap block (ab 0 + 0x70#64) ctBs pa sa vs))
          rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x70#64, ctBs, pa, sa, rfl⟩
          · exact ⟨rfl, hctMax, hpa_ct, hsa_ct⟩
          ir_open_inv (show (∃ₛ pa1 sa1 : Nat,
            ⌜pa - vecIntoBoxedPhysCost ctBs ≤ pa1 ∧ sa - vecIntoBoxedSlotsCost ctBs ≤ sa1⌝ ∗
            ptsToUninit (ab 0 + 0x70#64) 24 ∗ BoxSliceRetOwn block r0 r1 ctBs ∗ heap pa1 sa1) ⊢ _ from Entails.rfl)
            as ⟨pa1, sa1, ⟨hpa1_ge, hsa1_ge⟩⟩
          let ctBoxPtr := r0
          let ctBoxLen := r1
          let pqBs := pOut.pqRatchet.getD []
          have hpq_case :
              OptVecHeapOwn block pqCapW pqPtrW pOut.pqRatchet ⊢
                PqReadyOwn block
                  (if ConditionHolds .EQ (AtomSep.addPState pqCapW 1#64) then 0#64 else pqCapW)
                  (if ConditionHolds .NE (AtomSep.addPState pqCapW 1#64) then pqPtrW else 1#64)
                  (if ConditionHolds .EQ (AtomSep.addPState pqCapW 1#64) then 0#64 else pqLenW) pqBs := by
            cases hpq : pOut.pqRatchet with
            | none =>
              dsimp only [OptVecHeapOwn]
              refine pure_sepConj_elim_left fun h => ?_; subst h
              have heq : ConditionHolds .EQ (AtomSep.addPState vecNoneNicheWord 1#64) = true := by decide
              have hne : ConditionHolds .NE (AtomSep.addPState vecNoneNicheWord 1#64) = false := by decide
              simp only [heq, hne, ↓reduceIte, Bool.false_eq_true]
              unfold PqReadyOwn
              exact Entails.trans (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by simp [pqBs, hpq]⟩ Entails.rfl)
                (AtomSep.sepOr_intro_left _ _)
            | some xs =>
              dsimp only [OptVecHeapOwn]
              refine sepExists_elim fun c => pure_sepConj_elim_left fun ⟨hcw, hle, hc63, hnz, hbnd⟩ => ?_
              subst hcw
              have ⟨heq, hne⟩ := add1_eq_of_cap hc63
              simp only [heq, hne, ↓reduceIte, Bool.false_eq_true]
              have hxs_eq : pqBs = xs := by simp [pqBs, hpq]
              rw [hxs_eq]; unfold PqReadyOwn
              refine Entails.trans ?_ (AtomSep.sepOr_intro_right _ _)
              refine pure_sepConj_intro_left (hpqLen xs hpq) ?_
              unfold OptVecHeapOwn; dsimp only
              exact Entails.trans (pure_sepConj_intro_left ⟨rfl, hle, hc63, hnz, hbnd⟩ Entails.rfl)
                (sepExists_intro (fun k =>
                  ⌜BitVec.ofNat 64 c = BitVec.ofNat 64 k ∧ xs.length ≤ k ∧ k < 2 ^ 63 ∧
                    pqPtrW ≠ 0#64 ∧ pqPtrW.toNat + k ≤ 2 ^ 64⌝ ∗
                  (if k = 0 then emp else ptsTo pqPtrW .full xs ∗
                    ptsToUninit (pqPtrW + BitVec.ofNat 64 xs.length) (k - xs.length) ∗ block pqPtrW k)) c)
          ir_sep_rw [hpq_case]
          ir_steps
          set pqCap' : BitVec 64 := if ConditionHolds .EQ (AtomSep.addPState pqCapW 1#64) then 0#64 else pqCapW
          set pqPtr' : BitVec 64 := if ConditionHolds .NE (AtomSep.addPState pqCapW 1#64) then pqPtrW else 1#64
          set pqLen' : BitVec 64 := if ConditionHolds .EQ (AtomSep.addPState pqCapW 1#64) then 0#64 else pqLenW
          suffices h113 : ∀ (addrW0 addrW1 : BitVec 64) (pa2 sa2 : Nat),
              (if bs.length = 0 then 0 else mallocPhysCost bs.length) + physOut ≤ pa2 →
              (if bs.length = 0 then 0 else mallocSlotsCost bs.length) + slotsOut ≤ sa2 →
              IRReaches signalMsgTryFromIR (smOkCalleeEnv pl heap block fs ms vs) ab
                (fun _ => ptsToUninit (ab 0) 320 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗ Post ∗ ro4f0) 113
                [.i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length), .i64 sretPtr,
                 .i64 pqLen', .i64 ctBoxPtr, .i64 pqCap', .i64 ctBoxLen,
                 .i64 addrW0, .i64 (verByte.zeroExtend 64), .i64 rkPtrW]
                (ptsToU64 (ab 0) .full ((p8.zeroExtend 64 <<< 32) ||| p7.zeroExtend 64) ∗
                  ptsToU64 (ab 0 + 8#64) .full addrLenW ∗ ptsToUninit (ab 0 + 0x10#64) 4 ∗
                  ptsToU32 (ab 0 + 0x14#64) .full cntVal ∗ ptsToU64 (ab 0 + 0x18#64) .full ctLenW ∗
                  ptsToU64 (ab 0 + 0x20#64) .full pqLenW ∗ ptsToUninit (ab 0 + 0x28#64) 4 ∗
                  ptsToU32 (ab 0 + 0x2c#64) .full prevCnt ∗
                  ptsToU64 (ab 0 + 0x30#64) .full (Arm64.word64OfBytesLE [p15, p16, p17, p18, p19, p20, p21, p22] 0) ∗
                  ptsToU64 (ab 0 + 0x38#64) .full rkCapW ∗
                  ptsToU64 (ab 0 + 0x40#64) .full addrW1 ∗ ptsToU64 (ab 0 + 0x48#64) .full pqPtr' ∗
                  ptsToU64 (ab 0 + 0x50#64) .full (Arm64.word64OfBytesLE [p23, p24, p25, p26, p27, p28, p29, p30] 0) ∗
                  ptsToU8 (ab 0 + 0x58#64) .full p31 ∗ ptsToUninit (ab 0 + 0x59#64) 7 ∗
                  ptsToU32 (ab 0 + 0x60#64) .full (Arm64.word32OfBytesLE [p9, p10, p11, p12] 0) ∗
                  ptsToU16 (ab 0 + 0x64#64) .full (Arm64.word16OfBytesLE [p13, p14] 0) ∗
                  ptsToUninit (ab 0 + 0x66#64) 2 ∗
                  ptsTo (ab 0 + 0x68#64) .full [p0, p1, p2] ∗
                  ptsToU32 (ab 0 + 0x6b#64) .full (Arm64.word32OfBytesLE [p3, p4, p5, p6] 0) ∗
                  ptsToUninit (ab 0 + 0x6f#64) 1 ∗ ptsToUninit (ab 0 + 0x70#64) 24 ∗
                  ptsToUninit (ab 0 + 0x88#64) 16 ∗ ptsToUninit (ab 0 + 0x98#64) 48 ∗
                  ptsToUninit (ab 0 + 0xc8#64) 120 ∗ ptsToUninit (ab 0 + 0x148#64) 8 ∗
                  CleanupVecOwn block (BitVec.ofNat 64 rkCap) rkPtrW ∗
                  BoxSliceRetOwn block ctBoxPtr ctBoxLen ctBs ∗
                  PqReadyOwn block pqCap' pqPtr' pqLen' pqBs ∗
                  AddrReadyOwn block addrW0 addrW1 pOut.addresses ∗
                  ptsTo slicePtr dqSlice bs ∗ ptsToUninit sretPtr 120 ∗
                  heap pa2 sa2 ∗ Rest ∗ ro4f0)
                (tailPost := fun _ => Post ∗ ro4f0) by
            ir_branch had_none
            · cases had : pOut.addresses with
              | none =>
                ir_open_inv (optVecHeap_none_open block addrCapW addrPtrW) as had_niche
                subst had_niche
                ir_enter
                have hpa2 : (if bs.length = 0 then 0 else mallocPhysCost bs.length) + physOut ≤ pa1 := by
                  have hnz : bs.length ≠ 0 := by omega
                  have hmp := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length)
                  simp only [hnz, ↓reduceIte]; unfold smPostPhys at hpa; omega
                have hsa2 : (if bs.length = 0 then 0 else mallocSlotsCost bs.length) + slotsOut ≤ sa1 := by
                  have hnz : bs.length ≠ 0 := by omega
                  have hms := mallocSlotsCost_le_32 bs.length
                  simp only [hnz, ↓reduceIte]; unfold smPostSlots at hsa; omega
                refine IRReaches.conseq ?_ (h113 0#64 addrPtrW pa1 sa1 hpa2 hsa2)
                dsimp only [AddrReadyOwn]
                have hrw := hprev_eq
                have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 prevCnt) = prevCnt := by bv_omega
                have h0_pure : emp ⊢ ⌜(0#64 : BitVec 64) = 0#64⌝ ∗ emp := pure_sepConj_intro_left rfl Entails.rfl
                rw [had, hrw, htr32]; dsimp only; sep_rw [h0_pure]; sep_cancel
              | some addrBs =>
                ir_open_inv (optVecHeap_some_open block addrCapW addrPtrW addrBs) as ⟨adCap, hadCapW, _, had63, _, _⟩
                exfalso; subst hadCapW
                change ConditionHolds .EQ (AtomSep.addPState (BitVec.ofNat 64 adCap) 1#64) = true at had_none
                rw [(add1_eq_of_cap had63).1] at had_none; cases had_none
            cases had : pOut.addresses with
            | none =>
              ir_open_inv (optVecHeap_none_open block addrCapW addrPtrW) as had_niche
              exfalso; subst had_niche; simp [vecNoneNicheWord] at had_none
            | some addrBs =>
              rw [had] at hadLen hbd
              have hadLen_eq : addrLenW = BitVec.ofNat 64 addrBs.length := hadLen addrBs rfl
              ir_open_inv (optVecHeap_some_open block addrCapW addrPtrW addrBs) as ⟨adCap, hadCapW, hadLe, had63, hadNz, hadBnd⟩
              ir_sep_rw [show ptsToUninit (ab 0 + 0x98#64) 48 =
                  (ptsToUninit (ab 0 + 0x98#64) 16 ∗ ptsToUninit (ab 0 + 0xa8#64) 8 ∗ ptsToUninit (ab 0 + 0xb0#64) 24) by
                rw [ptsToUninit_add (addr := ab 0 + 0x98#64) (m := 16) (n := 32) (by decide),
                  ptsToUninit_add (addr := ab 0 + 0x98#64 + 16#64) (m := 8) (n := 24) (by decide)]
                simp only [BitVec.add_assoc, BitVec.reduceAdd]]
              ir_enter; ir_steps
              have had_vec : (ptsToU64 (ab 0 + 0x98#64) .full addrCapW ∗
                  ptsToU64 (ab 0 + 0x98#64 + 8#64) .full addrPtrW ∗
                  ptsToU64 (ab 0 + 0xa8#64) .full addrLenW ∗
                  (if adCap = 0 then emp else ptsTo addrPtrW .full addrBs ∗
                    ptsToUninit (addrPtrW + BitVec.ofNat 64 addrBs.length) (adCap - addrBs.length) ∗ block addrPtrW adCap)) ⊢
                  RustVecU8Own block (ab 0 + 0x98#64) .full addrBs := by
                rw [show (ab 0 + 0x98#64) + 8#64 = ab 0 + 0xa0#64 by bv_omega]
                refine Entails.trans ?_ (repack_rustVecU8_from_heapOwn (capW := addrCapW) (ptrW := addrPtrW)
                  block (add_off_bd (off := 0x98) (by omega)))
                unfold OptVecHeapOwn; dsimp only
                refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro (fun c =>
                  ⌜addrCapW = BitVec.ofNat 64 c ∧ addrBs.length ≤ c ∧ c < 2 ^ 63 ∧
                    addrPtrW ≠ 0#64 ∧ addrPtrW.toNat + c ≤ 2 ^ 64⌝ ∗
                  (if c = 0 then emp else ptsTo addrPtrW .full addrBs ∗
                    ptsToUninit (addrPtrW + BitVec.ofNat 64 addrBs.length) (c - addrBs.length) ∗ block addrPtrW c)) adCap))
                rw [hadLen_eq]
                exact Entails.trans (by sep_frame) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hadCapW, hadLe, had63, hadNz, hadBnd⟩ Entails.rfl))
              ir_sep_rw [had_vec]
              obtain ⟨hadMax, hadPhys, hadSlots⟩ := vecIntoBoxed_cost_bounds (hbd.2.2.2 addrBs rfl) hbs32
              have hpa_ad : vecIntoBoxedPhysCost addrBs ≤ pa1 := by unfold smPostPhys at hpa; omega
              have hsa_ad : vecIntoBoxedSlotsCost addrBs ≤ sa1 := by unfold smPostSlots at hsa; omega
              ir_call (abiCallSpec 1 2 (vecIntoBoxedSliceBudgetSpec heap block (ab 0 + 0x98#64) addrBs pa1 sa1 vs))
              rotate_left 1; · dsimp only [calleePredAt, smOkCalleeSpecs]; exact ⟨ab 0 + 0x98#64, addrBs, pa1, sa1, rfl⟩
              · exact ⟨rfl, hadMax, hpa_ad, hsa_ad⟩
              ir_open_inv (show (∃ₛ pa2 sa2 : Nat,
                ⌜pa1 - vecIntoBoxedPhysCost addrBs ≤ pa2 ∧ sa1 - vecIntoBoxedSlotsCost addrBs ≤ sa2⌝ ∗
                ptsToUninit (ab 0 + 0x98#64) 24 ∗ BoxSliceRetOwn block r0 r1 addrBs ∗ heap pa2 sa2) ⊢ _ from Entails.rfl)
                as ⟨pa2, sa2, ⟨hpa2_ge, hsa2_ge⟩⟩
              ir_steps
              ir_alloca_reclaim (ab 0 + 0x98#64) 48 [24, 24]
              have hpa2 : (if bs.length = 0 then 0 else mallocPhysCost bs.length) + physOut ≤ pa2 := by
                have hnz : bs.length ≠ 0 := by omega
                have hmp := mallocPhysCost_le_stepPhys (Nat.le_refl bs.length)
                simp only [hnz, ↓reduceIte]; unfold smPostPhys at hpa; omega
              have hsa2 : (if bs.length = 0 then 0 else mallocSlotsCost bs.length) + slotsOut ≤ sa2 := by
                have hnz : bs.length ≠ 0 := by omega
                have hms := mallocSlotsCost_le_32 bs.length
                simp only [hnz, ↓reduceIte]; unfold smPostSlots at hsa; omega
              refine IRReaches.conseq ?_ (h113 r0 r1 pa2 sa2 hpa2 hsa2)
              dsimp only [AddrReadyOwn]
              have htr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 prevCnt) = prevCnt := by bv_omega
              rw [had, hprev_eq, htr32]; dsimp only; sep_cancel
          -- Block 113 → 114 → 115 → (116 → 109)? → 83
          intro addrW0 addrW1 pa2 sa2 hpa2 hsa2
          exact sm_ok_ir_113 sretPtr slicePtr dqSlice bs physOut slotsOut verByte pk
            cntVal prevCnt ctBs pqBs pOut.addresses rkCap rkCapW rkPtrW ctBoxPtr ctBoxLen ctLenW
            pqCap' pqPtr' pqLen' pqLenW addrLenW addrW0 addrW1
            p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15
            p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31
            pa2 sa2 hsret hbs9 hbs32 hslice_bd hrkCapW hrk63 hpk32 hpa2 hsa2 htry_eq hpost

/-- Post-loop ok-path join (`+0x3b8`, `r.x24 = 0`): validates required fields, deserializes
`ratchetKey`, converts `ciphertext`/`addresses` to `Box<[u8]>`, clones `serialized`, writes
`SignalMessageOwn` or `Err(...)` to `sretPtr`, and runs the shared epilogue. -/
theorem sm_post_ok_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (pa sa physOut slotsOut : Nat) (verByte : BitVec 8) (bs : List (BitVec 8))
    (pOut : ProtoSignalMessage) (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hv_eq : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hdec : protoSignalCodec.decode ((bs.take (bs.length - 8)).drop 1) = some pOut)
    (hbd : SmFieldsBounded bs.length pOut)
    (hpa : smPostPhys bs.length + physOut ≤ pa) (hsa : smPostSlots + slotsOut ≤ sa)
    (hs : SmPostLoopRegs rb0 r spF sretPtr slicePtr bs.length verByte)
    (hx24 : r.x24 = 0#64)
    (hpost : ∀ pa' sa', physOut ≤ pa' → slotsOut ≤ sa' →
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa' sa' ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pOut ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo slicePtr dqSlice bs ∗ ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  obtain ⟨mb, hmb, hoff⟩ := smB70_mb
  obtain ⟨hbin, hinit, hba⟩ := smB70_init (smSubStackNeed m)
  have ⟨ha0, _⟩ := ab_eq_spF (smSubStackNeed m) rb0 spF hspF_def
  let ro4f0 := ptsTo (pl.atomAddr cst16_off4f0Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off4f0Atom)))
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_4f0_pts hpl hcodecs)
  have hcallees :=
    ((smOkCalleeEnv_ok m hpl hcore hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd).toOn
      (· ∈ signalMsgTryFromMachCFG.liveCallOffsets)).toTail
      (tailMaxCalleeStack := 432 + smSubStackNeed m) (Nat.le_add_left _ _) |>.toSp (rb0.sp - 432#64) rb0.sp
  have hir := sm_ok_ir_70 (pl := pl) (fs := m.freeStackNeed) (ms := m.mallocStackNeed)
    (vs := Nat.max m.freeStackNeed (Nat.max 64 m.reallocStackNeed))
    (ab := allocaBaseOf (smPostHints (smSubStackNeed m)).layout rb0.sp)
    sretPtr slicePtr dqSlice bs pa sa physOut slotsOut verByte pOut
    (by rw [ha0]; exact hspF) hsret hbs9 hbs32 hslice_bd hv_eq hv3 hv4 hdec hbd hpa hsa hpost
  rw [ha0] at hir
  have hlift := liftFnBlock_reaches_sp_on (flavor := .sysv) (m := signalMsgTryFromMachCFG)
    (hints := smPostHints (smSubStackNeed m)) (fn := signalMsgTryFromIR) (dq := .discarded) (stackVals := [])
    (irPost := fun _ => ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post ∗ ro4f0)
    (irTailPost := fun _ => Post ∗ ro4f0) (exitHook := fun _ _ _ => False)
    (finalPost := fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post)
    hcode smPostGot_ok (smDecompGot_ok (smSubStackNeed m))
    (allBlockIn64_withMaxCalleeStack (smSubStackNeed m) signalMsgTryFrom_all64) h432_le hcallees
    hir.toExit
    (fun _ => by
      rw [sm_ret_allocas (smSubStackNeed m) rb0 spF hspF_def]
      change _ ⊢ |==> ((ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ emp) ∗ (Post ∗ ro4f0))
      exact Entails.trans (by sep_frame) (bupd_intro _))
    (fun rb' _ hcs _ => by
      change (regsOwn rb' ∗ StackBelow rb0.sp (432 + smSubStackNeed m) ∗
        stackArgsOwn rb0.sp .discarded [] ∗ (Post ∗ ro4f0)) ⊢ _
      exact sm_ret_post_pack m rb0 rb' Post ro4f0 hcs)
    (fun _ _ _ _ _ _ _ _ _ h => False.elim h)
    hmb hbin hinit hba
    (by rw [← hx24]; exact smB70_fnStateRel (smSubStackNeed m) rb0 r spF sretPtr slicePtr bs.length verByte hsp0 h432_le hspF_def hs)
    ⟨by dsimp only [smPostHints, FrameLayout.numStackArgs]; rfl, fun _ _ h => by cases h⟩
  rw [hoff] at hlift
  refine Reaches.mono_pre ?_ hlift
  have hfp := smCalleeSavedArea_to_framePrivate pl rb0
    ([.i64 0#64, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length), .i64 (verByte.zeroExtend 64)] : List Val).reverse
    smB70St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB70St0.slots smB70_slots_eq
    (smPostHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
  rw [show (smPostHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
    show (smPostHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
  dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp]; sep_frame

/-- Unified post-loop join (`SmLoopJoinAt3b8`): combines `sm_post_ok_at_3b8` (`r.x24 = 0`) and
`sm_proto_err_at_3b8` (`r.x24 ≠ 0`) after recombining the split input slice. -/
theorem sm_join_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (physOut slotsOut : Nat) (verByte : BitVec 8) (bs protoBs : List (BitVec 8))
    (SliceFrame Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hbs9 : 9 ≤ bs.length) (hbs32 : bs.length < 2 ^ 32)
    (hslice_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64)
    (hv_eq : verByte = bs.headD 0) (hv3 : ¬ (verByte >>> 4 < preKyberVersion))
    (hv4 : ¬ (currentVersion < verByte >>> 4))
    (hpbs_eq : protoBs = (bs.take (bs.length - 8)).drop 1)
    (hrecomb : (ptsTo protoPtr dqSlice protoBs ∗ SliceFrame) = ptsTo slicePtr dqSlice bs)
    (hpost : ∀ pa' sa', physOut ≤ pa' → slotsOut ≤ sa' →
      SmTryFromResOwn m.Block sretPtr (SignalMessage.tryFrom protoSignalCodec bs) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap pa' sa' ∗ Rest ⊢ Post) :
    SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bs.length verByte protoBs
      (smPostPhys bs.length + physOut) (smPostSlots + slotsOut)
      (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  intro r pa sa hs hpa hsa
  cases hdec : protoSignalCodec.decode protoBs with
  | none =>
    intro hx24 pErr
    have htry_err : SignalMessage.tryFrom protoSignalCodec bs = .error .invalidProtobufEncoding := by
      have h := sm_tryFrom_of_valid_ver hbs9 hv_eq hv3 hv4
      rw [← hpbs_eq, hdec] at h; exact h
    have hpost_err := hpost pa sa (by omega) (by omega)
    dsimp only [SmTryFromResOwn] at hpost_err; rw [htry_err] at hpost_err; dsimp only at hpost_err
    refine Reaches.mono_pre ?_
      (sm_proto_err_at_3b8 m rb0 r spF sretPtr slicePtr bs.length pa sa verByte pErr
        (ptsTo slicePtr dqSlice bs ∗ Rest) Post hpl hcodecs hadrop hrt hm
        hsp0 h432_le hspF_def hsret hs hx24 (by sep_rw [hpost_err]; sep_frame))
    sep_rw [Entails.of_eq hrecomb]; sep_frame
  | some pOut =>
    intro hx24 hbd
    refine Reaches.mono_pre ?_
      (sm_post_ok_at_3b8 m rb0 r spF sretPtr slicePtr dqSlice pa sa physOut slotsOut verByte bs
        pOut Rest Post hpl hcore hcodecs hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd
        hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd hv_eq hv3 hv4
        (by rw [← hpbs_eq]; exact hdec) hbd hpa hsa hs hx24 hpost)
    sep_rw [Entails.of_eq hrecomb]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
