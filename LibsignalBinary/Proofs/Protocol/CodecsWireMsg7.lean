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
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.SignalMsgTryFromDecomp

/-!
# `P035` (`SignalMessage::try_from`) Prologue & Top-Level Contracts via VDec (`Protocol.CodecsWireMsg7`)

Proves the `B0..B8` / `B55` / `B82..B83` prologue and early error checks of
`SignalMessage::try_from` via `VDec.Lift.liftFnBlock_reaches_sp_on` in
`signal_message_try_from_core_atom_ok`, connects to the unified `sm_decode_loop_at_0f0` and
`sm_join_at_3b8`, and exports both `signalMessageTryFromFullSpec` and `signalMessageTryFromSpec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full Reaches
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  sepConj_assoc sepConj_elim_left sepExists sepExists_intro
  pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  SignalMessage SignalProtocolError preKyberVersion currentVersion macLength
)
open CryptoVerification.LibsignalProtoCodec (emptyProtoSignalMessage protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolAllocDropCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (ProtocolRatchetCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord isSpeCopyTag SignalMessageOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProtocolProstPrimitives)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  rdlReallocShrinkBudgetSpec rdlReallocShrinkBudgetSpec_frameX16
  rdlReallocShrinkBudgetSpec_frameX30
  RdlReallocShrinkOk rdlReallocShrinkOk_of_allocGrow
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smFieldsBounded_empty smStepPhys smStepSlots smPostPhys smPostSlots
  smTryFromPhysNeed smTryFromSlotsNeed smSubStackNeed smTryFromStackNeed
  SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs SmLoopJoinAt3b8 SmLoopJoinAt3b8.toErrJoin
  SmProtoFieldsL add_off_bd
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (sm_decode_loop_at_0f0)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  ro16SpeTag ro_cst8_offa8_pts ro_cst16_500_pts ro_cst16_510_pts ro_cst16_520_pts
  ro16_500_ok ro16_510_ok ro16_520_ok SmNonDupErr smNonDup_tooShort smNonDup_legacyVer
  smNonDup_unrecVer pack_sm_err_copy SmTryFromResOwn
  framePrivate_to_smCalleeSavedArea simd9To15Eq_of_mask_fe
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c (sm_join_at_3b8)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i (
  pack_optU32_none pack_optVecU8_none slice_split_proto
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface standardDeser4Ops
)
open LibsignalBinary.Generated.Protocol (
  cst8_offa8Atom cst16_off500Atom cst16_off510Atom cst16_off520Atom
)
open GeneratedLean.VDec.SignalMsgTryFromDecomp (
  signalMsgTryFromIR signalMsgTryFromMachCFG signalMsgTryFromHints
  signalMsgTryFrom_decompiled signalMsgTryFrom_all64
)
open VDec.IR (
  BlockId CalleeEnv IRReachesExit Ty Val allocasUninit
)
open VDec.Lift (
  CalleeAbiEnv FnBlockInHint FnHints FnLiftState FnStateRel FrameLayout GotSlotsOk SymVal
  allBlockIn64_withMaxCalleeStack allocaBaseOf blockStackArgs blockStackArgsAux
  calleeAbiEnv_ofList calleeEntryOk_data calleeEnvOfList checkFnDecompiled
  checkFnDecompiledGotAt checkFnDecompiled_withMaxCalleeStack checkFnMachAtom_mono_got
  framePrivateOwn framePrivateOwnAux gotSlotsOk_of_noGot initFnBlockState
  liftFnBlock_reaches_sp_on slotOwn stackArgsOwn stackArgsOwnAux
)

/-! ## 1. Re-Exports & `rfl`-Identical `SignalMessage::try_from` Specifications -/

export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedPhysCost vecIntoBoxedSlotsCost
  rdlReallocShrinkBudgetSpec rdlReallocShrinkBudgetSpec_frameX16
  rdlReallocShrinkBudgetSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  RdlReallocShrinkOk rdlReallocShrinkOk_of_allocGrow
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  smTryFromPhysNeed smTryFromSlotsNeed smTryFromStackNeed
)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (DecodeVarintSlowOk)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (smTryFromAtom)
export LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  vecIntoBoxedSliceBudgetSpec vecIntoBoxedSliceBudgetSpec_frameX16
  vecIntoBoxedSliceBudgetSpec_frameX30
  vec_into_boxed_slice_budget_atom_ok vec_into_boxed_slice_budget_sym_ok
)

@[expose] def signalMessageTryFromSym : String :=
  "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol8protocolNtB5_13SignalMessageINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from"

/-- Full `SignalMessage::try_from(slice @ x0/x1, sret @ x8 : 120 B)` specification preserving
`sm.addresses` (`rfl`-identical to `CodecsPksm1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromFullSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames signalMessageTryFromFullSpec

/-- Address-free `SignalMessage::try_from` specification (`rfl`-identical to
`Cli.ExtDepsProtocol1.signalMessageTryFromSpec`). -/
@[expose] def signalMessageTryFromSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 32 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
      slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn block sretPtr .full sm none
       | .error err => SignalMessageResultOwn block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ heap pa sa

#derive_abi_frames signalMessageTryFromSpec

/-! ## 2. VDec `B0` Prologue Harness (`B0..B8, B55, B82..B83`) -/

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

private def smProHints (mcs : Nat) : FnHints :=
  { signalMsgTryFromHints with layout := { signalMsgTryFromHints.layout with maxCalleeStack := mcs } }

private theorem smProDecompGot_ok (mcs : Nat) :
    checkFnDecompiledGotAt smTryFromAtom signalMsgTryFromMachCFG (smProHints mcs)
      signalMsgTryFromIR .sysv = true := by
  have h := checkFnDecompiled_withMaxCalleeStack mcs signalMsgTryFrom_decompiled
  unfold checkFnDecompiled at h
  obtain ⟨hm, hl⟩ := Bool.and_eq_true _ _ |>.mp h
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hm, hl⟩

private theorem smProGot_ok {pl : LinkPlacement} {ctx : SepProp} :
    GotSlotsOk signalMsgTryFromMachCFG pl ctx :=
  gotSlotsOk_of_noGot (by decide)

private def smBaseLayout : FrameLayout :=
  { frameSize := 432, maxCalleeStack := 0,
    regions := [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
      .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
      .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
      .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8] }

private def smB0Bin : FnBlockInHint :=
  { spOff := 0,
    symLocs := [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
      (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
      (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
      (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
      (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
      (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)],
    ssaLocs := [(.gpr 8#5, .i64), (.gpr 0#5, .i64), (.gpr 1#5, .i64)],
    hasFlags := false,
    dSaved := 0xff#8 }

private def smB0St0 : FnLiftState :=
  match initFnBlockState smBaseLayout smB0Bin with
  | some (st, _) => st
  | none => { spOff := 0, nextId := 0, gpr := .leaf none, vreg := .leaf none,
              slots := [], flags := none, revOps := [], dSaved := 0xff#8 }

private def smB11Bin : FnBlockInHint :=
  { spOff := -432,
    symLocs := [(.gpr 22#5, .entrySp (-280)), (.gpr 29#5, .entrySp (-96)),
      (.slot 0, .savedD .d8), (.slot 1, .savedCallee .x29), (.slot 2, .savedCallee .x30),
      (.slot 3, .savedCallee .x28), (.slot 4, .savedCallee .x27), (.slot 5, .savedCallee .x26),
      (.slot 6, .savedCallee .x25), (.slot 7, .savedCallee .x24), (.slot 8, .savedCallee .x23),
      (.slot 9, .savedCallee .x22), (.slot 10, .savedCallee .x21), (.slot 11, .savedCallee .x20),
      (.slot 12, .savedCallee .x19)],
    ssaLocs := [(.gpr 27#5, .i64), (.gpr 2#5, .i64), (.gpr 25#5, .i64),
      (.gpr 19#5, .i64), (.gpr 23#5, .i64), (.vreg 8#5, .v128),
      (.gpr 21#5, .i64), (.gpr 20#5, .i64), (.gpr 26#5, .i64)],
    hasFlags := false,
    dSaved := 0xfe#8 }

private def smB11St0 : FnLiftState :=
  match initFnBlockState smBaseLayout smB11Bin with
  | some (st, _) => st
  | none => { spOff := 0, nextId := 0, gpr := .leaf none, vreg := .leaf none,
              slots := [], flags := none, revOps := [], dSaved := 0xff#8 }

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

private def smB70St0 : FnLiftState :=
  match initFnBlockState smBaseLayout smB70Bin with
  | some (st, _) => st
  | none => { spOff := 0, nextId := 0, gpr := .leaf none, vreg := .leaf none,
              slots := [], flags := none, revOps := [], dSaved := 0xff#8 }

private theorem smB0_mb :
    ∃ mb, signalMsgTryFromMachCFG.blocks[0]? = some mb ∧ mb.startOff = 0 :=
  ⟨_, rfl, rfl⟩

private theorem smB0_init (mcs : Nat) :
    (smProHints mcs).blockIns[0]? = some smB0Bin ∧
    initFnBlockState (smProHints mcs).layout smB0Bin = some (smB0St0, [.i64, .i64, .i64]) ∧
    blockStackArgs (smProHints mcs).layout smB0Bin = some [] := by
  have hbin : (smProHints mcs).blockIns[0]? = some smB0Bin := rfl
  have hlay : (smProHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_, ?_⟩
  · rw [hlay]; rfl
  · rw [hlay]; dsimp only [blockStackArgs, blockStackArgsAux, FrameLayout.numStackArgs, smBaseLayout]; rfl

private theorem smB70_init (mcs : Nat) :
    (smProHints mcs).blockIns[70]? = some smB70Bin ∧
    initFnBlockState (smProHints mcs).layout smB70Bin =
      some (smB70St0, [Ty.i64, Ty.i64, Ty.i64, Ty.i64, Ty.i64]) := by
  have hbin : (smProHints mcs).blockIns[70]? = some smB70Bin := rfl
  have hlay : (smProHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_⟩; rw [hlay]; rfl

private theorem smB11_init (mcs : Nat) :
    (smProHints mcs).blockIns[11]? = some smB11Bin ∧
    initFnBlockState (smProHints mcs).layout smB11Bin =
      some (smB11St0, [Ty.i64, Ty.i64, Ty.i64, Ty.i64, Ty.i64, Ty.v128, Ty.i64, Ty.i64, Ty.i64]) := by
  have hbin : (smProHints mcs).blockIns[11]? = some smB11Bin := rfl
  have hlay : (smProHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_⟩; rw [hlay]; rfl

private theorem smB0_depth : smB0St0.gpr.HasDepth 5 ∧ smB0St0.vreg.HasDepth 5 := by
  constructor <;> (dsimp only [smB0St0, smBaseLayout, smB0Bin, initFnBlockState]; repeat constructor)

private theorem smB0_gpr_other :
    ∀ i < 31, i ≠ 0 → i ≠ 1 → i ≠ 8 → i < 19 → smB0St0.gpr.get i = none := by
  intro i hi h0 h1 h8 h19; interval_cases i <;> first | contradiction | rfl

private theorem smB0_vreg_none : ∀ i < 32, smB0St0.vreg.get i = none := by
  intro i hi; interval_cases i <;> rfl

private theorem smB0_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 : MachineRegs) (sretPtr slicePtr : BitVec 64) (bsLen : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = slicePtr) (hx1 : rb0.x1 = BitVec.ofNat 64 bsLen) :
    FnStateRel pl (smProHints mcs).layout rb0 smB0St0
      ([.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen)] : List Val).reverse
      rb0 (pl.atomAddr smTryFromAtom.id) := by
  refine
    { depth := smB0_depth.1
      vdepth := smB0_depth.2
      slots_len := rfl
      len_eq := rfl
      sp_bound := h432_le
      sp_align := hsp0
      sp_eq := by change rb0.sp = rb0.sp + 0#64; bv_omega
      sp_range := by change -Int.ofNat 432 ≤ 0 ∧ (0 : Int) ≤ 0; decide
      sp_off_align := by decide
      d_saved := fun _ _ => rfl
      gpr_ok := by
        intro idx sv hlt hget
        by_cases h0 : idx.toNat = 0
        · have hi : idx = 0#5 := BitVec.eq_of_toNat_eq h0; subst hi
          rw [show (0#5 : BitVec 5).toNat = 0 from rfl, show smB0St0.gpr.get 0 = some (.ssa 1 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 1 < 3; omega, by change Val.i64 slicePtr = Val.i64 rb0.x0; exact congrArg Val.i64 hx0.symm⟩
        by_cases h1 : idx.toNat = 1
        · have hi : idx = 1#5 := BitVec.eq_of_toNat_eq h1; subst hi
          rw [show (1#5 : BitVec 5).toNat = 1 from rfl, show smB0St0.gpr.get 1 = some (.ssa 2 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 2 < 3; omega, by change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 rb0.x1; exact congrArg Val.i64 hx1.symm⟩
        by_cases h8 : idx.toNat = 8
        · have hi : idx = 8#5 := BitVec.eq_of_toNat_eq h8; subst hi
          rw [show (8#5 : BitVec 5).toNat = 8 from rfl, show smB0St0.gpr.get 8 = some (.ssa 0 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 0 < 3; omega, by change Val.i64 sretPtr = Val.i64 rb0.x8; exact congrArg Val.i64 hx8.symm⟩
        by_cases h19 : idx.toNat < 19
        · rw [smB0_gpr_other idx.toNat hlt h0 h1 h8 h19] at hget; cases hget
        have hi_lt : idx.toNat < 31 := hlt
        have hi_ge : 19 ≤ idx.toNat := by omega
        have hi_eq : idx = BitVec.ofNat 5 idx.toNat := (BitVec.ofNat_toNat 5 idx).symm
        generalize hidxn : idx.toNat = n at hi_lt hi_ge hi_eq hget
        interval_cases n
        · subst hi_eq; rw [show smB0St0.gpr.get 19 = some (.savedCallee .x19) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 20 = some (.savedCallee .x20) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 21 = some (.savedCallee .x21) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 22 = some (.savedCallee .x22) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 23 = some (.savedCallee .x23) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 24 = some (.savedCallee .x24) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 25 = some (.savedCallee .x25) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 26 = some (.savedCallee .x26) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 27 = some (.savedCallee .x27) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 28 = some (.savedCallee .x28) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 29 = some (.savedCallee .x29) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
        · subst hi_eq; rw [show smB0St0.gpr.get 30 = some (.savedCallee .x30) from rfl] at hget; injection hget with h; subst h; exact ⟨trivial, rfl⟩
      vreg_ok := by intro idx id hget; rw [smB0_vreg_none idx.toNat idx.isLt] at hget; cases hget
      slots_wf := by
        intro id sv hs
        have : smB0St0.slots = List.replicate 13 none := rfl
        rw [this] at hs
        have : ((List.replicate 13 (none : Option SymVal))[id]?).join = none := by
          by_cases h : id < 13
          · interval_cases id <;> rfl
          · simp [h]
        rw [this] at hs; cases hs
      flags_ok := by intro _ h; cases h }

private theorem smB11_of_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64)
    (bsLen curLen : Nat) (verByte : BitVec 8) (v8 : BitVec 128)
    (hspF_def : spF = rb0.sp - 432#64) (hv8 : v8.truncate 64 = 1#64)
    (hrel : FnStateRel pl (smProHints mcs).layout rb0 smB11St0
      ([.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 curLen), .i64 (spF + 0x90#64),
        .i64 sretPtr, .i64 1#64, .v128 v8,
        .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)] : List Val).reverse
      r (pl.atomAddr smTryFromAtom.id)) :
    SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte ∧
    r.x27 = spF + 0x88#64 ∧ r.x25 = spF + 0x90#64 ∧ r.x2 = BitVec.ofNat 64 curLen := by
  have hsp : r.sp = spF := by
    have h := hrel.sp_eq; rw [hspF_def]; change r.sp = rb0.sp + BitVec.ofInt 64 (-432) at h; rw [h]; bv_omega
  have hx29 : r.x29 = spF + 0x150#64 := by
    have h := (hrel.gpr_ok 29#5 (.entrySp (-96)) (by decide) rfl).2
    change r.x29 = rb0.sp + BitVec.ofInt 64 (-96) at h; rw [h, hspF_def]; bv_omega
  have hx19 : r.x19 = sretPtr := by
    have h := (hrel.gpr_ok 19#5 (.ssa 3 .i64) (by decide) rfl).2
    change Val.i64 sretPtr = Val.i64 r.x19 at h; injection h with h'; exact h'.symm
  have hx20 : r.x20 = BitVec.ofNat 64 bsLen := by
    have h := (hrel.gpr_ok 20#5 (.ssa 7 .i64) (by decide) rfl).2
    change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20 at h; injection h with h'; exact h'.symm
  have hx21 : r.x21 = slicePtr := by
    have h := (hrel.gpr_ok 21#5 (.ssa 6 .i64) (by decide) rfl).2
    change Val.i64 slicePtr = Val.i64 r.x21 at h; injection h with h'; exact h'.symm
  have hx22 : r.x22 = spF + 0x98#64 := by
    have h := (hrel.gpr_ok 22#5 (.entrySp (-280)) (by decide) rfl).2
    change r.x22 = rb0.sp + BitVec.ofInt 64 (-280) at h; rw [h, hspF_def]; bv_omega
  have hx23 : r.x23 = 1#64 := by
    have h := (hrel.gpr_ok 23#5 (.ssa 4 .i64) (by decide) rfl).2
    change Val.i64 1#64 = Val.i64 r.x23 at h; injection h with h'; exact h'.symm
  have hx26 : r.x26 = verByte.zeroExtend 64 := by
    have h := (hrel.gpr_ok 26#5 (.ssa 8 .i64) (by decide) rfl).2
    change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x26 at h; injection h with h'; exact h'.symm
  have hx27 : r.x27 = spF + 0x88#64 := by
    have h := (hrel.gpr_ok 27#5 (.ssa 0 .i64) (by decide) rfl).2
    change Val.i64 (spF + 0x88#64) = Val.i64 r.x27 at h; injection h with h'; exact h'.symm
  have hx25 : r.x25 = spF + 0x90#64 := by
    have h := (hrel.gpr_ok 25#5 (.ssa 2 .i64) (by decide) rfl).2
    change Val.i64 (spF + 0x90#64) = Val.i64 r.x25 at h; injection h with h'; exact h'.symm
  have hx2 : r.x2 = BitVec.ofNat 64 curLen := by
    have h := (hrel.gpr_ok 2#5 (.ssa 1 .i64) (by decide) rfl).2
    change Val.i64 (BitVec.ofNat 64 curLen) = Val.i64 r.x2 at h; injection h with h'; exact h'.symm
  have hv8_eq : r.simd.v8 = v8 := by
    have h := (hrel.vreg_ok 8#5 5 rfl).2
    change Val.v128 v8 = Val.v128 r.simd.v8 at h; injection h with h'; exact h'.symm
  have hsimd := simd9To15Eq_of_mask_fe hrel.d_saved
  exact ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx26, hv8_eq ▸ hv8, hsimd⟩, hx27, hx25, hx2⟩

private theorem smB70_of_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr x24Val : BitVec 64)
    (bsLen : Nat) (verByte : BitVec 8) (hspF_def : spF = rb0.sp - 432#64)
    (hrel : FnStateRel pl (smProHints mcs).layout rb0 smB70St0
      ([.i64 x24Val, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
        .i64 (verByte.zeroExtend 64)] : List Val).reverse
      r (pl.atomAddr smTryFromAtom.id)) :
    SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte ∧ r.x24 = x24Val := by
  have hsp : r.sp = spF := by
    have h := hrel.sp_eq; rw [hspF_def]; change r.sp = rb0.sp + BitVec.ofInt 64 (-432) at h; rw [h]; bv_omega
  have hx19 : r.x19 = sretPtr := by
    have h := (hrel.gpr_ok 19#5 (.ssa 1 .i64) (by decide) rfl).2
    change Val.i64 sretPtr = Val.i64 r.x19 at h; injection h with h'; exact h'.symm
  have hx20 : r.x20 = BitVec.ofNat 64 bsLen := by
    have h := (hrel.gpr_ok 20#5 (.ssa 3 .i64) (by decide) rfl).2
    change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20 at h; injection h with h'; exact h'.symm
  have hx21 : r.x21 = slicePtr := by
    have h := (hrel.gpr_ok 21#5 (.ssa 2 .i64) (by decide) rfl).2
    change Val.i64 slicePtr = Val.i64 r.x21 at h; injection h with h'; exact h'.symm
  have hx24 : r.x24 = x24Val := by
    have h := (hrel.gpr_ok 24#5 (.ssa 0 .i64) (by decide) rfl).2
    change Val.i64 x24Val = Val.i64 r.x24 at h; injection h with h'; exact h'.symm
  have hx26 : r.x26 = verByte.zeroExtend 64 := by
    have h := (hrel.gpr_ok 26#5 (.ssa 4 .i64) (by decide) rfl).2
    change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x26 at h; injection h with h'; exact h'.symm
  have hsimd := simd9To15Eq_of_mask_fe hrel.d_saved
  exact ⟨⟨hsp, hx19, hx20, hx21, hx26, hsimd⟩, hx24⟩

private def smProCalleeEnv (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl signalMsgTryFromMachCFG.symSigs (List.replicate 25 (fun _ => False))

private theorem smProCalleeEnv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (mcs : Nat) :
    CalleeAbiEnv onExit smTryFromAtom pl ctx mcs
      signalMsgTryFromMachCFG.symSigs (smProCalleeEnv pl)
      signalMsgTryFromMachCFG.sretSyms :=
  calleeAbiEnv_ofList fun i _ hP => by
    have : i < 25 ∨ 25 ≤ i := Nat.lt_or_ge i 25
    rcases this with h | h
    · simp only [List.getElem?_replicate, h, ↓reduceIte] at hP
      cases hP; exact calleeEntryOk_data
    · simp [h] at hP

private theorem smProCalleeEnv_symAddr_13 (pl : LinkPlacement) :
    (smProCalleeEnv pl).symAddr 13 = pl.atomAddr cst16_off520Atom.id := by
  change pl.atomAddr cst16_off520Atom.id + 0#64 = _; bv_omega

private theorem smProCalleeEnv_symAddr_14 (pl : LinkPlacement) :
    (smProCalleeEnv pl).symAddr 14 = pl.atomAddr cst16_off510Atom.id := by
  change pl.atomAddr cst16_off510Atom.id + 0#64 = _; bv_omega

private theorem smProCalleeEnv_symAddr_15 (pl : LinkPlacement) :
    (smProCalleeEnv pl).symAddr 15 = pl.atomAddr cst16_off500Atom.id := by
  change pl.atomAddr cst16_off500Atom.id + 0#64 = _; bv_omega

private theorem smProCalleeEnv_symAddr_16 (pl : LinkPlacement) :
    (smProCalleeEnv pl).symAddr 16 = pl.atomAddr cst8_offa8Atom.id := by
  change pl.atomAddr cst8_offa8Atom.id + 0#64 = _; bv_omega

private theorem ab_eq_spF (mcs : Nat) (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 432#64) :
    allocaBaseOf (smProHints mcs).layout rb0.sp 0 = spF ∧
    allocaBaseOf (smProHints mcs).layout rb0.sp 1 = spF + 0x148#64 := by
  constructor
  · change (rb0.sp - 432#64) + 0#64 = spF; rw [← hspF]; bv_omega
  · change (rb0.sp - 432#64) + 328#64 = spF + 0x148#64; rw [← hspF]

private theorem sm_ret_allocas (mcs : Nat) (rb0 : MachineRegs) (spF : BitVec 64)
    (hspF : spF = rb0.sp - 432#64) :
    allocasUninit (allocaBaseOf (smProHints mcs).layout rb0.sp) (smProHints mcs).layout.allocaSizes 0 =
      (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ emp) := by
  have ⟨ha0, ha1⟩ := ab_eq_spF mcs rb0 spF hspF
  change ptsToUninit (allocaBaseOf (smProHints mcs).layout rb0.sp 0) 320 ∗
      ptsToUninit (allocaBaseOf (smProHints mcs).layout rb0.sp 1) 8 ∗ emp = _
  rw [ha0, ha1]

private theorem uninit_432_to_b0_frame (pl : LinkPlacement) (rb0 : MachineRegs)
    (spF atomBase : BitVec 64) (env : List Val) (n : Nat) (mcs : Nat)
    (hspF : spF = rb0.sp - 432#64) :
    ptsToUninit spF 432 ⊢
      framePrivateOwn pl (smProHints mcs).layout rb0 env n smB0St0.slots atomBase ∗
      ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 := by
  unfold framePrivateOwn
  have hlay1 : (smProHints mcs).layout.frameSize = 432 := rfl
  have hlay2 : (smProHints mcs).layout.regions =
      [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
       .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
       .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
       .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8] := rfl
  have hsl : smB0St0.slots = List.replicate 13 none := rfl
  rw [hlay1, hlay2, hsl, ← hspF]
  simp only [framePrivateOwnAux, List.getElem?_replicate, Nat.reduceLT, ↓reduceIte,
    Option.join, Option.bind_some, id_eq, slotOwn]
  rw [ptsToUninit_add (addr := spF) (m := 320) (n := 112) (by decide),
    ptsToUninit_add (addr := spF + 320#64) (m := 8) (n := 104) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64) (m := 8) (n := 96) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64) (m := 8) (n := 88) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 80) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 72) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 64) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 56) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 48) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 40) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 24) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 16) (by decide),
    ptsToUninit_add (addr := spF + 320#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) (m := 8) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_frame

private theorem sm_pro_ret_post_pack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

private theorem bv64_sub9_eq {n : Nat} (h9 : 9 ≤ n) (h32 : n < 2 ^ 32) :
    BitVec.ofNat 64 n - 9#64 = BitVec.ofNat 64 (n - 9) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; exact h9), htn,
      show (9#64 : BitVec 64).toNat = 9 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem ro16_as_u128 (addr : BitVec 64) (tag : Nat) :
    ptsTo addr .discarded (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) =
      ptsToU128 addr .discarded
        (Arm64.word128OfBytesLE (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0) := by
  dsimp only [ptsToU128]
  have hlen : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 16 := by
    simp [leBytes64]
  have h := AtomSep.Pure.leBytes128_word128OfBytesLE
    (xs := leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at h
  rw [h]

private theorem pack_sret_err_q0_payload {block : BitVec 64 → Nat → SepProp}
    {sretPtr : BitVec 64} {tag : Nat} {payloadK tailRest tail64 : List (BitVec 8)}
    {err : SignalProtocolError}
    (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hcopy : isSpeCopyTag tag = true) (hne23 : tag ≠ 23) (hnd : SmNonDupErr err)
    (hlen : payloadK.length + tailRest.length = 40) (ht64 : tail64.length = 64) :
    (ptsTo sretPtr .full
        (Arm64.leBytes128 (Arm64.word128OfBytesLE
          (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) 0)) ∗
      ptsTo (sretPtr + 0x10#64) .full payloadK ∗
      ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest ∗
      ptsTo (sretPtr + 0x38#64) .full tail64) ⊢
      SignalMessageResultOwn block sretPtr .full (.error err) := by
  have h16 : (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)).length = 16 := by
    simp [leBytes64]
  have hq0 := AtomSep.Pure.leBytes128_word128OfBytesLE
    (xs := leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) (off := 0) (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega)] at hq0
  rw [hq0, ptsTo_append (by simp [leBytes64]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  have hp40 : (ptsTo (sretPtr + 0x10#64) .full payloadK ∗
      ptsTo (sretPtr + 0x10#64 + BitVec.ofNat 64 payloadK.length) .full tailRest) =
      ptsTo (sretPtr + 0x10#64) .full (payloadK ++ tailRest) := by
    rw [ptsTo_append (by omega)]
  have hplen : (payloadK ++ tailRest).length = 40 := by simp [hlen]
  refine Entails.trans ?_ (pack_sm_err_copy hsret hcopy hne23 hnd hplen ht64)
  dsimp only [ptsToU64]; sep_rw [Entails.of_eq hp40]; sep_frame

/-! ## 3. `P035` `SignalMessage::try_from` Shared Prologue & Machine Verification (`0-sorry`) -/

/-- Shared `+0x000..+0x0f0` prologue, early error returns, empty-protobuf fast path, and loop
entry setup for `P035` (`SignalMessage::try_from`), reused by both worst-case and pooled proofs. -/
theorem signal_message_try_from_core_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat) (lenPred : Prop)
    (hlen32 : lenPred → bs.length < 2 ^ 32)
    (hpost_empty_p : lenPred → physNeed ≤ physAvail →
      smPostPhys bs.length + (physAvail - physNeed) ≤ physAvail)
    (hpost_empty_s : lenPred → slotsNeed ≤ slotsAvail →
      smPostSlots + (slotsAvail - slotsNeed) ≤ slotsAvail)
    (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hloop : ∀ (rb0 r0f0 : MachineRegs) (spF : BitVec 64) (b0 : BitVec 8)
        (protoTail : List (BitVec 8)),
      rb0.sp.toNat % 16 = 0 → 432 ≤ rb0.sp.toNat → spF = rb0.sp - 432#64 →
      spF.toNat % 16 = 0 → spF.toNat + 432 < 2 ^ 64 →
      sretPtr.toNat + 120 ≤ 2 ^ 64 → slicePtr.toNat + bs.length ≤ 2 ^ 64 →
      lenPred → 9 ≤ bs.length → bs.length < 2 ^ 32 →
      physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      ¬ (bs.headD 0 >>> 4 < preKyberVersion) →
      ¬ (currentVersion < bs.headD 0 >>> 4) →
      (bs.take (bs.length - 8)).drop 1 = b0 :: protoTail →
      (b0 :: protoTail).length ≤ bs.length →
      (slicePtr + 1#64).toNat + (b0 :: protoTail).length ≤ 2 ^ 64 →
      (ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗
        (ptsTo slicePtr dqSlice [bs.headD 0] ∗
          ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
            (bs.drop (bs.length - 8)))) = ptsTo slicePtr dqSlice bs →
      SmLoopRegs rb0 r0f0 spF sretPtr slicePtr bs.length (bs.headD 0) →
      r0f0.x27 = spF + 0x88#64 → r0f0.x25 = spF + 0x90#64 →
      r0f0.x2 = BitVec.ofNat 64 (b0 :: protoTail).length →
      let Post : SepProp :=
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          (match SignalMessage.tryFrom protoSignalCodec bs with
           | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
           | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
      let SliceFrame : SepProp :=
        ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
          ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
            (bs.drop (bs.length - 8))
      let finalPost : BitVec 64 → SepProp := fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post
      SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice bs.length
        (bs.headD 0) (b0 :: protoTail)
        (smPostPhys bs.length + (physAvail - physNeed))
        (smPostSlots + (slotsAvail - slotsNeed))
        (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ AtomSep.emp) finalPost →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
        (ctx ∗ regsOwn r0f0 ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
            (b0 :: protoTail) ∗
          ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
          (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ AtomSep.emp))
        finalPost) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      { stackNeed := smTryFromStackNeed m
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            lenPred ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 120 ≤ 2 ^ 64 ∧
            slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
            physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
        post := fun _ _ =>
          ∃ₛ pa sa : Nat,
            ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
            (match SignalMessage.tryFrom protoSignalCodec bs with
             | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
             | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
            ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa } := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only
  sym_open_inv as ⟨hx8, hx0, hx1, hlen, _hsret_al, hsret, hslice_bd, hphys, hslots⟩
  have hbs32 : bs.length < 2 ^ 32 := hlen32 hlen
  have h432_need : 432 ≤ smTryFromStackNeed m := by unfold smTryFromStackNeed; omega
  have hsp_split : StackBelow rb0.sp (smTryFromStackNeed m) ⊢
      ⌜432 ≤ rb0.sp.toNat⌝ ∗ StackBelow (rb0.sp - 432#64) (smSubStackNeed m) ∗
      ptsToUninit (rb0.sp - 432#64) 432 := by
    unfold StackBelow smTryFromStackNeed
    refine pure_sepConj_elim_left fun hle => ?_
    have h432 : 432 ≤ rb0.sp.toNat := by omega
    have hsub_le : smSubStackNeed m ≤ (rb0.sp - 432#64).toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432),
        show (432#64 : BitVec 64).toNat = 432 from rfl]; omega
    have hsub : rb0.sp - BitVec.ofNat 64 (432 + smSubStackNeed m) =
        (rb0.sp - 432#64) - BitVec.ofNat 64 (smSubStackNeed m) := by
      have : BitVec.ofNat 64 (432 + smSubStackNeed m) = 432#64 + BitVec.ofNat 64 (smSubStackNeed m) := by
        bv_omega
      rw [this]; bv_omega
    refine pure_sepConj_intro_left h432 ?_
    refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left hsub_le Entails.rfl) Entails.rfl)
    rw [hsub, show 432 + smSubStackNeed m = smSubStackNeed m + 432 by omega,
      ptsToUninit_add (by omega), show (rb0.sp - 432#64) - BitVec.ofNat 64 (smSubStackNeed m) +
        BitVec.ofNat 64 (smSubStackNeed m) = rb0.sp - 432#64 by bv_omega]
    exact Entails.rfl
  have hpre_split :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) ⊢
      ⌜432 ≤ rb0.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow (rb0.sp - 432#64) (smSubStackNeed m) ∗
          ptsToUninit (rb0.sp - 432#64) 432 ∗
          ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail) := by
    sep_rw [hsp_split]; sep_frame
  refine Reaches.mono_pre hpre_split ?_
  refine Reaches.pure_left fun h432_le => ?_
  let spF := rb0.sp - 432#64
  have hspF_def : spF = rb0.sp - 432#64 := rfl
  have hspF_lt : spF.toNat + 432 < 2 ^ 64 := by
    change (rb0.sp - 432#64).toNat + 432 < 2 ^ 64
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le),
      show (432#64 : BitVec 64).toNat = 432 from rfl]; omega
  have hspF : spF.toNat + 432 ≤ 2 ^ 64 := Nat.le_of_lt hspF_lt
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  let Post : SepProp :=
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post
  have hpost_err : ∀ err : SignalProtocolError,
      SignalMessage.tryFrom protoSignalCodec bs = .error err →
      SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗
        ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail ⊢ Post := by
    intro err htry
    dsimp only [Post]
    let G : Nat → Nat → SepProp := fun pa sa =>
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
       | .error e => SignalMessageResultOwn m.Block sretPtr .full (.error e)) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
    refine Entails.trans ?_
      (Entails.trans (sepExists_intro (G physAvail) slotsAvail)
        (sepExists_intro (fun pa => sepExists (G pa)) physAvail))
    dsimp only [G]; rw [htry]; dsimp only
    exact pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ (by sep_frame)
  -- Discardable `.rodata` bundle for `B1`, `B3`, `B5`, `B8`
  let ro520 := ptsTo (pl.atomAddr cst16_off520Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off520Atom)))
  let ro510 := ptsTo (pl.atomAddr cst16_off510Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off510Atom)))
  let ro500 := ptsTo (pl.atomAddr cst16_off500Atom.id) .discarded
    (leBytes64 vecNoneNicheWord ++ leBytes64 (speTagBaseWord + BitVec.ofNat 64 (ro16SpeTag cst16_off500Atom)))
  let roA8 := ptsTo (pl.atomAddr cst8_offa8Atom.id) .discarded (leBytes64 1#64)
  let roAll := ro520 ∗ ro510 ∗ ro500 ∗ roA8
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_520_pts hcodecs)
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_510_pts hcodecs)
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_500_pts hcodecs)
  apply Reaches.with_ctx_ptsTo_discarded (ro_cst8_offa8_pts hpl hmerged)
  -- Exit hook for `B70` (empty proto) and `B11` (non-empty proto)
  let exitHook : BlockId → List Val → SepProp → Prop := fun bid args P =>
    (bid = 70 ∧ ∃ (hbs9 : 9 ≤ bs.length) (hv3 : ¬ (bs.headD 0 >>> 4 < preKyberVersion))
        (hv4 : ¬ (currentVersion < bs.headD 0 >>> 4))
        (hpbs : (bs.take (bs.length - 8)).drop 1 = [])
        (hrecomb : (ptsTo (slicePtr + 1#64) dqSlice [] ∗
          (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
            ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 0) dqSlice (bs.drop (bs.length - 8)))) =
          ptsTo slicePtr dqSlice bs),
      args = [.i64 0#64, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length),
              .i64 ((bs.headD 0).zeroExtend 64)] ∧
      (P ⊢ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo (slicePtr + 1#64) dqSlice [] ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
            ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 0) dqSlice (bs.drop (bs.length - 8))) ∗
          ptsToUninit sretPtr 120 ∗ emp) ∗ roAll)) ∨
    (bid = 11 ∧ ∃ (b0 : BitVec 8) (protoTail : List (BitVec 8)) (v8 : BitVec 128)
        (hv8 : v8.truncate 64 = 1#64)
        (hbs9 : 9 ≤ bs.length) (hv3 : ¬ (bs.headD 0 >>> 4 < preKyberVersion))
        (hv4 : ¬ (currentVersion < bs.headD 0 >>> 4))
        (hpbs : (bs.take (bs.length - 8)).drop 1 = b0 :: protoTail)
        (hpbs_bs : (b0 :: protoTail).length ≤ bs.length)
        (hproto_bd : (slicePtr + 1#64).toNat + (b0 :: protoTail).length ≤ 2 ^ 64)
        (hrecomb : (ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗
          (ptsTo slicePtr dqSlice [bs.headD 0] ∗
            ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
              (bs.drop (bs.length - 8)))) = ptsTo slicePtr dqSlice bs),
      args = [.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b0 :: protoTail).length),
              .i64 (spF + 0x90#64), .i64 sretPtr, .i64 1#64, .v128 v8,
              .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length), .i64 ((bs.headD 0).zeroExtend 64)] ∧
      (P ⊢ ptsToUninit spF 136 ∗
        SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
          (b0 :: protoTail) ∗
        ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
        ((ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
            ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
              (bs.drop (bs.length - 8))) ∗
          ptsToUninit sretPtr 120 ∗ emp) ∗ roAll))
  have ⟨ha0, ha1⟩ := ab_eq_spF (smSubStackNeed m) rb0 spF hspF_def
  let ab := allocaBaseOf (smProHints (smSubStackNeed m)).layout rb0.sp
  have hab0 : ab 0 = spF := ha0
  have hab1 : ab 1 = spF + 0x148#64 := ha1
  -- Prove IR prologue starting at `B0`!
  have hir : IRReachesExit signalMsgTryFromIR (smProCalleeEnv pl) ab
      (fun _ => ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post ∗ roAll)
      (fun _ => Post ∗ roAll) exitHook
      0 [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)]
      (ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit sretPtr 120 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail ∗ roAll) := by
    ir_enter
    by_cases hbs9 : 9 ≤ bs.length
    · have hhi_c : (AtomSep.subPState (BitVec.ofNat 64 bs.length) 8#64).c = true := by
        have hle : 8#64 ≤ BitVec.ofNat 64 bs.length := by
          rw [BitVec.le_def, show (8#64 : BitVec 64).toNat = 8 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        simpa [ConditionHolds] using (AtomSep.conditionHolds_CS_subPState (BitVec.ofNat 64 bs.length) 8#64).trans (decide_eq_true hle)
      have hhi_ne : (BitVec.ofNat 64 bs.length == 8#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (8#64 : BitVec 64).toNat = 8 from rfl] at this; omega
      ir_branch hhi; swap; · exfalso; rw [hhi_c, hhi_ne] at hhi; cases hhi
      obtain ⟨hcons, hplen, hrecomb⟩ := slice_split_proto (dq := dqSlice) hbs9 hslice_bd
      let verByte := bs.headD 0
      let protoBs := (bs.take (bs.length - 8)).drop 1
      let macBs := bs.drop (bs.length - 8)
      let protoPtr := slicePtr + 1#64
      rw [← hrecomb]
      ir_enter; ir_steps
      by_cases hv3 : verByte >>> 4 < preKyberVersion
      · have hcs_f : (AtomSep.subPState (BitVec.zeroExtend 32 verByte) 0x30#32).c = false := by
          clear *- hv3; revert hv3; generalize verByte = b; revert b; decide
        ir_branch hcs; · exfalso; rw [hcs_f] at hcs; cases hcs
        -- `B3 → B6 → B82 → B83`: `Err(LegacyCiphertextVersion)`
        ir_sep_rw [show ptsToUninit sretPtr 120 =
            (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
             ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 64) by
          rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
            ptsToUninit_add (addr := sretPtr + 16#64) (m := 1) (n := 103) (by decide),
            ptsToUninit_add (addr := sretPtr + 16#64 + 1#64) (m := 39) (n := 64) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_materialize_uninit (sretPtr + 0x11#64) t39 ht39
        ir_materialize_uninit (sretPtr + 0x38#64) t64 ht64
        ir_enter; rw [smProCalleeEnv_symAddr_14]
        dsimp only [roAll, ro510]
        ir_sep_rw [ro16_as_u128 (pl.atomAddr cst16_off510Atom.id) (ro16SpeTag cst16_off510Atom)]
        ir_steps; ir_enter; ir_steps; ir_enter; ir_steps; ir_enter
        ir_sep_rw [(ro16_as_u128 (pl.atomAddr cst16_off510Atom.id) (ro16SpeTag cst16_off510Atom)).symm]
        have htr : BitVec.truncate 8 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte)) >>> (4 % 32))) =
            verByte >>> 4 := by clear *- ; generalize verByte = b; revert b; decide
        have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.legacyCiphertextVersion (verByte >>> 4)) := by
          have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
          unfold SignalMessage.tryFrom; dsimp only [verByte] at hv3 ⊢; simp only [hnlt, hv3, ↓reduceIte]; rfl
        have hpack := pack_sret_err_q0_payload (block := m.Block) (sretPtr := sretPtr)
          (tag := ro16SpeTag cst16_off510Atom) (payloadK := [verByte >>> 4]) (tailRest := t39) (tail64 := t64)
          (err := .legacyCiphertextVersion (verByte >>> 4)) hsret ro16_510_ok.1 ro16_510_ok.2
          (smNonDup_legacyVer _) (by simp [ht39]) ht64
        rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 ([verByte >>> 4] : List (BitVec 8)).length =
          sretPtr + 0x11#64 by dsimp only [List.length_cons, List.length_nil]; bv_omega] at hpack
        ir_ret; rw [htr]
        have hrecomb' : (ptsTo protoPtr dqSlice protoBs ∗
            (ptsToU8 slicePtr dqSlice verByte ∗ ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs)) =
            ptsTo slicePtr dqSlice bs := hrecomb
        dsimp only [ptsToU8] at hrecomb' ⊢
        sep_rw [Entails.of_eq hrecomb', hpack, hpost_err _ htry]; dsimp only [ro520, ro500, roA8]; sep_cancel
      have hcs_t : (AtomSep.subPState (BitVec.zeroExtend 32 verByte) 0x30#32).c = true := by
        clear *- hv3; revert hv3; generalize verByte = b; revert b; decide
      ir_branch hcs; swap; · exfalso; rw [hcs_t] at hcs; cases hcs
      ir_enter
      by_cases hv4 : currentVersion < verByte >>> 4
      · have hls_f : (!((AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte))) 0x4f#32).c &&
            !BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte)) == 0x4f#32)) = false := by
          clear *- hv4; revert hv4; generalize verByte = b; revert b; decide
        ir_branch hls; · exfalso; rw [hls_f] at hls; cases hls
        -- `B5 → B6 → B82 → B83`: `Err(UnrecognizedCiphertextVersion)`
        ir_sep_rw [show ptsToUninit sretPtr 120 =
            (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
             ptsToUninit (sretPtr + 0x11#64) 39 ∗ ptsToUninit (sretPtr + 0x38#64) 64) by
          rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
            ptsToUninit_add (addr := sretPtr + 16#64) (m := 1) (n := 103) (by decide),
            ptsToUninit_add (addr := sretPtr + 16#64 + 1#64) (m := 39) (n := 64) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_materialize_uninit (sretPtr + 0x11#64) t39 ht39
        ir_materialize_uninit (sretPtr + 0x38#64) t64 ht64
        ir_enter; rw [smProCalleeEnv_symAddr_15]
        dsimp only [roAll, ro500]
        ir_sep_rw [ro16_as_u128 (pl.atomAddr cst16_off500Atom.id) (ro16SpeTag cst16_off500Atom)]
        ir_steps; ir_enter; ir_steps; ir_enter; ir_steps; ir_enter
        ir_sep_rw [(ro16_as_u128 (pl.atomAddr cst16_off500Atom.id) (ro16SpeTag cst16_off500Atom)).symm]
        have htr : BitVec.truncate 8 (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte)) >>> (4 % 32))) =
            verByte >>> 4 := by clear *- ; generalize verByte = b; revert b; decide
        have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.unrecognizedCiphertextVersion (verByte >>> 4)) := by
          have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
          unfold SignalMessage.tryFrom; dsimp only [verByte] at hv3 hv4 ⊢; simp only [hnlt, hv3, hv4, ↓reduceIte]; rfl
        have hpack := pack_sret_err_q0_payload (block := m.Block) (sretPtr := sretPtr)
          (tag := ro16SpeTag cst16_off500Atom) (payloadK := [verByte >>> 4]) (tailRest := t39) (tail64 := t64)
          (err := .unrecognizedCiphertextVersion (verByte >>> 4)) hsret ro16_500_ok.1 ro16_500_ok.2
          (smNonDup_unrecVer _) (by simp [ht39]) ht64
        rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 ([verByte >>> 4] : List (BitVec 8)).length =
          sretPtr + 0x11#64 by dsimp only [List.length_cons, List.length_nil]; bv_omega] at hpack
        ir_ret; rw [htr]
        have hrecomb' : (ptsTo protoPtr dqSlice protoBs ∗
            (ptsToU8 slicePtr dqSlice verByte ∗ ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs)) =
            ptsTo slicePtr dqSlice bs := hrecomb
        dsimp only [ptsToU8] at hrecomb' ⊢
        sep_rw [Entails.of_eq hrecomb', hpack, hpost_err _ htry]; dsimp only [ro520, ro510, roA8]; sep_cancel
      have hls_t : (!((AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte))) 0x4f#32).c &&
          !BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte)) == 0x4f#32)) = true := by
        clear *- hv4; revert hv4; generalize verByte = b; revert b; decide
      ir_branch hls; swap; · exfalso; rw [hls_t] at hls; cases hls
      -- `B7`: initialize 6 proto fields + slice cursor (`0x88`, `0x148`)
      ir_sep_rw [show ptsToUninit spF 320 =
          (ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
           ptsToUninit (spF + 0x98#64) 8 ∗ ptsToUninit (spF + 0xa0#64) 16 ∗
           ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToUninit (spF + 0xb8#64) 16 ∗
           ptsToUninit (spF + 0xc8#64) 8 ∗ ptsToUninit (spF + 0xd0#64) 16 ∗
           ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 16 ∗
           ptsToUninit (spF + 0xf8#64) 4 ∗ ptsToUninit (spF + 0xfc#64) 4 ∗
           ptsToUninit (spF + 0x100#64) 4 ∗ ptsToUninit (spF + 0x104#64) 4 ∗
           ptsToUninit (spF + 0x108#64) 56) by
        rw [ptsToUninit_add (addr := spF) (m := 136) (n := 184) (by decide),
          ptsToUninit_add (addr := spF + 136#64) (m := 16) (n := 168) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64) (m := 8) (n := 160) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64) (m := 16) (n := 144) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 136) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 120) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 112) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 96) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 8) (n := 88) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64) (m := 16) (n := 72) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64) (m := 4) (n := 68) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64) (m := 4) (n := 64) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64 + 4#64) (m := 4) (n := 60) (by decide),
          ptsToUninit_add (addr := spF + 136#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 8#64 + 16#64 + 4#64 + 4#64 + 4#64) (m := 4) (n := 56) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      ir_materialize_uninit (spF + 0xa0#64) rkT hrkT
      ir_materialize_uninit (spF + 0xb8#64) ctT hctT
      ir_materialize_uninit (spF + 0xd0#64) pqT hpqT
      ir_materialize_uninit (spF + 0xe8#64) adT hadT
      ir_materialize_uninit (spF + 0xfc#64) cntT hcntT
      ir_materialize_uninit (spF + 0x104#64) prvT hprvT
      ir_enter; ir_steps
      repeat (rw [hab0]; ir_steps)
      have hp_empty :
          (ptsToU64 (spF + 0x98#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xa0#64) .full rkT ∗
           ptsToU64 (spF + 0xb0#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xb8#64) .full ctT ∗
           ptsToU64 (spF + 0xc8#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xd0#64) .full pqT ∗
           ptsToU64 (spF + 0xe0#64) .full 0xffffffffffffffff#64 ∗ ptsTo (spF + 0xe8#64) .full adT ∗
           ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xfc#64) .full cntT ∗
           ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x104#64) .full prvT) ⊢
          SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage := by
        unfold SmProtoFieldsOwn; dsimp only [emptyProtoSignalMessage]
        have h98 := pack_optVecU8_none m.Block (slot := spF + 0x98#64) (add_off_bd (off := 0x98) (by omega)) hrkT
        have hb0 := pack_optVecU8_none m.Block (slot := spF + 0xb0#64) (add_off_bd (off := 0xb0) (by omega)) hctT
        have hc8 := pack_optVecU8_none m.Block (slot := spF + 0xc8#64) (add_off_bd (off := 0xc8) (by omega)) hpqT
        have he0 := pack_optVecU8_none m.Block (slot := spF + 0xe0#64) (add_off_bd (off := 0xe0) (by omega)) hadT
        have hf8 := pack_optU32_none (slot := spF + 0xf8#64) (add_off_bd (off := 0xf8) (by omega)) hcntT
        have h100 := pack_optU32_none (slot := spF + 0x100#64) (add_off_bd (off := 0x100) (by omega)) hprvT
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h98 hb0 hc8 he0 hf8 h100
        dsimp only [ptsToU64, ptsToU32, vecNoneNicheWord] at h98 hb0 hc8 he0 hf8 h100 ⊢
        sep_rw [h98, hb0, hc8, he0, hf8, h100]; sep_frame
      have hver_ext : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 verByte) = verByte.zeroExtend 64 := by
        clear *- ; generalize verByte = b; revert b; decide
      have hsub9 : BitVec.ofNat 64 bs.length - 9#64 = BitVec.ofNat 64 protoBs.length := by
        rw [hplen, bv64_sub9_eq hbs9 hbs32]
      have hplen' : protoBs.length = bs.length - 9 := hplen
      cases hpbs : protoBs with
      | nil =>
        have hbs_eq9 : bs.length = 9 := by rw [hpbs] at hplen'; simp at hplen'; omega
        ir_branch heq9; swap
        · exfalso; simp [hbs_eq9] at heq9
        -- `B55 → B70` (`exitHook` at `bid = 70`)
        ir_enter
        have hu8a : ptsToU64 (spF + 0x88#64) .full (slicePtr + 1#64) ⊢
            |==> ptsToUninit (spF + 0x88#64) 8 := by
          simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (spF + 0x88#64) (leBytes64 (slicePtr + 1#64))
        have hu8b : ptsToU64 (spF + 0x88#64 + 8#64) .full (BitVec.ofNat 64 bs.length - 9#64) ⊢
            |==> ptsToUninit (spF + 0x88#64 + 8#64) 8 := by
          simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (spF + 0x88#64 + 8#64)
            (leBytes64 (BitVec.ofNat 64 bs.length - 9#64))
        have hu8c : ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ⊢
            |==> ptsToUninit (spF + 0x148#64) 8 := by
          simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (spF + 0x148#64) (leBytes64 (spF + 0x88#64))
        have hu16_join : (ptsToUninit (spF + 0x88#64) 8 ∗ ptsToUninit (spF + 0x88#64 + 8#64) 8) =
            ptsToUninit (spF + 0x88#64) 16 :=
          (ptsToUninit_add (addr := spF + 0x88#64) (m := 8) (n := 8) (by decide)).symm
        refine IRReachesExit.bupd (by
          rw [show BitVec.ofInt 64 136 = 0x88#64 from rfl]
          sep_rw [hu8a, hu8b, hu8c]
          exact bupd_intro _) ?_
        have hpbs0 : List.drop 1 (List.take (bs.length - 8) bs) = [] := hpbs
        have hrecomb0 : (ptsTo (slicePtr + 1#64) dqSlice [] ∗
            (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
              ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 0) dqSlice (bs.drop (bs.length - 8)))) =
            ptsTo slicePtr dqSlice bs := by
          have h := hrecomb; rw [hpbs0] at h; exact h
        refine IRReachesExit.exit_hook (Or.inl ⟨rfl, hbs9, hv3, hv4, hpbs, hrecomb0,
          by rw [hver_ext], ?_⟩)
        rw [hpbs0]
        sep_rw [Entails.of_eq hu16_join, hp_empty]; dsimp only [roAll, protoPtr, verByte, macBs]; sep_frame
      | cons b0 protoTail =>
        have hbs_ne9 : bs.length ≠ 9 := by rw [hpbs] at hplen'; simp at hplen'; omega
        ir_branch heq9
        · exfalso
          have heq : BitVec.ofNat 64 bs.length = 9#64 := by simpa using heq9
          have ht := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (9#64 : BitVec 64).toNat = 9 from rfl] at ht
          exact hbs_ne9 ht
        -- `B8 → B11` (`exitHook` at `bid = 11`)
        ir_enter; rw [smProCalleeEnv_symAddr_16]
        dsimp only [roAll]
        have ha8_u64 : roA8 = ptsToU64 (pl.atomAddr cst8_offa8Atom.id) .discarded 1#64 := rfl
        ir_sep_rw [ha8_u64]; ir_steps
        ir_sep_rw [ha8_u64.symm]
        have hpbs_bs : (b0 :: protoTail).length ≤ bs.length := by rw [hpbs] at hplen'; omega
        have hproto_bd : (slicePtr + 1#64).toNat + (b0 :: protoTail).length ≤ 2 ^ 64 := by
          have h1 : slicePtr.toNat + 1 < 2 ^ 64 := by omega
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h1]
          rw [hpbs] at hplen'; omega
        have hpbs1 : List.drop 1 (List.take (bs.length - 8) bs) = b0 :: protoTail := hpbs
        have hrecomb_c : (ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗
            (ptsTo slicePtr dqSlice [bs.headD 0] ∗
              ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
                (bs.drop (bs.length - 8)))) = ptsTo slicePtr dqSlice bs := by
          have h := hrecomb; dsimp only [ptsToU8] at h; rw [hpbs1] at h; exact h
        have hcur_pack :
            (ptsToU64 (spF + 0x88#64) .full (slicePtr + 1#64) ∗
              ptsToU64 (spF + 0x88#64 + 8#64) .full (BitVec.ofNat 64 bs.length - 9#64) ∗
              ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64)) ⊢
            ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
              ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
              (b0 :: protoTail) := by
          rw [hsub9, hpbs]; unfold ProstBufCursorOwn
          rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          refine pure_sepConj_intro_left
            ⟨add_off_bd (off := 0x148) (by omega), add_off_bd (off := 0x88) (by omega), hproto_bd⟩ ?_
          sep_frame
        refine IRReachesExit.exit_hook (Or.inr ⟨rfl, b0, protoTail, (1#64 : BitVec 64).zeroExtend 128,
          by decide, hbs9, hv3, hv4, hpbs, hpbs_bs, hproto_bd, hrecomb_c, ?_, ?_⟩)
        · rw [hab0, hsub9, hpbs, hver_ext]; rfl
        · have hpbs1 : List.drop 1 (List.take (bs.length - 8) bs) = b0 :: protoTail := hpbs
          rw [hpbs1, show BitVec.ofInt 64 136 = 0x88#64 from rfl]
          sep_rw [hp_empty, hcur_pack]; dsimp only [roAll, protoPtr, verByte, macBs]; sep_cancel
    · -- `bs.length ≤ 8`: `B1 → B82 → B83` (`Err(CiphertextMessageTooShort)`)
      ir_branch hhi
      · exfalso
        by_cases h8 : bs.length = 8
        · rw [h8] at hhi; simp at hhi
        · have hc : (AtomSep.subPState (BitVec.ofNat 64 bs.length) 8#64).c = false := by
            have hnle : ¬ (8#64 ≤ BitVec.ofNat 64 bs.length) := by
              rw [BitVec.le_def, show (8#64 : BitVec 64).toNat = 8 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            simpa [ConditionHolds] using (AtomSep.conditionHolds_CS_subPState (BitVec.ofNat 64 bs.length) 8#64).trans (decide_eq_false hnle)
          rw [hc] at hhi; cases hhi
      ir_sep_rw [show ptsToUninit sretPtr 120 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
           ptsToUninit (sretPtr + 0x18#64) 32 ∗ ptsToUninit (sretPtr + 0x38#64) 64) by
        rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
          ptsToUninit_add (addr := sretPtr + 16#64) (m := 8) (n := 96) (by decide),
          ptsToUninit_add (addr := sretPtr + 16#64 + 8#64) (m := 32) (n := 64) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      ir_materialize_uninit (sretPtr + 0x18#64) t32 ht32
      ir_materialize_uninit (sretPtr + 0x38#64) t64 ht64
      ir_enter; ir_steps; rw [smProCalleeEnv_symAddr_13]
      dsimp only [roAll, ro520]
      ir_sep_rw [ro16_as_u128 (pl.atomAddr cst16_off520Atom.id) (ro16SpeTag cst16_off520Atom)]
      ir_steps; ir_enter; ir_steps; ir_enter
      ir_sep_rw [(ro16_as_u128 (pl.atomAddr cst16_off520Atom.id) (ro16SpeTag cst16_off520Atom)).symm]
      have htry : SignalMessage.tryFrom protoSignalCodec bs = .error (.ciphertextMessageTooShort bs.length) := by
        have hlt9 : bs.length < macLength + 1 := by dsimp [macLength]; omega
        unfold SignalMessage.tryFrom; simp only [hlt9, ↓reduceIte]; rfl
      have hpack := pack_sret_err_q0_payload (block := m.Block) (sretPtr := sretPtr)
        (tag := ro16SpeTag cst16_off520Atom) (payloadK := leBytes64 (BitVec.ofNat 64 bs.length))
        (tailRest := t32) (tail64 := t64) (err := .ciphertextMessageTooShort bs.length)
        hsret ro16_520_ok.1 ro16_520_ok.2 (smNonDup_tooShort _) (by simp [leBytes64, ht32]) ht64
      rw [show sretPtr + 0x10#64 + BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 bs.length)).length =
        sretPtr + 0x18#64 by simp only [leBytes64, List.length_cons, List.length_nil]; bv_omega] at hpack
      ir_ret
      dsimp only [ptsToU64] at hpack ⊢
      sep_rw [hpack, hpost_err _ htry]; dsimp only [ro510, ro500, roA8]; sep_cancel
  -- Lift `B0` via `liftFnBlock_reaches_sp_on`!
  obtain ⟨mb0, hmb0, hoff0⟩ := smB0_mb
  obtain ⟨hbin0, hinit0, hba0⟩ := smB0_init (smSubStackNeed m)
  have hcallees :=
    ((smProCalleeEnv_ok (onExit := onExit) (pl := pl) (ctx := ctx) (smSubStackNeed m)).toOn
      (· ∈ signalMsgTryFromMachCFG.liveCallOffsets)).toTail
      (tailMaxCalleeStack := 432 + smSubStackNeed m) (Nat.le_add_left _ _) |>.toSp (rb0.sp - 432#64) rb0.sp
  have hlift := liftFnBlock_reaches_sp_on (flavor := .sysv) (m := signalMsgTryFromMachCFG)
    (hints := smProHints (smSubStackNeed m)) (fn := signalMsgTryFromIR) (dq := .discarded) (stackVals := [])
    (irPost := fun _ => ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ Post ∗ roAll)
    (irTailPost := fun _ => Post ∗ roAll) (exitHook := exitHook) (finalPost := finalPost)
    hcode smProGot_ok (smProDecompGot_ok (smSubStackNeed m))
    (allBlockIn64_withMaxCalleeStack (smSubStackNeed m) signalMsgTryFrom_all64) h432_le hcallees hir
    (fun _ => by
      rw [sm_ret_allocas (smSubStackNeed m) rb0 spF hspF_def]
      change _ ⊢ |==> ((ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗ emp) ∗ (Post ∗ roAll))
      exact Entails.trans (by sep_frame) (bupd_intro _))
    (fun rb' _ hcs _ => by
      change (regsOwn rb' ∗ StackBelow rb0.sp (432 + smSubStackNeed m) ∗
        stackArgsOwn rb0.sp .discarded [] ∗ (Post ∗ roAll)) ⊢ _
      exact sm_pro_ret_post_pack m rb0 rb' Post roAll hcs)
    (fun bid args P mbE binE stE _ _ rbE hexit hmbE hbinE hinitE _ hrelE _ => by
      have hjoin_mk : ∀ (hbs9 : 9 ≤ bs.length) (hv3 : ¬ (bs.headD 0 >>> 4 < preKyberVersion))
          (hv4 : ¬ (currentVersion < bs.headD 0 >>> 4)) (protoBs : List (BitVec 8))
          (hpbs : (bs.take (bs.length - 8)).drop 1 = protoBs)
          (hrecomb : (ptsTo (slicePtr + 1#64) dqSlice protoBs ∗
            (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
              ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 protoBs.length) dqSlice (bs.drop (bs.length - 8)))) =
            ptsTo slicePtr dqSlice bs),
          SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice bs.length
            (bs.headD 0) protoBs
            (smPostPhys bs.length + (physAvail - physNeed))
            (smPostSlots + (slotsAvail - slotsNeed))
            ((ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
                ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 protoBs.length) dqSlice (bs.drop (bs.length - 8))) ∗
              ptsToUninit sretPtr 120 ∗ emp) finalPost := by
        intro hbs9 hv3 hv4 protoBs hpbs hrecomb
        exact sm_join_at_3b8 m rb0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
          (physAvail - physNeed) (slotsAvail - slotsNeed) (bs.headD 0) bs protoBs
          (ptsToU8 slicePtr dqSlice (bs.headD 0) ∗
            ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 protoBs.length) dqSlice (bs.drop (bs.length - 8)))
          emp Post hpl hcore hcodecs hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd
          hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd rfl hv3 hv4 hpbs.symm hrecomb
          (fun paOut saOut hpaOut hsaOut => by
            dsimp only [Post]
            let G : Nat → Nat → SepProp := fun pa sa =>
              ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
              (match SignalMessage.tryFrom protoSignalCodec bs with
               | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
               | .error e => SignalMessageResultOwn m.Block sretPtr .full (.error e)) ∗
              ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
            refine Entails.trans ?_
              (Entails.trans (sepExists_intro (G paOut) saOut)
                (sepExists_intro (fun pa => sepExists (G pa)) paOut))
            dsimp only [G, SmTryFromResOwn]
            exact pure_sepConj_intro_left ⟨hpaOut, hsaOut⟩
              (by cases SignalMessage.tryFrom protoSignalCodec bs <;> (dsimp only; sep_frame)))
      rcases hexit with ⟨rfl, hbs9, hv3, hv4, hpbs, hrecomb0, rfl, hP⟩ |
                        ⟨rfl, b0, protoTail, v8, hv8, hbs9, hv3, hv4, hpbs, hpbs_bs, hproto_bd, hrecomb_c, rfl, hP⟩
      · -- `B70` (`protoBs = []`): invoke `sm_join_at_3b8`
        have hmb70 : mbE.startOff = 0x3b8 := by
          have : some mbE = signalMsgTryFromMachCFG.blocks[70]? := hmbE.symm
          change some mbE = some _ at this; injection this with h; subst h; rfl
        obtain ⟨hbin70_eq, hinit70_eq⟩ := smB70_init (smSubStackNeed m)
        have hbin70 : binE = smB70Bin := Option.some.inj (hbinE.symm.trans hbin70_eq)
        subst hbin70
        have hst70 : stE = smB70St0 := congrArg Prod.fst (Option.some.inj (hinitE.symm.trans hinit70_eq))
        subst hst70
        obtain ⟨hs3b8, hx24⟩ := smB70_of_fnStateRel (smSubStackNeed m) rb0 rbE spF sretPtr slicePtr 0#64
          bs.length (bs.headD 0) hspF_def hrelE
        have hfp_out := framePrivate_to_smCalleeSavedArea pl rb0
          ([.i64 0#64, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length),
            .i64 ((bs.headD 0).zeroExtend 64)] : List Val).reverse
          smB70St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB70St0.slots rfl
          (smProHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
        have hj0 := hjoin_mk hbs9 hv3 hv4 [] hpbs hrecomb0 rbE physAvail slotsAvail hs3b8
          (hpost_empty_p hlen hphys) (hpost_empty_s hlen hslots)
        have hdec_nil : protoSignalCodec.decode [] = some emptyProtoSignalMessage := rfl
        rw [hdec_nil] at hj0
        rw [hmb70, show (smProHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
          show (smProHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
        refine Reaches.mono_pre ?_ (hj0 hx24 (smFieldsBounded_empty bs.length))
        dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp_out, hP]
        dsimp only [roAll, ro520, ro510, ro500, roA8]; sep_cancel
      · -- `B11` (`protoBs = b0 :: protoTail`): invoke `hloop`
        have hmb11 : mbE.startOff = 0x0f0 := by
          have : some mbE = signalMsgTryFromMachCFG.blocks[11]? := hmbE.symm
          change some mbE = some _ at this; injection this with h; subst h; rfl
        obtain ⟨hbin11_eq, hinit11_eq⟩ := smB11_init (smSubStackNeed m)
        have hbin11 : binE = smB11Bin := Option.some.inj (hbinE.symm.trans hbin11_eq)
        subst hbin11
        have hst11 : stE = smB11St0 := congrArg Prod.fst (Option.some.inj (hinitE.symm.trans hinit11_eq))
        subst hst11
        obtain ⟨hs_loop, hx27, hx25, hx2⟩ := smB11_of_fnStateRel (smSubStackNeed m) rb0 rbE spF
          sretPtr slicePtr bs.length (b0 :: protoTail).length (bs.headD 0) v8 hspF_def hv8 hrelE
        have hfp_out := framePrivate_to_smCalleeSavedArea pl rb0
          ([.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b0 :: protoTail).length), .i64 (spF + 0x90#64),
            .i64 sretPtr, .i64 1#64, .v128 v8, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length),
            .i64 ((bs.headD 0).zeroExtend 64)] : List Val).reverse
          smB11St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB11St0.slots rfl
          (smProHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
        have hj := hjoin_mk hbs9 hv3 hv4 (b0 :: protoTail) hpbs hrecomb_c
        rw [hmb11, show (smProHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
          show (smProHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
        refine Reaches.mono_pre ?_
          (hloop rb0 rbE spF b0 protoTail hsp0 h432_le hspF_def hsp_al hspF_lt
            hsret hslice_bd hlen hbs9 hbs32 hphys hslots hv3 hv4 hpbs hpbs_bs
            hproto_bd hrecomb_c hs_loop hx27 hx25 hx2 hj)
        dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp_out, hP]
        dsimp only [roAll, ro520, ro510, ro500, roA8]; sep_cancel)
    hmb0 hbin0 hinit0 hba0
    (smB0_fnStateRel (smSubStackNeed m) rb0 sretPtr slicePtr bs.length hsp0 h432_le hx8 hx0 hx1)
    ⟨by dsimp only [smProHints, FrameLayout.numStackArgs]; rfl, fun _ _ h => by cases h⟩
  rw [hoff0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hlift
  refine Reaches.mono_pre ?_ hlift
  have hfr := uninit_432_to_b0_frame pl rb0 spF (pl.atomAddr smTryFromAtom.id)
    ([.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)] : List Val).reverse
    smB0St0.nextId (smSubStackNeed m) hspF_def
  rw [show (smProHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
    show (smProHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
  dsimp only [stackArgsOwn, stackArgsOwnAux, roAll, ro520, ro510, ro500, roA8]
  sep_rw [hfr]; sep_frame

theorem signal_message_try_from_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      (signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  refine signal_message_try_from_core_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
    (bs.length < 2 ^ 32) id
    (fun _ hphys => by unfold smTryFromPhysNeed at hphys ⊢; omega)
    (fun _ hslots => by unfold smTryFromSlotsNeed at hslots ⊢; omega)
    hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm hshrink hlog_align hlog_bnd ?_
  intro rb0 r0f0 spF b0 protoTail _ _ _ hsp_al hspF _ _ _ _ hbs32 hphys hslots _ _
    _ hpbs_bs hproto_bd _ hs_loop hx27 hx25 hx2 Post SliceFrame finalPost hjoin
  let okP := smPostPhys bs.length + (physAvail - smTryFromPhysNeed bs.length)
  let okS := smPostSlots + (slotsAvail - smTryFromSlotsNeed bs.length)
  let L := ProtoDeser4LoopIface.ofStandard m bs.length (smSubStackNeed m)
    okP okS (Nat.le_refl _) prost hslow
  have hpa_loop : (b0 :: protoTail).length * smStepPhys bs.length + okP ≤ physAvail := by
    have hm1 : (b0 :: protoTail).length * smStepPhys bs.length ≤
        bs.length * smStepPhys bs.length := Nat.mul_le_mul_right _ hpbs_bs
    dsimp only [okP, List.length_cons] at hm1 ⊢
    unfold smTryFromPhysNeed at hphys ⊢; omega
  have hsa_loop : (b0 :: protoTail).length * smStepSlots + okS ≤ slotsAvail := by
    have hm1 : (b0 :: protoTail).length * smStepSlots ≤
        bs.length * smStepSlots := Nat.mul_le_mul_right _ hpbs_bs
    dsimp only [okS, List.length_cons] at hm1 ⊢
    unfold smTryFromSlotsNeed at hslots ⊢; omega
  exact Reaches.mono_pre
    (by dsimp only [SmProtoFieldsL, SmProtoFieldsOwn, L, ProtoDeser4LoopIface.ofStandard,
          AutoArm64W1S6DeserDefs.ProtoDeser4LoopLaws.toIface, standardDeser4Ops]; sep_frame)
    (sm_decode_loop_at_0f0 L rb0 r0f0 spF sretPtr slicePtr (slicePtr + 1#64) dqSlice
      (bs.headD 0) b0 (b0 :: protoTail) protoTail emptyProtoSignalMessage
      (physAvail, slotsAvail) _ _ hpl hcodecs wire hsp_al hspF
      (Nat.le_refl _) (by rw [Nat.sub_self, List.drop_zero])
      hpbs_bs hbs32 hproto_bd (smFieldsBounded_empty bs.length) rfl
      ⟨hpa_loop, hsa_loop⟩ hs_loop hx27 hx25 hx2 hjoin hjoin.toErrJoin)

theorem signal_message_try_from_full_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  rw [show pl.symAddr signalMessageTryFromSym = pl.atomAddr smTryFromAtom.id from hpl.sym_53]
  exact signal_message_try_from_full_atom_ok m wire prost sretPtr slicePtr dqSlice bs
    physAvail slotsAvail hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
    hslow hshrink hlog_align hlog_bnd

theorem signal_message_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr smTryFromAtom.id) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  refine AbiCallOk.conseq
    (spec := signalMessageTryFromFullSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
      physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
      (smTryFromStackNeed m))
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (signal_message_try_from_full_atom_ok m wire prost sretPtr slicePtr dqSlice bs
      physAvail slotsAvail hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
      hslow hshrink hlog_align hlog_bnd)
  dsimp only [signalMessageTryFromFullSpec, signalMessageTryFromSpec]
  refine AtomSep.sepExists_mono fun pa => AtomSep.sepExists_mono fun sa => ?_
  cases htry : SignalMessage.tryFrom protoSignalCodec bs with
  | error _ => exact Entails.rfl
  | ok sm => dsimp only; rw [hno_addr sm htry]; exact Entails.rfl

theorem signal_message_try_from_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hno_addr : ∀ sm, SignalMessage.tryFrom protoSignalCodec bs = .ok sm → sm.addresses = none)
    (hpl : ProtocolPlacementCore pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetCoreCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hslow : DecodeVarintSlowOk ctx m) (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.symAddr signalMessageTryFromSym) ctx
      (signalMessageTryFromSpec m.Heap m.Block sretPtr slicePtr dqSlice bs
        physAvail slotsAvail (smTryFromPhysNeed bs.length) (smTryFromSlotsNeed bs.length)
        (smTryFromStackNeed m)) := by
  rw [show pl.symAddr signalMessageTryFromSym = pl.atomAddr smTryFromAtom.id from hpl.sym_53]
  exact signal_message_try_from_atom_ok m wire prost sretPtr slicePtr dqSlice bs
    physAvail slotsAvail hno_addr hpl hcore hcodecs hadrop hratchet hmerged hlog hrt hm
    hslow hshrink hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7
