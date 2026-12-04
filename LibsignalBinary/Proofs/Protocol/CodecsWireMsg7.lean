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
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Prologue & Top-Level Contracts (`Protocol.CodecsWireMsg7`)

Proves the `+0x000..+0x0f0` / `+0x298..+0x29c` prologue and version checks of
`SignalMessage::try_from` once in `signal_message_try_from_core_atom_ok`, connects to the unified
`sm_decode_loop_at_0f0` and `sm_join_at_3b8`, and exports both `signalMessageTryFromFullSpec`
(`sm.addresses`, `rfl`-identical to `CodecsPksm1.signalMessageTryFromSpec`) and
`signalMessageTryFromSpec` (`none`, `rfl`-identical to
`Cli.ExtDepsProtocol1.signalMessageTryFromSpec`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches sepConj_assoc
  sepExists sepExists_intro pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (
  SignalMessage SignalProtocolError preKyberVersion currentVersion macLength
)
open CryptoVerification.LibsignalProtoCodec (emptyProtoSignalMessage protoSignalCodec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCoreCtx ProtocolCodecsCtx ProtocolAllocDropCtx
  ProtocolRatchetPqxdhCtx ProtocolMergedRoCtx maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord SignalMessageOwn SignalMessageResultOwn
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
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  DecodeVarintSlowOk reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs SmLoopJoinAt3b8 SmLoopJoinAt3b8.toErrJoin
  SmProtoFieldsL add_off_bd reaches_with_regs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6 (sm_decode_loop_at_0f0)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  ro16SpeTag ro_cst8_offa8_pts ro_cst16_500_pts ro_cst16_510_pts ro_cst16_520_pts
  ro16_500_ok ro16_510_ok ro16_520_ok reaches_pack_sm_err sm_epilogue_at_450
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7h (SmTryFromResOwn)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7i (
  sm_join_at_3b8 smNonDup_tooShort smNonDup_legacyVer smNonDup_unrecVer
  pack_optU32_none pack_optVecU8_none slice_split_proto split_spF_432 split_spF_320_init
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface standardDeser4Ops
)
open LibsignalBinary.Generated.Protocol (cst16_off500Atom cst16_off510Atom cst16_off520Atom)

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

@[simp] theorem signalMessageTryFromFullSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromFullSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageTryFromFullSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromFullSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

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

@[simp] theorem signalMessageTryFromSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

@[simp] theorem signalMessageTryFromSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (sretPtr slicePtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (pa sa pn sln sn : Nat) :
    (signalMessageTryFromSpec heap block sretPtr slicePtr dq bs pa sa pn sln sn).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. `P035` `SignalMessage::try_from` Shared Prologue & Machine Verification (`0-sorry`) -/

private theorem smTryFromStack_sub432 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    smTryFromStackNeed m - 432 = smSubStackNeed m :=
  Nat.add_sub_cancel_left 432 (smSubStackNeed m)

private theorem smTryFromStack_ge432 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    432 ≤ smTryFromStackNeed m :=
  Nat.le_add_right 432 (smSubStackNeed m)

private theorem q0_split_of_eq (sretPtr w1 : BitVec 64)
    (h128 : Arm64.leBytes128 (w1 ++ vecNoneNicheWord) =
      leBytes64 vecNoneNicheWord ++ leBytes64 w1) :
    ptsTo sretPtr .full (Arm64.leBytes128 (w1 ++ vecNoneNicheWord)) =
      (ptsToU64 sretPtr .full vecNoneNicheWord ∗ ptsToU64 (sretPtr + 8#64) .full w1) := by
  rw [h128, ptsTo_append (by dsimp [leBytes64]; omega),
      show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
  rfl

private theorem lsr4_trunc8_eq (b : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b >>> 4))) = b >>> 4 := by
  bv_omega

private theorem bv64_sub9_eq {n : Nat} (h9 : 9 ≤ n) (h32 : n < 2 ^ 32) :
    BitVec.ofNat 64 n - 9#64 = BitVec.ofNat 64 (n - 9) := by
  have htn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn]; exact h9), htn,
      show (9#64 : BitVec 64).toNat = 9 from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

set_option maxHeartbeats 400000 in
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
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hmerged : ctx ⊢ ProtocolMergedRoCtx pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hshrink : RdlReallocShrinkOk ctx m)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide)
    (hloop : ∀ (rb0 r0f0 : MachineRegs) (spF : BitVec 64) (b0 : BitVec 8)
        (protoTail : List (BitVec 8)),
      rb0.sp.toNat % 16 = 0 → 432 ≤ rb0.sp.toNat → spF = rb0.sp - 432#64 →
      spF.toNat % 16 = 0 → spF.toNat + 432 ≤ 2 ^ 64 →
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
        (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Carbon.emp) finalPost →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
        (ctx ∗ regsOwn r0f0 ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            ((slicePtr + 1#64) + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
            (b0 :: protoTail) ∗
          ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗ m.Heap physAvail slotsAvail ∗
          (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Carbon.emp))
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
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only
  sym_open_inv as ⟨hx8, hx0, hx1, hlen, _hsret_al, hsret, hslice_bd, hphys, hslots⟩
  have hbs32 : bs.length < 2 ^ 32 := hlen32 hlen
  have hrb0_eq : rb0 =
      { rb0 with x0 := slicePtr, x1 := BitVec.ofNat 64 bs.length, x8 := sretPtr } := by
    cases rb0; dsimp at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl
  conv in (regsOwn rb0) => rw [hrb0_eq]
  have h432_need : 432 ≤ smTryFromStackNeed m := smTryFromStack_ge432 m
  sym_stack_alloc 432
  have h432_le : 432 ≤ rb0.sp.toNat := by omega
  let spF := rb0.sp - 432#64
  have hspF_def : spF = rb0.sp - 432#64 := rfl
  have hspF : spF.toNat + 432 ≤ 2 ^ 64 := by dsimp [spF]; bv_omega
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  rw [smTryFromStack_sub432 m, ← hspF_def, split_spF_432 spF]
  sym_steps to 0x030
  have hcallee_pack :
      (ptsTo (spF + 0x140#64) .full (leBytes64 (rb0.simd.v8.truncate 64)) ∗
        ptsTo (spF + 0x150#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (spF + 0x160#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
        ptsTo (spF + 0x170#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (spF + 0x180#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (spF + 0x190#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (spF + 0x1a0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) =
      SmCalleeSavedArea spF rb0 := rfl
  let Post : SepProp :=
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match SignalMessage.tryFrom protoSignalCodec bs with
       | .ok sm => SignalMessageOwn m.Block sretPtr .full sm sm.addresses
       | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err)) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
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
  by_cases hbs9 : 9 ≤ bs.length
  · sym_branch hhi
    · obtain ⟨hcons, hplen, hrecomb⟩ := slice_split_proto (dq := dqSlice) hbs9 hslice_bd
      let verByte := bs.headD 0
      let protoBs := (bs.take (bs.length - 8)).drop 1
      let macBs := bs.drop (bs.length - 8)
      let protoPtr := slicePtr + 1#64
      conv => arg 3; rw [← hrecomb]
      dsimp [ptsToU8]
      sym_steps to 0x050
      by_cases hv3 : verByte >>> 4 < preKyberVersion
      · sym_branch hhs
        · exfalso; dsimp only [verByte] at hv3; revert hhs hv3; generalize bs.headD 0#8 = b; revert b; decide
        · have hsret_sp1 : ptsToUninit sretPtr 120 =
              (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
                ptsToUninit (sretPtr + 0x11#64) 103) := by
            rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
                ptsToUninit_add (addr := sretPtr + 0x10#64) (m := 1) (n := 103) (by decide),
                show (sretPtr + 0x10#64) + 1#64 = sretPtr + 0x11#64 by bv_omega, ← sepConj_assoc]
          rw [hsret_sp1]
          refine Reaches.mono_pre
            (show _ ⊢ ctx ∗ regsOwn _ ∗
              ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
              ptsToUninit (sretPtr + 0x11#64) 103 ∗
              StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
              ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
              ptsTo protoPtr dqSlice protoBs ∗ ptsTo slicePtr dqSlice [verByte] ∗
              ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs ∗
              m.Heap physAvail slotsAvail by
              sep_rw [Entails.of_eq hcallee_pack]; sep_frame) ?_
          sym_steps to 0x05c
          apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_510_pts hcodecs)
          sym_step
          apply Reaches.drop_discarded_after_regs
          sym_steps to 0x450
          refine reaches_with_regs fun r450 hr450 => ?_
          rw [lsr4_trunc8_eq (bs.headD 0#8), q0_split_of_eq sretPtr _ (by decide)]
          refine reaches_pack_sm_err m.Block sretPtr (ro16SpeTag cst16_off510Atom)
            [verByte >>> 4] (.legacyCiphertextVersion (verByte >>> 4))
            hsret ro16_510_ok.1 ro16_510_ok.2 (smNonDup_legacyVer _) (by simp)
            (by dsimp only [List.length_cons, List.length_nil]; sep_frame; exact Entails.rfl) ?_
          have htry : SignalMessage.tryFrom protoSignalCodec bs =
              .error (.legacyCiphertextVersion (verByte >>> 4)) := by
            have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
            unfold SignalMessage.tryFrom
            dsimp only [verByte] at hv3 ⊢
            simp only [hnlt, hv3, ↓reduceIte]; rfl
          refine Reaches.mono_pre ?_
            (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
              (by rw [hr450])
              (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          have hrec' : (ptsTo protoPtr dqSlice protoBs ∗
              (ptsTo slicePtr dqSlice [verByte] ∗
                ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs)) =
              ptsTo slicePtr dqSlice bs := hrecomb
          sep_rw [Entails.of_eq hrec']
          sep_rw [hpost_err _ htry]; sep_frame
      · sym_branch hhs
        · sym_step
          by_cases hv4 : currentVersion < verByte >>> 4
          · sym_branch hls
            · exfalso; dsimp only [verByte] at hv4; revert hls hv4; generalize bs.headD 0#8 = b; revert b; decide
            · have hsret_sp1 : ptsToUninit sretPtr 120 =
                  (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
                    ptsToUninit (sretPtr + 0x11#64) 103) := by
                rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
                    ptsToUninit_add (addr := sretPtr + 0x10#64) (m := 1) (n := 103) (by decide),
                    show (sretPtr + 0x10#64) + 1#64 = sretPtr + 0x11#64 by bv_omega, ← sepConj_assoc]
              rw [hsret_sp1]
              refine Reaches.mono_pre
                (show _ ⊢ ctx ∗ regsOwn _ ∗
                  ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 1 ∗
                  ptsToUninit (sretPtr + 0x11#64) 103 ∗
                  StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
                  ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
                  ptsTo protoPtr dqSlice protoBs ∗ ptsTo slicePtr dqSlice [verByte] ∗
                  ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs ∗
                  m.Heap physAvail slotsAvail by
                  sep_rw [Entails.of_eq hcallee_pack]; sep_frame) ?_
              sym_steps to 0x074
              apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_500_pts hcodecs)
              sym_step
              apply Reaches.drop_discarded_after_regs
              sym_steps to 0x450
              refine reaches_with_regs fun r450 hr450 => ?_
              rw [lsr4_trunc8_eq (bs.headD 0#8), q0_split_of_eq sretPtr _ (by decide)]
              refine reaches_pack_sm_err m.Block sretPtr (ro16SpeTag cst16_off500Atom)
                [verByte >>> 4] (.unrecognizedCiphertextVersion (verByte >>> 4))
                hsret ro16_500_ok.1 ro16_500_ok.2 (smNonDup_unrecVer _) (by simp)
                (by dsimp only [List.length_cons, List.length_nil]; sep_frame; exact Entails.rfl) ?_
              have htry : SignalMessage.tryFrom protoSignalCodec bs =
                  .error (.unrecognizedCiphertextVersion (verByte >>> 4)) := by
                have hnlt : ¬ (bs.length < macLength + 1) := by dsimp [macLength]; omega
                unfold SignalMessage.tryFrom
                dsimp only [verByte] at hv3 hv4 ⊢
                simp only [hnlt, hv3, hv4, ↓reduceIte]; rfl
              refine Reaches.mono_pre ?_
                (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
                  (by rw [hr450])
                  (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
              have hrec' : (ptsTo protoPtr dqSlice protoBs ∗
                  (ptsTo slicePtr dqSlice [verByte] ∗
                    ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs)) =
                  ptsTo slicePtr dqSlice bs := hrecomb
              sep_rw [Entails.of_eq hrec']
              sep_rw [hpost_err _ htry]; sep_frame
          · sym_branch hls
            · rw [split_spF_320_init spF]
              refine reaches_materialize_any (spF + 0xa0#64) 16 (by sep_frame; exact Entails.rfl)
                fun rkT hrkT => ?_
              refine reaches_materialize_any (spF + 0xb8#64) 16 (by sep_frame; exact Entails.rfl)
                fun ctT hctT => ?_
              refine reaches_materialize_any (spF + 0xd0#64) 16 (by sep_frame; exact Entails.rfl)
                fun pqT hpqT => ?_
              refine reaches_materialize_any (spF + 0xe8#64) 16 (by sep_frame; exact Entails.rfl)
                fun adT hadT => ?_
              refine reaches_materialize_any (spF + 0xfc#64) 4 (by sep_frame; exact Entails.rfl)
                fun cntT hcntT => ?_
              refine reaches_materialize_any (spF + 0x104#64) 4 (by sep_frame; exact Entails.rfl)
                fun prvT hprvT => ?_
              sym_steps to 0x0b0
              rw [show BitVec.ofNat 64 bs.length - 9#64 = BitVec.ofNat 64 protoBs.length by
                    rw [hplen, bv64_sub9_eq hbs9 hbs32]]
              have hp_empty :
                  (ptsTo (spF + 0x98#64) .full (leBytes64 0xffffffffffffffff#64) ∗
                    ptsTo (spF + 0xa0#64) .full rkT ∗
                    ptsTo (spF + 0xb0#64) .full (leBytes64 0xffffffffffffffff#64) ∗
                    ptsTo (spF + 0xb8#64) .full ctT ∗
                    ptsTo (spF + 0xc8#64) .full (leBytes64 0xffffffffffffffff#64) ∗
                    ptsTo (spF + 0xd0#64) .full pqT ∗
                    ptsTo (spF + 0xe0#64) .full (leBytes64 0xffffffffffffffff#64) ∗
                    ptsTo (spF + 0xe8#64) .full adT ∗
                    ptsTo (spF + 0xf8#64) .full (leBytes32 0#32) ∗
                    ptsTo (spF + 0xfc#64) .full cntT ∗
                    ptsTo (spF + 0x100#64) .full (leBytes32 0#32) ∗
                    ptsTo (spF + 0x104#64) .full prvT) ⊢
                  SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage := by
                unfold SmProtoFieldsOwn; dsimp only [emptyProtoSignalMessage]
                have h98 := pack_optVecU8_none m.Block (slot := spF + 0x98#64)
                  (add_off_bd (off := 0x98) (by omega)) hrkT
                have hb0 := pack_optVecU8_none m.Block (slot := spF + 0xb0#64)
                  (add_off_bd (off := 0xb0) (by omega)) hctT
                have hc8 := pack_optVecU8_none m.Block (slot := spF + 0xc8#64)
                  (add_off_bd (off := 0xc8) (by omega)) hpqT
                have he0 := pack_optVecU8_none m.Block (slot := spF + 0xe0#64)
                  (add_off_bd (off := 0xe0) (by omega)) hadT
                have hf8 := pack_optU32_none (slot := spF + 0xf8#64)
                  (add_off_bd (off := 0xf8) (by omega)) hcntT
                have h100 := pack_optU32_none (slot := spF + 0x100#64)
                  (add_off_bd (off := 0x100) (by omega)) hprvT
                rw [show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega] at h98
                rw [show (spF + 0xb0#64) + 8#64 = spF + 0xb8#64 by bv_omega] at hb0
                rw [show (spF + 0xc8#64) + 8#64 = spF + 0xd0#64 by bv_omega] at hc8
                rw [show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega] at he0
                rw [show (spF + 0xf8#64) + 4#64 = spF + 0xfc#64 by bv_omega] at hf8
                rw [show (spF + 0x100#64) + 4#64 = spF + 0x104#64 by bv_omega] at h100
                sep_rw [h98]; sep_rw [hb0]; sep_rw [hc8]; sep_rw [he0]
                sep_rw [hf8]; sep_rw [h100]; sep_frame
              let physOut := physAvail - physNeed
              let slotsOut := slotsAvail - slotsNeed
              let SliceFrame : SepProp :=
                ptsToU8 slicePtr dqSlice verByte ∗
                  ptsTo (protoPtr + BitVec.ofNat 64 protoBs.length) dqSlice macBs
              have hjoin := sm_join_at_3b8 m rb0 spF sretPtr slicePtr protoPtr dqSlice
                physOut slotsOut verByte bs protoBs SliceFrame Carbon.emp Post
                hpl hcore hcodecs hadrop hratchet hlog hrt hm hshrink hlog_align hlog_bnd
                hsp0 h432_le hspF_def hspF hsret hbs9 hbs32 hslice_bd rfl hv3 hv4 rfl hrecomb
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
              cases hpbs : protoBs with
              | nil =>
                have hbs_eq9 : bs.length = 9 := by
                  have hl : protoBs.length = bs.length - 9 := hplen
                  rw [hpbs] at hl; simp at hl; omega
                sym_branch heq9
                · sym_steps to 0x3b8
                  refine reaches_with_regs fun r3b8 hr3b8 => ?_
                  refine reaches_forget_any (spF + 0x88#64)
                    (leBytes64 protoPtr ++ leBytes64 (BitVec.ofNat 64 [].length)) 16
                    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
                  refine reaches_forget_any (spF + 0x148#64) (leBytes64 (spF + 0x88#64)) 8
                    (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
                  have hs3b8 : SmPostLoopRegs rb0 r3b8 spF sretPtr slicePtr bs.length verByte := by
                    rw [hr3b8]
                    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  have hj0 := hjoin r3b8 physAvail slotsAvail hs3b8
                    (hpost_empty_p hlen hphys) (hpost_empty_s hlen hslots)
                  rw [hpbs] at hj0
                  have hdec_nil : protoSignalCodec.decode [] = some emptyProtoSignalMessage := rfl
                  rw [hdec_nil] at hj0
                  refine Reaches.mono_pre ?_
                    (hj0 (by rw [hr3b8]) (smFieldsBounded_empty bs.length))
                  sep_rw [Entails.of_eq hcallee_pack]; sep_rw [hp_empty]
                  dsimp [SliceFrame, ptsToU8]; sep_frame
                · simp [hbs_eq9] at heq9
              | cons b0 protoTail =>
                have hbs_ne9 : bs.length ≠ 9 := by
                  have hl : protoBs.length = bs.length - 9 := hplen
                  rw [hpbs] at hl; simp at hl; omega
                sym_branch heq9
                · rw [beq_iff_eq] at heq9
                  have ht := congrArg BitVec.toNat heq9
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
                  exact absurd ht hbs_ne9
                · refine Reaches.mono_pre
                    (show _ ⊢ ctx ∗ regsOwn _ ∗
                      StackBelow spF (smSubStackNeed m) ∗
                      SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
                      SmProtoFieldsOwn m.Block spF emptyProtoSignalMessage ∗
                      ptsToUninit (spF + 0x108#64) 56 ∗
                      ptsTo (spF + 0x88#64) .full
                        (leBytes64 protoPtr ++ leBytes64 (BitVec.ofNat 64 (b0 :: protoTail).length)) ∗
                      ptsTo (spF + 0x148#64) .full (leBytes64 (spF + 0x88#64)) ∗
                      ptsTo protoPtr dqSlice protoBs ∗ m.Heap physAvail slotsAvail ∗
                      (SliceFrame ∗ ptsToUninit sretPtr 120 ∗ Carbon.emp) by
                      sep_rw [Entails.of_eq hcallee_pack]; sep_rw [hp_empty]
                      dsimp [SliceFrame, ptsToU8]; sep_frame) ?_
                  sym_steps to 0x0c0
                  apply Reaches.with_ctx_ptsTo_discarded (ro_cst8_offa8_pts hpl hmerged)
                  sym_step
                  apply Reaches.drop_discarded_after_regs
                  sym_steps to 0x0f0
                  refine reaches_with_regs fun r0f0 hr0f0 => ?_
                  have hproto_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64 := by
                    dsimp [protoPtr]; rw [hplen]; omega
                  have hcur_pack :
                      (ptsTo (spF + 0x88#64) .full
                        (leBytes64 protoPtr ++ leBytes64 (BitVec.ofNat 64 (b0 :: protoTail).length)) ∗
                        ptsTo (spF + 0x148#64) .full (leBytes64 (spF + 0x88#64))) ⊢
                      ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
                        (protoPtr + BitVec.ofNat 64 ((b0 :: protoTail).length - (b0 :: protoTail).length))
                        (b0 :: protoTail) := by
                    unfold ProstBufCursorOwn
                    rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                        ptsTo_append (by dsimp [leBytes64]; omega),
                        show (leBytes64 protoPtr).length = 8 from rfl]
                    have hp_c : (spF + 0x148#64).toNat + 8 ≤ 2 ^ 64 ∧
                        (spF + 0x88#64).toNat + 16 ≤ 2 ^ 64 ∧
                        protoPtr.toNat + (b0 :: protoTail).length ≤ 2 ^ 64 :=
                      ⟨add_off_bd (off := 0x148) (by omega),
                       add_off_bd (off := 0x88) (by omega),
                       hpbs ▸ hproto_bd⟩
                    refine pure_sepConj_intro_left hp_c ?_
                    dsimp [ptsToU64]; sep_frame
                  have hpbs_bs : (b0 :: protoTail).length ≤ bs.length := by
                    have hl : protoBs.length = bs.length - 9 := hplen
                    rw [hpbs] at hl; omega
                  have hd8_0f0 : r0f0.simd.v8.truncate 64 = 1#64 := by
                    rw [hr0f0]; dsimp only; decide
                  have hs_loop : SmLoopRegs rb0 r0f0 spF sretPtr slicePtr bs.length verByte := by
                    refine ⟨by rw [hr0f0], by rw [hr0f0], by rw [hr0f0], by rw [hr0f0],
                      by rw [hr0f0], by rw [hr0f0], by rw [hr0f0]; dsimp only; decide,
                      by rw [hr0f0]; rfl, hd8_0f0, ?_⟩
                    rw [hr0f0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  have hrecomb' :
                      (ptsTo (slicePtr + 1#64) dqSlice (b0 :: protoTail) ∗
                        (ptsTo slicePtr dqSlice [bs.headD 0] ∗
                          ptsTo ((slicePtr + 1#64) + BitVec.ofNat 64 (b0 :: protoTail).length) dqSlice
                            (bs.drop (bs.length - 8)))) = ptsTo slicePtr dqSlice bs := by
                    rw [← hpbs]; exact hrecomb
                  have hjoin' := hjoin
                  dsimp only [SliceFrame, physOut, slotsOut, protoPtr, verByte, macBs] at hjoin' ⊢
                  rw [hpbs] at hjoin' ⊢
                  refine Reaches.mono_pre ?_
                    (hloop rb0 r0f0 spF b0 protoTail hsp0 h432_le hspF_def hsp_al hspF
                      hsret hslice_bd hlen hbs9 hbs32 hphys hslots hv3 hv4 hpbs hpbs_bs
                      (hpbs ▸ hproto_bd) hrecomb' hs_loop
                      (by rw [hr0f0]) (by rw [hr0f0]) (by rw [hr0f0]; rfl) hjoin')
                  sep_rw [hcur_pack]; sep_frame
            · exfalso; dsimp only [verByte] at hv4; revert hls hv4; generalize bs.headD 0#8 = b; revert b; decide
        · exfalso; dsimp only [verByte] at hv3; revert hhs hv3; generalize bs.headD 0#8 = b; revert b; decide
    · simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat] at hhi
      omega
  · have hbs8 : bs.length ≤ 8 := by omega
    sym_branch hhi
    · simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat] at hhi
      omega
    · have hsret_sp8 : ptsToUninit sretPtr 120 =
          (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
            ptsToUninit (sretPtr + 0x18#64) 96) := by
        rw [ptsToUninit_add (addr := sretPtr) (m := 16) (n := 104) (by decide),
            ptsToUninit_add (addr := sretPtr + 0x10#64) (m := 8) (n := 96) (by decide),
            show (sretPtr + 0x10#64) + 8#64 = sretPtr + 0x18#64 by bv_omega, ← sepConj_assoc]
      rw [hsret_sp8]
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn _ ∗
          ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 0x10#64) 8 ∗
          ptsToUninit (sretPtr + 0x18#64) 96 ∗
          StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
          ptsToUninit spF 320 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail by
          sep_rw [Entails.of_eq hcallee_pack]; sep_frame) ?_
      sym_steps to 0x03c
      apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_520_pts hcodecs)
      sym_step
      apply Reaches.drop_discarded_after_regs
      sym_steps to 0x450
      refine reaches_with_regs fun r450 hr450 => ?_
      rw [q0_split_of_eq sretPtr _ (by decide)]
      refine reaches_pack_sm_err m.Block sretPtr (ro16SpeTag cst16_off520Atom)
        (leBytes64 (BitVec.ofNat 64 bs.length)) (.ciphertextMessageTooShort bs.length)
        hsret ro16_520_ok.1 ro16_520_ok.2 (smNonDup_tooShort _) (by simp [leBytes64])
        (by
          rw [show (leBytes64 (BitVec.ofNat 64 bs.length)).length = 8 from rfl]
          sep_frame; exact Entails.rfl) ?_
      have htry : SignalMessage.tryFrom protoSignalCodec bs =
          .error (.ciphertextMessageTooShort bs.length) := by
        have hlt9 : bs.length < macLength + 1 := by dsimp [macLength]; omega
        unfold SignalMessage.tryFrom
        simp only [hlt9, ↓reduceIte]; rfl
      refine Reaches.mono_pre ?_
        (sm_epilogue_at_450 m rb0 r450 spF Post hcodecs hsp0 h432_le hspF_def
          (by rw [hr450])
          (by rw [hr450]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
      sep_rw [hpost_err _ htry]; sep_frame

theorem signal_message_try_from_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (wire : ProtocolExtWire onExit pl ctx m)
    (prost : ProtocolProstPrimitives onExit pl ctx m)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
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
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl) (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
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
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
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
  refine Carbon.sepExists_mono fun pa => Carbon.sepExists_mono fun sa => ?_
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
    (hcodecs : ctx ⊢ ProtocolCodecsCtx pl) (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hratchet : ctx ⊢ ProtocolRatchetPqxdhCtx pl) (hmerged : ctx ⊢ ProtocolMergedRoCtx pl)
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
