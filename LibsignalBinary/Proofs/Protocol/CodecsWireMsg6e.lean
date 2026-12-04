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
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) `uint32` Tag Branches (`2`, `3`) (`Protocol.CodecsWireMsg6e`)

Proves the `counter` (tag `2`, `+0x23c`) and `previousCounter` (tag `3`, `+0x18c`) varint merge and
`DecodeError::push` branches of `P035` (`SignalMessage::try_from`) uniformly over
`ProtoDeser4LoopIface` for [LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6e

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsToUninit_add Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType mergeUint32 mergeField decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  mergeUint32_some_suffix SmFieldsBounded sm_decodeLoop_fuel_irrel
  smSubStackNeed SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmErrJoinAt3b8 SmErrJoinAt3b8.toLoopJoin SmProtoFieldsL SmLoopContAt0e0
  smLoopRegs_preserved smLoopRegs_after_sym_call
  add_off_bd spF_off_bounds reaches_with_regs
  reaches_sep_pure reaches_sep_exists reaches_err0_nz
  sm_push_err_at_3b0 optU32_of_d8_one pack_optU32_some
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
)

attribute [local simp]
  deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30

attribute [local irreducible] smSubStackNeed

private theorem writeSlice_zero_eq {bs patch : List (BitVec 8)} (h : bs.length = patch.length) :
    Carbon.Pure.writeSlice bs 0 patch = patch := by
  unfold Carbon.Pure.writeSlice
  rw [List.take_zero, List.nil_append, Nat.zero_add, List.drop_eq_nil_of_le (by omega),
    List.append_nil]

private theorem optU32_none_unpack (slot : BitVec 64) :
    OptU32WordAt slot .full none ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜slot.toNat + 8 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        ptsToU32 slot .full 0#32 ∗ ptsTo (slot + 4#64) .full pad :=
  Entails.rfl

private theorem optU32_some_unpack (slot : BitVec 64) (v : BitVec 32) :
    OptU32WordAt slot .full (some v) ⊢
      ⌜slot.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v :=
  Entails.rfl

/-- Tag 3 (`previousCounter`, `+0x18c..+0x1a8`, err `+0x300..+0x320` -> `+0x3b0`). -/
theorem sm_tag3_at_18c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (wt : WireType) (verByte : BitVec 8)
    (protoBs rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hmf_eq : (match mergeField pCur 3 wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x18c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv1a0 := hpl.no_veneers smTryFromAtom.id 0x1a0
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have h100_8 : (spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x100) (by omega)
  have h104_4 : (spF + 0x104#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0x104) (by omega)
  have h_at_bl : ∀ (r1 : MachineRegs) (oldVal : BitVec 32),
      SmLoopRegs rb0 r1 spF sretPtr slicePtr bsLen verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = spF + 0x104#64 → r1.x2 = spF + 0x148#64 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x1a0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (smSubStackNeed m) ∗
          ptsToU32 (spF + 0x100#64) .full 1#32 ∗ ptsToU32 (spF + 0x104#64) .full oldVal ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
        finalPost := by
    intro r1 oldVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := spF + 0x150#64, sp := spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0x104#64) .full oldVal ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
        ptsToU32 (spF + 0x100#64) .full 1#32 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (L.int32_merge_ok wt (spF + 0x104#64) (spF + 0x148#64) (spF + 0x88#64)
      protoPtr dqSlice oldVal protoBs rest curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    dsimp only [mergeField] at hmf_eq
    cases hm : mergeUint32 wt rest with
    | some pair =>
      rcases pair with ⟨v, nextBs⟩
      dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_sep_pure
        (rCall.x0 = 0#64 ∧ nextBs.length ≤ protoBs.length ∧
         nextBs = protoBs.drop (protoBs.length - nextBs.length))
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun ⟨hr0, hnb_le, hnb_drop⟩ => ?_
      have hnb_lt : nextBs.length < curLen :=
        Nat.lt_of_le_of_lt (mergeUint32_some_suffix hm).1 hrest_lt
      have hdec_inv : decodeLoop nextBs.length { pCur with previousCounter := some v } nextBs =
          protoSignalCodec.decode protoBs :=
        (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) _ nextBs
          (Nat.le_refl _) (by omega)).trans hmf_eq
      have hp_opt := pack_optU32_some (slot := spF + 0x100#64) v h100_8
      rw [show spF + 0x100#64 + 4#64 = spF + 0x104#64 by bv_omega] at hp_opt
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s { pCur with previousCounter := some v } ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
          unfold SmProtoFieldsL; rw [hrCall]; sep_rw [hp_opt]; sep_frame) ?_
      sym_branch hbr
      · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (hcont rCall { pCur with previousCounter := some v } s nextBs
            hnb_lt hnb_le hnb_drop hp_bnd hdec_inv (L.inv_shrink hs_inv (by omega)) hs_post)
      · exfalso; simp [hr0] at hbr
    | none =>
      dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 (spF + 0x104#64) .full oldVal ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
        ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl) fun pa => ?_
      refine reaches_sep_exists (fun sa : Nat =>
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 (spF + 0x104#64) .full oldVal ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
        ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
        (by sep_frame; exact Entails.rfl) fun sa => ?_
      refine reaches_sep_pure
        (mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128)
        (by sep_frame; exact Entails.rfl) fun ⟨hpa128, hsa128, hpa_e, hsa_e⟩ => ?_
      refine reaches_err0_nz rCall.x0
        (by sep_frame; exact Entails.rfl) fun hr0_nz => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          ProstDecodeErr0Own m.Block rCall.x0 ∗
          ptsToU32 (spF + 0x104#64) .full oldVal ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗
          ptsToU32 (spF + 0x100#64) .full 1#32 ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ Frame by rw [hrCall]; sep_frame) ?_
      sym_branch hbr
      · exfalso; simp [hr0_nz] at hbr
      · refine reaches_forget_any (spF + 0x148#64) (leBytes64 (spF + 0x88#64)) 8
          (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        have hu56 : ptsToUninit (spF + 0x108#64) 56 =
            (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) := by
          rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide),
            show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega]
        sep_rw [Entails.of_eq hu56]
        refine reaches_materialize_any (spF + 0x108#64) 8 (by sep_frame; exact Entails.rfl)
          fun bs8 _ => ?_
        have hx29_call : rCall.x29 = spF + 0x150#64 := by rw [hrCall]
        have hsp_call : rCall.sp = spF := by rw [hrCall]
        have hrCall_eq : rCall = { rCall with x29 := spF + 0x150#64, sp := spF } := by
          cases rCall; dsimp at hx29_call hsp_call; subst hx29_call hsp_call; rfl
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn { rCall with x29 := spF + 0x150#64, sp := spF } ∗
            StackBelow spF (smSubStackNeed m) ∗
            ptsTo (spF + 0x108#64) .full bs8 ∗ ptsToUninit (spF + 0x110#64) 48 ∗
            ptsToUninit (spF + 0x148#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
            ProstDecodeErr0Own m.Block rCall.x0 ∗
            ptsToU32 (spF + 0x100#64) .full 1#32 ∗ ptsToU32 (spF + 0x104#64) .full oldVal ∗
            L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
            L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
            L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
            ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
            sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]; sep_frame) ?_
        sym_steps
        refine reaches_with_regs fun rPush hrPush => ?_
        have hp_opt := pack_optU32_some (slot := spF + 0x100#64) oldVal h100_8
        rw [show spF + 0x100#64 + 4#64 = spF + 0x104#64 by bv_omega] at hp_opt
        have hs_err : SmLoopRegs rb0 rPush spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrPush, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre
          (by unfold SmProtoFieldsOwn; dsimp [ptsToU64]
              sep_rw [hp_opt, L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
                L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
                L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
                L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]
              sep_frame)
          (sm_push_err_at_3b0 m rb0 rPush spF sretPtr slicePtr protoPtr rCall.x0 _ _ 16#64
            dqSlice bsLen pa sa errPhysOut errSlotsOut
            verByte protoBs { pCur with previousCounter := some oldVal } Frame finalPost
            hpl hcodecs hwire hsp_al hspF hmf_eq.symm hpa128 hsa128 hpa_e hsa_e
            hs_err (by rw [hrPush]; exact ⟨hoff.1, rfl, rfl, rfl, rfl⟩)
            (herr.toLoopJoin hmf_eq.symm))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx29_r hx22_r hsp_r; subst hx29_r hx22_r hsp_r; rfl
  unfold SmProtoFieldsL
  cases pCur.previousCounter with
  | none =>
    sep_rw [optU32_none_unpack (spF + 0x100#64)]
    refine reaches_sep_exists (fun pad : List (BitVec 8) =>
      ⌜(spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x100#64 + 4#64) .full pad)
      (by sep_frame; exact Entails.rfl) fun pad4 => ?_
    refine reaches_sep_pure ((spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 ∧ pad4.length = 4)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hpad4⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x100#64 + 4#64) .full pad4 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hpad4]),
      optU32_of_d8_one, show spF + 0x100#64 + 4#64 = spF + 0x104#64 by bv_omega]
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl rPre 0#32 hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
  | some oldV =>
    sep_rw [optU32_some_unpack (spF + 0x100#64) oldV]
    refine reaches_sep_pure ((spF + 0x100#64).toNat + 8 ≤ 2 ^ 64)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    rw [show spF + 0x100#64 + 4#64 = spF + 0x104#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0x100#64) .full 1#32 ∗ ptsToU32 (spF + 0x104#64) .full oldV ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl rPre oldV hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))

/-- Tag 2 (`counter`, `+0x23c..+0x258`, err `+0x390..+0x3ac` -> `+0x3b0`). -/
theorem sm_tag2_at_23c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (wt : WireType) (verByte : BitVec 8)
    (protoBs rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 ≤ 2 ^ 64)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hmf_eq : (match mergeField pCur 2 wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x23c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv250 := hpl.no_veneers smTryFromAtom.id 0x250
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have hf8_8 : (spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0xf8) (by omega)
  have hfc_4 : (spF + 0xfc#64).toNat + 4 ≤ 2 ^ 64 := add_off_bd (off := 0xfc) (by omega)
  have h_at_bl : ∀ (r1 : MachineRegs) (oldVal : BitVec 32),
      SmLoopRegs rb0 r1 spF sretPtr slicePtr bsLen verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = spF + 0xfc#64 → r1.x2 = spF + 0x148#64 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x250#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (smSubStackNeed m) ∗
          ptsToU32 (spF + 0xf8#64) .full 1#32 ∗ ptsToU32 (spF + 0xfc#64) .full oldVal ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
        finalPost := by
    intro r1 oldVal hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := spF + 0x150#64, sp := spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0xfc#64) .full oldVal ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
        ptsToU32 (spF + 0xf8#64) .full 1#32 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (L.int32_merge_ok wt (spF + 0xfc#64) (spF + 0x148#64) (spF + 0x88#64)
      protoPtr dqSlice oldVal protoBs rest curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    dsimp only [mergeField] at hmf_eq
    cases hm : mergeUint32 wt rest with
    | some pair =>
      rcases pair with ⟨v, nextBs⟩
      dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_sep_pure
        (rCall.x0 = 0#64 ∧ nextBs.length ≤ protoBs.length ∧
         nextBs = protoBs.drop (protoBs.length - nextBs.length))
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun ⟨hr0, hnb_le, hnb_drop⟩ => ?_
      have hnb_lt : nextBs.length < curLen :=
        Nat.lt_of_le_of_lt (mergeUint32_some_suffix hm).1 hrest_lt
      have hdec_inv : decodeLoop nextBs.length { pCur with counter := some v } nextBs =
          protoSignalCodec.decode protoBs :=
        (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) _ nextBs
          (Nat.le_refl _) (by omega)).trans hmf_eq
      have hp_opt := pack_optU32_some (slot := spF + 0xf8#64) v hf8_8
      rw [show spF + 0xf8#64 + 4#64 = spF + 0xfc#64 by bv_omega] at hp_opt
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s { pCur with counter := some v } ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
          unfold SmProtoFieldsL; rw [hrCall]; sep_rw [hp_opt]; sep_frame) ?_
      sym_branch hbr
      · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (hcont rCall { pCur with counter := some v } s nextBs
            hnb_lt hnb_le hnb_drop hp_bnd hdec_inv (L.inv_shrink hs_inv (by omega)) hs_post)
      · exfalso; simp [hr0] at hbr
    | none =>
      dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_sep_exists (fun pa : Nat => ∃ₛ sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 (spF + 0xfc#64) .full oldVal ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
        ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl) fun pa => ?_
      refine reaches_sep_exists (fun sa : Nat =>
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 (spF + 0xfc#64) .full oldVal ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
        ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa sa)
        (by sep_frame; exact Entails.rfl) fun sa => ?_
      refine reaches_sep_pure
        (mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errPhysOut ≤ pa - mallocPhysCost 128 ∧ errSlotsOut ≤ sa - mallocSlotsCost 128)
        (by sep_frame; exact Entails.rfl) fun ⟨hpa128, hsa128, hpa_e, hsa_e⟩ => ?_
      refine reaches_err0_nz rCall.x0
        (by sep_frame; exact Entails.rfl) fun hr0_nz => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          ProstDecodeErr0Own m.Block rCall.x0 ∗
          ptsToU32 (spF + 0xfc#64) .full oldVal ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
          m.Heap pa sa ∗
          ptsToU32 (spF + 0xf8#64) .full 1#32 ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          ptsToUninit (spF + 0x108#64) 56 ∗ Frame by rw [hrCall]; sep_frame) ?_
      sym_branch hbr
      · exfalso; simp [hr0_nz] at hbr
      · refine reaches_forget_any (spF + 0x148#64) (leBytes64 (spF + 0x88#64)) 8
          (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        have hu56 : ptsToUninit (spF + 0x108#64) 56 =
            (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) := by
          rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide),
            show (spF + 0x108#64) + 8#64 = spF + 0x110#64 by bv_omega]
        sep_rw [Entails.of_eq hu56]
        refine reaches_materialize_any (spF + 0x108#64) 8 (by sep_frame; exact Entails.rfl)
          fun bs8 _ => ?_
        have hx29_call : rCall.x29 = spF + 0x150#64 := by rw [hrCall]
        have hsp_call : rCall.sp = spF := by rw [hrCall]
        have hrCall_eq : rCall = { rCall with x29 := spF + 0x150#64, sp := spF } := by
          cases rCall; dsimp at hx29_call hsp_call; subst hx29_call hsp_call; rfl
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn { rCall with x29 := spF + 0x150#64, sp := spF } ∗
            StackBelow spF (smSubStackNeed m) ∗
            ptsTo (spF + 0x108#64) .full bs8 ∗ ptsToUninit (spF + 0x110#64) 48 ∗
            ptsToUninit (spF + 0x148#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
            ProstDecodeErr0Own m.Block rCall.x0 ∗
            ptsToU32 (spF + 0xf8#64) .full 1#32 ∗ ptsToU32 (spF + 0xfc#64) .full oldVal ∗
            L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
            L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
            L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
            ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame by
            sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]; sep_frame) ?_
        sym_steps
        refine reaches_with_regs fun rPush hrPush => ?_
        have hp_opt := pack_optU32_some (slot := spF + 0xf8#64) oldVal hf8_8
        rw [show spF + 0xf8#64 + 4#64 = spF + 0xfc#64 by bv_omega] at hp_opt
        have hs_err : SmLoopRegs rb0 rPush spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrPush, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre
          (by unfold SmProtoFieldsOwn; dsimp [ptsToU64]
              sep_rw [hp_opt, L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
                L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
                L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
                L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]
              sep_frame)
          (sm_push_err_at_3b0 m rb0 rPush spF sretPtr slicePtr protoPtr rCall.x0 _ _ 7#64
            dqSlice bsLen pa sa errPhysOut errSlotsOut
            verByte protoBs { pCur with counter := some oldVal } Frame finalPost
            hpl hcodecs hwire hsp_al hspF hmf_eq.symm hpa128 hsa128 hpa_e hsa_e
            hs_err (by rw [hrPush]; exact ⟨hoff.1, rfl, rfl, rfl, rfl⟩)
            (herr.toLoopJoin hmf_eq.symm))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hd8_r := hs.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx29_r hx22_r hsp_r; subst hx29_r hx22_r hsp_r; rfl
  unfold SmProtoFieldsL
  cases pCur.counter with
  | none =>
    sep_rw [optU32_none_unpack (spF + 0xf8#64)]
    refine reaches_sep_exists (fun pad : List (BitVec 8) =>
      ⌜(spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
      ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xf8#64 + 4#64) .full pad)
      (by sep_frame; exact Entails.rfl) fun pad4 => ?_
    refine reaches_sep_pure ((spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 ∧ pad4.length = 4)
      (by sep_frame; exact Entails.rfl) fun ⟨_, hpad4⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xf8#64 + 4#64) .full pad4 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [hd8_r, writeSlice_zero_eq (by simp [leBytes32, leBytes64, hpad4]),
      optU32_of_d8_one, show spF + 0xf8#64 + 4#64 = spF + 0xfc#64 by bv_omega]
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl rPre 0#32 hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
  | some oldV =>
    sep_rw [optU32_some_unpack (spF + 0xf8#64) oldV]
    refine reaches_sep_pure ((spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64)
      (by sep_frame; exact Entails.rfl) fun _ => ?_
    rw [show spF + 0xf8#64 + 4#64 = spF + 0xfc#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU32 (spF + 0xf8#64) .full 1#32 ∗ ptsToU32 (spF + 0xfc#64) .full oldV ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (h_at_bl rPre oldV hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6e
