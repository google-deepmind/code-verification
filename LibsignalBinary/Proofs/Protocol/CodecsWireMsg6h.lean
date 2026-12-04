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
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6f -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Tag `5` & Key/Cursor Helpers (`Protocol.CodecsWireMsg6h`)

Proves the `pqRatchet` (tag `5`, `+0x25c`) byte-merge branch and pure key-decode / cursor-advance
lemmas for `P035` (`SignalMessage::try_from`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeVarintAux decodeKey mergeBytes mergeField decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarint_cons_bit7_false decodeVarintAux_suffix drop_chain suffix_of_drop_k
  mergeBytes_some_suffix SmFieldsBounded sm_decodeLoop_fuel_irrel
  smSubStackNeed SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  cursor_chain_ptr reaches_forget_any reaches_materialize_any
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmErrJoinAt3b8 SmErrJoinAt3b8.toLoopJoin SmProtoFieldsL SmLoopContAt0e0
  smLoopRegs_preserved smLoopRegs_after_sym_call
  spF_off_bounds reaches_with_regs
  sm_push_err_at_3b0 cmn_one_false_of_lt_pow63
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6f (
  writeSlice_zero_eq pack_optVecU8_some
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  VecTailOwn ProtoDeser4LoopIface
  deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30
  reaches_optVecSlot_none reaches_optVecSlot_some
  reaches_deser_bytes_merge_some reaches_deser_bytes_merge_none
)

attribute [local simp]
  deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30

attribute [local irreducible] smSubStackNeed

/-! ## 1. Tag `5` (`pqRatchet`, `+0x25c`) -/

/-- Tag 5 (`pqRatchet`, `+0x25c..+0x280`, err `+0x36c..+0x38c` -> `+0x3b0`). -/
theorem sm_tag5_at_25c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hmf_eq : (match mergeField pCur 5 wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x25c#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv278 := hpl.no_veneers smTryFromAtom.id 0x278
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have h_at_bl : ∀ (r1 : MachineRegs) (oldBs : List (BitVec 8)),
      SmLoopRegs rb0 r1 spF sretPtr slicePtr bsLen verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = spF + 0xc8#64 → r1.x2 = spF + 0x148#64 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x278#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (smSubStackNeed m) ∗
          L.ops.VecSlot 2 s (spF + 0xc8#64) oldBs ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
        finalPost := by
    intro r1 oldBs hs1 hx0_1 hx1_1 hx2_1
    have hsp1 := hs1.1; have hx29_1 := hs1.2.1
    have hr1_eq : r1 = { r1 with x29 := spF + 0x150#64, sp := spF } := by
      cases r1; dsimp at hx29_1 hsp1; subst hx29_1 hsp1; rfl
    have hpure_merge : r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
        r1.x1 = spF + 0xc8#64 ∧ r1.x2 = spF + 0x148#64 ∧
        rest.length < curLen ∧ rest.length ≤ protoBs.length ∧
        rest = protoBs.drop (protoBs.length - rest.length) ∧
        protoBs.length ≤ bsLen ∧ bsLen < 2 ^ 32 ∧ protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
        L.ops.Inv s curLen :=
      ⟨hx0_1, hx1_1, hx2_1, hrest_lt, hrest_le, hrest_drop, hpbs_bs, hbs32, hslice_bd, hs_inv⟩
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        L.ops.VecSlot 2 s (spF + 0xc8#64) oldBs ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (L.bytes_merge_vec_ok 2 wt (spF + 0xc8#64) (spF + 0x148#64)
      (spF + 0x88#64) protoPtr dqSlice oldBs protoBs rest curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    dsimp only [mergeField] at hmf_eq
    cases hm : mergeBytes wt rest with
    | some pair =>
      rcases pair with ⟨valBs, nextBs⟩; dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_some L 2 s rCall.x0 (spF + 0xc8#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice valBs protoBs nextBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun s' hr0 hs'_inv hoth hnb_le hnb_drop => ?_
      have hnb_lt : nextBs.length < curLen :=
        Nat.lt_of_le_of_lt (mergeBytes_some_suffix hm).2.1 hrest_lt
      have hval_le : valBs.length ≤ bsLen :=
        Nat.le_trans (mergeBytes_some_suffix hm).1 (Nat.le_trans hrest_le hpbs_bs)
      have hp_bnd' : SmFieldsBounded bsLen { pCur with pqRatchet := some valBs } :=
        ⟨hp_bnd.1, hp_bnd.2.1, fun _ hv => by cases hv; exact hval_le, hp_bnd.2.2.2⟩
      have hdec_inv : decodeLoop nextBs.length { pCur with pqRatchet := some valBs } nextBs =
          protoSignalCodec.decode protoBs :=
        (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) _ nextBs
          (Nat.le_refl _) (by omega)).trans hmf_eq
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s' { pCur with pqRatchet := some valBs } ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s' ∗ Frame by
          unfold SmProtoFieldsL; rw [hrCall]
          rw [hoth 0 (by decide), hoth 1 (by decide), hoth 3 (by decide)]
          sep_rw [L.vecSlot_to_opt_some 2 s' (spF + 0xc8#64) valBs]; sep_frame) ?_
      sym_branch hbr
      · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (hcont rCall { pCur with pqRatchet := some valBs } s' nextBs
            hnb_lt hnb_le hnb_drop hp_bnd' hdec_inv hs'_inv hs_post)
      · exfalso; simp [hr0] at hbr
    | none =>
      dsimp only; rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_none (m := m) rCall.x0 (spF + 0xc8#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice errPhysOut errSlotsOut oldBs protoBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun pa' sa' hpa128 hsa128 hpa_e hsa_e hr0_nz => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          ProstDecodeErr0Own m.Block rCall.x0 ∗
          RustVecU8Own m.Block (spF + 0xc8#64) .full oldBs ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa' sa' ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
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
        have hx29_c : rCall.x29 = spF + 0x150#64 := by rw [hrCall]
        have hsp_c : rCall.sp = spF := by rw [hrCall]
        have hrCall_eq : rCall = { rCall with x29 := spF + 0x150#64, sp := spF } := by
          cases rCall; dsimp at hx29_c hsp_c; subst hx29_c hsp_c; rfl
        refine Reaches.mono_pre
          (show _ ⊢ ctx ∗ regsOwn { rCall with x29 := spF + 0x150#64, sp := spF } ∗
            StackBelow spF (smSubStackNeed m) ∗
            ptsTo (spF + 0x108#64) .full bs8 ∗ ptsToUninit (spF + 0x110#64) 48 ∗
            ptsToUninit (spF + 0x148#64) 8 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
            ProstDecodeErr0Own m.Block rCall.x0 ∗
            RustVecU8Own m.Block (spF + 0xc8#64) .full oldBs ∗
            L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
            L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
            ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa' sa' ∗ Frame by
            sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]; sep_frame) ?_
        sym_steps
        refine reaches_with_regs fun rPush hrPush => ?_
        have hs_err : SmLoopRegs rb0 rPush spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrPush, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre
          (by unfold SmProtoFieldsOwn; dsimp [ptsToU64]
              sep_rw [pack_optVecU8_some m.Block (spF + 0xc8#64) oldBs,
                L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
                L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
                L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
          (sm_push_err_at_3b0 m rb0 rPush spF sretPtr slicePtr protoPtr rCall.x0 _ _ 10#64
            dqSlice bsLen pa' sa' errPhysOut errSlotsOut
            verByte protoBs { pCur with pqRatchet := some oldBs } Frame finalPost
            hpl hcodecs hwire hsp_al hspF hmf_eq.symm hpa128 hsa128 hpa_e hsa_e
            hs_err (by rw [hrPush]; exact ⟨hoff.1, rfl, rfl, rfl, rfl⟩)
            (herr.toLoopJoin hmf_eq.symm))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold SmProtoFieldsL
  cases pCur.pqRatchet with
  | none =>
    refine reaches_optVecSlot_none L 2 s (spF + 0xc8#64) (by sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 hc8_24 ht1 _ => ?_
    rw [show spF + 0xc8#64 + 8#64 = spF + 0xd0#64 by bv_omega,
      show spF + 0xc8#64 + 16#64 = spF + 0xd8#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xc8#64) .full vecNoneNicheWord ∗
        ptsTo (spF + 0xd0#64) .full t1 ∗ ptsTo (spF + 0xd8#64) .full t2 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    refine reaches_with_regs fun rPre hrPre => ?_
    rw [writeSlice_zero_eq (by simp [leBytes64, ht1])]
    have hz := L.vecSlot_zero_init 2 s (spF + 0xc8#64) hc0 hc8_24
    rw [show spF + 0xc8#64 + 16#64 = spF + 0xd8#64 by bv_omega] at hz
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
  | some oldBs =>
    refine reaches_optVecSlot_some L 2 s (spF + 0xc8#64) oldBs (by sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xc8#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (spF + 0xc8#64) cap oldBs ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
    sym_steps
    sym_branch hbr
    · sym_steps
      refine reaches_with_regs fun rPre hrPre => ?_
      have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
        smLoopRegs_preserved hs
          (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre
        (by sep_rw [L.vecSlot_repack 2 s (spF + 0xc8#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
    · exfalso
      rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

/-! ## 2. Pure Key-Decode, Flag, & Cursor-Advance Helpers -/

theorem lsr32_eq_zero_iff (key : BitVec 64) :
    (key >>> 32 == 0#64) = true ↔ key.toNat < 2 ^ 32 := by
  rw [beq_iff_eq]
  constructor <;> intro h <;> bv_omega

theorem and7_toNat (key : BitVec 64) : (key &&& 7#64).toNat = key.toNat % 8 := by
  rw [BitVec.toNat_and]
  change key.toNat &&& (2 ^ 3 - 1) = key.toNat % 8
  exact Nat.and_two_pow_sub_one_eq_mod key.toNat 3

theorem wireType_of_lt6 {n : Nat} (h : n < 6) :
    ∃ wt : WireType, WireType.ofNat? n = some wt ∧ wt.toNat = n := by
  match n with
  | 0 => exact ⟨.varint, rfl, rfl⟩
  | 1 => exact ⟨.sixtyFourBit, rfl, rfl⟩
  | 2 => exact ⟨.lengthDelimited, rfl, rfl⟩
  | 3 => exact ⟨.startGroup, rfl, rfl⟩
  | 4 => exact ⟨.endGroup, rfl, rfl⟩
  | 5 => exact ⟨.thirtyTwoBit, rfl, rfl⟩
  | _ + 6 => omega

theorem wireType_none_of_ge6 {n : Nat} (h : 6 ≤ n) : WireType.ofNat? n = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rfl

theorem lsr3_w32_eq_div8 {key : BitVec 64} (hk : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).zeroExtend 64 = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) ∧
    key.toNat / 8 < 2 ^ 29 := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  have h29 : key.toNat / 8 < 2 ^ 29 := by omega
  have h32 : ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, h32, h29⟩
  rw [h32]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64)]

theorem decodeKey_of_valid {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest))
    (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt)
    (htag : 1 ≤ key.toNat / 8) :
    decodeKey cur = some ((key.toNat / 8, wt), rest) := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  have hn2 : ¬ (key.toNat / 8 < 1) := by omega
  unfold decodeKey
  rw [hdv]; dsimp only
  simp only [hn1, ↓reduceIte, hwt, hn2]

theorem decodeKey_none_of_ge32 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey cur = none := by
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hge, ↓reduceIte]

theorem decodeKey_none_of_wt_ge6 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hge : 6 ≤ key.toNat % 8) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only
  simp only [hn1, ↓reduceIte, wireType_none_of_ge6 hge]

theorem decodeKey_none_of_tag0 {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 = 0) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only
  simp only [hn1, ↓reduceIte, hwt, ht0]; rfl

theorem sgt32_three_of_ge7 {tag : Nat} (hge : 7 ≤ tag) (hlt : tag < 2 ^ 29) :
    BitVec.slt 3#32 (BitVec.ofNat 32 tag) = true := by
  have htn : (BitVec.ofNat 32 tag).toNat = tag := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (3#32 : BitVec 32).toNat = 3 from rfl,
    decide_eq_true_eq]
  omega

theorem fast1_cursor_advance {protoPtr : BitVec 64} {protoBs rest : List (BitVec 8)} {b0 : BitVec 8}
    (hcur_le : (b0 :: rest).length ≤ protoBs.length)
    (hcur_drop : b0 :: rest = protoBs.drop (protoBs.length - (b0 :: rest).length))
    (hpbs32 : protoBs.length < 2 ^ 32) (hf : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.signExtend 64, rest) ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: rest).length)) + 1#64 =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length ∧
    rest.length < (b0 :: rest).length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k (s := b0 :: rest) (rest := rest) (k := 1) (by simp) rfl
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hlen1 : (b0 :: rest).length - rest.length = 1 := by simp
  have hptr := cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1
  rw [hlen1] at hptr
  have hsub : BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
    simp only [List.length_cons]; bv_omega
  exact ⟨decodeVarint_cons_bit7_false rest hf, hptr, hsub, by simp, hdc.1, hdc.2⟩

theorem slice_varint_cursor_advance {protoPtr : BitVec 64} {protoBs cur rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint cur = some (key, rest))
    (hcur_le : cur.length ≤ protoBs.length)
    (hcur_drop : cur = protoBs.drop (protoBs.length - cur.length))
    (hpbs32 : protoBs.length < 2 ^ 32) :
    let k := cur.length - rest.length
    1 ≤ k ∧ k ≤ cur.length ∧
    decide (BitVec.ofNat 64 cur.length < BitVec.ofNat 64 k) = false ∧
    BitVec.ofNat 64 cur.length - BitVec.ofNat 64 k = BitVec.ofNat 64 rest.length ∧
    (protoPtr + BitVec.ofNat 64 (protoBs.length - cur.length)) + BitVec.ofNat 64 k =
      protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length) ∧
    rest.length < cur.length ∧
    rest.length ≤ protoBs.length ∧
    rest = protoBs.drop (protoBs.length - rest.length) := by
  obtain ⟨j, hj1, hjl, hr⟩ := decodeVarintAux_suffix cur 0 0 key rest hdv
  have hbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hs1 := suffix_of_drop_k hjl hr
  have hdc := drop_chain hcur_le hcur_drop hs1.1 hs1.2
  have hrlen : rest.length = cur.length - j := by rw [hr, List.length_drop]
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_, cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1,
    by omega, hdc.1, hdc.2⟩
  · apply decide_eq_false
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem ptsTo_split_last_byte {curPtr : BitVec 64} {dq : Dfrac} {cur : List (BitVec 8)}
    (hne : cur ≠ []) (hcur64 : cur.length < 2 ^ 64) (_hbnd : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    ptsTo curPtr dq cur =
      (ptsTo curPtr dq cur.dropLast ∗
       ptsToU8 ((curPtr + BitVec.ofNat 64 cur.length) - 1#64) dq (cur.getLast hne)) ∧
    (curPtr + BitVec.ofNat 64 cur.length) + 0xffffffffffffffff#64 =
      (curPtr + BitVec.ofNat 64 cur.length) - 1#64 := by
  have h1 : 1 ≤ cur.length := List.length_pos_of_ne_nil hne
  have hcat : cur = cur.dropLast ++ [cur.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl : cur.dropLast.length = cur.length - 1 := List.length_dropLast
  have hm1_lt : cur.length - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hcur64
  have hp : curPtr + BitVec.ofNat 64 (cur.length - 1) =
      (curPtr + BitVec.ofNat 64 cur.length) - 1#64 := by
    have hsub1 : BitVec.ofNat 64 cur.length - 1#64 = BitVec.ofNat 64 (cur.length - 1) := by
      have htn1 : (BitVec.ofNat 64 cur.length).toNat = cur.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]
      have htn2 : (BitVec.ofNat 64 (cur.length - 1)).toNat = cur.length - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_lt]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le]
      · rw [htn1, htn2]; rfl
      · rw [BitVec.le_def, htn1]; exact h1
    rw [← hsub1]; bv_omega
  refine ⟨?_, by bv_omega⟩
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by rw [hdl]; simp; omega), hdl, hp]
  rfl

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6h
