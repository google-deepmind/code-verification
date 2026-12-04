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
# `P035` (`SignalMessage::try_from`) Bytes Tag Branches (`6`, `4`) (`Protocol.CodecsWireMsg6g`)

Proves the `addresses` (tag `6`, `+0x1c4`) and `ciphertext` (tag `4`, `+0x214`) length-delimited
byte-merge branches of `P035` (`SignalMessage::try_from`) uniformly over `ProtoDeser4LoopIface` for
[LibsignalBinary](../../../README.md)
Phase 2.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6g

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add Reaches
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType mergeBytes mergeField decodeLoop protoSignalCodec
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
  mergeBytes_some_suffix SmFieldsBounded sm_decodeLoop_fuel_irrel
  smSubStackNeed SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  reaches_forget_any reaches_materialize_any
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

/-- Tag 6 (`addresses`, `+0x1c4..+0x1e8`, err `+0x324..+0x344` -> `+0x3b0`). -/
theorem sm_tag6_at_1c4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hmf_eq : (match mergeField pCur 6 wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x1c4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv1e0 := hpl.no_veneers smTryFromAtom.id 0x1e0
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have h_at_bl : ∀ (r1 : MachineRegs) (oldBs : List (BitVec 8)),
      SmLoopRegs rb0 r1 spF sretPtr slicePtr bsLen verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = spF + 0xe0#64 → r1.x2 = spF + 0x148#64 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x1e0#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (smSubStackNeed m) ∗
          L.ops.VecSlot 3 s (spF + 0xe0#64) oldBs ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
        r1.x1 = spF + 0xe0#64 ∧ r1.x2 = spF + 0x148#64 ∧
        rest.length < curLen ∧ rest.length ≤ protoBs.length ∧
        rest = protoBs.drop (protoBs.length - rest.length) ∧
        protoBs.length ≤ bsLen ∧ bsLen < 2 ^ 32 ∧ protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
        L.ops.Inv s curLen :=
      ⟨hx0_1, hx1_1, hx2_1, hrest_lt, hrest_le, hrest_drop, hpbs_bs, hbs32, hslice_bd, hs_inv⟩
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        L.ops.VecSlot 3 s (spF + 0xe0#64) oldBs ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (L.bytes_merge_vec_ok 3 wt (spF + 0xe0#64) (spF + 0x148#64)
      (spF + 0x88#64) protoPtr dqSlice oldBs protoBs rest curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    dsimp only [mergeField] at hmf_eq
    cases hm : mergeBytes wt rest with
    | some pair =>
      rcases pair with ⟨valBs, nextBs⟩; dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_some L 3 s rCall.x0 (spF + 0xe0#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice valBs protoBs nextBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun s' hr0 hs'_inv hoth hnb_le hnb_drop => ?_
      have hnb_lt : nextBs.length < curLen :=
        Nat.lt_of_le_of_lt (mergeBytes_some_suffix hm).2.1 hrest_lt
      have hval_le : valBs.length ≤ bsLen :=
        Nat.le_trans (mergeBytes_some_suffix hm).1 (Nat.le_trans hrest_le hpbs_bs)
      have hp_bnd' : SmFieldsBounded bsLen { pCur with addresses := some valBs } :=
        ⟨hp_bnd.1, hp_bnd.2.1, hp_bnd.2.2.1, fun _ hv => by cases hv; exact hval_le⟩
      have hdec_inv : decodeLoop nextBs.length { pCur with addresses := some valBs } nextBs =
          protoSignalCodec.decode protoBs :=
        (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) _ nextBs
          (Nat.le_refl _) (by omega)).trans hmf_eq
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s' { pCur with addresses := some valBs } ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s' ∗ Frame by
          unfold SmProtoFieldsL; rw [hrCall]
          rw [hoth 0 (by decide), hoth 1 (by decide), hoth 2 (by decide)]
          sep_rw [L.vecSlot_to_opt_some 3 s' (spF + 0xe0#64) valBs]; sep_frame) ?_
      sym_branch hbr
      · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (hcont rCall { pCur with addresses := some valBs } s' nextBs
            hnb_lt hnb_le hnb_drop hp_bnd' hdec_inv hs'_inv hs_post)
      · exfalso; simp [hr0] at hbr
    | none =>
      dsimp only; rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_none (m := m) rCall.x0 (spF + 0xe0#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice errPhysOut errSlotsOut oldBs protoBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun pa' sa' hpa128 hsa128 hpa_e hsa_e hr0_nz => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          ProstDecodeErr0Own m.Block rCall.x0 ∗
          RustVecU8Own m.Block (spF + 0xe0#64) .full oldBs ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa' sa' ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
            RustVecU8Own m.Block (spF + 0xe0#64) .full oldBs ∗
            L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
            L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
              sep_rw [pack_optVecU8_some m.Block (spF + 0xe0#64) oldBs,
                L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
                L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
                L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet]; sep_frame)
          (sm_push_err_at_3b0 m rb0 rPush spF sretPtr slicePtr protoPtr rCall.x0 _ _ 9#64
            dqSlice bsLen pa' sa' errPhysOut errSlotsOut
            verByte protoBs { pCur with addresses := some oldBs } Frame finalPost
            hpl hcodecs hwire hsp_al hspF hmf_eq.symm hpa128 hsa128 hpa_e hsa_e
            hs_err (by rw [hrPush]; exact ⟨hoff.1, rfl, rfl, rfl, rfl⟩)
            (herr.toLoopJoin hmf_eq.symm))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold SmProtoFieldsL
  cases pCur.addresses with
  | none =>
    refine reaches_optVecSlot_none L 3 s (spF + 0xe0#64) (by sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 he0_24 ht1 _ => ?_
    rw [show spF + 0xe0#64 + 8#64 = spF + 0xe8#64 by bv_omega,
      show spF + 0xe0#64 + 16#64 = spF + 0xf0#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xe0#64) .full vecNoneNicheWord ∗
        ptsTo (spF + 0xe8#64) .full t1 ∗ ptsTo (spF + 0xf0#64) .full t2 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
    have hz := L.vecSlot_zero_init 3 s (spF + 0xe0#64) hc0 he0_24
    rw [show spF + 0xe0#64 + 16#64 = spF + 0xf0#64 by bv_omega] at hz
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
  | some oldBs =>
    refine reaches_optVecSlot_some L 3 s (spF + 0xe0#64) oldBs (by sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xe0#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (spF + 0xe0#64) cap oldBs ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
        (by sep_rw [L.vecSlot_repack 3 s (spF + 0xe0#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
    · exfalso
      rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

/-- Tag 4 (`ciphertext`, `+0x214..+0x238`, err `+0x2e8..+0x2fc` -> `+0x380..+0x38c` -> `+0x3b0`). -/
theorem sm_tag4_at_214 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hmf_eq : (match mergeField pCur 4 wt rest with
               | none => none
               | some (p', nb) => decodeLoop (curLen - 1) p' nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx0 : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcont : SmLoopContAt0e0 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen verByte
      protoBs Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x214#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF s pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv230 := hpl.no_veneers smTryFromAtom.id 0x230
  have hsn : smSubStackNeed m ≤ smSubStackNeed m := Nat.le_refl _
  have hoff := spF_off_bounds hspF
  have h_at_bl : ∀ (r1 : MachineRegs) (oldBs : List (BitVec 8)),
      SmLoopRegs rb0 r1 spF sretPtr slicePtr bsLen verByte →
      r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat →
      r1.x1 = spF + 0xb0#64 → r1.x2 = spF + 0x148#64 →
      Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x230#64)
        (ctx ∗ regsOwn r1 ∗ StackBelow spF (smSubStackNeed m) ∗
          L.ops.VecSlot 1 s (spF + 0xb0#64) oldBs ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
        r1.x1 = spF + 0xb0#64 ∧ r1.x2 = spF + 0x148#64 ∧
        rest.length < curLen ∧ rest.length ≤ protoBs.length ∧
        rest = protoBs.drop (protoBs.length - rest.length) ∧
        protoBs.length ≤ bsLen ∧ bsLen < 2 ^ 32 ∧ protoPtr.toNat + protoBs.length ≤ 2 ^ 64 ∧
        L.ops.Inv s curLen :=
      ⟨hx0_1, hx1_1, hx2_1, hrest_lt, hrest_le, hrest_drop, hpbs_bs, hbs32, hslice_bd, hs_inv⟩
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r1 with x29 := spF + 0x150#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        L.ops.VecSlot 1 s (spF + 0xb0#64) oldBs ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
        OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ Frame by
        sep_rw [Entails.of_eq (congrArg regsOwn hr1_eq)]; sep_frame) ?_
    sym_call (L.bytes_merge_vec_ok 1 wt (spF + 0xb0#64) (spF + 0x148#64)
      (spF + 0x88#64) protoPtr dqSlice oldBs protoBs rest curLen s)
    have hcs1 : CalleeSavedPreserved _ _ := ‹_›
    refine reaches_with_regs fun rCall hrCall => ?_
    dsimp only [mergeField] at hmf_eq
    cases hm : mergeBytes wt rest with
    | some pair =>
      rcases pair with ⟨valBs, nextBs⟩; dsimp only
      rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_some L 1 s rCall.x0 (spF + 0xb0#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice valBs protoBs nextBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun s' hr0 hs'_inv hoth hnb_le hnb_drop => ?_
      have hnb_lt : nextBs.length < curLen :=
        Nat.lt_of_le_of_lt (mergeBytes_some_suffix hm).2.1 hrest_lt
      have hval_le : valBs.length ≤ bsLen :=
        Nat.le_trans (mergeBytes_some_suffix hm).1 (Nat.le_trans hrest_le hpbs_bs)
      have hp_bnd' : SmFieldsBounded bsLen { pCur with ciphertext := some valBs } :=
        ⟨hp_bnd.1, fun _ hv => by cases hv; exact hval_le, hp_bnd.2.2.1, hp_bnd.2.2.2⟩
      have hdec_inv : decodeLoop nextBs.length { pCur with ciphertext := some valBs } nextBs =
          protoSignalCodec.decode protoBs :=
        (sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) _ nextBs
          (Nat.le_refl _) (by omega)).trans hmf_eq
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
          SmProtoFieldsL L spF s' { pCur with ciphertext := some valBs } ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s' ∗ Frame by
          unfold SmProtoFieldsL; rw [hrCall]
          rw [hoth 0 (by decide), hoth 2 (by decide), hoth 3 (by decide)]
          sep_rw [L.vecSlot_to_opt_some 1 s' (spF + 0xb0#64) valBs]; sep_frame) ?_
      sym_branch hbr
      · have hs_post : SmLoopRegs rb0 rCall spF sretPtr slicePtr bsLen verByte :=
          smLoopRegs_after_sym_call hs1 hcs1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        exact Reaches.mono_pre (by sep_frame)
          (hcont rCall { pCur with ciphertext := some valBs } s' nextBs
            hnb_lt hnb_le hnb_drop hp_bnd' hdec_inv hs'_inv hs_post)
      · exfalso; simp [hr0] at hbr
    | none =>
      dsimp only; rw [hm] at hmf_eq; dsimp only [Option.map] at hmf_eq
      refine reaches_deser_bytes_merge_none (m := m) rCall.x0 (spF + 0xb0#64) (spF + 0x148#64)
        (spF + 0x88#64) protoPtr dqSlice errPhysOut errSlotsOut oldBs protoBs
        (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
        fun pa' sa' hpa128 hsa128 hpa_e hsa_e hr0_nz => ?_
      refine Reaches.mono_pre
        (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow spF (smSubStackNeed m) ∗
          ProstDecodeErr0Own m.Block rCall.x0 ∗
          RustVecU8Own m.Block (spF + 0xb0#64) .full oldBs ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa' sa' ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
            RustVecU8Own m.Block (spF + 0xb0#64) .full oldBs ∗
            L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
              sep_rw [pack_optVecU8_some m.Block (spF + 0xb0#64) oldBs,
                L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
                L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
                L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
          (sm_push_err_at_3b0 m rb0 rPush spF sretPtr slicePtr protoPtr rCall.x0 _ _ 10#64
            dqSlice bsLen pa' sa' errPhysOut errSlotsOut
            verByte protoBs { pCur with ciphertext := some oldBs } Frame finalPost
            hpl hcodecs hwire hsp_al hspF hmf_eq.symm hpa128 hsa128 hpa_e hsa_e
            hs_err (by rw [hrPush]; exact ⟨hoff.1, rfl, rfl, rfl, rfl⟩)
            (herr.toLoopJoin hmf_eq.symm))
  have hsp_r := hs.1; have hx29_r := hs.2.1; have hx22_r := hs.2.2.2.2.2.1
  have hx23_r := hs.2.2.2.2.2.2.1
  have hr_eq : r = { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } := by
    cases r; dsimp at hx29_r hx23_r hx22_r hsp_r; subst hx29_r hx23_r hx22_r hsp_r; rfl
  unfold SmProtoFieldsL
  cases pCur.ciphertext with
  | none =>
    refine reaches_optVecSlot_none L 1 s (spF + 0xb0#64) (by sep_frame; exact Entails.rfl)
      fun t1 t2 hc0 hb0_24 ht1 _ => ?_
    rw [show spF + 0xb0#64 + 8#64 = spF + 0xb8#64 by bv_omega,
      show spF + 0xb0#64 + 16#64 = spF + 0xc0#64 by bv_omega]
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xb0#64) .full vecNoneNicheWord ∗
        ptsTo (spF + 0xb8#64) .full t1 ∗ ptsTo (spF + 0xc0#64) .full t2 ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
    have hz := L.vecSlot_zero_init 1 s (spF + 0xb0#64) hc0 hb0_24
    rw [show spF + 0xb0#64 + 16#64 = spF + 0xc0#64 by bv_omega] at hz
    have hs1 : SmLoopRegs rb0 rPre spF sretPtr slicePtr bsLen verByte :=
      smLoopRegs_preserved hs
        (by rw [hrPre]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hx23_r.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_rw [hz]; sep_frame)
      (h_at_bl rPre [] hs1 (by rw [hrPre]; exact hx0)
        (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
  | some oldBs =>
    refine reaches_optVecSlot_some L 1 s (spF + 0xb0#64) oldBs (by sep_frame; exact Entails.rfl)
      fun cap hcap hceq => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { r with x29 := spF + 0x150#64, x23 := 1#64, x22 := spF + 0x98#64, sp := spF } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ptsToU64 (spF + 0xb0#64) .full (BitVec.ofNat 64 cap) ∗
        VecTailOwn m.Block (spF + 0xb0#64) cap oldBs ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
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
        (by sep_rw [L.vecSlot_repack 1 s (spF + 0xb0#64) cap oldBs hceq]; sep_frame)
        (h_at_bl rPre oldBs hs1 (by rw [hrPre]; exact hx0)
          (by rw [hrPre]) (by rw [hrPre]; exact hoff.2.2.2.1))
    · exfalso
      rw [bne_eq_false_iff_eq] at hbr
      exact cmn_one_false_of_lt_pow63 hcap (beq_iff_eq.mpr hbr)

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6g
