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
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPksm2c -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import GeneratedLean.ProtocolAtoms

/-!
# Error Continuations, `skip_field`, & Merge Call Helpers (`Protocol.CodecsPksm2d`)

Defines `PksmTagStep` and proves `+0x46c` (`DecodeError::push`), `+0x338` (`DecodeError::from`),
unknown-tag `skip_field` (`+0x2dc`), and the generic `int32::merge` and `bytes::merge` call-site
continuations for `P028` (`PreKeySignalMessage::try_from`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsPksm2d

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  StackBelow regsOwn ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add sepConj_mono_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSessionApi (ProtoPreKeySignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType skipField recursionLimit mergeBytes mergeUint32
)
open CryptoVerification.SignalSession.Cli.RunProofs.Pksm (
  mergeProtoField decodeProtoLoop decodeProto
)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCodecsCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  speTagBaseWord RustVecU8Own OptVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostRawVecGrowOneCap ProstGrowBudgetOk ProstPushBudgetOk
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  ProtocolExtWire
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  mergeBytes_some_suffix mergeUint32_some_suffix skipField_some_suffix
  prostKindNonOwning_of_word prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0
  prostDecodeErrorInner_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm1 (pksmTryFromAtom)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2a (
  PksmFieldsBounded pksm_decodeLoop_fuel_irrel pksmSubStackNeed
  PksmCalleeSavedArea PksmProtoFieldsOwn
  PksmLoopRegs PksmLoopRegs.toPostLoop
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2b (
  reaches_with_regs reaches_sep_pure reaches_sep_exists
  reaches_forget_any reaches_materialize_any reaches_err0_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsPksm2c (
  pksm_spF_off_bounds pksm_subStack_bounds
  PksmLoopJoinAt474 PksmProtoFieldsL pksmProtoFieldsL_to_own PksmLoopContAt0e8
  pksmLoopRegs_after_sym_call pack_optU32_some
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  ProtoDeser4LoopIface
  deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30
  deserSubInt32MergeSpec deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
  deserSubBytesMergeVecSpec deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30
  reaches_deser_bytes_merge_some reaches_deser_bytes_merge_none
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30
  deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
  deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30

attribute [local irreducible] pksmSubStackNeed

/-! ## 1. Loop Tag-Step Bundle & Shared Error Continuations (`+0x46c`, `+0x338`, `+0x2dc`) -/

structure PksmTagStep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl) where
  rb0 : MachineRegs
  spF : BitVec 64
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  protoPtr : BitVec 64
  dqSlice : Dfrac
  bsLen : Nat
  curLen : Nat
  subStack : Nat
  smStack : Nat
  physOut : Nat
  slotsOut : Nat
  verByte : BitVec 8
  protoBs : List (BitVec 8)
  Frame : SepProp
  finalPost : BitVec 64 → SepProp
  L : ProtoDeser4LoopIface ctx m bsLen subStack physOut slotsOut physOut slotsOut
  hpl : ProtocolPlacementCore pl
  hcodecs : ctx ⊢ ProtocolCodecsCtx pl
  hwire : ProtocolExtWire onExit pl ctx m
  hsp_al : spF.toNat % 16 = 0
  hspF : spF.toNat + 608 ≤ 2 ^ 64
  hsub : pksmSubStackNeed m smStack ≤ subStack
  hpbs_bs : protoBs.length ≤ bsLen
  hbs32 : bsLen < 2 ^ 32
  hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64
  hcont : PksmLoopContAt0e8 L rb0 spF sretPtr slicePtr protoPtr dqSlice curLen
    verByte protoBs Frame finalPost
  hjoin : PksmLoopJoinAt474 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen subStack
    verByte protoBs physOut slotsOut Frame finalPost

@[expose] def PksmTagPre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (pCur : ProtoPreKeySignalMessage)
    (s : st.L.ops.State) (rest : List (BitVec 8)) : SepProp :=
  ctx ∗ regsOwn r ∗ StackBelow st.spF st.subStack ∗
    PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
    PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
    ptsToUninit (st.spF + 0x1f8#64) 8 ∗
    ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
      (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
    ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame

@[expose] def PksmTagStepInv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (tag : Nat) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8)) : Prop :=
  rest.length < st.curLen ∧ rest.length ≤ st.protoBs.length ∧
  rest = st.protoBs.drop (st.protoBs.length - rest.length) ∧
  PksmFieldsBounded st.bsLen pCur ∧
  (match mergeProtoField pCur tag wt rest with
   | none => none
   | some (p', nb) => decodeProtoLoop (st.curLen - 1) p' nb) = decodeProto st.protoBs ∧
  st.L.ops.Inv s st.curLen ∧
  PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte ∧
  r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat

theorem pksm_push_err_at_46c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs)
    (boxPtr msgPtr fieldPtr fieldLen : BitVec 64) (pa sa : Nat) (pCur : ProtoPreKeySignalMessage)
    (hdec_none : decodeProto st.protoBs = none)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpa_out : st.physOut ≤ pa - mallocPhysCost 128) (hsa_out : st.slotsOut ≤ sa - mallocSlotsCost 128)
    (hs : PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hr_args : r.x0 = st.spF + 0x1b0#64 ∧ r.x1 = msgPtr ∧ r.x2 = 19#64 ∧
      r.x3 = fieldPtr ∧ r.x4 = fieldLen) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x46c#64)
      (ctx ∗ regsOwn r ∗ StackBelow st.spF st.subStack ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
        ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToU64 (st.spF + 0x1b0#64) .full boxPtr ∗
        ptsToUninit (st.spF + 0x1b8#64) 56 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame)
      st.finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv46c := st.hpl.no_veneers pksmTryFromAtom.id 0x46c
  have hsn := (pksm_subStack_bounds m st.hsub).2.2.2.1
  have hsp_al := st.hsp_al
  have hsp_r := hs.1; have hx29_r := hs.2.1
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := hr_args
  have hoff := pksm_spF_off_bounds st.hspF
  unfold ProstDecodeErr0Own
  refine reaches_sep_exists (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
    ProstDecodeErrorInnerOwn m.Block boxPtr kb 0 [])
    (by sep_frame; exact Entails.rfl) fun kindBytes => ?_
  refine reaches_sep_pure (ProstKindNonOwning kindBytes)
    (by sep_frame; exact Entails.rfl) fun hkind => ?_
  let entry : ProstStackEntry :=
    { msgPtr := msgPtr, msgLen := 19#64, fieldPtr := fieldPtr, fieldLen := fieldLen }
  have hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk MAX_MALLOC_REQ
    simp only [List.length_nil, Nat.lt_irrefl, ite_false]; exact ⟨by decide, hpa128, hsa128⟩
  have hpure_push : r.x0 = st.spF + 0x1b0#64 ∧ r.x1 = entry.msgPtr ∧ r.x2 = entry.msgLen ∧
      r.x3 = entry.fieldPtr ∧ r.x4 = entry.fieldLen ∧
      ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa :=
    ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩
  have hr_sp : r = { r with x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hsp_r; subst hx29_r hsp_r; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗ ptsToU64 (st.spF + 0x1b0#64) .full boxPtr ∗
      ProstDecodeErrorInnerOwn m.Block boxPtr kindBytes 0 [] ∗ m.Heap pa sa ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
      ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x1b8#64) 56 ∗
      ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_sp)]; sep_frame) ?_
  sym_call (st.hwire.prost_err_push_ok (st.spF + 0x1b0#64) .full boxPtr kindBytes 0 [] entry pa sa)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  sym_steps
  have hp_nz := prostDecodeErrorInner_peek_nz m.Block boxPtr kindBytes 4 [entry]
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := boxPtr)
    (cap := 4) (es := [entry]) hkind (by decide)
  have hcap_eq : DefsSpecsWire.prostPushCapAfter 0 0 = 4 := by decide
  have hpa_eq : DefsSpecsWire.prostPushPhysAfter 0 0 pa = pa - mallocPhysCost 128 := by
    unfold DefsSpecsWire.prostPushPhysAfter DefsSpecsWire.prostGrowPhysAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact congrArg (fun n => pa - mallocPhysCost n) (by decide)
  have hsa_eq : DefsSpecsWire.prostPushSlotsAfter 0 0 sa = sa - mallocSlotsCost 128 := by
    unfold DefsSpecsWire.prostPushSlotsAfter DefsSpecsWire.prostGrowSlotsAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact congrArg (fun n => sa - mallocSlotsCost n) (by decide)
  rw [hcap_eq, hpa_eq, hsa_eq]
  refine reaches_sep_pure (boxPtr ≠ 0#64)
    (by sep_rw [hp_nz]; sep_frame; exact Entails.rfl) fun hbox_nz => ?_
  refine reaches_forget_any (st.spF + 0x1b0#64) (leBytes64 boxPtr) 8 (by simp [leBytes64])
    (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  have hu72 : (ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x1b0#64) 8 ∗
      ptsToUninit (st.spF + 0x1b8#64) 56) = ptsToUninit (st.spF + 0x1a8#64) 72 := by
    have h1 := (ptsToUninit_add (addr := st.spF + 0x1b0#64) (m := 8) (n := 56) (by decide)).symm
    rw [show (st.spF + 0x1b0#64) + 8#64 = st.spF + 0x1b8#64 by bv_omega] at h1
    have h2 := (ptsToUninit_add (addr := st.spF + 0x1a8#64) (m := 8) (n := 64) (by decide)).symm
    rw [show (st.spF + 0x1a8#64) + 8#64 = st.spF + 0x1b0#64 by bv_omega] at h2
    rw [h1, h2]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn _ ∗ (StackBelow st.spF st.subStack ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
      ptsToUninit (st.spF + 0x1a8#64) 72 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
      ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      m.Heap (pa - mallocPhysCost 128) (sa - mallocSlotsCost 128) ∗ st.Frame) by
      sep_rw [hp_box]; sep_rw [Entails.of_eq hu72]; sep_frame) ?_
  refine reaches_with_regs fun rNow hrNow => ?_
  have hx24_now : rNow.x24 = boxPtr := by rw [hrNow]
  have hs_post : PksmLoopRegs st.rb0 rNow st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
    pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hrNow]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hj := st.hjoin rNow (pa - mallocPhysCost 128) (sa - mallocSlotsCost 128)
    (PksmLoopRegs.toPostLoop hs_post) hpa_out hsa_out
  rw [hdec_none, hx24_now] at hj
  exact Reaches.mono_pre (by sep_frame) (hj (hx24_now ▸ hbox_nz) pCur)

theorem pksm_from_err_at_338 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (kindWord : BitVec 64) (kTag pa sa : Nat)
    (pCur : ProtoPreKeySignalMessage)
    (hkTag : kTag < 11) (hkindW : kindWord = speTagBaseWord + BitVec.ofNat 64 kTag)
    (hdec_none : decodeProto st.protoBs = none)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hpa_out : st.physOut ≤ pa - mallocPhysCost 72) (hsa_out : st.slotsOut ≤ sa - mallocSlotsCost 72)
    (hs : PksmLoopRegs st.rb0 r st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hx8 : r.x8 = kindWord) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x338#64)
      (ctx ∗ regsOwn r ∗ StackBelow st.spF st.subStack ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
        ptsToUninit (st.spF + 0x1a8#64) 72 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa sa ∗ st.Frame)
      st.finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv340 := st.hpl.no_veneers pksmTryFromAtom.id 0x340
  have hsn := (pksm_subStack_bounds m st.hsub).1
  have hsp_al := st.hsp_al
  have hoff := pksm_spF_off_bounds st.hspF
  have h1b0_48 : (st.spF + 0x1b0#64).toNat + 48 ≤ 2 ^ 64 := hoff.2.2.2.2.2.2.1
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hu72 : ptsToUninit (st.spF + 0x1a8#64) 72 =
      (ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x1b0#64) 48 ∗
        ptsToUninit (st.spF + 0x1e0#64) 16) := by
    rw [ptsToUninit_add (addr := st.spF + 0x1a8#64) (m := 8) (n := 64) (by decide),
      show (st.spF + 0x1a8#64) + 8#64 = st.spF + 0x1b0#64 by bv_omega,
      ptsToUninit_add (addr := st.spF + 0x1b0#64) (m := 48) (n := 16) (by decide),
      show (st.spF + 0x1b0#64) + 48#64 = st.spF + 0x1e0#64 by bv_omega]
  rw [hu72]
  have hr_eq : r = { r with x8 := kindWord, x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx8 hx29_r hsp_r; subst hx8 hx29_r hsp_r; rfl
  sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]
  refine reaches_materialize_any (st.spF + 0x1b0#64) 48 (by sep_frame; exact Entails.rfl)
    fun bs48 hbs48 => ?_
  have htl8 : (bs48.take 8).length = 8 := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hpad40 : (bs48.drop 8).length = 40 := by rw [List.length_drop]; omega
  have hbs48_split : ptsTo (st.spF + 0x1b0#64) .full bs48 =
      (ptsTo (st.spF + 0x1b0#64) .full (bs48.take 8) ∗
       ptsTo (st.spF + 0x1b8#64) .full (bs48.drop 8)) := by
    conv => lhs; rw [(List.take_append_drop 8 bs48).symm]
    rw [ptsTo_append (by rw [htl8]; omega), htl8,
      show (st.spF + 0x1b0#64) + 8#64 = st.spF + 0x1b8#64 by bv_omega]
  rw [hbs48_split]
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x8 := kindWord, x29 := st.spF + 0x200#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗
      ptsTo (st.spF + 0x1b0#64) .full (bs48.take 8) ∗ ptsTo (st.spF + 0x1b8#64) .full (bs48.drop 8) ∗
      ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x1e0#64) 16 ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
      ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      m.Heap pa sa ∗ st.Frame by sep_frame) ?_
  sym_steps
  rw [hoff.2.1]
  have hmerge48 : (ptsTo (st.spF + 0x1b0#64) .full (leBytes64 kindWord) ∗
      ptsTo (st.spF + 0x1b8#64) .full (bs48.drop 8)) =
      ptsTo (st.spF + 0x1b0#64) .full (leBytes64 kindWord ++ bs48.drop 8) := by
    have hl8 : (leBytes64 kindWord).length = 8 := by simp [leBytes64]
    have h := (ptsTo_append (addr := st.spF + 0x1b0#64) (dq := .full)
      (bs1 := leBytes64 kindWord) (bs2 := bs48.drop 8) (by rw [hl8, hpad40]; decide)).symm
    rw [hl8, show (st.spF + 0x1b0#64) + 8#64 = st.spF + 0x1b8#64 by bv_omega] at h; exact h
  sep_rw [Entails.of_eq hmerge48]
  have hkind := prostKindNonOwning_of_word (bs48.drop 8) hpad40 hkTag hkindW
  sym_call (st.hwire.prost_err_from_ok (st.spF + 0x1b0#64) .full (leBytes64 kindWord ++ bs48.drop 8) pa sa)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  refine reaches_forget_any (st.spF + 0x1b0#64) (leBytes64 kindWord ++ bs48.drop 8) 48 hkind.1
    (by rw [hrCall]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow st.spF st.subStack ∗
      ptsToUninit (st.spF + 0x1a8#64) 72 ∗
      ProstDecodeErrorInnerOwn m.Block rCall.x0 (leBytes64 kindWord ++ bs48.drop 8) 0 [] ∗
      PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ PksmProtoFieldsOwn m.Block st.spF pCur ∗
      ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗ st.Frame by
      rw [hrCall, hu72]; sep_frame) ?_
  sym_steps
  refine reaches_with_regs fun rEnd hrEnd => ?_
  have hx24_end : rEnd.x24 = rCall.x0 := by rw [hrEnd]
  have hp_nz := prostDecodeErrorInner_peek_nz m.Block rCall.x0
    (leBytes64 kindWord ++ bs48.drop 8) 0 []
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block)
    (boxPtr := rCall.x0) (cap := 0) (es := []) hkind (by decide)
  refine reaches_sep_pure (rCall.x0 ≠ 0#64)
    (by sep_rw [hp_nz]; sep_frame; exact Entails.rfl) fun hbox_nz => ?_
  have hs_post : PksmLoopRegs st.rb0 rEnd st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
    pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have hj := st.hjoin rEnd (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)
    (PksmLoopRegs.toPostLoop hs_post) hpa_out hsa_out
  rw [hdec_none, hx24_end] at hj
  exact Reaches.mono_pre (by sep_rw [hp_box]; sep_frame) (hj (hx24_end ▸ hbox_nz) pCur)

theorem pksm_skip_field_at_2dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (r : MachineRegs) (tag : Nat) (wt : WireType)
    (pCur : ProtoPreKeySignalMessage) (s : st.L.ops.State) (rest : List (BitVec 8))
    (htag29 : tag < 2 ^ 29) (htag_hi : 9 ≤ tag)
    (hx1 : r.x1.truncate 32 = BitVec.ofNat 32 tag)
    (hinv : PksmTagStepInv st r tag wt pCur s rest) :
    Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x2dc#64)
      (PksmTagPre st r pCur s rest) st.finalPost := by
  obtain ⟨hrest_lt, hrest_le, hrest_drop, hp_bnd, hmf_eq, hs_inv, hs, hx0⟩ := hinv
  have hcode : ctx ⊢ CodeAtomLoaded pksmTryFromAtom pl :=
    Entails.trans st.hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hv2e4 := st.hpl.no_veneers pksmTryFromAtom.id 0x2e4
  have hsn : st.subStack ≤ st.subStack := Nat.le_refl _
  have hsp_al := st.hsp_al
  have hpbs32 : st.protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt st.hpbs_bs st.hbs32
  have hoff := pksm_spF_off_bounds st.hspF
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have htag_eq : mergeProtoField pCur tag wt rest =
      (skipField (2 * rest.length + 2) recursionLimit tag wt rest).map (fun nb => (pCur, nb)) := by
    obtain ⟨k, rfl⟩ : ∃ k, tag = k + 9 := ⟨tag - 9, by omega⟩; rfl
  rw [htag_eq] at hmf_eq
  have hr_eq : r = { r with x29 := st.spF + 0x200#64, sp := st.spF } := by
    cases r; dsimp at hx29_r hsp_r; subst hx29_r hsp_r; rfl
  unfold PksmTagPre
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with x29 := st.spF + 0x200#64, sp := st.spF } ∗
      StackBelow st.spF st.subStack ∗ PksmCalleeSavedArea st.spF st.rb0 ∗
      ptsToUninit st.spF 280 ∗ PksmProtoFieldsL st.L st.spF s pCur ∗
      ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗
      ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
        (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - rest.length)) rest ∗
      ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps
  rw [hoff.1]
  have hpure_skip : r.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
      r.x1.truncate 32 = BitVec.ofNat 32 tag ∧ st.spF + 0x1a8#64 = st.spF + 0x1a8#64 ∧
      (0x64#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 recursionLimit ∧
      tag < 2 ^ 29 ∧ rest.length < st.curLen ∧ rest.length ≤ st.protoBs.length ∧
      rest = st.protoBs.drop (st.protoBs.length - rest.length) ∧
      st.protoBs.length < 2 ^ 32 ∧ st.protoPtr.toNat + st.protoBs.length ≤ 2 ^ 64 ∧
      st.L.ops.Inv s st.curLen :=
    ⟨hx0, hx1, rfl, rfl, htag29, hrest_lt, hrest_le, hrest_drop, hpbs32, st.hslice_bd, hs_inv⟩
  sym_call (st.L.skip_field_ok wt tag (st.spF + 0x1a8#64) (st.spF + 0x118#64)
    st.protoPtr st.dqSlice st.protoBs rest st.curLen s)
  have hcs : CalleeSavedPreserved _ _ := ‹_›
  refine reaches_with_regs fun rCall hrCall => ?_
  cases hsk : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
  | some nextBs =>
    dsimp only; rw [hsk] at hmf_eq; dsimp only [Option.map] at hmf_eq
    refine reaches_sep_pure
      (rCall.x0 = 0#64 ∧ nextBs.length ≤ st.protoBs.length ∧
       nextBs = st.protoBs.drop (st.protoBs.length - nextBs.length))
      (by rw [hrCall]; dsimp only; sep_frame; exact Entails.rfl)
      fun ⟨hr0, hnb_le, hnb_drop⟩ => ?_
    have hnb_lt : nextBs.length < st.curLen :=
      Nat.lt_of_le_of_lt (skipField_some_suffix _ _ _ _ _ _ hsk).1 hrest_lt
    have hdec_inv : decodeProtoLoop nextBs.length pCur nextBs = decodeProto st.protoBs :=
      (pksm_decodeLoop_fuel_irrel nextBs.length (st.curLen - 1) pCur nextBs
        (Nat.le_refl _) (by omega)).trans hmf_eq
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow st.spF st.subStack ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        PksmProtoFieldsL st.L st.spF s pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗
        ProstBufCursorOwn (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          (st.protoPtr + BitVec.ofNat 64 (st.protoBs.length - nextBs.length)) nextBs ∗
        ptsTo st.protoPtr st.dqSlice st.protoBs ∗ st.L.ops.LoopHeap s ∗ st.Frame by
        rw [hrCall]; sep_frame) ?_
    sym_branch hbr
    · have hs_post : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact Reaches.mono_pre (by sep_frame)
        (st.hcont rCall pCur s nextBs hnb_lt hnb_le hnb_drop hp_bnd hdec_inv
          (st.L.inv_shrink hs_inv (by omega)) hs_post)
    · exfalso; simp [hr0] at hbr
  | none =>
    dsimp only; rw [hsk] at hmf_eq; dsimp only [Option.map] at hmf_eq
    refine reaches_sep_exists (fun pa' : Nat => ∃ₛ sa' : Nat,
      ⌜rCall.x0 ≠ 0#64 ∧ st.physOut ≤ pa' ∧ st.slotsOut ≤ sa'⌝ ∗
      ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa' sa')
      (by rw [hrCall]; sep_frame; exact Entails.rfl) fun pa' => ?_
    refine reaches_sep_exists (fun sa' : Nat =>
      ⌜rCall.x0 ≠ 0#64 ∧ st.physOut ≤ pa' ∧ st.slotsOut ≤ sa'⌝ ∗
      ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa' sa')
      (by sep_frame; exact Entails.rfl) fun sa' => ?_
    refine reaches_sep_pure (rCall.x0 ≠ 0#64 ∧ st.physOut ≤ pa' ∧ st.slotsOut ≤ sa')
      (by sep_frame; exact Entails.rfl) fun ⟨hr0_nz, hpa_out, hsa_out⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rCall ∗ StackBelow st.spF st.subStack ∗
        ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
        ptsToUninit (st.spF + 0x118#64) 16 ∗ ProstDecodeErr0Own m.Block rCall.x0 ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        PksmProtoFieldsOwn m.Block st.spF pCur ∗ ptsToUninit (st.spF + 0x1b0#64) 64 ∗
        ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
        m.Heap pa' sa' ∗ st.Frame by
        rw [← hrCall]; sep_rw [pksmProtoFieldsL_to_own st.L st.spF s pCur]; sep_frame) ?_
    sym_branch hbr
    · exfalso; simp [hr0_nz] at hbr
    · sym_steps
      refine reaches_with_regs fun rEnd hrEnd => ?_
      have hx24_end : rEnd.x24 = rCall.x0 := by rw [hrEnd]
      refine reaches_forget_any (st.spF + 0x1a8#64) (leBytes64 (st.spF + 0x118#64)) 8
        (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      have hu72 : (ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x1b0#64) 64) =
          ptsToUninit (st.spF + 0x1a8#64) 72 := by
        have h := (ptsToUninit_add (addr := st.spF + 0x1a8#64) (m := 8) (n := 64) (by decide)).symm
        rw [show (st.spF + 0x1a8#64) + 8#64 = st.spF + 0x1b0#64 by bv_omega] at h; exact h
      have hp_box := prostDecodeErrorBox4_of_err0 m.Block rCall.x0
      have hs_post : PksmLoopRegs st.rb0 rEnd st.spF st.sretPtr st.slicePtr st.bsLen st.verByte :=
        pksmLoopRegs_after_sym_call hs hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          (by rw [hrEnd, hrCall]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hj := st.hjoin rEnd pa' sa' (PksmLoopRegs.toPostLoop hs_post) hpa_out hsa_out
      rw [← hmf_eq, hx24_end] at hj
      exact Reaches.mono_pre (by sep_rw [hp_box]; sep_rw [Entails.of_eq hu72]; sep_frame)
        (hj (hx24_end ▸ hr0_nz) pCur)

/-! ## 2. Generic `int32::merge` & `bytes::merge` Call-Site Continuations -/

theorem reaches_optU32_none {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (slot : BitVec 64) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ OptU32WordAt slot .full none ∗ F)
    (hk : ∀ pad4 : List (BitVec 8), slot.toNat + 8 ≤ 2 ^ 64 → pad4.length = 4 →
      Reaches onExit pc (ptsToU32 slot .full 0#32 ∗ ptsTo (slot + 4#64) .full pad4 ∗ F) post) :
    Reaches onExit pc P post := by
  dsimp only [OptU32WordAt] at hextract
  refine Reaches.mono_pre hextract ?_
  refine reaches_sep_exists (F := F) (fun pad : List (BitVec 8) =>
    ⌜slot.toNat + 8 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
    ptsToU32 slot .full 0#32 ∗ ptsTo (slot + 4#64) .full pad)
    (by sep_frame) fun pad4 => ?_
  exact reaches_sep_pure (F := ptsToU32 slot .full 0#32 ∗ ptsTo (slot + 4#64) .full pad4 ∗ F)
    (slot.toNat + 8 ≤ 2 ^ 64 ∧ pad4.length = 4) (by sep_frame) fun ⟨hb, hl⟩ => hk pad4 hb hl

theorem reaches_optU32_some {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P F : SepProp} (slot : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hextract : P ⊢ OptU32WordAt slot .full (some v) ∗ F)
    (hk : slot.toNat + 8 ≤ 2 ^ 64 →
      Reaches onExit pc (ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v ∗ F) post) :
    Reaches onExit pc P post := by
  dsimp only [OptU32WordAt] at hextract
  refine Reaches.mono_pre hextract ?_
  exact reaches_sep_pure (F := ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v ∗ F)
    (slot.toNat + 8 ≤ 2 ^ 64) (by sep_frame) hk

theorem pksm_int32_call_pure {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) {r1 : MachineRegs} {wt : WireType} {valPtr : BitVec 64}
    {s : st.L.ops.State} {rest : List (BitVec 8)}
    (hx0_1 : r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1_1 : r1.x1 = valPtr) (hx2_1 : r1.x2 = st.spF + 0x1a8#64)
    (hval4 : valPtr.toNat + 4 ≤ 2 ^ 64)
    (hrest_lt : rest.length < st.curLen) (hrest_le : rest.length ≤ st.protoBs.length)
    (hrest_drop : rest = st.protoBs.drop (st.protoBs.length - rest.length))
    (hs_inv : st.L.ops.Inv s st.curLen) :
    r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
    r1.x1 = valPtr ∧ r1.x2 = st.spF + 0x1a8#64 ∧ valPtr.toNat + 4 ≤ 2 ^ 64 ∧
    rest.length < st.curLen ∧ rest.length ≤ st.protoBs.length ∧
    rest = st.protoBs.drop (st.protoBs.length - rest.length) ∧
    st.protoBs.length < 2 ^ 32 ∧ st.protoPtr.toNat + st.protoBs.length ≤ 2 ^ 64 ∧
    st.L.ops.Inv s st.curLen :=
  ⟨hx0_1, hx1_1, hx2_1, hval4, hrest_lt, hrest_le, hrest_drop,
    Nat.lt_of_le_of_lt st.hpbs_bs st.hbs32, st.hslice_bd, hs_inv⟩

theorem pksm_bytes_call_pure {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) {r1 : MachineRegs} {wt : WireType} {slot : BitVec 64}
    {s : st.L.ops.State} {rest : List (BitVec 8)}
    (hx0_1 : r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx1_1 : r1.x1 = slot) (hx2_1 : r1.x2 = st.spF + 0x1a8#64)
    (hrest_lt : rest.length < st.curLen) (hrest_le : rest.length ≤ st.protoBs.length)
    (hrest_drop : rest = st.protoBs.drop (st.protoBs.length - rest.length))
    (hs_inv : st.L.ops.Inv s st.curLen) :
    r1.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧
    r1.x1 = slot ∧ r1.x2 = st.spF + 0x1a8#64 ∧
    rest.length < st.curLen ∧ rest.length ≤ st.protoBs.length ∧
    rest = st.protoBs.drop (st.protoBs.length - rest.length) ∧
    st.protoBs.length ≤ st.bsLen ∧ st.bsLen < 2 ^ 32 ∧
    st.protoPtr.toNat + st.protoBs.length ≤ 2 ^ 64 ∧
    st.L.ops.Inv s st.curLen :=
  ⟨hx0_1, hx1_1, hx2_1, hrest_lt, hrest_le, hrest_drop,
    st.hpbs_bs, st.hbs32, st.hslice_bd, hs_inv⟩

theorem pksm_int32_merge_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (postPc slot valPtr : BitVec 64) (oldVal : BitVec 32)
    (RestFields : SepProp) (pUpd : BitVec 32 → ProtoPreKeySignalMessage)
    (rDummy rCall : MachineRegs) (wt : WireType) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hslot8 : slot.toNat + 8 ≤ 2 ^ 64) (hslot_add4 : slot + 4#64 = valPtr)
    (hpack : ∀ v, (OptU32WordAt slot .full (some v) ∗ RestFields) ⊢
      PksmProtoFieldsL st.L st.spF s (pUpd v))
    (hbnd_upd : ∀ v, PksmFieldsBounded st.bsLen (pUpd v))
    (hrest_lt : rest.length < st.curLen)
    (hmf_eq : (match mergeUint32 wt rest with
               | none => none
               | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs)
    (hs_inv : st.L.ops.Inv s st.curLen)
    (hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hok_br : ∀ (v : BitVec 32) (nextBs : List (BitVec 8)),
      rCall.x0 = 0#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0e8#64)
        (PksmTagPre st rCall (pUpd v) s nextBs) st.finalPost →
      Reaches onExit postPc (PksmTagPre st rCall (pUpd v) s nextBs) st.finalPost)
    (herr_br : ∀ (bs8 : List (BitVec 8)) (pa' sa' : Nat),
      rCall.x0 ≠ 0#64 → bs8.length = 8 → decodeProto st.protoBs = none →
      mallocPhysCost 128 ≤ pa' → mallocSlotsCost 128 ≤ sa' →
      st.physOut ≤ pa' - mallocPhysCost 128 → st.slotsOut ≤ sa' - mallocSlotsCost 128 →
      Reaches onExit postPc
        (ctx ∗ regsOwn { rCall with x29 := st.spF + 0x200#64, sp := st.spF } ∗
          StackBelow st.spF st.subStack ∗
          ptsTo (st.spF + 0x1b0#64) .full bs8 ∗ ptsToUninit (st.spF + 0x1b8#64) 56 ∗
          ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x118#64) 16 ∗
          ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ProstDecodeErr0Own m.Block rCall.x0 ∗
          PksmProtoFieldsOwn m.Block st.spF (pUpd oldVal) ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa' sa' ∗ st.Frame)
        st.finalPost) :
    Reaches onExit postPc
      (ctx ∗ regsOwn rCall ∗ StackBelow st.spF st.subStack ∗
        (deserSubInt32MergeSpec st.L.ops st.subStack st.physOut st.slotsOut
          wt valPtr (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          st.protoPtr st.dqSlice oldVal st.protoBs rest st.curLen s).post rDummy rCall ∗
        ptsToU32 slot .full 1#32 ∗ RestFields ∗
        PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame)
      st.finalPost := by
  unfold deserSubInt32MergeSpec; dsimp only
  cases hm : mergeUint32 wt rest with
  | some pair =>
    rcases pair with ⟨v, nextBs⟩; dsimp only; rw [hm] at hmf_eq
    refine reaches_sep_pure
      (rCall.x0 = 0#64 ∧ nextBs.length ≤ st.protoBs.length ∧
       nextBs = st.protoBs.drop (st.protoBs.length - nextBs.length))
      (by sep_frame; exact Entails.rfl)
      fun ⟨hr0, hnb_le, hnb_drop⟩ => ?_
    have hnb_lt : nextBs.length < st.curLen :=
      Nat.lt_of_le_of_lt (mergeUint32_some_suffix hm).1 hrest_lt
    have hdec_inv : decodeProtoLoop nextBs.length (pUpd v) nextBs = decodeProto st.protoBs :=
      (pksm_decodeLoop_fuel_irrel nextBs.length (st.curLen - 1) _ nextBs
        (Nat.le_refl _) (by omega)).trans hmf_eq
    have hp_opt := pack_optU32_some (slot := slot) v hslot8
    rw [hslot_add4] at hp_opt
    have hgo : Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0e8#64)
        (PksmTagPre st rCall (pUpd v) s nextBs) st.finalPost :=
      Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
        (st.hcont rCall (pUpd v) s nextBs hnb_lt hnb_le hnb_drop
          (hbnd_upd v) hdec_inv (st.L.inv_shrink hs_inv (by omega)) hs_call)
    exact Reaches.mono_pre
      (by unfold PksmTagPre; sep_rw [hp_opt]; sep_rw [hpack v]; sep_frame)
      (hok_br v nextBs hr0 hgo)
  | none =>
    dsimp only; rw [hm] at hmf_eq
    refine reaches_sep_exists (fun pa' : Nat => ∃ₛ sa' : Nat,
      ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
        st.physOut ≤ pa' - mallocPhysCost 128 ∧ st.slotsOut ≤ sa' - mallocSlotsCost 128⌝ ∗
      ptsToU32 valPtr .full oldVal ∗ ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa' sa')
      (by sep_frame; exact Entails.rfl) fun pa' => ?_
    refine reaches_sep_exists (fun sa' : Nat =>
      ⌜mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
        st.physOut ≤ pa' - mallocPhysCost 128 ∧ st.slotsOut ≤ sa' - mallocSlotsCost 128⌝ ∗
      ptsToU32 valPtr .full oldVal ∗ ptsToU64 (st.spF + 0x1a8#64) .full (st.spF + 0x118#64) ∗
      ptsToUninit (st.spF + 0x118#64) 16 ∗ ptsTo st.protoPtr st.dqSlice st.protoBs ∗
      ProstDecodeErr0Own m.Block rCall.x0 ∗ m.Heap pa' sa')
      (by sep_frame; exact Entails.rfl) fun sa' => ?_
    refine reaches_sep_pure
      (mallocPhysCost 128 ≤ pa' ∧ mallocSlotsCost 128 ≤ sa' ∧
        st.physOut ≤ pa' - mallocPhysCost 128 ∧ st.slotsOut ≤ sa' - mallocSlotsCost 128)
      (by sep_frame; exact Entails.rfl) fun ⟨hpa128, hsa128, hpa_out, hsa_out⟩ => ?_
    refine reaches_err0_nz rCall.x0 (by sep_frame; exact Entails.rfl) fun hr0_nz => ?_
    refine reaches_forget_any (st.spF + 0x1a8#64) (leBytes64 (st.spF + 0x118#64)) 8
      (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    have hu64 : ptsToUninit (st.spF + 0x1b0#64) 64 =
        (ptsToUninit (st.spF + 0x1b0#64) 8 ∗ ptsToUninit (st.spF + 0x1b8#64) 56) := by
      rw [ptsToUninit_add (addr := st.spF + 0x1b0#64) (m := 8) (n := 56) (by decide),
        show (st.spF + 0x1b0#64) + 8#64 = st.spF + 0x1b8#64 by bv_omega]
    sep_rw [Entails.of_eq hu64]
    refine reaches_materialize_any (st.spF + 0x1b0#64) 8 (by sep_frame; exact Entails.rfl)
      fun bs8 hbs8 => ?_
    have hx29_c := hs_call.2.1; have hsp_c := hs_call.1
    have hrCall_eq : rCall = { rCall with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases rCall; dsimp at hx29_c hsp_c; subst hx29_c hsp_c; rfl
    have hp_opt := pack_optU32_some (slot := slot) oldVal hslot8
    rw [hslot_add4] at hp_opt
    exact Reaches.mono_pre
      (by sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]
          sep_rw [hp_opt]
          sep_rw [Entails.trans (hpack oldVal) (pksmProtoFieldsL_to_own st.L st.spF s (pUpd oldVal))]
          sep_frame)
      (herr_br bs8 pa' sa' hr0_nz hbs8 hmf_eq.symm hpa128 hsa128 hpa_out hsa_out)

theorem pksm_bytes_merge_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (st : PksmTagStep ctx m) (idx : Fin 4) (postPc slot : BitVec 64) (oldBs : List (BitVec 8))
    (RestFields : st.L.ops.State → SepProp) (pUpd : List (BitVec 8) → ProtoPreKeySignalMessage)
    (rDummy rCall : MachineRegs) (wt : WireType) (s : st.L.ops.State) (rest : List (BitVec 8))
    (hpack : ∀ s' v, (st.L.ops.OptVecSlot idx s' slot (some v) ∗ RestFields s') ⊢
      PksmProtoFieldsL st.L st.spF s' (pUpd v))
    (hrest_eq : ∀ s',
      (∀ j : Fin 4, j ≠ idx → ∀ sl o, st.L.ops.OptVecSlot j s sl o = st.L.ops.OptVecSlot j s' sl o) →
      RestFields s = RestFields s')
    (hrest_to_own : ∀ v, (OptVecU8Own m.Block slot .full (some v) ∗ RestFields s) ⊢
      PksmProtoFieldsOwn m.Block st.spF (pUpd v))
    (hbnd_upd : ∀ v, v.length ≤ st.bsLen → PksmFieldsBounded st.bsLen (pUpd v))
    (hrest_lt : rest.length < st.curLen) (hrest_le : rest.length ≤ st.protoBs.length)
    (hmf_eq : (match mergeBytes wt rest with
               | none => none
               | some (v, nb) => decodeProtoLoop (st.curLen - 1) (pUpd v) nb) = decodeProto st.protoBs)
    (hs_call : PksmLoopRegs st.rb0 rCall st.spF st.sretPtr st.slicePtr st.bsLen st.verByte)
    (hok_br : ∀ (valBs nextBs : List (BitVec 8)) (s' : st.L.ops.State),
      rCall.x0 = 0#64 →
      Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0e8#64)
        (PksmTagPre st rCall (pUpd valBs) s' nextBs) st.finalPost →
      Reaches onExit postPc (PksmTagPre st rCall (pUpd valBs) s' nextBs) st.finalPost)
    (herr_br : ∀ (bs8 : List (BitVec 8)) (pa' sa' : Nat),
      rCall.x0 ≠ 0#64 → bs8.length = 8 → decodeProto st.protoBs = none →
      mallocPhysCost 128 ≤ pa' → mallocSlotsCost 128 ≤ sa' →
      st.physOut ≤ pa' - mallocPhysCost 128 → st.slotsOut ≤ sa' - mallocSlotsCost 128 →
      Reaches onExit postPc
        (ctx ∗ regsOwn { rCall with x29 := st.spF + 0x200#64, sp := st.spF } ∗
          StackBelow st.spF st.subStack ∗
          ptsTo (st.spF + 0x1b0#64) .full bs8 ∗ ptsToUninit (st.spF + 0x1b8#64) 56 ∗
          ptsToUninit (st.spF + 0x1a8#64) 8 ∗ ptsToUninit (st.spF + 0x118#64) 16 ∗
          ptsToUninit (st.spF + 0x1f8#64) 8 ∗ ProstDecodeErr0Own m.Block rCall.x0 ∗
          PksmProtoFieldsOwn m.Block st.spF (pUpd oldBs) ∗
          PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
          ptsTo st.protoPtr st.dqSlice st.protoBs ∗ m.Heap pa' sa' ∗ st.Frame)
        st.finalPost) :
    Reaches onExit postPc
      (ctx ∗ regsOwn rCall ∗ StackBelow st.spF st.subStack ∗
        (deserSubBytesMergeVecSpec st.L.ops st.bsLen st.subStack st.physOut st.slotsOut
          idx wt slot (st.spF + 0x1a8#64) (st.spF + 0x118#64)
          st.protoPtr st.dqSlice oldBs st.protoBs rest st.curLen s).post rDummy rCall ∗
        RestFields s ∗ PksmCalleeSavedArea st.spF st.rb0 ∗ ptsToUninit st.spF 280 ∗
        ptsToUninit (st.spF + 0x1b0#64) 64 ∗ ptsToUninit (st.spF + 0x1f8#64) 8 ∗ st.Frame)
      st.finalPost := by
  unfold deserSubBytesMergeVecSpec; dsimp only
  cases hm : mergeBytes wt rest with
  | some pair =>
    rcases pair with ⟨valBs, nextBs⟩; dsimp only; rw [hm] at hmf_eq
    refine reaches_deser_bytes_merge_some st.L idx s rCall.x0 slot (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice valBs st.protoBs nextBs
      (by sep_frame; exact Entails.rfl)
      fun s' hr0 hs'_inv hoth hnb_le hnb_drop => ?_
    have hnb_lt : nextBs.length < st.curLen :=
      Nat.lt_of_le_of_lt (mergeBytes_some_suffix hm).2.1 hrest_lt
    have hval_le : valBs.length ≤ st.bsLen :=
      Nat.le_trans (mergeBytes_some_suffix hm).1 (Nat.le_trans hrest_le st.hpbs_bs)
    have hdec_inv : decodeProtoLoop nextBs.length (pUpd valBs) nextBs = decodeProto st.protoBs :=
      (pksm_decodeLoop_fuel_irrel nextBs.length (st.curLen - 1) _ nextBs
        (Nat.le_refl _) (by omega)).trans hmf_eq
    have hgo : Reaches onExit (pl.atomAddr pksmTryFromAtom.id + 0x0e8#64)
        (PksmTagPre st rCall (pUpd valBs) s' nextBs) st.finalPost :=
      Reaches.mono_pre (by unfold PksmTagPre; sep_frame)
        (st.hcont rCall (pUpd valBs) s' nextBs hnb_lt hnb_le hnb_drop
          (hbnd_upd valBs hval_le) hdec_inv hs'_inv hs_call)
    exact Reaches.mono_pre
      (by unfold PksmTagPre
          sep_rw [st.L.vecSlot_to_opt_some idx s' slot valBs]
          rw [hrest_eq s' hoth]
          sep_rw [hpack s' valBs]; sep_frame)
      (hok_br valBs nextBs s' hr0 hgo)
  | none =>
    dsimp only; rw [hm] at hmf_eq
    refine reaches_deser_bytes_merge_none rCall.x0 slot (st.spF + 0x1a8#64)
      (st.spF + 0x118#64) st.protoPtr st.dqSlice st.physOut st.slotsOut oldBs st.protoBs
      (by sep_frame; exact Entails.rfl)
      fun pa' sa' hpa128 hsa128 hpa' hsa' hr0_nz => ?_
    refine reaches_forget_any (st.spF + 0x1a8#64) (leBytes64 (st.spF + 0x118#64)) 8
      (by simp [leBytes64]) (by dsimp [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    have hu64 : ptsToUninit (st.spF + 0x1b0#64) 64 =
        (ptsToUninit (st.spF + 0x1b0#64) 8 ∗ ptsToUninit (st.spF + 0x1b8#64) 56) := by
      rw [ptsToUninit_add (addr := st.spF + 0x1b0#64) (m := 8) (n := 56) (by decide),
        show (st.spF + 0x1b0#64) + 8#64 = st.spF + 0x1b8#64 by bv_omega]
    sep_rw [Entails.of_eq hu64]
    refine reaches_materialize_any (st.spF + 0x1b0#64) 8 (by sep_frame; exact Entails.rfl)
      fun bs8 hbs8 => ?_
    have hx29_c := hs_call.2.1; have hsp_c := hs_call.1
    have hrCall_eq : rCall = { rCall with x29 := st.spF + 0x200#64, sp := st.spF } := by
      cases rCall; dsimp at hx29_c hsp_c; subst hx29_c hsp_c; rfl
    exact Reaches.mono_pre
      (by sep_rw [Entails.of_eq (congrArg regsOwn hrCall_eq)]
          sep_rw [show RustVecU8Own m.Block slot .full oldBs ⊢
            OptVecU8Own m.Block slot .full (some oldBs) from Entails.rfl]
          sep_rw [hrest_to_own oldBs]; sep_frame)
      (herr_br bs8 pa' sa' hr0_nz hbs8 hmf_eq.symm hpa128 hsa128 hpa' hsa')

end LibsignalBinary.Proofs.Protocol.CodecsPksm2d
