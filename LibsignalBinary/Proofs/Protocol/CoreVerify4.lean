/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsPreKey2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreVerify3a -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5IdentityKeyPairTryFromDecomp
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CoreVerify4a
import LibsignalBinary.Proofs.Common.IpmBalance
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `P002` `IdentityKeyPair::try_from` Unified ProofLib V5 Verification (`Protocol.CoreVerify4`)

Proves the backend-parametric `0-sorry` ProofLib V5 (`MidProg`) theorem
`identity_key_pair_try_from_gen_atom_ok` over
`GeneratedLean.VDec.ProtoV5IdentityKeyPairTryFromDecomp` (shared by both worst-case
`MallocngIface` here and `.gib2` pooled `Deser2State` in `Protocol.PoolAlloc4f4`) and exports
all `identity_key_pair_try_from_*` contracts in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ABI.V2 (
  AtomVeneersLoaded CallSig CallSpec FnSpecAt atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_ofAbiSpec
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey PublicKey SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes recursionLimit skipField)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open VerifiedLibraries.RustStd (rustDeallocSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore
  decodeErrorFromKindSym decodeErrorPushSym maxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  IdentityKeyAt IdentityKeyPairAt PrivateKeyAt PublicKeyAt
  ProstDecodeErrorBoxOwn ProstDecodeErrorInnerOwn ProstKindNonOwning ProstStackEntry
  RustVecU8Own SignalProtocolErrorOwn speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  DecodeVarintSlowPost MaxLogOffCtx ProtocolExtSpqr ProtocolExtWire SliceRefOwn
  decodeVarintSlowCallSpec invalidVarintKindWord
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (decodeIdentityKey)
open LibsignalBinary.Proofs.Protocol.CoreCurve (
  CurvePubKeyResultOwn publicKeyDeserializeSpec publicKeyTryFromSym public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueDecodeErrorAtom dropGlueDecodeErrorBoxSpec drop_glue_decode_error_box_atom_ok
  freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  bytesMergeStepPhys decodeVarintSliceAtom decodeVarintSliceSpec
  prostBytesMergeVecAtom prostBytesMergeVecSpec prostSkipFieldAtom prostSkipFieldSpec
  prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (
  DecodeVarintSlowOk decodeVarintSlowOk_of_spqr
)
open LibsignalBinary.Proofs.Protocol.CodecsProst (protocolProstPrimitives_ok)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey1 (FILE_CAP)
open LibsignalBinary.Proofs.Protocol.CodecsPreKey2 (
  bv64_ofNat_sub cursor_advance_bound cursor_chain_ptr
  decodeFieldsLoop_fuel_irrel decodeVarintAux_suffix decodeVarint_cons_bit7_false
  decodeVarint_none_of_varintSlow_none drop_chain
  mergeBytes_some_suffix prostBytesMergeStepPhys_le prostCost72_bounds
  prostDecodeErr0Own_to_box4 prostDecodeErrInner_to_box4 prostDecodeSubStack
  prostDecodeSubStack_bounds prostKindNonOwning_of_word prostLoopPhys prostLoopSlots
  prostLoop_le_budget prostPush0_facts ptsTo_split_at_drop ptsTo_split_last_at_m1
  signExtend32_ze64_bit31 signExtend64_bit63 skipField_some_suffix suffix_of_drop_k varintSlow_some_iff
)
open LibsignalBinary.Proofs.Protocol.CoreVerify3a (
  IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS IDKP_TRY_FROM_STACK
  IdentityKeyPairResultOwn identityKeyPairTryFromAtom
  identityKeyPairTryFromFixedSpec identityKeyPairTryFromSpec identityKeyPairTryFromSym
  dealloc_no_refund_in_runtime_ctx deserializePrivateKey idkp_spe_copy_pack ofNat64_eq_zero_iff
  tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (
  wt_ofNat64_trunc8 tag_ze64_trunc32 idkp_err_of_decode_none
)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_127AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_128AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_141AtomId
)
open ProofLib.V4 (AllocaId CallConv CallConvTable Val V4CallSpec V4Fn)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64Loc FrameChunksAbLayout arm64V4Arch
  aapcs64CallConv aapcs64Sret callConvToCallSig?
  frameChunksAb
)
open ProofLib.Arm64.V4.Bridges (
  callConvToCallSig?_aapcs64C callConvToCallSig?_aapcs64Sret mkV4GprSpec
)
open ProofLib.Core.V5 (MidBlockCtx MidFn MidProg midAllocaRes wpProgCall)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals
  abiCallOk_of_wpProgCall_sret_first arm64ProgLinked_empty arm64ProgLinked_add
  fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret
  mkV4SretSpec
)
open GeneratedLean.VDec.ProtoV5IdentityKeyPairTryFromDecomp (
  protoIdentityKeyPairTryFrom_cc protoIdentityKeyPairTryFrom_ccTable
  protoIdentityKeyPairTryFrom_hints protoIdentityKeyPairTryFrom_l2
  protoIdentityKeyPairTryFrom_lowerSoundWith
)

attribute [local irreducible]
  prostDecodeSubStack bytesMergeStepPhys decodeFieldsLoop skipField
  RustVecU8Own IdentityKeyPairResultOwn ProstDecodeErr0Own
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

/-! ## 1. Loop Backend Interface (Unifies Worst-Case & `.gib2` Pooled Decode Loops) -/

@[expose] def idkpErrHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physMin slotsMin : Nat) : SepProp :=
  ∃ₛ pa sa : Nat, ⌜physMin ≤ pa ∧ slotsMin ≤ sa⌝ ∗ m.Heap pa sa

@[expose] def idkpErrPushHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physMin slotsMin : Nat) : SepProp :=
  ∃ₛ pa sa : Nat,
    ⌜2200000 ≤ pa ∧ 36 ≤ sa ∧ physMin ≤ pa - 2200000 ∧ slotsMin ≤ sa - 36⌝ ∗ m.Heap pa sa

@[expose] def idkpVarintSliceSpec (block : BitVec 64 → Nat → SepProp)
    (heapOk heapErr : SepProp) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (cur : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0 = sretPtr ∧ rb.x1 = dataPtr ∧ rb.x2 = BitVec.ofNat 64 cur.length ∧
      (∃ hne : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne).getLsbD 7 = false) ∧
      cur.length ≤ FILE_CAP ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      dataPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo dataPtr dq cur ∗ heapOk
  post := fun _ _ =>
    ptsTo dataPtr dq cur ∗
    match decodeVarint cur with
    | some (val, rest) =>
      ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - rest.length)) ∗ heapOk
    | none =>
      ∃ₛ (errPtr : BitVec 64) (pad8 : List (BitVec 8)),
        ⌜pad8.length = 8⌝ ∗
        ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full errPtr ∗
        ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own block errPtr ∗ heapErr

@[expose] def idkpSkipFieldSpec (block : BitVec 64 → Nat → SepProp)
    (heapOk heapErr : SepProp) (wt : WireType) (tag : BitVec 32)
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (rest : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1.truncate 32 = tag ∧
      rb.x2 = bufPtrPtr ∧ rb.x3 = BitVec.ofNat 64 recursionLimit ∧
      rest.length ≤ FILE_CAP⌝ ∗
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗ ptsTo dataPtr dq rest ∗ heapOk
  post := fun _ rb' =>
    ptsTo dataPtr dq rest ∗
    match skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
    | some nextBs =>
      ⌜rb'.x0 = 0#64⌝ ∗
      ProstBufCursorOwn bufPtrPtr slicePtr
        (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗ heapOk
    | none =>
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ProstDecodeErr0Own block rb'.x0 ∗ heapErr

@[expose] def idkpBytesMergeSpec {S : Type} (Inv : S → Nat → Prop)
    (VecF VecO : S → BitVec 64 → List (BitVec 8) → SepProp) (Heap : S → SepProp)
    (block : BitVec 64 → Nat → SepProp) (heapErrPush : SepProp) (s : S)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs rest : List (BitVec 8)) (stk : Nat) : AbiSpec where
  stackNeed := stk
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
      rest.length ≤ FILE_CAP⌝ ∗
    VecF s vecPtr oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗
    ptsTo dataPtr dq rest ∗ Heap s
  post := fun _ rb' =>
    match mergeBytes wt rest with
    | some (valBs, nextBs) =>
      ∃ₛ s' : S,
        ⌜rb'.x0 = 0#64 ∧ Inv s' nextBs.length ∧ VecO s' = VecO s⌝ ∗
        VecF s' vecPtr valBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
        ptsTo dataPtr dq rest ∗ Heap s'
    | none =>
      RustVecU8Own block vecPtr .full oldBs ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
      ptsTo dataPtr dq rest ∗ ProstDecodeErr0Own block rb'.x0 ∗ heapErrPush

structure IdkpLoopBackend {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx] (m : MallocngIface onExit pl)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physMin slotsMin subStack : Nat) where
  S : Type
  IsInit : S → Prop
  Inv : S → Nat → Prop
  Vec1 : S → BitVec 64 → List (BitVec 8) → SepProp
  Vec2 : S → BitVec 64 → List (BitVec 8) → SepProp
  Heap : S → SepProp
  enter : m.Heap physAvail slotsAvail ⊢ ∃ₛ s : S, ⌜Inv s bs.length ∧ IsInit s⌝ ∗ Heap s
  init_vec1 : ∀ {s p}, IsInit s → p.toNat + 24 ≤ 2 ^ 64 →
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
    Vec1 s p []
  init_vec2 : ∀ {s p}, IsInit s → p.toNat + 24 ≤ 2 ^ 64 →
    (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
    Vec2 s p []
  vec1_to_own : ∀ s p v, Vec1 s p v ⊢ RustVecU8Own m.Block p .full v
  vec2_to_own : ∀ s p v, Vec2 s p v ⊢ RustVecU8Own m.Block p .full v
  inv_shrink : ∀ {s r1 r2}, Inv s r1 → r2 ≤ r1 → Inv s r2
  exit_ok : ∀ s rem, Inv s rem → Heap s ⊢ idkpErrHeap m physMin slotsMin
  exit_from : ∀ s rem, Inv s rem → 1 ≤ rem → Heap s ⊢ idkpErrPushHeap m physMin slotsMin
  varint_slice_ok : ∀ s cur sretPtr dataPtr, Inv s cur.length → 1 ≤ cur.length →
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (idkpVarintSliceSpec m.Block (Heap s) (idkpErrHeap m physMin slotsMin)
        sretPtr dataPtr dqSlice cur subStack)
  varint_slow_ok : ∀ s cur outerPtr sliceCellPtr dataPtr, Inv s cur.length → 1 ≤ cur.length →
    AbiCallOk onExit (pl.symAddr Placement.decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec subStack outerPtr sliceCellPtr dataPtr .full dqSlice cur
        (Heap s) (fun kb bp => ProstDecodeErrorInnerOwn m.Block bp kb 0 [] ∗
          idkpErrHeap m physMin slotsMin))
  skip_field_ok : ∀ s curLen wt tag bufPtrPtr slicePtr dataPtr rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostSkipFieldAtom.id) ctx
      (idkpSkipFieldSpec m.Block (Heap s) (idkpErrHeap m physMin slotsMin)
        wt tag bufPtrPtr slicePtr dataPtr dqSlice rest subStack)
  bytes_merge_1_ok : ∀ s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (idkpBytesMergeSpec Inv Vec1 Vec2 Heap m.Block (idkpErrPushHeap m physMin slotsMin)
        s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack)
  bytes_merge_2_ok : ∀ s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest,
    Inv s curLen → rest.length + 1 ≤ curLen →
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (idkpBytesMergeSpec Inv Vec2 Vec1 Heap m.Block (idkpErrPushHeap m physMin slotsMin)
        s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack)

/-! ## 2. Pure & Spatial Helpers -/

private def VecBufOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) : SepProp :=
  ptsTo ptr .full v ∗
  (if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)

private theorem vecBufOwn_split (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) :
    VecBufOwn block ptr cap v =
      (ptsTo ptr .full v ∗
       (if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)) := rfl

private theorem vecBufOwn_add_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (P : SepProp) : P ⊢ P ∗ VecBufOwn block ptr 0 [] := by
  dsimp only [VecBufOwn]; simp only [↓reduceIte, ptsTo_nil]; sep_perm

private theorem vecBufOwn_of_rustVec (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) (hle : v.length ≤ cap) :
    (if cap = 0 then emp else ptsTo ptr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap else emp)) ⊢
    VecBufOwn block ptr cap v := by
  dsimp only [VecBufOwn]
  by_cases hc : cap = 0
  · subst hc; have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; sep_perm
  · simp only [hc, ↓reduceIte]; exact Entails.rfl

private theorem vecBufOwn_clear (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    VecBufOwn block ptr cap v ⊢
      |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap) := by
  dsimp only [VecBufOwn]
  by_cases hc : cap = 0
  · subst hc; have hv : v = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)
    subst hv; simp only [↓reduceIte, ptsTo_nil]; exact Entails.trans (by sep_perm) (bupd_intro _)
  · simp only [hc, ↓reduceIte]
    have hm : (ptsToUninit ptr v.length ∗ ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length)) ⊢
        ptsToUninit ptr cap := by
      have hu := ptsToUninit_add (addr := ptr) (m := v.length) (n := cap - v.length) (by omega)
      rw [show v.length + (cap - v.length) = cap by omega] at hu; exact Entails.of_eq hu.symm
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr v))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    exact Entails.trans (by sep_perm) (sepConj_mono_left (block ptr cap) hm)

private theorem pubKeyDeser_exhaustive (bs : List (BitVec 8)) :
    PublicKey.deserialize bs = .error .noKeyTypeIdentifier ∨
    (∃ t, PublicKey.deserialize bs = .error (.badKeyType t)) ∨
    (∃ n, PublicKey.deserialize bs = .error (.badKeyLength n)) ∨
    (∃ pk, PublicKey.deserialize bs = .ok pk) := by
  unfold PublicKey.deserialize
  cases bs with
  | nil => exact Or.inl rfl
  | cons t rest =>
    dsimp only
    by_cases ht : t ≠ CryptoGames.LibsignalSession.djbType
    · simp [ht]
    · simp only [ht, ↓reduceIte]; by_cases h32 : 32 ≤ rest.length <;> simp [h32]

private theorem clampScalar_toList_split (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (CryptoGames.Ratchet.clampScalar ⟨bs, h32⟩).toList =
      [bs[0]'(by omega) &&& 0xf8#8] ++ (bs.drop 1).take 30 ++ [(bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8] := by
  apply List.ext_getElem
  · simp [h32]
  · intro i hi1 _
    have hi32 : i < 32 := by simpa using hi1
    simp only [CryptoGames.Ratchet.clampScalar, List.Vector.set, List.Vector.get]
    rcases i with _ | i'
    · simp [List.getElem_set_ne, List.getElem_set_self]
    · by_cases h31 : i' = 30
      · subst h31; simp [List.getElem_set_self, h32]
      · have hlt : i' < 30 := by omega
        simp [List.getElem_set_ne (by omega : 31 ≠ i' + 1),
          List.getElem_set_ne (by omega : 0 ≠ i' + 1), hlt, h32]

private theorem drop_take_split (bs : List (BitVec 8)) (a b : Nat) :
    (bs.drop a).take b ++ bs.drop (a + b) = bs.drop a := by
  rw [← List.drop_drop, List.take_append_drop]

private theorem drop_singleton_split (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length) :
    [bs[k]] ++ bs.drop (k + 1) = bs.drop k := by
  have h1 := List.take_append_drop 1 (bs.drop k)
  rw [List.drop_drop, List.take_one_drop_eq_of_lt_length hk] at h1
  exact h1

private theorem ptsTo_split32_pk (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗ ptsToU8 (p + 8#64) .full (bs[8]'(by omega)) ∗
       ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗ ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE bs 15) ∗ ptsToU64 (p + 23#64) .full (word64OfBytesLE bs 23) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  unfold ptsToU64 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
  have hcat : bs = (bs.drop 0).take 8 ++ ([bs[8]'(by omega)] ++ ((bs.drop 9).take 4 ++
      ((bs.drop 13).take 2 ++ ((bs.drop 15).take 8 ++ ((bs.drop 23).take 8 ++ [bs[31]'(by omega)]))))) := by
    have h31 : [bs[31]'(by omega)] = bs.drop 31 := by
      have h := drop_singleton_split bs 31 (by omega)
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at h; exact h
    rw [h31, drop_take_split, drop_take_split, drop_take_split, drop_take_split,
      drop_singleton_split bs 8 (by omega), drop_take_split]; rfl
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_split32_priv (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU8 p .full (bs[0]'(by omega)) ∗ ptsToU32 (p + 1#64) .full (word32OfBytesLE bs 1) ∗
       ptsToU32 (p + 5#64) .full (word32OfBytesLE bs 5) ∗ ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗
       ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE bs 15) ∗
       ptsToU8 (p + 31#64) .full (bs[31]'(by omega))) := by
  unfold ptsToU128 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hcat : bs = [bs[0]'(by omega)] ++ ((bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++
      ((bs.drop 9).take 4 ++ ((bs.drop 13).take 2 ++ ((bs.drop 15).take 16 ++ [bs[31]'(by omega)]))))) := by
    have h31 : [bs[31]'(by omega)] = bs.drop 31 := by
      have h := drop_singleton_split bs 31 (by omega)
      rw [List.drop_eq_nil_of_le (by omega), List.append_nil] at h; exact h
    rw [h31, drop_take_split, drop_take_split, drop_take_split, drop_take_split, drop_take_split,
      drop_singleton_split bs 0 (by omega)]; rfl
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo_join32_clamped (p : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    (ptsToU8 p .full (bs[0]'(by omega) &&& 0xf8#8) ∗ ptsToU32 (p + 1#64) .full (word32OfBytesLE bs 1) ∗
     ptsToU32 (p + 5#64) .full (word32OfBytesLE bs 5) ∗ ptsToU32 (p + 9#64) .full (word32OfBytesLE bs 9) ∗
     ptsToU16 (p + 13#64) .full (word16OfBytesLE bs 13) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE bs 15) ∗
     ptsToU8 (p + 31#64) .full ((bs[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
    ptsTo p .full (CryptoGames.Ratchet.clampScalar ⟨bs, h32⟩).toList := by
  rw [clampScalar_toList_split bs h32]; unfold ptsToU128 ptsToU32 ptsToU16 ptsToU8
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), AtomSep.Pure.leBytes16_word16OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]
  have hmid : (bs.drop 1).take 30 = (bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++
      ((bs.drop 9).take 4 ++ ((bs.drop 13).take 2 ++ (bs.drop 15).take 16))) := by
    have h15 : (bs.drop 15).take 16 ++ bs.drop 31 = bs.drop 15 := drop_take_split bs 15 16
    have h1 : (bs.drop 1).take 30 ++ bs.drop 31 = bs.drop 1 := drop_take_split bs 1 30
    have h2 : ((bs.drop 1).take 4 ++ ((bs.drop 5).take 4 ++ ((bs.drop 9).take 4 ++
        ((bs.drop 13).take 2 ++ (bs.drop 15).take 16)))) ++ bs.drop 31 = bs.drop 1 := by
      simp only [List.append_assoc, h15]
      rw [drop_take_split bs 13 2, drop_take_split bs 9 4, drop_take_split bs 5 4, drop_take_split bs 1 4]
    exact List.append_cancel_right (h1.trans h2.symm)
  rw [hmid, List.append_assoc]; repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

private theorem ptsToU64_join {p q : BitVec 64} {v : BitVec 64} (bs : List (BitVec 8))
    (hp : p + 8#64 = q) (hb : 8 + bs.length ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo q .full bs) = ptsTo p .full (leBytes64 v ++ bs) := by
  unfold ptsToU64; rw [← hp, ptsTo_append (by simp; omega), AtomSep.Pure.leBytes64_length]

private theorem idkp_mergeField_le :
    ∀ (st st' : IdentityKeyPairStructure) (tag : Nat) (wt : WireType) (b next : List (BitVec 8)),
      IdentityKeyPairStructure.mergeField st tag wt b = some (st', next) → next.length ≤ b.length := by
  intro st st' tag wt b next hm
  unfold IdentityKeyPairStructure.mergeField skipUnknown at hm
  split at hm
  · cases h : mergeBytes wt b with
    | none => simp [h] at hm
    | some p => simp [h] at hm; rcases hm with ⟨_, rfl⟩; have := mergeBytes_some_suffix h; omega
  · cases h : mergeBytes wt b with
    | none => simp [h] at hm
    | some p => simp [h] at hm; rcases hm with ⟨_, rfl⟩; have := mergeBytes_some_suffix h; omega
  · cases h : skipField (2 * b.length + 2) recursionLimit tag wt b with
    | none => simp [h] at hm
    | some r => simp [h] at hm; rcases hm with ⟨_, rfl⟩; exact (skipField_some_suffix _ _ _ _ _ _ h).1

private theorem idkp_decodeFieldsLoop_step {curBs rest nextBs : List (BitVec 8)}
    {st st' : IdentityKeyPairStructure} {tag : Nat} {wt : WireType}
    (hne : 1 ≤ curBs.length)
    (hdk : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = some ((tag, wt), rest))
    (hmf : IdentityKeyPairStructure.mergeField st tag wt rest = some (st', nextBs))
    (hnext_lt : nextBs.length < curBs.length) :
    decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs := by
  cases curBs with
  | nil => simp at hne
  | cons _ tl =>
    simp only [List.length_cons, decodeFieldsLoop, hdk, hmf]
    exact decodeFieldsLoop_fuel_irrel IdentityKeyPairStructure.mergeField idkp_mergeField_le
      tl.length nextBs.length nextBs st' (by simp at hnext_lt; omega) (Nat.le_refl _)

private theorem clamp_lo_trunc (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0xf8#32) = b &&& 0xf8#8 := by
  revert b; decide +kernel

private theorem uninit_split_2 (p : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsToUninit p (m + n) = (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) :=
  ptsToUninit_add h

private theorem ptsTo_forget_u64 (p : BitVec 64) (v : BitVec 64) :
    ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 :=
  AtomSep.ptsToU64_to_uninit p v

private theorem ptsTo_forget_bytes (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact ptsTo_uninit_of_full p bs

private theorem ptsToU64_zero_split (p : BitVec 64) :
    ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  unfold ptsToU64 ptsToU32
  rw [show leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 from rfl,
      ptsTo_append (by decide +kernel), AtomSep.Pure.leBytes32_length]

private theorem ptsToU64_one_split (p : BitVec 64) :
    ptsToU64 p .full 1#64 = (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  unfold ptsToU64 ptsToU32
  rw [show leBytes64 1#64 = leBytes32 1#32 ++ leBytes32 0#32 from rfl,
      ptsTo_append (by decide +kernel), AtomSep.Pure.leBytes32_length]

private theorem ptsTo_split_n (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length)
    (hlt : bs.length ≤ 2 ^ 64 := by simp; omega) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  have hlen : (bs.take n).length = n := List.length_take_of_le hn
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by rw [hlen, List.length_drop]; omega), hlen]

private theorem ptsTo72_split_spe (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 72) :
    ptsTo p .full bs ⊢ |==>
      (ptsToUninit p 1 ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 7) ∗
       ptsToUninit (p + 8#64) 8 ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 8) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 32) ∗ ptsTo (p + 56#64) .full (bs.drop 56)) := by
  have hsplit : ptsTo p .full bs =
      (ptsTo p .full (bs.take 1) ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 7) ∗
       ptsTo (p + 8#64) .full ((bs.drop 8).take 8) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 8) ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 32) ∗ ptsTo (p + 56#64) .full (bs.drop 56)) := by
    rw [ptsTo_split_n p bs 1 (by omega) (by omega),
        ptsTo_split_n (p + 1#64) (bs.drop 1) 7 (by simp [hbs]) (by simp [hbs]),
        List.drop_drop,
        ptsTo_split_n (p + 1#64 + 7#64) (bs.drop 8) 8 (by simp [hbs]) (by simp [hbs]),
        List.drop_drop,
        ptsTo_split_n (p + 1#64 + 7#64 + 8#64) (bs.drop 16) 8 (by simp [hbs]) (by simp [hbs]),
        List.drop_drop,
        ptsTo_split_n (p + 1#64 + 7#64 + 8#64 + 8#64) (bs.drop 24) 32 (by simp [hbs]) (by simp [hbs]),
        List.drop_drop]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit]
  ipm enter as [h0, [h1, [h8, [h16, [h24, h56]]]]]
  ipm update u0 consuming h0 by ptsTo_forget_bytes p (bs.take 1) 1 (by simp [hbs])
  ipm update u8 consuming h8 by ptsTo_forget_bytes (p + 8#64) ((bs.drop 8).take 8) 8 (by simp [hbs])
  ipm update intro; ipm frame!

private theorem ptsTo72_split_spe_pair (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 72) :
    ptsTo p .full bs ⊢ |==>
      (ptsToUninit p 1 ∗ ptsTo (p + 1#64) .full ((bs.drop 1).take 7) ∗
       ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 8#64 + 8#64) 8 ∗
       ptsTo (p + 24#64) .full ((bs.drop 24).take 32) ∗ ptsTo (p + 56#64) .full (bs.drop 56)) := by
  refine Entails.trans (ptsTo72_split_spe p bs hbs) ?_
  ipm enter as h
  ipm update [h0, [h1, [h8, [h16, [h24, h56]]]]] from hyp h
  ipm update u16 consuming h16 by ptsTo_forget_bytes (p + 16#64) ((bs.drop 16).take 8) 8 (by simp [hbs])
  rw [show p + 16#64 = p + 8#64 + 8#64 by bv_omega]
  ipm update intro; ipm frame!

private theorem uninit65_split_ok (p : BitVec 64) :
    ptsToUninit p 65 =
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 8 ∗ ptsToUninit (p + 9#64) 1 ∗
       ptsToUninit (p + 10#64) 4 ∗ ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 1 ∗
       ptsToUninit (p + 34#64) 4 ∗ ptsToUninit (p + 38#64) 4 ∗ ptsToUninit (p + 42#64) 4 ∗
       ptsToUninit (p + 46#64) 2 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 1) := by
  rw [ptsToUninit_add (m := 1) (n := 64) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 56) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 55) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 51) (by decide +kernel),
      ptsToUninit_add (m := 2) (n := 49) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 41) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 33) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 32) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 31) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 27) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 23) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 19) (by decide +kernel),
      ptsToUninit_add (m := 2) (n := 17) (by decide +kernel),
      ptsToUninit_add (m := 16) (n := 1) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsTo72_split_ok (p : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 72) :
    ptsTo p .full bs ⊢ |==>
      (ptsToUninit p 1 ∗ ptsToUninit (p + 1#64) 8 ∗ ptsToUninit (p + 9#64) 1 ∗
       ptsToUninit (p + 10#64) 4 ∗ ptsToUninit (p + 14#64) 2 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 1 ∗
       ptsToUninit (p + 34#64) 4 ∗ ptsToUninit (p + 38#64) 4 ∗ ptsToUninit (p + 42#64) 4 ∗
       ptsToUninit (p + 46#64) 2 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 1 ∗
       ptsTo (p + 65#64) .full (bs.drop 65)) := by
  rw [ptsTo_split_n p bs 65 (by omega)]
  ipm enter as [h65, h7]
  ipm update u65 consuming h65 by ptsTo_forget_bytes p (bs.take 65) 65 (by simp [hbs])
  rw [uninit65_split_ok p]
  ipm update intro
  ipm have [a0, [a1, [a2, [a3, [a4, [a5, [a6, [a7, [a8, [a9, [a10, [a11, [a12, [a13, a14]]]]]]]]]]]]]] from hyp u65
  ipm frame!

private theorem uninit144_split_entry (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 32 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 8 ∗
       ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 48) := by
  rw [ptsToUninit_add (m := 32) (n := 112) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 104) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 96) (by decide +kernel),
      ptsToUninit_add (m := 16) (n := 80) (by decide +kernel),
      ptsToUninit_add (m := 16) (n := 64) (by decide +kernel),
      ptsToUninit_add (m := 16) (n := 48) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToU128_split_0_1 (p : BitVec 64) :
    ptsTo p .full (leBytes128 18446744073709551616#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64) := by
  unfold ptsToU64
  rw [show leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 1#64 from rfl,
      ptsTo_append (by decide +kernel), AtomSep.Pure.leBytes64_length]

private theorem ptsToU128_split_0_0 (p : BitVec 64) :
    ptsTo p .full (leBytes128 0#128) =
      (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  unfold ptsToU64
  rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 from rfl,
      ptsTo_append (by decide +kernel), AtomSep.Pure.leBytes64_length]

private theorem ptsToU128_split_1_0 (p : BitVec 64) :
    ptsTo p .full (leBytes128 1#128) =
      (ptsToU64 p .full 1#64 ∗ ptsToU64 (p + 8#64) .full 0#64) := by
  unfold ptsToU64
  rw [show leBytes128 1#128 = leBytes64 1#64 ++ leBytes64 0#64 from rfl,
      ptsTo_append (by decide +kernel), AtomSep.Pure.leBytes64_length]

private theorem uninit144_split_val (p : BitVec 64) :
    ptsToUninit p 144 =
      (ptsToUninit p 96 ∗ ptsToUninit (p + 96#64) 40 ∗ ptsToUninit (p + 136#64) 8) := by
  rw [ptsToUninit_add (m := 96) (n := 48) (by decide +kernel),
      ptsToUninit_add (m := 40) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit96_split_priv (p : BitVec 64) :
    ptsToUninit p 96 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 1 ∗
       ptsToUninit (p + 17#64) 7 ∗ ptsToUninit (p + 24#64) 4 ∗
       ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 66) := by
  rw [ptsToUninit_add (m := 8) (n := 88) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 80) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 79) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 72) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 68) (by decide +kernel),
      ptsToUninit_add (m := 2) (n := 66) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (m := 8) (n := 40) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 32) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem ptsToU64_forget_both (p : BitVec 64) (a b : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ⊢ |==> ptsToUninit p 16 := by
  ipm enter as [ha, hb]
  ipm update ua consuming ha by ptsTo_forget_u64 p a
  ipm update ub consuming hb by ptsTo_forget_u64 (p + 8#64) b
  ipm update intro
  ipm have u consuming [ua, ub] by Entails.of_eq (uninit_split_2 p 8 8 (by decide +kernel)).symm
  ipm goal exact u

private theorem rustVec_hdr_forget (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  ipm enter as [hc, [hp, hl]]
  ipm update u16 consuming [hc, hp] by ptsToU64_forget_both p c ptr
  ipm update u8 consuming hl by ptsTo_forget_u64 (p + 16#64) l
  ipm update intro
  ipm have u consuming [u16, u8] by Entails.of_eq (uninit_split_2 p 16 8 (by decide +kernel)).symm
  ipm goal exact u

private theorem uninit144_join_nk (p : BitVec 64) :
    (ptsToUninit p 96 ∗ ptsToUninit (p + 96#64) 1 ∗ ptsToUninit (p + 96#64 + 1#64) 7 ∗
     ptsToUninit (p + 104#64) 1 ∗ ptsToUninit (p + 105#64) 1 ∗ ptsToUninit (p + 106#64) 6 ∗
     ptsToUninit (p + 96#64 + 16#64) 24 ∗ ptsToUninit (p + 136#64) 8) = ptsToUninit p 144 := by
  symm
  rw [ptsToUninit_add (m := 96) (n := 48) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 47) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 40) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 39) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 38) (by decide +kernel),
      ptsToUninit_add (m := 6) (n := 32) (by decide +kernel),
      ptsToUninit_add (m := 24) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit144_join_bt (p : BitVec 64) :
    (ptsToUninit p 96 ∗ ptsToUninit (p + 96#64) 1 ∗ ptsToUninit (p + 96#64 + 1#64) 7 ∗
     ptsToUninit (p + 104#64) 1 ∗ ptsToUninit (p + 105#64) 1 ∗
     ptsToUninit (p + 96#64 + 10#64) 30 ∗ ptsToUninit (p + 136#64) 8) = ptsToUninit p 144 := by
  symm
  rw [ptsToUninit_add (m := 96) (n := 48) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 47) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 40) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 39) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 38) (by decide +kernel),
      ptsToUninit_add (m := 30) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit144_join_bl (p : BitVec 64) :
    (ptsToUninit p 96 ∗ ptsToUninit (p + 96#64) 1 ∗ ptsToUninit (p + 96#64 + 1#64) 7 ∗
     ptsToUninit (p + 104#64) 1 ∗ ptsToUninit (p + 105#64) 1 ∗ ptsToUninit (p + 106#64) 6 ∗
     ptsToUninit (p + 96#64 + 16#64) 8 ∗ ptsToUninit (p + 96#64 + 24#64) 16 ∗
     ptsToUninit (p + 136#64) 8) = ptsToUninit p 144 := by
  symm
  rw [ptsToUninit_add (m := 96) (n := 48) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 47) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 40) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 39) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 38) (by decide +kernel),
      ptsToUninit_add (m := 6) (n := 32) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 24) (by decide +kernel),
      ptsToUninit_add (m := 16) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit144_join_ok (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 1 ∗
     ptsToUninit (p + 17#64) 7 ∗ ptsToUninit (p + 24#64) 4 ∗
     ptsToUninit (p + 28#64) 2 ∗ ptsToUninit (p + 30#64) 66 ∗
     ptsToUninit (p + 96#64) 1 ∗ ptsToUninit (p + 96#64 + 1#64) 32 ∗
     ptsToUninit (p + 96#64 + 33#64) 7 ∗ ptsToUninit (p + 136#64) 8) = ptsToUninit p 144 := by
  symm
  rw [ptsToUninit_add (m := 8) (n := 136) (by decide +kernel),
      ptsToUninit_add (m := 8) (n := 128) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 127) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 120) (by decide +kernel),
      ptsToUninit_add (m := 4) (n := 116) (by decide +kernel),
      ptsToUninit_add (m := 2) (n := 114) (by decide +kernel),
      ptsToUninit_add (m := 66) (n := 48) (by decide +kernel),
      ptsToUninit_add (m := 1) (n := 47) (by decide +kernel),
      ptsToUninit_add (m := 32) (n := 15) (by decide +kernel),
      ptsToUninit_add (m := 7) (n := 8) (by decide +kernel)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

/-! ## 3. ProofLib V5 `MidProg` Environment, Linking & Modular Block Lemmas -/

private def idkpSymAddr (pl : LinkPlacement) : ProofLib.V4.SymId → BitVec 64
  | 0 => pl.atomAddr prostBytesMergeVecAtom.id
  | 1 => pl.atomAddr decodeVarintSliceAtom.id
  | 2 => pl.atomAddr prostSkipFieldAtom.id
  | 3 => pl.symAddr Placement.decodeVarintSlowSym
  | 4 => pl.symAddr publicKeyTryFromSym
  | 5 => pl.symAddr decodeErrorFromKindSym
  | 6 => pl.symAddr rustDeallocSym
  | 7 => pl.atomAddr dropGlueDecodeErrorAtom.id
  | 8 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_141AtomId
  | 9 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_127AtomId
  | 10 => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_128AtomId
  | 11 => pl.symAddr decodeErrorPushSym
  | 12 => pl.symAddr "_RNvCs4UbzI4zCyis_5bytes13panic_advance"
  | 100 => pl.atomAddr identityKeyPairTryFromAtom.id
  | _ => 0#64

private def idkpStackOf (subStack : Nat) : ProofLib.V4.SymId → Nat
  | 100 => 224 + subStack
  | _ => subStack

private def idkpExt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp)
    (subStack : Nat) : Arm64EnvCtx where
  symAddr := idkpSymAddr pl
  callConvs := protoIdentityKeyPairTryFrom_ccTable
  calls := fun s ccId sp =>
    ∀ cc sig, protoIdentityKeyPairTryFrom_ccTable.lookup ccId = some cc →
      callConvToCallSig? cc (idkpStackOf subStack s) .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (idkpSymAddr pl s) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig sp)
  callsInd := fun _ _ _ => False

private def idkpProg : MidProg :=
  MidProg.empty.add 100 {
    cc := 0
    fn := protoIdentityKeyPairTryFrom_l2
    abPred := FrameChunksAbLayout protoIdentityKeyPairTryFrom_hints.frameSize
      protoIdentityKeyPairTryFrom_hints.chunks
  }

private theorem idkp_ab1_eq (ab : AllocaId → BitVec 64)
    (hab : FrameChunksAbLayout protoIdentityKeyPairTryFrom_hints.frameSize
      protoIdentityKeyPairTryFrom_hints.chunks ab) :
    ab 0 + 168#64 = ab 1 := by
  obtain ⟨sp0, _, rfl⟩ := hab
  change (sp0 + BitVec.ofInt 64 (-224)) + 168#64 = sp0 + BitVec.ofInt 64 (-56)
  bv_omega

private theorem idkpExt_sound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (subStack : Nat) :
    Arm64ExtSound onExit ctx (idkpExt onExit pl ctx subStack) (idkpStackOf subStack) .sysv :=
  fun _ _ cc sig _ hCall hLk hSig => hCall cc sig hLk hSig

private theorem idkpProg_linked (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (subStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded identityKeyPairTryFromAtom pl) :
    Arm64ProgLinked onExit ctx idkpProg (idkpExt onExit pl ctx subStack) (idkpStackOf subStack) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (idkpExt_sound onExit pl ctx subStack)) rfl ?_
  intro envCtx hSym hInd hConv hEnv
  refine protoIdentityKeyPairTryFrom_lowerSoundWith onExit pl ctx envCtx subStack (fun _ => subStack)
    hCode hVen (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hmem hLk hSig hCall
    have hTarget : pl.isUndefWeakTarget desc.target = false ∧
        idkpStackOf subStack desc.sym = subStack ∧
        desc.flavor = .sysv ∧
        pl.resolveTarget desc.target desc.addend = idkpSymAddr pl desc.sym := by
      simp only [protoIdentityKeyPairTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, rfl, rfl, by
        simp only [idkpSymAddr]
        first | (rw [LinkPlacement.resolveTarget_atom_zero]; done)
              | (rw [LinkPlacement.resolveTarget_sym_zero]; done)
              | (rw [LinkPlacement.resolveTarget_atom_zero]; rfl)
              | (rw [LinkPlacement.resolveTarget_sym_zero]; rfl)⟩
    obtain ⟨hwk, hst, hfl, hres⟩ := hTarget
    refine ⟨hwk, ?_⟩
    rw [hres]
    exact hEnv desc.sym desc.ccId calleeCc sig spec hLk (by rw [hst, ← hfl]; exact hSig) hCall
  · intro desc hmem
    simp only [protoIdentityKeyPairTryFrom_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl <;>
    simp [hSym, idkpExt, idkpSymAddr]

private theorem idkpExt_call_gpr
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {subStack : Nat} {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId} {nArgs nRets : Nat}
    {abiSpec : AbiSpec} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hCc : protoIdentityKeyPairTryFrom_ccTable.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ idkpStackOf subStack sym)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (idkpSymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (idkpExt onExit pl ctx subStack).calls sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn) := by
  intro cc sig hLk hSig
  rw [hCc] at hLk; injection hLk with hccEq; subst hccEq
  rw [callConvToCallSig?_aapcs64C nArgs nRets (idkpStackOf subStack sym) .sysv hA hR] at hSig
  injection hSig with hsigEq; subst hsigEq
  exact fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR

private theorem idkpExt_call_sret
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {subStack : Nat} {sym : ProofLib.V4.SymId} {ccId : ProofLib.V4.CallConvId} {nArgs : Nat}
    {abiSpec : AbiSpec} {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    (hCc : protoIdentityKeyPairTryFrom_ccTable.lookup ccId = some (aapcs64Sret nArgs))
    (hStack : abiSpec.stackNeed ≤ idkpStackOf subStack sym)
    (hPre : ∀ rb : MachineRegs, preFn rb.x8 (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn rb.x8 (aapcs64GprVals nArgs rb))
    (hOk : AbiCallOk onExit (idkpSymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) :
    (idkpExt onExit pl ctx subStack).calls sym ccId (mkV4SretSpec ccId nArgs preFn postFn) := by
  intro cc sig hLk hSig
  rw [hCc] at hLk; injection hLk with hccEq; subst hccEq
  rw [callConvToCallSig?_aapcs64Sret nArgs (idkpStackOf subStack sym) .sysv hA] at hSig
  injection hSig with hsigEq; subst hsigEq
  exact fnSpecAt_of_abiCallOk_sret hStack hPre hPost hOk hA

private structure IdkpCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  m : MallocngIface onExit pl
  sretPtr : BitVec 64
  sretInit : List (BitVec 8)
  hsret_init : sretInit.length = 72
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  physAvail : Nat
  slotsAvail : Nat
  physMin : Nat
  slotsMin : Nat
  subStack : Nat
  ab : AllocaId → BitVec 64
  hab0 : (ab 0).toNat + 144 ≤ 2 ^ 64
  hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64
  hab1_eq : ab 0 + 168#64 = ab 1
  hsret_bd : sretPtr.toNat + 72 ≤ 2 ^ 64
  hs_bd : slicePtr.toNat + bs.length ≤ 2 ^ 64
  hbs_cap : bs.length ≤ FILE_CAP
  hst : prostDecodeSubStack m ≤ subStack
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcore : ctx ⊢ ProtocolCoreCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  hlog : ctx ⊢ MaxLogOffCtx pl
  hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0
  hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64
  hwire : ProtocolExtWire onExit pl ctx m
  B : IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail physMin slotsMin subStack

private abbrev idkpTailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx) : SepProp :=
  ∃ₛ pa sa : Nat, ⌜c.physMin ≤ pa ∧ c.slotsMin ≤ sa⌝ ∗
    IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
    ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa

private abbrev idkpPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx) : List Val → SepProp :=
  fun rets => |==>
    (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep protoIdentityKeyPairTryFrom_l2.allocas c.ab ∗
      ProofLib.Arm64.V5.matchGprList 0 rets fun _ => idkpTailPost c)

private abbrev IdkpCtx.midCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx) :
    MidBlockCtx arm64V4Arch .erased where
  prog := idkpProg
  ext := idkpExt onExit pl ctx c.subStack
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := protoIdentityKeyPairTryFrom_l2
  ab := c.ab
  post := idkpPost c
  tailPost := idkpPost c

private abbrev IdkpCtx.wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (c : IdkpCtx onExit pl ctx)
    (blk : Nat) (args : List Val) : SepProp :=
  c.midCtx.wpBlk blk args

section Blocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem idkp_allocas_eq :
    protoIdentityKeyPairTryFrom_l2.allocas = [{ size := 144, align := 16 }, { size := 8, align := 8 }] :=
  rfl

private theorem idkp_call_dealloc (c : IdkpCtx onExit pl ctx) (ptr : BitVec 64) (cap pa sa : Nat) :
    (idkpExt onExit pl ctx c.subStack).calls 6 2
      (mkV4GprSpec 2 3 0
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 cap ∧ x2 = 1#64 ∧ cap ≠ 0 ∧ ptr ≠ 0#64⌝ ∗
            ptsToUninit ptr cap ∗ c.m.Block ptr cap ∗ c.m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => c.m.Heap pa sa)) := by
  have hsb := prostDecodeSubStack_bounds c.m
  refine idkpExt_call_gpr (nArgs := 3) (nRets := 0)
    (abiSpec := freeBlockNoRefundSpec c.m.Heap c.m.Block ptr cap pa sa c.m.freeStackNeed)
    rfl (by change c.m.freeStackNeed ≤ c.subStack; have := c.hst; omega)
    (fun rb => by
      dsimp only [aapcs64GprVals, freeBlockNoRefundSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, hcnz, hpnz⟩ =>
        pure_sepConj_intro_left (by simp_all) Entails.rfl)
    (fun _ _ => by dsimp only [freeBlockNoRefundSpec]; exact Entails.rfl)
    (dealloc_no_refund_in_runtime_ctx c.m ptr cap pa sa c.hpl c.hrt c.hm)

private theorem b52_ret (c : IdkpCtx onExit pl ctx) (pa sa : Nat)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢ c.wp 52 [] := by
  prog_enter
  prog_steps_block
  dsimp only [IdkpCtx.midCtx, idkpPost, ProofLib.Arm64.V5.matchGprList, idkpTailPost]
  change _ ⊢ |==> (midAllocaRes arm64V4Arch.logic protoIdentityKeyPairTryFrom_l2.allocas c.ab ∗ _)
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, idkp_allocas_eq]
  dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
  rw [show (0 + 1 : Nat) = 1 from rfl]
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left c.hab0 (sepConj_mono_right _
    (pure_sepConj_intro_left c.hab1 (Entails.refl _)))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ pa))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ sa))
  refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ (Entails.refl _)))
  sep_perm

private theorem b50_free_priv (c : IdkpCtx onExit pl ctx) (privPtr : BitVec 64) (privCap pa sa : Nat)
    (hc63 : privCap < 2 ^ 63) (hne : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 50 [.int .w64 (BitVec.ofNat 64 privCap), .int .w64 privPtr] := by
  prog_enter; prog_steps_block
  by_cases hc : privCap = 0
  · subst hc; simp only [↓reduceIte]
    prog_branch_true
    exact Entails.trans (by sep_perm) (b52_ret c pa sa hpa hsa)
  · simp only [hc, ↓reduceIte]
    prog_branch_false
    prog_enter; prog_steps_block
    prog_ext_call! (idkp_call_dealloc c privPtr privCap pa sa) => _
    prog_term
    exact Entails.trans (by sep_perm) (b52_ret c pa sa hpa hsa)

private theorem b49_free_pub (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa : Nat)
    (hcnz : pubCap ≠ 0) (hpPub : pubPtr ≠ 0#64)
    (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗
      ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 49 [.int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr] := by
  prog_enter; prog_steps_block
  prog_ext_call! (idkp_call_dealloc c pubPtr pubCap pa sa) => _
  prog_term
  exact Entails.trans (by sep_perm) (b50_free_priv c privPtr privCap pa sa hcPriv hpPriv hpa hsa)

private theorem b48_spe (c : IdkpCtx onExit pl ctx) (tag : Nat) (err : SignalProtocolError)
    (w2 pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
    (herr : tryFromIdentityKeyPair c.bs = .error err)
    (htag : DefsLayout.isSpeCopyTag tag = true) (hne23 : tag ≠ 23)
    (hm_err : ∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → DefsLayout.SpeMatchesModel rv err)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 48 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag),
        .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr, .int .w64 w2] := by
  have hAbs : (|==> c.wp 48 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag),
      .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
      .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr, .int .w64 w2]) ⊢
      c.wp 48 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + BitVec.ofNat 64 tag),
        .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr, .int .w64 w2] := by
    dsimp only [IdkpCtx.wp, MidBlockCtx.wpBlk, IdkpCtx.midCtx]
    exact ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch)
      (fn := protoIdentityKeyPairTryFrom_l2) (blkId := 48) (post := idkpPost c)
      (fuel := 6) (postBupd := true) (fun _ _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide +kernel)
  refine Entails.trans ?_ hAbs
  ipm enter as [ha0, [ha1, [hsret, [hpub, [hpriv, [hsl, hheap]]]]]]
  ipm update [h0, [hp7, [hw0, [hw1, [hm32, ht16]]]]] consuming hsret by
    ptsTo72_split_spe_pair c.sretPtr c.sretInit c.hsret_init
  ipm update intro
  v5_ipm_do (prog_enter; prog_steps_block)
  have hres_pack : (ptsTo c.sretPtr .full (Val.encodeLE ProofLib.V4.MemW.w8 (Val.int ProofLib.V4.W.w8 1#8)) ∗
      ptsTo (c.sretPtr + 1#64) .full ((c.sretInit.drop 1).take 7) ∗
      ptsTo (c.sretPtr + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 (speTagBaseWord + BitVec.ofNat 64 tag))) ∗
      ptsTo (c.sretPtr + 8#64 + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 w2)) ∗
      ptsTo (c.sretPtr + 24#64) .full ((c.sretInit.drop 24).take 32) ∗
      ptsTo (c.sretPtr + 56#64) .full (c.sretInit.drop 56)) ⊢
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) := by
    dsimp only [Val.encodeLE]
    have h16 : (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag)) ∗
        ptsTo (c.sretPtr + 8#64 + 8#64) .full (leBytes64 w2)) =
        ptsTo (c.sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w2) :=
      ptsToU64_join (leBytes64 w2) rfl (by simp)
    rw [herr]
    refine Entails.trans ?_ (idkp_spe_copy_pack (block := c.m.Block) c.sretPtr w2 tag err
      ((c.sretInit.drop 1).take 7) ((c.sretInit.drop 24).take 32) (c.sretInit.drop 56)
      c.hsret_bd (by simp [c.hsret_init]) (by simp [c.hsret_init]) (by simp [c.hsret_init])
      htag hne23 hm_err)
    rw [← h16]; sep_perm
  ipm have hres consuming [H, hp7, H11, H1, hm32, ht16] by hres_pack
  by_cases hcb : pubCap = 0
  · subst hcb
    simp only [beq_self_eq_true, ↓reduceIte]
    ipm goal apply by b50_free_priv c privPtr privCap pa sa hcPriv hpPriv hpa hsa; ipm frame!
  · have hne0 : (BitVec.ofNat 64 pubCap == 0#64) = false := by
      cases h : (BitVec.ofNat 64 pubCap == 0#64)
      · rfl
      · exact False.elim (hcb ((ofNat64_eq_zero_iff (by omega)).mp h))
    simp only [hne0, hcb, Bool.false_eq_true, ↓reduceIte]
    ipm have [hpu, hpb] from hyp hpub
    ipm goal apply by b49_free_pub c pubPtr privPtr pubCap privCap pa sa hcb hpPub hcPriv hpPriv hpa hsa
    ipm frame!

private theorem idkp_call_drop_glue (c : IdkpCtx onExit pl ctx) (errPtr : BitVec 64) (pa sa : Nat) :
    (idkpExt onExit pl ctx c.subStack).calls 7 7
      (mkV4GprSpec 7 1 0
        (fun xs => match xs with
          | [x0] => ⌜x0 = errPtr⌝ ∗ ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ c.m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => c.m.Heap pa sa)) := by
  have hsb := prostDecodeSubStack_bounds c.m
  refine idkpExt_call_gpr (nArgs := 1) (nRets := 0)
    (abiSpec := dropGlueDecodeErrorBoxSpec c.m.Heap c.m.Block errPtr 4 pa sa c.m.freeStackNeed)
    rfl (by change 32 + c.m.freeStackNeed ≤ c.subStack; have := c.hst; omega)
    (fun rb => by
      dsimp only [aapcs64GprVals, dropGlueDecodeErrorBoxSpec]
      exact Entails.rfl)
    (fun _ _ => by dsimp only [dropGlueDecodeErrorBoxSpec]; exact Entails.rfl)
    (drop_glue_decode_error_box_atom_ok c.m errPtr 4 pa sa c.hpl c.halloc c.hrt c.hm)

private theorem idkp_call_err_from (c : IdkpCtx onExit pl ctx) (kindPtr : BitVec 64)
    (kindBytes : List (BitVec 8)) (pa sa : Nat)
    (hbd : kindPtr.toNat + 48 ≤ 2 ^ 64) (hkl : kindBytes.length = 48)
    (hpa : mallocPhysCost 72 ≤ pa) (hsa : mallocSlotsCost 72 ≤ sa) :
    (idkpExt onExit pl ctx c.subStack).calls 5 6
      (mkV4GprSpec 6 1 1
        (fun xs => match xs with
          | [x0] => ⌜x0 = kindPtr⌝ ∗ ptsTo kindPtr .full kindBytes ∗ c.m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            ptsTo kindPtr .full kindBytes ∗
            ProstDecodeErrorInnerOwn c.m.Block r0 kindBytes 0 [] ∗
            c.m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)
          | _ => ⌜False⌝)) := by
  have hsb := prostDecodeSubStack_bounds c.m
  refine idkpExt_call_gpr (nArgs := 1) (nRets := 1)
    (abiSpec := prostDecodeErrorFromCallSpec c.m.Heap c.m.Block kindPtr .full kindBytes pa sa
      (32 + c.m.mallocStackNeed))
    rfl (by change 32 + c.m.mallocStackNeed ≤ c.subStack; have := c.hst; omega)
    (fun rb => by
      dsimp only [aapcs64GprVals, prostDecodeErrorFromCallSpec]
      refine pure_sepConj_elim_left fun h0 =>
        pure_sepConj_intro_left ⟨h0, hbd, hkl, hpa, hsa⟩ Entails.rfl)
    (fun _ _ => by dsimp only [aapcs64GprVals, prostDecodeErrorFromCallSpec]; exact Entails.rfl)
    (c.hwire.prost_err_from_ok kindPtr .full kindBytes pa sa)

private theorem idkp_call_err_push (c : IdkpCtx onExit pl ctx) (selfPtr errPtr : BitVec 64)
    (kindBytes : List (BitVec 8)) (entry : ProstStackEntry) (pa sa : Nat)
    (hbud : DefsSpecsWire.ProstPushBudgetOk 0 0 pa sa) :
    (idkpExt onExit pl ctx c.subStack).calls 11 8
      (mkV4GprSpec 8 5 0
        (fun xs => match xs with
          | [x0, x1, x2, x3, x4] =>
            ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧
              x3 = entry.fieldPtr ∧ x4 = entry.fieldLen⌝ ∗
            ptsToU64 selfPtr .full errPtr ∗
            ProstDecodeErrorInnerOwn c.m.Block errPtr kindBytes 0 [] ∗ c.m.Heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ =>
          ptsToU64 selfPtr .full errPtr ∗
          ProstDecodeErrorInnerOwn c.m.Block errPtr kindBytes (prostPushCapAfter 0 0) [entry] ∗
          c.m.Heap (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa))) := by
  have hsb := prostDecodeSubStack_bounds c.m
  refine idkpExt_call_gpr (nArgs := 5) (nRets := 0)
    (abiSpec := prostDecodeErrorPushCallSpec c.m.Heap c.m.Block selfPtr .full errPtr kindBytes
      0 [] entry pa sa (176 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed))
    rfl (by change 176 + Nat.max c.m.mallocStackNeed c.m.reallocStackNeed ≤ c.subStack; have := c.hst; omega)
    (fun rb => by
      dsimp only [aapcs64GprVals, prostDecodeErrorPushCallSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4⟩ =>
        pure_sepConj_intro_left (by simp_all) Entails.rfl)
    (fun _ _ => by dsimp only [prostDecodeErrorPushCallSpec]; exact Entails.rfl)
    (c.hwire.prost_err_push_ok selfPtr .full errPtr kindBytes 0 [] entry pa sa)

private theorem idkp_call_pubkey (c : IdkpCtx onExit pl ctx) (outPtr slicePtr : BitVec 64)
    (bs : List (BitVec 8)) :
    (idkpExt onExit pl ctx c.subStack).calls 4 5
      (mkV4SretSpec 5 2
        (fun sret xs => match xs with
          | [x0, x1] =>
            ⌜sret = outPtr ∧ x0 = slicePtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
              bs.length < 2 ^ 63 ∧ outPtr.toNat + 40 ≤ 2 ^ 64 ∧
              slicePtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit outPtr 40 ∗ ptsTo slicePtr .full bs
          | _ => ⌜False⌝)
        (fun _ _ =>
          ptsTo slicePtr .full bs ∗ CurvePubKeyResultOwn outPtr .full (PublicKey.deserialize bs))) := by
  have hsb := prostDecodeSubStack_bounds c.m
  refine idkpExt_call_sret (nArgs := 2)
    (abiSpec := publicKeyDeserializeSpec outPtr slicePtr .full bs)
    rfl (by have := c.hst; dsimp [publicKeyDeserializeSpec, idkpStackOf]; omega)
    (fun rb => by dsimp only [aapcs64GprVals, publicKeyDeserializeSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [publicKeyDeserializeSpec]; exact Entails.rfl)
    (public_key_try_from_sym_ok outPtr slicePtr .full bs c.hpl c.hcore c.hlog c.hlog_align c.hlog_bnd)

private theorem b40_err (c : IdkpCtx onExit pl ctx) (errPtr : BitVec 64) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 40 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64), .int .w64 errPtr] := by
  ipm enter as [ha0, [ha1, [hsret, [hbox, [hsl, hheap]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm update [h0, [hp7, [hw0, [hw2, [hm32, ht16]]]]] consuming hsret by
    ptsTo72_split_spe c.sretPtr c.sretInit c.hsret_init
  v5_ipm_do (prog_ext_call! (idkp_call_drop_glue c errPtr pa sa) => _)
  v5_ipm_do prog_steps_block
  have hres_pack : (ptsTo c.sretPtr .full (Val.encodeLE ProofLib.V4.MemW.w8 (Val.int ProofLib.V4.W.w8 1#8)) ∗
      ptsTo (c.sretPtr + 1#64) .full ((c.sretInit.drop 1).take 7) ∗
      ptsTo (c.sretPtr + 8#64) .full (Val.encodeLE ProofLib.V4.MemW.w64 (Val.int ProofLib.V4.W.w64 (speTagBaseWord + 2#64))) ∗
      ptsTo (c.sretPtr + 16#64) .full ((c.sretInit.drop 16).take 8) ∗
      ptsTo (c.sretPtr + 24#64) .full ((c.sretInit.drop 24).take 32) ∗
      ptsTo (c.sretPtr + 56#64) .full (c.sretInit.drop 56)) ⊢
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) := by
    dsimp only [Val.encodeLE]
    set w2bs := (c.sretInit.drop 16).take 8
    have hw2bs : w2bs.length = 8 := by simp [w2bs, c.hsret_init]
    have hw2_rt : w2bs = leBytes64 (word64OfBytesLE w2bs 0) := by
      simpa [List.take_of_length_le (Nat.le_of_eq hw2bs)] using
        (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega)).symm
    have h16 : (ptsToU64 (c.sretPtr + 8#64) .full (speTagBaseWord + 2#64) ∗
        ptsTo (c.sretPtr + 16#64) .full w2bs) =
        ptsTo (c.sretPtr + 8#64) .full
          (leBytes64 (speTagBaseWord + 2#64) ++ leBytes64 (word64OfBytesLE w2bs 0)) := by
      rw [← hw2_rt]; exact ptsToU64_join w2bs (by bv_omega) (by omega)
    rw [idkp_err_of_decode_none hnone]
    refine Entails.trans ?_ (idkp_spe_copy_pack (block := c.m.Block) c.sretPtr (word64OfBytesLE w2bs 0) 2
      .invalidProtobufEncoding ((c.sretInit.drop 1).take 7) ((c.sretInit.drop 24).take 32) (c.sretInit.drop 56)
      c.hsret_bd (by simp [c.hsret_init]) (by simp [c.hsret_init]) (by simp [c.hsret_init])
      (by decide +kernel) (by decide +kernel) (fun _ h => h))
    rw [← h16]; unfold ptsToU64; sep_perm
  ipm have hres consuming [H, hp7, H1, hw2, hm32, ht16] by hres_pack
  ipm goal apply by b52_ret c pa sa hpa hsa; ipm frame!

private theorem b36_err (c : IdkpCtx onExit pl ctx) (errPtr : BitVec 64)
    (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    ((|==> ptsToUninit (c.ab 0) 48) ∗
      RustVecU8Own c.m.Block (c.ab 0 + 48#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 72#64) .full st.privateKey ∗
      (|==> ptsToUninit (c.ab 0 + 96#64) 48) ∗ (|==> ptsToUninit (c.ab 1) 8) ∗
      ptsTo c.sretPtr .full c.sretInit ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 36 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64), .int .w64 errPtr] := by
  ipm enter as [hu48, [hv1, [hv2, [hu48b, [ha1, [hsret, [hbox, [hsl, hheap]]]]]]]]
  unfold RustVecU8Own
  ipm have exists pubCap, exists pubPtr, [pure hp1p, [hc1, [hp1, [hl1, hb1]]]] from hyp hv1
  obtain ⟨_, hlePub, hcPub63, hpPubNe, hbdPub⟩ := hp1p
  ipm have exists privCap, exists privPtr, [pure hp2p, [hc2, [hp2, [hl2, hb2]]]] from hyp hv2
  obtain ⟨_, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩ := hp2p
  ipm have hb1 consuming hb1 by vecBufOwn_of_rustVec c.m.Block pubPtr pubCap st.publicKey hlePub
  ipm have hb2 consuming hb2 by vecBufOwn_of_rustVec c.m.Block privPtr privCap st.privateKey hlePriv
  v5_ipm_do (prog_enter; prog_steps_block)
  have hpack_a0 : ((|==> ptsToUninit (c.ab 0) 48) ∗
      ptsToU64 (c.ab 0 + 48#64) .full (BitVec.ofNat 64 pubCap) ∗
      ptsToU64 (c.ab 0 + 48#64 + 8#64) .full pubPtr ∗
      ptsToU64 (c.ab 0 + 48#64 + 16#64) .full (BitVec.ofNat 64 st.publicKey.length) ∗
      ptsToU64 (c.ab 0 + 72#64) .full (BitVec.ofNat 64 privCap) ∗
      ptsToU64 (c.ab 0 + 72#64 + 8#64) .full privPtr ∗
      ptsToU64 (c.ab 0 + 72#64 + 16#64) .full (BitVec.ofNat 64 st.privateKey.length) ∗
      (|==> ptsToUninit (c.ab 0 + 96#64) 48)) ⊢
      |==> ptsToUninit (c.ab 0) 144 := by
    ipm enter as [hu48, [hc1, [hp1, [hl1, [hc2, [hp2, [hl2, hu48b]]]]]]]
    ipm update hu48 from hyp hu48
    ipm update hu48b from hyp hu48b
    ipm update hu_v1 consuming [hc1, hp1, hl1] by
      rustVec_hdr_forget (c.ab 0 + 48#64) (BitVec.ofNat 64 pubCap) pubPtr
        (BitVec.ofNat 64 st.publicKey.length)
    ipm update hu_v2 consuming [hc2, hp2, hl2] by
      rustVec_hdr_forget (c.ab 0 + 72#64) (BitVec.ofNat 64 privCap) privPtr
        (BitVec.ofNat 64 st.privateKey.length)
    have h24_24 : (ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 24) =
        ptsToUninit (c.ab 0 + 48#64) 48 := by
      rw [← show (c.ab 0 + 48#64) + 24#64 = c.ab 0 + 72#64 by bv_omega]
      exact (uninit_split_2 (c.ab 0 + 48#64) 24 24 (by decide +kernel)).symm
    ipm have hu_v12 consuming [hu_v1, hu_v2] by Entails.of_eq h24_24
    ipm have hu96 consuming [hu48, hu_v12] by Entails.of_eq (uninit_split_2 (c.ab 0) 48 48 (by decide +kernel)).symm
    ipm have ha0 consuming [hu96, hu48b] by Entails.of_eq (uninit_split_2 (c.ab 0) 96 48 (by decide +kernel)).symm
    ipm update intro; ipm goal exact ha0
  have hb38 : (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) ∗
      ProstDecodeErrorBoxOwn c.m.Block 4 errPtr ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 38 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64), .int .w64 errPtr,
        .int .w64 (BitVec.ofNat 64 privCap), .int .w64 privPtr] := by
    prog_enter; prog_steps_block
    by_cases hcp : privCap = 0
    · subst hcp; simp only [beq_self_eq_true, ↓reduceIte]
      exact Entails.trans (by sep_perm) (b40_err c errPtr pa sa hnone hpa hsa)
    · have hnePriv : (BitVec.ofNat 64 privCap == 0#64) = false := by
        cases h : (BitVec.ofNat 64 privCap == 0#64)
        · rfl
        · exact False.elim (hcp ((ofNat64_eq_zero_iff (by omega)).mp h))
      simp only [hnePriv, hcp, Bool.false_eq_true, ↓reduceIte]
      prog_enter; prog_steps_block
      prog_ext_call! (idkp_call_dealloc c privPtr privCap pa sa) => _
      prog_term
      exact Entails.trans (by sep_perm) (b40_err c errPtr pa sa hnone hpa hsa)
  by_cases hcb : pubCap = 0
  · subst hcb; simp only [beq_self_eq_true, ↓reduceIte]
    ipm update hb1 consuming hb1 by vecBufOwn_clear c.m.Block pubPtr 0 st.publicKey hlePub hbdPub
    ipm update hb2 consuming hb2 by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm update ha1 from hyp ha1
    ipm update ha0 consuming [hu48, hc1, hp1, hl1, hc2, hp2, hl2, hu48b] by hpack_a0
    ipm goal apply by hb38; ipm frame!
  · have hnePub : (BitVec.ofNat 64 pubCap == 0#64) = false := by
      cases h : (BitVec.ofNat 64 pubCap == 0#64)
      · rfl
      · exact False.elim (hcb ((ofNat64_eq_zero_iff (by omega)).mp h))
    simp only [hnePub, Bool.false_eq_true, ↓reduceIte]
    rw [show c.ab 0 + 48#64 + 8#64 = c.ab 0 + 56#64 by bv_omega]
    v5_ipm_do (prog_enter; prog_steps_block)
    rw [show c.ab 0 + 56#64 = c.ab 0 + 48#64 + 8#64 by bv_omega]
    ipm update hb1 consuming hb1 by vecBufOwn_clear c.m.Block pubPtr pubCap st.publicKey hlePub hbdPub
    ipm update hb2 consuming hb2 by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm update ha1 from hyp ha1
    ipm update ha0 consuming [hu48, hc1, hp1, hl1, hc2, hp2, hl2, hu48b] by hpack_a0
    simp only [hcb, ↓reduceIte]
    ipm have [hpu, hpb] from hyp hb1
    v5_ipm_do (prog_ext_call! (idkp_call_dealloc c pubPtr pubCap pa sa) => _)
    v5_ipm_do prog_term
    ipm goal apply by hb38; ipm frame!

private theorem b34_from (c : IdkpCtx onExit pl ctx) (k : Nat) (prefixBs : List (BitVec 8))
    (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hk11 : k < 11) (hpre_le : prefixBs.length ≤ 40)
    (hpaF : 2200000 ≤ pa) (hsaF : 36 ≤ sa)
    (hpaM : c.physMin ≤ pa - 2200000) (hsaM : c.slotsMin ≤ sa - 36) :
    ((|==> ptsToUninit (c.ab 0) 48) ∗
      RustVecU8Own c.m.Block (c.ab 0 + 48#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 72#64) .full st.privateKey ∗
      ptsToUninit (c.ab 0 + 96#64) 8 ∗
      ptsTo (c.ab 0 + 104#64) .full prefixBs ∗
      ptsToUninit (c.ab 0 + 104#64 + BitVec.ofNat 64 prefixBs.length) (40 - prefixBs.length) ∗
      (|==> ptsToUninit (c.ab 1) 8) ∗ ptsTo c.sretPtr .full c.sretInit ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 34 [.int .w64 (speTagBaseWord + BitVec.ofNat 64 k), .int .w64 c.sretPtr,
        .int .w64 (speTagBaseWord + 9#64), .int .w64 (c.ab 0 + 144#64)] := by
  have hc72 := prostCost72_bounds
  ipm enter as [hu48, [hv1, [hv2, [hu96, [hpref, [huRest, [ha1, [hsret, [hsl, hheap]]]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  dsimp only [Val.encodeLE, Val.as64]
  v5_ipm_do (prog_materialize (c.ab 0 + 104#64 + BitVec.ofNat 64 prefixBs.length))
  intro padRest hpadRest
  ipm enter as [hpRest, [[[[[[[H, hu48], hv1], hv2], hpref], ha1], hsret], hsl], hheap]
  let pad40 := prefixBs ++ padRest
  have hpad40 : pad40.length = 40 := by simp [pad40, hpadRest]; omega
  let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
  have hkl : kindBs.length = 48 := by simp [kindBs, hpad40]
  have hkno : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
  have h40_eq : (ptsTo (c.ab 0 + 104#64) .full prefixBs ∗
      ptsTo (c.ab 0 + 104#64 + BitVec.ofNat 64 prefixBs.length) .full padRest) =
      ptsTo (c.ab 0 + 104#64) .full pad40 := by
    dsimp only [pad40]; exact (ptsTo_append (by omega)).symm
  ipm have hp40 consuming [hpref, hpRest] by Entails.of_eq h40_eq
  ipm have hkb consuming [H, hp40] by
    Entails.of_eq (ptsToU64_join pad40 (by bv_omega : (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64) (by omega))
  v5_ipm_do (prog_ext_call! (idkp_call_err_from c (c.ab 0 + 96#64) kindBs pa sa
    (by have := c.hab0; bv_omega) hkl (by omega) (by omega)) => errPtr)
  v5_ipm_do (prog_term; prog_steps_block 3)
  ipm have hbox consuming H2 by prostDecodeErrInner_to_box4 c.m.Block errPtr (c := 0) [] hkno (by decide +kernel)
  ipm have hu48b consuming hkb by ptsTo_forget_bytes (c.ab 0 + 96#64) kindBs 48 hkl
  ipm goal apply by
    b36_err c errPtr st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hnone (by omega) (by omega)
  ipm frame!

private theorem b56_push (c : IdkpCtx onExit pl ctx) (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
    (st : IdentityKeyPairStructure) (pa sa : Nat)
    (hnone : IdentityKeyPairStructure.decode c.bs = none)
    (hpaP : 2200000 ≤ pa) (hsaP : 36 ≤ sa)
    (hpaM : c.physMin ≤ pa - 2200000) (hsaM : c.slotsMin ≤ sa - 36) :
    ((|==> ptsToUninit (c.ab 0) 48) ∗
      RustVecU8Own c.m.Block (c.ab 0 + 48#64) .full st.publicKey ∗
      RustVecU8Own c.m.Block (c.ab 0 + 72#64) .full st.privateKey ∗
      ptsToU64 (c.ab 0 + 96#64) .full errPtr ∗ ptsToUninit (c.ab 0 + 104#64) 40 ∗
      (|==> ptsToUninit (c.ab 1) 8) ∗ ProstDecodeErr0Own c.m.Block errPtr ∗
      ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 56 [.int .w64 (c.ab 0 + 96#64), .int .w64 msgPtr, .int .w64 c.sretPtr,
        .int .w64 (speTagBaseWord + 9#64), .int .w64 (c.ab 0 + 144#64),
        .int .w64 24#64, .int .w64 fieldPtr, .int .w64 fieldLen] := by
  obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts hpaP hsaP
  let entry : ProstStackEntry := ⟨msgPtr, 24#64, fieldPtr, fieldLen⟩
  ipm enter as [hu48, [hv1, [hv2, [hptr, [hu40, [ha1, [herr0, [hsret, [hsl, hheap]]]]]]]]]
  unfold ProstDecodeErr0Own
  ipm have exists kindBytes, [pure hkind, hinn] from hyp herr0
  v5_ipm_do prog_enter
  ipm exit
  rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
  prog_ext_call (idkp_call_err_push c (c.ab 0 + 96#64) errPtr kindBytes entry pa sa hbud) with
    ((|==> ptsToUninit (c.ab 0) 48) ∗
     RustVecU8Own c.m.Block (c.ab 0 + 48#64) .full st.publicKey ∗
     RustVecU8Own c.m.Block (c.ab 0 + 72#64) .full st.privateKey ∗
     ptsToUninit (c.ab 0 + 104#64) 40 ∗ (|==> ptsToUninit (c.ab 1) 8) ∗
     ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs)
  · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl⟩ Entails.rfl))
    sep_perm
  intro rets
  dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
  cases rets with
  | cons _ _ => exact pure_sepConj_elim_left False.elim
  | nil =>
    dsimp only [ProofLib.Arm64.V5.matchGprList]
    prog_pure_n 2; prog_load; prog_term
    ipm enter as [[hptr, [hinn', hheap']], [hu48, [hv1, [hv2, [hu40, [ha1, [hsret, hsl]]]]]]]
    have hu48b_pack : (ptsToU64 (c.ab 0 + 96#64) .full errPtr ∗ ptsToUninit (c.ab 0 + 104#64) 40) ⊢
        |==> ptsToUninit (c.ab 0 + 96#64) 48 := by
      ipm enter as [hptr, hu40]
      ipm update hu8 consuming hptr by ptsTo_forget_u64 (c.ab 0 + 96#64) errPtr
      have h8_40 : (ptsToUninit (c.ab 0 + 96#64) 8 ∗ ptsToUninit (c.ab 0 + 104#64) 40) =
          ptsToUninit (c.ab 0 + 96#64) 48 := by
        rw [← show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega]
        exact (uninit_split_2 (c.ab 0 + 96#64) 8 40 (by decide +kernel)).symm
      ipm have hu48b consuming [hu8, hu40] by Entails.of_eq h8_40
      ipm update intro; ipm goal exact hu48b
    ipm have hu48b consuming [hptr, hu40] by hu48b_pack
    ipm have hbox consuming hinn' by
      prostDecodeErrInner_to_box4 c.m.Block errPtr [entry] hkind (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4)
    ipm goal apply by
      b36_err c errPtr st (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa) hnone (by omega) (by omega)
    ipm frame!

private theorem clamp_hi_insertBits (b : BitVec 8) :
    BitVec.truncate 8 (ProofLib.V4.bvInsertBits 0 6 (64#32) (BitVec.zeroExtend 32 b)) =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  revert b; decide +kernel

private theorem b29_clamp (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa : Nat) (st : IdentityKeyPairStructure) (pk : PublicKey)
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hpk : PublicKey.deserialize st.publicKey = .ok pk)
    (hp32 : st.privateKey.length = 32)
    (hpPub : pubPtr ≠ 0#64) (hcPub : pubCap < 2 ^ 63)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    let hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    (ptsToUninit (c.ab 0) 8 ∗
      ptsToU64 (c.ab 0 + 8#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
      ptsToU8 (c.ab 0 + 16#64) .full (pk.bytes.toList[31]'(by omega)) ∗
      ptsToUninit (c.ab 0 + 17#64) 7 ∗
      ptsToU32 (c.ab 0 + 24#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
      ptsToU16 (c.ab 0 + 28#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
      ptsToUninit (c.ab 0 + 30#64) 66 ∗
      (|==> (ptsToUninit (c.ab 0 + 96#64) 1 ∗ ptsToUninit (c.ab 0 + 96#64 + 1#64) 32 ∗
        ptsToUninit (c.ab 0 + 96#64 + 33#64) 7)) ∗
      ptsToUninit (c.ab 0 + 136#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 29 [.int .w64 (BitVec.zeroExtend 64 (pk.bytes.toList[8]'(by omega))),
        .int .w64 c.sretPtr, .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr,
        .int .w64 (word64OfBytesLE pk.bytes.toList 15),
        .int .w64 (word64OfBytesLE pk.bytes.toList 0)] := by
  intro hpk32
  rw [vecBufOwn_split c.m.Block privPtr privCap st.privateKey,
      ptsTo_split32_priv privPtr st.privateKey hp32]
  prog_enter; prog_steps_block
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo c.sretPtr .full c.sretInit ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo72_split_ok c.sretPtr c.sretInit c.hsret_init)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) ?_
  refine Entails.trans (AtomSep.bupd_mono ?_) (AtomSep.IPM.ElimBupd.elim_bupd (L := AtomSep.IPM.instIpmLogicAtomSep))
  prog_steps_block
  simp only [Val.encodeLE, Val.asInt, Val.as64, Val.as128, ↓reduceDIte]
  rw [clamp_hi_insertBits, clamp_lo_trunc]
  have hres_pack : (ptsTo c.sretPtr .full [0#8] ∗
      ptsTo (c.sretPtr + 1#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 0)) ∗
      ptsTo (c.sretPtr + 9#64) .full [pk.bytes.toList[8]'(by omega)] ∗
      ptsTo (c.sretPtr + 10#64) .full (leBytes32 (word32OfBytesLE pk.bytes.toList 9)) ∗
      ptsTo (c.sretPtr + 14#64) .full (leBytes16 (word16OfBytesLE pk.bytes.toList 13)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 15)) ∗
      ptsTo (c.sretPtr + 24#64) .full (leBytes64 (word64OfBytesLE pk.bytes.toList 23)) ∗
      ptsTo (c.sretPtr + 32#64) .full [pk.bytes.toList[31]'(by omega)] ∗
      ptsTo (c.sretPtr + 33#64) .full [st.privateKey[0]'(by omega) &&& 0xf8#8] ∗
      ptsTo (c.sretPtr + 34#64) .full (leBytes32 (word32OfBytesLE st.privateKey 1)) ∗
      ptsTo (c.sretPtr + 38#64) .full (leBytes32 (word32OfBytesLE st.privateKey 5)) ∗
      ptsTo (c.sretPtr + 42#64) .full (leBytes32 (word32OfBytesLE st.privateKey 9)) ∗
      ptsTo (c.sretPtr + 46#64) .full (leBytes16 (word16OfBytesLE st.privateKey 13)) ∗
      ptsTo (c.sretPtr + 48#64) .full (leBytes128 (word128OfBytesLE st.privateKey 15)) ∗
      ptsTo (c.sretPtr + 64#64) .full [(st.privateKey[31]'(by omega) &&& 0x7f#8) ||| 0x40#8] ∗
      ptsTo (c.sretPtr + 65#64) .full (c.sretInit.drop 65)) ⊢
      IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) := by
    let skVec : List.Vector (BitVec 8) 32 := ⟨st.privateKey, hp32⟩
    have hok_eq : tryFromIdentityKeyPair c.bs = .ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar skVec⟩) := by
      unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey
      rw [hdec]; dsimp only; rw [hpk]; simp only [hp32, ↓reduceDIte]; rfl
    have hpk_join : (ptsToU64 (c.sretPtr + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
        ptsToU8 (c.sretPtr + 9#64) .full (pk.bytes.toList[8]'(by omega)) ∗
        ptsToU32 (c.sretPtr + 10#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
        ptsToU16 (c.sretPtr + 14#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
        ptsToU64 (c.sretPtr + 16#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
        ptsToU64 (c.sretPtr + 24#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
        ptsToU8 (c.sretPtr + 32#64) .full (pk.bytes.toList[31]'(by omega))) =
        ptsTo (c.sretPtr + 1#64) .full pk.bytes.toList := by
      rw [ptsTo_split32_pk (c.sretPtr + 1#64) pk.bytes.toList hpk32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hsk_join : (ptsToU8 (c.sretPtr + 33#64) .full (st.privateKey[0]'(by omega) &&& 0xf8#8) ∗
        ptsToU32 (c.sretPtr + 34#64) .full (word32OfBytesLE st.privateKey 1) ∗
        ptsToU32 (c.sretPtr + 38#64) .full (word32OfBytesLE st.privateKey 5) ∗
        ptsToU32 (c.sretPtr + 42#64) .full (word32OfBytesLE st.privateKey 9) ∗
        ptsToU16 (c.sretPtr + 46#64) .full (word16OfBytesLE st.privateKey 13) ∗
        ptsToU128 (c.sretPtr + 48#64) .full (word128OfBytesLE st.privateKey 15) ∗
        ptsToU8 (c.sretPtr + 64#64) .full ((st.privateKey[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
        ptsTo (c.sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList := by
      rw [← ptsTo_join32_clamped (c.sretPtr + 33#64) st.privateKey hp32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hres_ok : (ptsToU8 c.sretPtr .full 0#8 ∗ ptsTo (c.sretPtr + 1#64) .full pk.bytes.toList ∗
        ptsTo (c.sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList ∗
        ptsTo (c.sretPtr + 65#64) .full (c.sretInit.drop 65)) ⊢
        IdentityKeyPairResultOwn c.m.Block c.sretPtr (tryFromIdentityKeyPair c.bs) := by
      rw [hok_eq]; unfold IdentityKeyPairResultOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
      refine Entails.trans ?_ (sepExists_intro _ (c.sretInit.drop 65))
      refine pure_sepConj_intro_left ⟨c.hsret_bd, by simp [c.hsret_init]⟩ ?_
      rw [show (c.sretPtr + 1#64) + 32#64 = c.sretPtr + 33#64 by bv_omega]
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega)
          (AtomSep.sepConj_mono (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega) Entails.rfl)
            (pure_sepConj_intro_left (by have := c.hsret_bd; bv_omega) Entails.rfl)))))
      sep_perm
    refine Entails.trans ?_ hres_ok
    rw [← hpk_join, ← hsk_join]
    unfold ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128
    sep_perm
  have ha0_pack : (ptsToUninit (c.ab 0) 8 ∗
      ptsToU64 (c.ab 0 + 8#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
      ptsToU8 (c.ab 0 + 16#64) .full (pk.bytes.toList[31]'(by omega)) ∗
      ptsToUninit (c.ab 0 + 17#64) 7 ∗
      ptsToU32 (c.ab 0 + 24#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
      ptsToU16 (c.ab 0 + 28#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
      ptsToUninit (c.ab 0 + 30#64) 66 ∗
      (|==> (ptsToUninit (c.ab 0 + 96#64) 1 ∗ ptsToUninit (c.ab 0 + 96#64 + 1#64) 32 ∗
        ptsToUninit (c.ab 0 + 96#64 + 33#64) 7)) ∗
      ptsToUninit (c.ab 0 + 136#64) 8) ⊢ |==> ptsToUninit (c.ab 0) 144 := by
    ipm enter as [hu0, [h8s, [h16s, [h17s, [h24s, [h28s, [hu66, [h96, hu8_top]]]]]]]]
    ipm update [u96, [u97, u129]] from hyp h96
    ipm update us8 consuming h8s by ptsTo_forget_u64 (c.ab 0 + 8#64) _
    ipm update us16 consuming h16s by ptsTo_forget_bytes (c.ab 0 + 16#64) [pk.bytes.toList[31]'(by omega)] 1 rfl
    ipm update us24 consuming h24s by ptsTo_forget_bytes (c.ab 0 + 24#64) (leBytes32 _) 4 (AtomSep.Pure.leBytes32_length _)
    ipm update us28 consuming h28s by ptsTo_forget_bytes (c.ab 0 + 28#64) (leBytes16 _) 2 (AtomSep.Pure.leBytes16_length _)
    ipm have ha0 consuming [hu0, us8, us16, h17s, us24, us28, hu66, u96, u97, u129, hu8_top] by
      Entails.of_eq (uninit144_join_ok (c.ab 0))
    ipm update intro; ipm goal exact ha0
  have hpriv_pack : (ptsToU8 privPtr .full (st.privateKey[0]'(by omega)) ∗
      ptsToU32 (privPtr + 1#64) .full (word32OfBytesLE st.privateKey 1) ∗
      ptsToU32 (privPtr + 5#64) .full (word32OfBytesLE st.privateKey 5) ∗
      ptsToU32 (privPtr + 9#64) .full (word32OfBytesLE st.privateKey 9) ∗
      ptsToU16 (privPtr + 13#64) .full (word16OfBytesLE st.privateKey 13) ∗
      ptsToU128 (privPtr + 15#64) .full (word128OfBytesLE st.privateKey 15) ∗
      ptsToU8 (privPtr + 31#64) .full (st.privateKey[31]'(by omega)) ∗
      (if privCap = 0 then emp else
        ptsToUninit (privPtr + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗
        c.m.Block privPtr privCap)) ⊢
      |==> (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ c.m.Block privPtr privCap) := by
    ipm enter as [pr0, [pr1, [pr5, [pr9, [pr13, [pr15, [pr31, hprivR]]]]]]]
    ipm have hprivB consuming [pr0, pr1, pr5, pr9, pr13, pr15, pr31] by
      Entails.of_eq (ptsTo_split32_priv privPtr st.privateKey hp32).symm
    ipm have hpriv consuming [hprivB, hprivR] by
      Entails.of_eq (vecBufOwn_split c.m.Block privPtr privCap st.privateKey).symm
    ipm goal apply by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm frame!
  refine Entails.trans (Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_left _ hres_pack)
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ ha0_pack))
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv_pack)))))) ?_
  by_cases hcb : pubCap = 0
  · subst hcb
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    prog_enter; prog_term; prog_term
    refine Entails.trans ?_
      (ProofLib.Core.V5.wpBlockTerm_bupd_of_absorbs (A := arm64V4Arch)
        (fn := protoIdentityKeyPairTryFrom_l2) (blkId := 50) (post := idkpPost c)
        (fuel := 4) (postBupd := true) (fun _ _ => Entails.of_eq (AtomSep.bupd_trans _)) (by decide +kernel))
    ipm enter as [hres, [ha0, [hprivCl, [[ha1, hpubCl], [hsl, hheap]]]]]
    ipm update ha0 from hyp ha0
    ipm update hprivCl from hyp hprivCl
    ipm update intro
    ipm goal apply by b50_free_priv c privPtr privCap pa sa hcPriv hpPriv hpa hsa
    ipm frame!
  · have hne0 : (BitVec.ofNat 64 pubCap != 0#64) = true := by
      rw [bne_iff_ne]; intro heq; exact hcb ((ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mpr heq))
    simp only [hne0, hcb, ↓reduceIte]
    ipm enter as [hres, [ha0, [hprivCl, [[ha1, [hpu, hpb]], [hsl, hheap]]]]]
    ipm update ha0 from hyp ha0
    ipm update hprivCl from hyp hprivCl
    ipm goal apply by b49_free_pub c pubPtr privPtr pubCap privCap pa sa hcb hpPub hcPriv hpPriv hpa hsa
    ipm frame!

private theorem b28_ok (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa : Nat) (st : IdentityKeyPairStructure) (pk : PublicKey)
    (pad7 : List (BitVec 8))
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hpk : PublicKey.deserialize st.publicKey = .ok pk) (hpad7 : pad7.length = 7)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 96 ∗ ptsTo (c.ab 0 + 96#64) .full [0#8] ∗
      ptsToU64 (c.ab 0 + 97#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
      ptsToU8 (c.ab 0 + 105#64) .full (pk.bytes.toList[8]'(by have := pk.bytes.toList_length; omega)) ∗
      ptsToU32 (c.ab 0 + 106#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
      ptsToU16 (c.ab 0 + 110#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
      ptsToU64 (c.ab 0 + 112#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
      ptsToU64 (c.ab 0 + 120#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
      ptsToU8 (c.ab 0 + 128#64) .full (pk.bytes.toList[31]'(by have := pk.bytes.toList_length; omega)) ∗
      ptsTo (c.ab 0 + 96#64 + 33#64) .full pad7 ∗
      ptsToUninit (c.ab 0 + 136#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 28 [.int .w64 (BitVec.zeroExtend 64 (pk.bytes.toList[8]'(by have := pk.bytes.toList_length; omega))),
        .int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64), .int .w64 (c.ab 0 + 144#64),
        .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr,
        .int .w64 (BitVec.ofNat 64 st.privateKey.length)] := by
  have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
  ipm enter as [hu96, [ht0, [pk0, [pk8, [pk9, [pk13, [pk15, [pk23, [pk31, [hp7, [hu8_top, [ha1, [hpubCl, [hpriv, [hsret, [hsl, hheap]]]]]]]]]]]]]]]]
  ipm have [hu0, [h8s, [h16s, [h17s, [h24s, [h28s, hu66]]]]]] consuming hu96 by
    Entails.of_eq (uninit96_split_priv (c.ab 0))
  v5_ipm_do (prog_enter; prog_steps_block)
  have hforget_pk : (ptsTo (c.ab 0 + 96#64) .full [0#8] ∗
      ptsToU64 (c.ab 0 + 97#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
      ptsToU8 (c.ab 0 + 105#64) .full (pk.bytes.toList[8]'(by omega)) ∗
      ptsToU32 (c.ab 0 + 106#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
      ptsToU16 (c.ab 0 + 110#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗
      ptsToU64 (c.ab 0 + 112#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
      ptsToU64 (c.ab 0 + 120#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗
      ptsToU8 (c.ab 0 + 128#64) .full (pk.bytes.toList[31]'(by omega)) ∗
      ptsTo (c.ab 0 + 96#64 + 33#64) .full pad7) ⊢
      |==> (ptsToUninit (c.ab 0 + 96#64) 1 ∗ ptsToUninit (c.ab 0 + 96#64 + 1#64) 32 ∗
        ptsToUninit (c.ab 0 + 96#64 + 33#64) 7) := by
    ipm enter as [ht0, [pk0, [pk8, [pk9, [pk13, [pk15, [pk23, [pk31, hp7]]]]]]]]
    ipm update u96 consuming ht0 by ptsTo_forget_bytes (c.ab 0 + 96#64) [0#8] 1 rfl
    ipm update u129 consuming hp7 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 33#64) pad7 7 hpad7
    rw [show c.ab 0 + 97#64 = c.ab 0 + 96#64 + 1#64 by bv_omega,
        show c.ab 0 + 105#64 = c.ab 0 + 96#64 + 1#64 + 8#64 by bv_omega,
        show c.ab 0 + 106#64 = c.ab 0 + 96#64 + 1#64 + 9#64 by bv_omega,
        show c.ab 0 + 110#64 = c.ab 0 + 96#64 + 1#64 + 13#64 by bv_omega,
        show c.ab 0 + 112#64 = c.ab 0 + 96#64 + 1#64 + 15#64 by bv_omega,
        show c.ab 0 + 120#64 = c.ab 0 + 96#64 + 1#64 + 23#64 by bv_omega,
        show c.ab 0 + 128#64 = c.ab 0 + 96#64 + 1#64 + 31#64 by bv_omega]
    have hpk_re := (ptsTo_split32_pk (c.ab 0 + 96#64 + 1#64) pk.bytes.toList hpk32).symm
    ipm have hpkB consuming [pk0, pk8, pk9, pk13, pk15, pk23, pk31] by Entails.of_eq hpk_re
    ipm update u97 consuming hpkB by ptsTo_forget_bytes (c.ab 0 + 96#64 + 1#64) pk.bytes.toList 32 hpk32
    ipm update intro; ipm frame!
  by_cases hp32 : st.privateKey.length = 32
  · simp only [hp32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Val.encodeLE]
    ipm have h96 consuming [ht0, pk0, pk8, pk9, pk13, pk15, pk23, pk31, hp7] by hforget_pk
    ipm goal apply by
      b29_clamp c pubPtr privPtr pubCap privCap pa sa st pk hdec hpk hp32
        hpPub hcPub hlePriv hcPriv hpPriv hbdPriv hpa hsa
    ipm frame!
  · have hne32 : (BitVec.ofNat 64 st.privateKey.length != 32#64) = true := by
      rw [bne_iff_ne]; intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hp32 ht
    simp only [hne32, ↓reduceIte]
    dsimp only [Val.encodeLE]
    ipm update [u96, [u97, u129]] consuming [ht0, pk0, pk8, pk9, pk13, pk15, pk23, pk31, hp7] by hforget_pk
    ipm update hprivCl consuming hpriv by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm update us8 consuming H by ptsTo_forget_u64 (c.ab 0 + 8#64) _
    ipm update us16 consuming H1 by ptsTo_forget_bytes (c.ab 0 + 16#64) [pk.bytes.toList[31]'(by omega)] 1 rfl
    ipm update us24 consuming H111 by ptsTo_forget_bytes (c.ab 0 + 24#64) (leBytes32 _) 4 (AtomSep.Pure.leBytes32_length _)
    ipm update us28 consuming H11 by ptsTo_forget_bytes (c.ab 0 + 28#64) (leBytes16 _) 2 (AtomSep.Pure.leBytes16_length _)
    ipm have ha0 consuming [hu0, us8, us16, h17s, us24, us28, hu66, u96, u97, u129, hu8_top] by
      Entails.of_eq (uninit144_join_ok (c.ab 0))
    have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyLength st.privateKey.length) := by
      unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey
      rw [hdec]; dsimp only; rw [hpk]; simp [hp32]; rfl
    ipm goal apply by
      b48_spe c 9 (.badKeyLength st.privateKey.length) (BitVec.ofNat 64 st.privateKey.length)
        pubPtr privPtr pubCap privCap pa sa herr (by decide +kernel) (by decide +kernel) (fun _ h => h)
        hcPub hpPub hcPriv hpPriv hpa hsa
    ipm frame!

private theorem b25_bad_len (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa n : Nat) (st : IdentityKeyPairStructure) (pad7 tail16 : List (BitVec 8))
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hbl : PublicKey.deserialize st.publicKey = .error (.badKeyLength n))
    (hpad7 : pad7.length = 7) (htail16 : tail16.length = 16)
    (hcPub : pubCap < 2 ^ 63) (hpPub : pubPtr ≠ 0#64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63) (hpPriv : privPtr ≠ 0#64)
    (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 96 ∗ ptsTo (c.ab 0 + 96#64) .full [1#8] ∗
      ptsTo (c.ab 0 + 96#64 + 1#64) .full pad7 ∗
      ptsToU8 (c.ab 0 + 104#64) .full 2#8 ∗ ptsToU8 (c.ab 0 + 105#64) .full 0#8 ∗
      ptsTo (c.ab 0 + 106#64) .full (List.replicate 6 0#8) ∗
      ptsToU64 (c.ab 0 + 112#64) .full (BitVec.ofNat 64 n) ∗
      ptsTo (c.ab 0 + 96#64 + 24#64) .full tail16 ∗
      ptsToUninit (c.ab 0 + 136#64) 8 ∗ ptsToUninit (c.ab 1) 8 ∗
      (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ c.m.Block pubPtr pubCap) ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 25 [.int .w64 0#64, .int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
        .int .w64 (c.ab 0 + 144#64), .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr] := by
  ipm enter as [hu96, [ht0, [hp7, [hb104, [hb105, [hb106, [hlenN, [ht16, [hu8_top, [ha1, [hpubCl, [hpriv, [hsret, [hsl, hheap]]]]]]]]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block)
  ipm update hprivCl consuming hpriv by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
  ipm update u96 consuming ht0 by ptsTo_forget_bytes (c.ab 0 + 96#64) [1#8] 1 rfl
  ipm update u97 consuming hp7 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 1#64) pad7 7 hpad7
  ipm update u104 consuming hb104 by ptsTo_forget_bytes (c.ab 0 + 104#64) [2#8] 1 rfl
  ipm update u105 consuming hb105 by ptsTo_forget_bytes (c.ab 0 + 105#64) [0#8] 1 rfl
  ipm update u106 consuming hb106 by ptsTo_forget_bytes (c.ab 0 + 106#64) (List.replicate 6 0#8) 6 rfl
  rw [show c.ab 0 + 112#64 = c.ab 0 + 96#64 + 16#64 by bv_omega]
  ipm update u112 consuming hlenN by ptsTo_forget_u64 (c.ab 0 + 96#64 + 16#64) (BitVec.ofNat 64 n)
  ipm update u120 consuming ht16 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 24#64) tail16 16 htail16
  ipm have ha0 consuming [hu96, u96, u97, u104, u105, u106, u112, u120, hu8_top] by
    Entails.of_eq (uninit144_join_bl (c.ab 0))
  have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyLength n) := by
    unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbl]; rfl
  rw [show (BitVec.ofNat 64 n &&& 0xffffffffffffff00#64) ||| (BitVec.ofNat 64 n &&& 0xff#64) =
      BitVec.ofNat 64 n by
    rw [← BitVec.and_or_distrib_left,
        show (0xffffffffffffff00#64 : BitVec 64) ||| 0xff#64 = BitVec.allOnes 64 from rfl,
        BitVec.and_allOnes]]
  ipm goal apply by
    b48_spe c 9 (.badKeyLength n) (BitVec.ofNat 64 n) pubPtr privPtr pubCap privCap pa sa herr
      (by decide +kernel) (by decide +kernel) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa
  ipm frame!

private theorem b24_val (c : IdkpCtx onExit pl ctx) (pubPtr privPtr : BitVec 64)
    (pubCap privCap pa sa : Nat) (st : IdentityKeyPairStructure)
    (hdec : IdentityKeyPairStructure.decode c.bs = some st)
    (hlePub : st.publicKey.length ≤ pubCap) (hcPub : pubCap < 2 ^ 63)
    (hpPub : pubPtr ≠ 0#64) (hbdPub : pubPtr.toNat + pubCap ≤ 2 ^ 64)
    (hlePriv : st.privateKey.length ≤ privCap) (hcPriv : privCap < 2 ^ 63)
    (hpPriv : privPtr ≠ 0#64) (hbdPriv : privPtr.toNat + privCap ≤ 2 ^ 64)
    (hpa : c.physMin ≤ pa) (hsa : c.slotsMin ≤ sa) :
    (ptsToUninit (c.ab 0) 144 ∗ ptsToUninit (c.ab 1) 8 ∗
      VecBufOwn c.m.Block pubPtr pubCap st.publicKey ∗
      VecBufOwn c.m.Block privPtr privCap st.privateKey ∗
      ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ c.m.Heap pa sa) ⊢
      c.wp 24 [.int .w64 (BitVec.ofNat 64 st.publicKey.length), .int .w64 c.sretPtr,
        .int .w64 (speTagBaseWord + 9#64), .int .w64 (c.ab 0 + 144#64),
        .int .w64 pubPtr, .int .w64 (BitVec.ofNat 64 privCap),
        .int .w64 (BitVec.ofNat 64 pubCap), .int .w64 privPtr,
        .int .w64 (BitVec.ofNat 64 st.privateKey.length)] := by
  ipm enter as [ha0, [ha1, [hpub, [hpriv, [hsret, [hsl, hheap]]]]]]
  ipm have [hu96, [hu40, hu8_top]] consuming ha0 by Entails.of_eq (uninit144_split_val (c.ab 0))
  ipm have [hpubBytes, hpubRest] consuming hpub by Entails.of_eq (vecBufOwn_split c.m.Block pubPtr pubCap st.publicKey)
  v5_ipm_do (prog_enter; prog_steps_block)
  have h96_40 : (c.ab 0 + 96#64).toNat + 40 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hpub_bd : pubPtr.toNat + st.publicKey.length ≤ 2 ^ 64 := by omega
  v5_ipm_do (prog_ext_call! (idkp_call_pubkey c (c.ab 0 + 96#64) pubPtr st.publicKey) => _)
  · exact ⟨by bv_omega, rfl, rfl, by omega, h96_40, hpub_bd⟩
  ipm have hpub consuming [hpubBytes, hpubRest] by Entails.of_eq (vecBufOwn_split c.m.Block pubPtr pubCap st.publicKey).symm
  ipm update hpubCl consuming hpub by vecBufOwn_clear c.m.Block pubPtr pubCap st.publicKey hlePub hbdPub
  rcases pubKeyDeser_exhaustive st.publicKey with hnk | ⟨t, hbt⟩ | ⟨n, hbl⟩ | ⟨pk, hpk⟩
  · rw [hnk]; dsimp only [CurvePubKeyResultOwn]
    ipm have exists pad7, exists tail24, [pure hpkp, [ht0, [hp7, [hw8, ht24]]]] from hyp H2
    obtain ⟨_, hpad7, htail24⟩ := hpkp
    have hsplit8 : ptsTo (c.ab 0 + 96#64 + 8#64) .full (leBytes64 0#64) =
        (ptsToU8 (c.ab 0 + 104#64) .full 0#8 ∗ ptsToU8 (c.ab 0 + 105#64) .full 0#8 ∗
         ptsTo (c.ab 0 + 106#64) .full (List.replicate 6 0#8)) := by
      rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega,
          show leBytes64 0#64 = [0#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]
      unfold ptsToU8; rw [ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel)]
      simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    ipm have [hb104, [hb105, hb106]] consuming hw8 by Entails.of_eq hsplit8
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block)
    ipm update hprivCl consuming hpriv by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm update u96 consuming ht0 by ptsTo_forget_bytes (c.ab 0 + 96#64) [1#8] 1 rfl
    ipm update u97 consuming hp7 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 1#64) pad7 7 hpad7
    ipm update u104 consuming hb104 by ptsTo_forget_bytes (c.ab 0 + 104#64) [0#8] 1 rfl
    ipm update u105 consuming hb105 by ptsTo_forget_bytes (c.ab 0 + 105#64) [0#8] 1 rfl
    ipm update u106 consuming hb106 by ptsTo_forget_bytes (c.ab 0 + 106#64) (List.replicate 6 0#8) 6 rfl
    ipm update u112 consuming ht24 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 16#64) tail24 24 htail24
    ipm have ha0 consuming [hu96, u96, u97, u104, u105, u106, u112, hu8_top] by
      Entails.of_eq (uninit144_join_nk (c.ab 0))
    have herr : tryFromIdentityKeyPair c.bs = .error .noKeyTypeIdentifier := by
      unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hnk]; rfl
    ipm goal apply by
      b48_spe c 7 .noKeyTypeIdentifier 0#64 pubPtr privPtr pubCap privCap pa sa herr
        (by decide +kernel) (by decide +kernel) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa
    ipm frame!
  · rw [hbt]; dsimp only [CurvePubKeyResultOwn]
    ipm have exists pad7, exists tail30, [pure hpkp, [ht0, [hp7, [hw2, ht30]]]] from hyp H2
    obtain ⟨_, hpad7, htail30⟩ := hpkp
    have hsplit2 : ptsTo (c.ab 0 + 96#64 + 8#64) .full [1#8, t] =
        (ptsToU8 (c.ab 0 + 104#64) .full 1#8 ∗ ptsToU8 (c.ab 0 + 105#64) .full t) := by
      rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega]; unfold ptsToU8
      rw [show [1#8, t] = [1#8] ++ [t] from rfl, ptsTo_append (by simp), List.length_singleton, BitVec.add_assoc]; rfl
    ipm have [hb104, hb105] consuming hw2 by Entails.of_eq hsplit2
    v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block; prog_enter; prog_steps_block)
    ipm update hprivCl consuming hpriv by vecBufOwn_clear c.m.Block privPtr privCap st.privateKey hlePriv hbdPriv
    ipm update u96 consuming ht0 by ptsTo_forget_bytes (c.ab 0 + 96#64) [1#8] 1 rfl
    ipm update u97 consuming hp7 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 1#64) pad7 7 hpad7
    ipm update u104 consuming hb104 by ptsTo_forget_bytes (c.ab 0 + 104#64) [1#8] 1 rfl
    ipm update u105 consuming hb105 by ptsTo_forget_bytes (c.ab 0 + 105#64) [t] 1 rfl
    ipm update u106 consuming ht30 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 10#64) tail30 30 htail30
    ipm have ha0 consuming [hu96, u96, u97, u104, u105, u106, hu8_top] by
      Entails.of_eq (uninit144_join_bt (c.ab 0))
    have herr : tryFromIdentityKeyPair c.bs = .error (.badKeyType t) := by
      unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbt]; rfl
    have ht8 : ∀ b : BitVec 8, BitVec.zeroExtend 64 b &&& 255#64 = BitVec.zeroExtend 64 b := by
      decide +kernel
    rw [ht8 t]
    ipm goal apply by
      b48_spe c 8 (.badKeyType t) (BitVec.zeroExtend 64 t) pubPtr privPtr pubCap privCap pa sa herr
        (by decide +kernel) (by decide +kernel) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa
    ipm frame!
  · rw [hbl]; dsimp only [CurvePubKeyResultOwn]
    ipm have exists pad7, exists tail16, [pure hpkp, [ht0, [hp7, [hw8, [hlenN, ht16]]]]] from hyp H2
    obtain ⟨_, hpad7, htail16⟩ := hpkp
    have hsplit8 : ptsTo (c.ab 0 + 96#64 + 8#64) .full (leBytes64 2#64) =
        (ptsToU8 (c.ab 0 + 104#64) .full 2#8 ∗ ptsToU8 (c.ab 0 + 105#64) .full 0#8 ∗
         ptsTo (c.ab 0 + 106#64) .full (List.replicate 6 0#8)) := by
      rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega,
          show leBytes64 2#64 = [2#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]
      unfold ptsToU8; rw [ptsTo_append (by decide +kernel), ptsTo_append (by decide +kernel)]
      simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    ipm have [hb104, [hb105, hb106]] consuming hw8 by Entails.of_eq hsplit8
    rw [show c.ab 0 + 96#64 + 16#64 = c.ab 0 + 112#64 by bv_omega]
    v5_ipm_do prog_steps_block
    ipm goal apply by
      b25_bad_len c pubPtr privPtr pubCap privCap pa sa n st pad7 tail16 hdec hbl hpad7 htail16
        hcPub hpPub hlePriv hcPriv hpPriv hbdPriv hpa hsa
    ipm frame!
  · rw [hpk]; dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
    ipm have exists pad7, [pure hpkp, [ht0, [[pure _hpk, hpkB], hp7]]] from hyp H2
    obtain ⟨_, hpad7⟩ := hpkp
    have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
    ipm have [pk0, [pk8, [pk9, [pk13, [pk15, [pk23, pk31]]]]]] consuming hpkB by
      Entails.of_eq (ptsTo_split32_pk (c.ab 0 + 96#64 + 1#64) pk.bytes.toList hpk32)
    rw [show c.ab 0 + 96#64 + 1#64 + 8#64 = c.ab 0 + 105#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 + 9#64 = c.ab 0 + 106#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 + 13#64 = c.ab 0 + 110#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 + 15#64 = c.ab 0 + 112#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 + 23#64 = c.ab 0 + 120#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 + 31#64 = c.ab 0 + 128#64 by bv_omega,
        show c.ab 0 + 96#64 + 1#64 = c.ab 0 + 97#64 by bv_omega]
    v5_ipm_do prog_steps_block
    ipm goal apply by
      b28_ok c pubPtr privPtr pubCap privCap pa sa st pk pad7 hdec hpk hpad7
        hcPub hpPub hlePriv hcPriv hpPriv hbdPriv hpa hsa
    ipm frame!

private theorem idkp_call_varint_slice (c : IdkpCtx onExit pl ctx) (s : c.B.S)
    (cur : List (BitVec 8)) (sretPtr dataPtr : BitVec 64)
    (hs : c.B.Inv s cur.length) (hne : 1 ≤ cur.length)
    (hpre : ∃ hne' : cur ≠ [], 11 ≤ cur.length ∨ (cur.getLast hne').getLsbD 7 = false)
    (hcap : cur.length ≤ FILE_CAP)
    (hsret_bd : sretPtr.toNat + 24 ≤ 2 ^ 64) (hdata_bd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (idkpExt onExit pl ctx c.subStack).calls 1 2
      (mkV4GprSpec 2 3 0
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0 = sretPtr ∧ x1 = dataPtr ∧ x2 = BitVec.ofNat 64 cur.length⌝ ∗
            ptsToUninit sretPtr 24 ∗ ptsTo dataPtr c.dqSlice cur ∗ c.B.Heap s
          | _ => ⌜False⌝)
        (fun _ _ =>
          ptsTo dataPtr c.dqSlice cur ∗
          match decodeVarint cur with
          | none =>
            ∃ₛ (errPtr : BitVec 64) (pad8 : List (BitVec 8)), ⌜pad8.length = 8⌝ ∗
              ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full errPtr ∗
              ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own c.m.Block errPtr ∗
              idkpErrHeap c.m c.physMin c.slotsMin
          | some (v, rest) =>
            ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full v ∗
            ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (cur.length - rest.length)) ∗
            c.B.Heap s)) := by
  refine idkpExt_call_gpr (nArgs := 3) (nRets := 0)
    (abiSpec := idkpVarintSliceSpec c.m.Block (c.B.Heap s) (idkpErrHeap c.m c.physMin c.slotsMin)
      sretPtr dataPtr c.dqSlice cur c.subStack)
    rfl (Nat.le_refl _)
    (fun rb => by
      dsimp only [aapcs64GprVals, idkpVarintSliceSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
        pure_sepConj_intro_left ⟨h0, h1, h2, hpre, hcap, hsret_bd, hdata_bd⟩ Entails.rfl)
    (fun _ _ => by dsimp only [idkpVarintSliceSpec]; cases decodeVarint cur <;> exact Entails.rfl)
    (c.B.varint_slice_ok s cur sretPtr dataPtr hs hne)

private theorem idkp_call_varint_slow (c : IdkpCtx onExit pl ctx) (s : c.B.S)
    (cur : List (BitVec 8)) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (hs : c.B.Inv s cur.length) (hne : 1 ≤ cur.length)
    (hlt64 : cur.length < 2 ^ 64) (hdata_bd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (idkpExt onExit pl ctx c.subStack).calls 3 4
      (mkV4GprSpec 4 1 2
        (fun xs => match xs with
          | [x0] =>
            ⌜x0 = bufPtrPtr⌝ ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
            SliceRefOwn slicePtr dataPtr cur.length ∗ ptsTo dataPtr c.dqSlice cur ∗ c.B.Heap s
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0, r1] =>
            match CryptoVerification.LibsignalTripleRatchet.varintSlow cur with
            | some (val, k) =>
              ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗
              SliceRefOwn slicePtr (dataPtr + BitVec.ofNat 64 k) (cur.length - k) ∗
              ptsTo dataPtr c.dqSlice cur ∗ c.B.Heap s
            | none =>
              ptsToU64 bufPtrPtr .full slicePtr ∗
              SliceRefOwn slicePtr (dataPtr + BitVec.ofNat 64 (min 10 cur.length))
                (cur.length - min 10 cur.length) ∗
              ptsTo dataPtr c.dqSlice cur ∗
              ∃ₛ padBs : List (BitVec 8), ⌜r0 = 1#64 ∧ padBs.length = 40⌝ ∗
                ProstDecodeErrorInnerOwn c.m.Block r1 (leBytes64 invalidVarintKindWord ++ padBs) 0 [] ∗
                idkpErrHeap c.m c.physMin c.slotsMin
          | _ => ⌜False⌝)) := by
  refine idkpExt_call_gpr (nArgs := 1) (nRets := 2)
    (abiSpec := decodeVarintSlowCallSpec c.subStack bufPtrPtr slicePtr dataPtr .full c.dqSlice cur
      (c.B.Heap s) (fun kb bp => ProstDecodeErrorInnerOwn c.m.Block bp kb 0 [] ∗
        idkpErrHeap c.m c.physMin c.slotsMin))
    rfl (Nat.le_refl _)
    (fun rb => by
      dsimp only [aapcs64GprVals, decodeVarintSlowCallSpec]
      refine pure_sepConj_elim_left fun h0 =>
        pure_sepConj_intro_left ⟨h0, hlt64, hdata_bd⟩ Entails.rfl)
    (fun _ rb' => by
      dsimp only [aapcs64GprVals, decodeVarintSlowCallSpec, DecodeVarintSlowPost]
      cases CryptoVerification.LibsignalTripleRatchet.varintSlow cur <;> exact Entails.rfl)
    (c.B.varint_slow_ok s cur bufPtrPtr slicePtr dataPtr hs hne)

private theorem idkp_call_skip_field (c : IdkpCtx onExit pl ctx) (s : c.B.S) (curLen : Nat)
    (wt : WireType) (tag : BitVec 32) (bufPtrPtr slicePtr dataPtr : BitVec 64)
    (rest : List (BitVec 8))
    (hs : c.B.Inv s curLen) (hlt : rest.length + 1 ≤ curLen) (hcap : rest.length ≤ FILE_CAP) :
    (idkpExt onExit pl ctx c.subStack).calls 2 3
      (mkV4GprSpec 3 4 1
        (fun xs => match xs with
          | [x0, x1, x2, x3] =>
            ⌜x0 = BitVec.ofNat 64 wt.toNat ∧ x1 = BitVec.zeroExtend 64 tag ∧
              x2 = bufPtrPtr ∧ x3 = 100#64⌝ ∗
            ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗ ptsTo dataPtr c.dqSlice rest ∗ c.B.Heap s
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            ptsTo dataPtr c.dqSlice rest ∗
            match skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
            | none =>
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ProstDecodeErr0Own c.m.Block r0 ∗ idkpErrHeap c.m c.physMin c.slotsMin
            | some nextBs =>
              ⌜r0 = 0#64⌝ ∗
              ProstBufCursorOwn bufPtrPtr slicePtr
                (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗ c.B.Heap s
          | _ => ⌜False⌝)) := by
  refine idkpExt_call_gpr (nArgs := 4) (nRets := 1)
    (abiSpec := idkpSkipFieldSpec c.m.Block (c.B.Heap s) (idkpErrHeap c.m c.physMin c.slotsMin)
      wt tag bufPtrPtr slicePtr dataPtr c.dqSlice rest c.subStack)
    rfl (Nat.le_refl _)
    (fun rb => by
      dsimp only [aapcs64GprVals, idkpSkipFieldSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3⟩ =>
        pure_sepConj_intro_left ⟨by rw [h0]; exact wt_ofNat64_trunc8 wt,
          by rw [h1]; bv_omega, h2, by rw [h3]; decide +kernel, hcap⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [aapcs64GprVals, idkpSkipFieldSpec]
      cases skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest <;> exact Entails.rfl)
    (c.B.skip_field_ok s curLen wt tag bufPtrPtr slicePtr dataPtr rest hs hlt)

private theorem idkp_call_bytes_merge_1 (c : IdkpCtx onExit pl ctx) (s : c.B.S) (curLen : Nat)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (oldBs rest : List (BitVec 8))
    (hs : c.B.Inv s curLen) (hlt : rest.length + 1 ≤ curLen) (hcap : rest.length ≤ FILE_CAP) :
    (idkpExt onExit pl ctx c.subStack).calls 0 1
      (mkV4GprSpec 1 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0 = BitVec.ofNat 64 wt.toNat ∧ x1 = vecPtr ∧ x2 = bufPtrPtr⌝ ∗
            c.B.Vec1 s vecPtr oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗
            ptsTo dataPtr c.dqSlice rest ∗ c.B.Heap s
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            match mergeBytes wt rest with
            | none =>
              RustVecU8Own c.m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
              ptsToUninit slicePtr 16 ∗ ptsTo dataPtr c.dqSlice rest ∗
              ProstDecodeErr0Own c.m.Block r0 ∗ idkpErrPushHeap c.m c.physMin c.slotsMin
            | some (v', nextBs) =>
              ∃ₛ s', ⌜r0 = 0#64 ∧ c.B.Inv s' nextBs.length ∧
                (∀ p' xs', c.B.Vec2 s' p' xs' = c.B.Vec2 s p' xs')⌝ ∗
                c.B.Vec1 s' vecPtr v' ∗
                ProstBufCursorOwn bufPtrPtr slicePtr
                  (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
                ptsTo dataPtr c.dqSlice rest ∗ c.B.Heap s'
          | _ => ⌜False⌝)) := by
  refine idkpExt_call_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := idkpBytesMergeSpec c.B.Inv c.B.Vec1 c.B.Vec2 c.B.Heap c.m.Block
      (idkpErrPushHeap c.m c.physMin c.slotsMin) s wt vecPtr bufPtrPtr slicePtr dataPtr
      c.dqSlice oldBs rest c.subStack)
    rfl (Nat.le_refl _)
    (fun rb => by
      dsimp only [aapcs64GprVals, idkpBytesMergeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
        pure_sepConj_intro_left ⟨by rw [h0]; exact wt_ofNat64_trunc8 wt, h1, h2, hcap⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [aapcs64GprVals, idkpBytesMergeSpec]
      cases mergeBytes wt rest with
      | none => exact Entails.rfl
      | some val =>
        refine sepExists_elim fun s' => Entails.trans ?_ (sepExists_intro _ s')
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, fun p' xs' => by rw [h2]⟩ Entails.rfl)
    (c.B.bytes_merge_1_ok s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest hs hlt)

private theorem idkp_call_bytes_merge_2 (c : IdkpCtx onExit pl ctx) (s : c.B.S) (curLen : Nat)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (oldBs rest : List (BitVec 8))
    (hs : c.B.Inv s curLen) (hlt : rest.length + 1 ≤ curLen) (hcap : rest.length ≤ FILE_CAP) :
    (idkpExt onExit pl ctx c.subStack).calls 0 1
      (mkV4GprSpec 1 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
            ⌜x0 = BitVec.ofNat 64 wt.toNat ∧ x1 = vecPtr ∧ x2 = bufPtrPtr⌝ ∗
            c.B.Vec2 s vecPtr oldBs ∗ ProstBufCursorOwn bufPtrPtr slicePtr dataPtr rest ∗
            ptsTo dataPtr c.dqSlice rest ∗ c.B.Heap s
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
            match mergeBytes wt rest with
            | none =>
              RustVecU8Own c.m.Block vecPtr .full oldBs ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
              ptsToUninit slicePtr 16 ∗ ptsTo dataPtr c.dqSlice rest ∗
              ProstDecodeErr0Own c.m.Block r0 ∗ idkpErrPushHeap c.m c.physMin c.slotsMin
            | some (v', nextBs) =>
              ∃ₛ s', ⌜r0 = 0#64 ∧ c.B.Inv s' nextBs.length ∧
                (∀ p' xs', c.B.Vec1 s' p' xs' = c.B.Vec1 s p' xs')⌝ ∗
                c.B.Vec2 s' vecPtr v' ∗
                ProstBufCursorOwn bufPtrPtr slicePtr
                  (dataPtr + BitVec.ofNat 64 (rest.length - nextBs.length)) nextBs ∗
                ptsTo dataPtr c.dqSlice rest ∗ c.B.Heap s'
          | _ => ⌜False⌝)) := by
  refine idkpExt_call_gpr (nArgs := 3) (nRets := 1)
    (abiSpec := idkpBytesMergeSpec c.B.Inv c.B.Vec2 c.B.Vec1 c.B.Heap c.m.Block
      (idkpErrPushHeap c.m c.physMin c.slotsMin) s wt vecPtr bufPtrPtr slicePtr dataPtr
      c.dqSlice oldBs rest c.subStack)
    rfl (Nat.le_refl _)
    (fun rb => by
      dsimp only [aapcs64GprVals, idkpBytesMergeSpec]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
        pure_sepConj_intro_left ⟨by rw [h0]; exact wt_ofNat64_trunc8 wt, h1, h2, hcap⟩ Entails.rfl)
    (fun _ _ => by
      dsimp only [aapcs64GprVals, idkpBytesMergeSpec]
      cases mergeBytes wt rest with
      | none => exact Entails.rfl
      | some val =>
        refine sepExists_elim fun s' => Entails.trans ?_ (sepExists_intro _ s')
        exact pure_sepConj_elim_left fun ⟨h0, h1, h2⟩ =>
          pure_sepConj_intro_left ⟨h0, h1, fun p' xs' => by rw [h2]⟩ Entails.rfl)
    (c.B.bytes_merge_2_ok s curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest hs hlt)

private theorem sext64_msb_test (b : BitVec 8) :
    ((BitVec.signExtend 64 b &&& 9223372036854775808#64) != 0#64) = b.getLsbD 7 := by
  revert b; decide +kernel

private theorem sext32_zext64_msb_test (b : BitVec 8) :
    ((BitVec.zeroExtend 64 (BitVec.signExtend 32 b) &&& 2147483648#64) != 0#64) = b.getLsbD 7 := by
  revert b; decide +kernel

private theorem b4_cur_forget_split (c : IdkpCtx onExit pl ctx) (p : BitVec 64) (xs : List (BitVec 8)) :
    (ptsToUninit (c.ab 0) 32 ∗ ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64) p xs) ⊢
      ((|==> ptsToUninit (c.ab 0) 48) ∗ (|==> ptsToUninit (c.ab 1) 8)) := by
  ipm enter as [hu32, hcur]
  unfold ProstBufCursorOwn
  ipm have [_, [hb1, [hp, hl]]] from hyp hcur
  ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
  have hu48 : (ptsToUninit (c.ab 0) 32 ∗ ptsToU64 (c.ab 0 + 32#64) .full p ∗
      ptsToU64 (c.ab 0 + 32#64 + 8#64) .full (BitVec.ofNat 64 xs.length)) ⊢
      |==> ptsToUninit (c.ab 0) 48 := by
    ipm enter as [hu32, [hp, hl]]
    ipm update hu16 consuming [hp, hl] by ptsToU64_forget_both (c.ab 0 + 32#64) p (BitVec.ofNat 64 xs.length)
    ipm have hu48 consuming [hu32, hu16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
    ipm update intro; ipm goal exact hu48
  ipm have hu48 consuming [hu32, hp, hl] by hu48
  ipm frame!

private theorem b3_cont (c : IdkpCtx onExit pl ctx)
    (curLen : Nat)
    (ih : ∀ m < curLen, ∀ (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S),
      curBs.length = m → 1 ≤ curBs.length → curBs.length ≤ c.bs.length →
      curBs = c.bs.drop (c.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      c.B.Inv s curBs.length →
      (ptsToUninit (c.ab 0) 32 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs ∗
        c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 4 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
          .int .w64 (c.ab 0 + 144#64), .int .w64 (c.ab 0 + 48#64),
          .int .w64 (c.ab 0 + 40#64), .int .w64 (c.ab 0 + 32#64),
          .int .w64 (BitVec.ofNat 64 curBs.length)])
    (st' : IdentityKeyPairStructure) (nextBs : List (BitVec 8)) (s' : c.B.S)
    (hlt : nextBs.length < curLen) (hle' : nextBs.length ≤ c.bs.length)
    (hd' : nextBs = c.bs.drop (c.bs.length - nextBs.length))
    (hinv' : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs)
    (hs' : c.B.Inv s' nextBs.length) :
    (ptsToUninit (c.ab 0) 32 ∗
      ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
        (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs ∗
      c.B.Vec1 s' (c.ab 0 + 48#64) st'.publicKey ∗ c.B.Vec2 s' (c.ab 0 + 72#64) st'.privateKey ∗
      ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s') ⊢
      c.wp 3 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
        .int .w64 (c.ab 0 + 144#64), .int .w64 (c.ab 0 + 48#64)] := by
  ipm enter as [hu32, [hcur, [hv1, [hv2, [hu48, [hsret, [hsl, hheap]]]]]]]
  unfold ProstBufCursorOwn
  ipm have [pure hcp, [hb1, [hp, hlen]]] from hyp hcur
  obtain ⟨hc168, hc32, hcur_bd⟩ := hcp
  rw [← c.hab1_eq, show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
  v5_ipm_do (prog_enter; prog_steps_block)
  rw [c.hab1_eq, show c.ab 0 + 40#64 = c.ab 0 + 32#64 + 8#64 by bv_omega]
  by_cases hne : nextBs.length = 0
  · rw [hne]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hne
    have hdec : IdentityKeyPairStructure.decode c.bs = some st' := by
      rw [hinv', hnil]; unfold decodeFieldsLoop; rfl
    ipm have hv1 consuming hv1 by c.B.vec1_to_own s' (c.ab 0 + 48#64) st'.publicKey
    ipm have hv2 consuming hv2 by c.B.vec2_to_own s' (c.ab 0 + 72#64) st'.privateKey
    ipm have hheap consuming hheap by c.B.exit_ok s' nextBs.length hs'
    dsimp only [idkpErrHeap]
    ipm have exists pa', exists sa', [pure hpas', hheap] from hyp hheap
    obtain ⟨hpa', hsa'⟩ := hpas'
    unfold RustVecU8Own
    ipm have exists pubCap, exists pubPtr, [pure hp1p, [hc1, [hp1, [hl1, hb1_buf]]]] from hyp hv1
    obtain ⟨_, hlePub, hcPub, hpPub, hbdPub⟩ := hp1p
    ipm have exists privCap, exists privPtr, [pure hp2p, [hc2, [hp2, [hl2, hb2_buf]]]] from hyp hv2
    obtain ⟨_, hlePriv, hcPriv, hpPriv, hbdPriv⟩ := hp2p
    ipm have hb1_buf consuming hb1_buf by vecBufOwn_of_rustVec c.m.Block pubPtr pubCap st'.publicKey hlePub
    ipm have hb2_buf consuming hb2_buf by vecBufOwn_of_rustVec c.m.Block privPtr privCap st'.privateKey hlePriv
    v5_ipm_do (prog_enter; prog_steps_block)
    have hcmn : (BitVec.ofNat 64 pubCap + 1#64 == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro heq
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pubCap < 2 ^ 64)] at ht
      change (pubCap + 1) % 2 ^ 64 = 0 at ht; omega
    simp only [hcmn, Bool.false_eq_true, ↓reduceIte]
    rw [show c.ab 0 + 48#64 + 16#64 = c.ab 0 + 64#64 by bv_omega,
        show c.ab 0 + 72#64 + 8#64 = c.ab 0 + 80#64 by bv_omega,
        show c.ab 0 + 72#64 + 16#64 = c.ab 0 + 80#64 + 8#64 by bv_omega]
    v5_ipm_do (prog_enter; prog_steps_block)
    rw [show c.ab 0 + 80#64 + 8#64 = c.ab 0 + 72#64 + 16#64 by bv_omega,
        show c.ab 0 + 80#64 = c.ab 0 + 72#64 + 8#64 by bv_omega,
        show c.ab 0 + 64#64 = c.ab 0 + 48#64 + 16#64 by bv_omega]
    ipm update ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
    ipm update hu16_2 consuming [hp, hlen] by ptsToU64_forget_both (c.ab 0 + 32#64) _ _
    ipm update hu_v1 consuming [hc1, hp1, hl1] by rustVec_hdr_forget (c.ab 0 + 48#64) _ _ _
    ipm update hu_v2 consuming [hc2, hp2, hl2] by rustVec_hdr_forget (c.ab 0 + 72#64) _ _ _
    ipm have hu48a consuming [hu32, hu16_2] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
    have h24_24 : (ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 24) =
        ptsToUninit (c.ab 0 + 48#64) 48 := by
      rw [← show (c.ab 0 + 48#64) + 24#64 = c.ab 0 + 72#64 by bv_omega]
      exact (uninit_split_2 (c.ab 0 + 48#64) 24 24 (by decide +kernel)).symm
    ipm have huv consuming [hu_v1, hu_v2] by Entails.of_eq h24_24
    ipm have hu96 consuming [hu48a, huv] by Entails.of_eq (uninit_split_2 (c.ab 0) 48 48 (by decide +kernel)).symm
    ipm have ha0 consuming [hu96, hu48] by Entails.of_eq (uninit_split_2 (c.ab 0) 96 48 (by decide +kernel)).symm
    ipm goal apply by
      b24_val c pubPtr privPtr pubCap privCap pa' sa' st' hdec
        hlePub hcPub hpPub hbdPub hlePriv hcPriv hpPriv hbdPriv hpa' hsa'
    ipm frame!
  · have hne0 : (BitVec.ofNat 64 nextBs.length == 0#64) = false := by
      have hcap := c.hbs_cap; unfold FILE_CAP at hcap
      cases h : (BitVec.ofNat 64 nextBs.length == 0#64)
      · rfl
      · exact False.elim (hne ((ofNat64_eq_zero_iff (by omega)).mp h))
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    have hpack : (ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
        ptsToU64 (c.ab 0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) ∗
        ptsToU64 (c.ab 0 + 32#64 + 8#64) .full (BitVec.ofNat 64 nextBs.length)) ⊢
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs :=
      pure_sepConj_intro_left ⟨hc168, hc32, hcur_bd⟩ Entails.rfl
    ipm have hcur consuming [hb1, hp, hlen] by hpack
    rw [show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
    ipm goal apply by ih nextBs.length hlt nextBs st' s' rfl (by omega) hle' hd' hinv' hs'
    ipm frame!

private theorem b12_disp (c : IdkpCtx onExit pl ctx)
    (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S)
    (hpos : 1 ≤ curBs.length) (hle : curBs.length ≤ c.bs.length)
    (hinv : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs)
    (hsinv : c.B.Inv s curBs.length)
    (hb3_cont : ∀ (st' : IdentityKeyPairStructure) (nextBs : List (BitVec 8)) (s' : c.B.S),
      nextBs.length < curBs.length → nextBs.length ≤ c.bs.length →
      nextBs = c.bs.drop (c.bs.length - nextBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs →
      c.B.Inv s' nextBs.length →
      (ptsToUninit (c.ab 0) 32 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - nextBs.length)) nextBs ∗
        c.B.Vec1 s' (c.ab 0 + 48#64) st'.publicKey ∗ c.B.Vec2 s' (c.ab 0 + 72#64) st'.privateKey ∗
        ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s') ⊢
        c.wp 3 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
          .int .w64 (c.ab 0 + 144#64), .int .w64 (c.ab 0 + 48#64)])
    (key : BitVec 64) (rest : List (BitVec 8))
    (hrest_lt : rest.length + 1 ≤ curBs.length)
    (hd_rest : rest = c.bs.drop (c.bs.length - rest.length))
    (hdec_v : decodeVarint curBs = some (key, rest)) :
    (ptsToUninit (c.ab 0) 32 ∗
      ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
        (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest ∗
      c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
      ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
      c.wp 12 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
        .int .w64 (c.ab 0 + 144#64), .int .w64 key, .int .w64 (c.ab 0 + 48#64)] := by
  have hnone_of_dk : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none →
      IdentityKeyPairStructure.decode c.bs = none := by
    intro hfail; rw [hinv]; cases hc : curBs.length with
    | zero => omega
    | succ _ => unfold decodeFieldsLoop; cases hcb : curBs with
      | nil => simp [hcb] at hc | cons _ _ => simp [hcb] at hfail ⊢; rw [hfail]
  have hnone_of_mf : ∀ (tag : Nat) (wt : WireType),
      CryptoVerification.LibsignalProtoCodec.decodeKey curBs = some ((tag, wt), rest) →
      IdentityKeyPairStructure.mergeField st tag wt rest = none →
      IdentityKeyPairStructure.decode c.bs = none := by
    intro tag wt hdk hfail; rw [hinv]; cases hc : curBs.length with
    | zero => omega
    | succ _ => unfold decodeFieldsLoop; cases hcb : curBs with
      | nil => simp [hcb] at hc | cons _ _ => simp only [hcb] at hdk ⊢; simp only [hdk, hfail]
  have hrest_cap : rest.length ≤ FILE_CAP := by have := c.hbs_cap; omega
  ipm enter as [hu32, [hcur, [hv1, [hv2, [hu48, [hsret, [hsl, hheap]]]]]]]
  v5_ipm_do (prog_enter; prog_steps_block)
  by_cases hhi : key >>> 32 = 0#64
  · simp only [hhi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hkey_lt32 : key.toNat < 2 ^ 32 := by
      have h := congrArg BitVec.toNat hhi
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
      change key.toNat / 2 ^ 32 = 0 at h; omega
    v5_ipm_do (prog_enter; prog_steps_block)
    by_cases hwt6 : (key &&& 7#64).toNat < 6
    · have huge_f : (BitVec.ule 6#64 (key &&& 7#64)) = false := by
        rw [Bool.eq_false_iff]; intro h; have hle6 := BitVec.ule_iff_le.mp h
        rw [BitVec.le_def] at hle6; change 6 ≤ (key &&& 7#64).toNat at hle6; omega
      simp only [huge_f, Bool.false_eq_true, ↓reduceIte]
      have hwt_ex : ∃ wt : WireType, WireType.ofNat? (key &&& 7#64).toNat = some wt ∧
          (key &&& 7#64) = BitVec.ofNat 64 wt.toNat := by
        interval_cases hv : (key &&& 7#64).toNat
        · exact ⟨.varint, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
        · exact ⟨.sixtyFourBit, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
        · exact ⟨.lengthDelimited, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
        · exact ⟨.startGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
        · exact ⟨.endGroup, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
        · exact ⟨.thirtyTwoBit, rfl, BitVec.eq_of_toNat_eq (by rw [hv]; rfl)⟩
      rcases hwt_ex with ⟨wt, hwt_of, hwt_eq⟩
      have hmod8 : key.toNat % 8 = (key &&& 7#64).toNat := by
        rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
          Nat.and_two_pow_sub_one_eq_mod key.toNat 3]
      v5_ipm_do (prog_enter; prog_steps_block)
      set tag32 := (key.truncate 32) >>> 3
      have htag_toNat : tag32.toNat = key.toNat / 8 := by
        dsimp only [tag32]
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
          Nat.mod_eq_of_lt hkey_lt32, Nat.shiftRight_eq_div_pow]
      by_cases htag0 : tag32 = 0#32
      · simp only [htag0, beq_self_eq_true, ↓reduceIte]
        have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
          unfold CryptoVerification.LibsignalProtoCodec.decodeKey; rw [hdec_v]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
          have hz : key.toNat / 8 = 0 := by rw [← htag_toNat, htag0]; rfl
          simp [hz]
        ipm have [hu48_lo, ha1] consuming [hu32, hcur] by b4_cur_forget_split c _ rest
        ipm have [hu96, hu40] consuming hu48 by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 8 40 (by decide +kernel))
        rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega]
        ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
        ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
        ipm have hheap consuming hheap by c.B.exit_from s curBs.length hsinv hpos
        dsimp only [idkpErrPushHeap]
        ipm have exists pa1, exists sa1, [pure hp1s, hheap] from hyp hheap
        obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
        v5_ipm_do (prog_enter; prog_steps_block)
        have hnil_p : (emp : SepProp) ⊢ ptsTo (c.ab 0 + 104#64) .full [] :=
          Entails.of_eq (ptsTo_nil _ _).symm
        ipm have hpref by hnil_p
        ipm goal apply by
          b34_from c 5 [] st pa1 sa1 (hnone_of_dk hdk_none) (by decide +kernel) (by decide +kernel)
            hpaF hsaF hpaM hsaM
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
        ipm frame!
      · have htag0_f : (tag32 == 0#32) = false := beq_false_of_ne htag0
        simp only [htag0_f, Bool.false_eq_true, ↓reduceIte]
        have htag_pos : 0 < key.toNat / 8 := by
          by_contra hz; apply htag0; apply BitVec.eq_of_toNat_eq
          rw [htag_toNat]; change key.toNat / 8 = 0; omega
        have hdk_some : CryptoVerification.LibsignalProtoCodec.decodeKey curBs =
            some ((key.toNat / 8, wt), rest) := by
          unfold CryptoVerification.LibsignalProtoCodec.decodeKey; rw [hdec_v]; dsimp only
          rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
          simp [show ¬(key.toNat / 8 < 1) by omega]
        v5_ipm_do (prog_enter; prog_steps_block)
        by_cases htag2 : tag32 = 2#32
        · simp only [htag2, beq_self_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          rw [hwt_eq]
          ipm have [hslPre, hslRest] consuming hsl by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest)
          ipm exit
          rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
          prog_ext_call (idkp_call_bytes_merge_2 c s curBs.length wt (c.ab 0 + 72#64) (c.ab 1)
            (c.ab 0 + 32#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) st.privateKey rest
            hsinv hrest_lt hrest_cap) with
            (ptsToUninit (c.ab 0) 32 ∗ c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗
             ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
             ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - rest.length)))
          · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
            refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
              ⟨rfl, by bv_omega, c.hab1_eq⟩ Entails.rfl))
            sep_perm
          intro rets
          dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
          cases rets with
          | nil => exact pure_sepConj_elim_left False.elim
          | cons r0 rs =>
            cases r0 with
            | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
            | int w ret0 =>
              cases w with
              | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
              | w64 =>
                cases rs with
                | cons _ _ => exact pure_sepConj_elim_left False.elim
                | nil =>
                  dsimp only [ProofLib.Arm64.V5.matchGprList]
                  prog_steps_block
                  cases hmb : mergeBytes wt rest with
                  | none =>
                    dsimp only
                    ipm enter as [[hv2, [hb1, [hs16, [hslRest, [herr0, hheap]]]]], [hu32, [hv1, [hu48, [hsret, hslPre]]]]]
                    ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                    ipm have [pure hbm_nz, herr0] consuming herr0 by prostDecodeErr0Own_peek_nz c.m.Block _
                    have hne_ret : (ret0 != 0#64) = true := bne_iff_ne.mpr hbm_nz
                    simp only [hne_ret, ↓reduceIte]
                    have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                      have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                      rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                    ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
                    ipm have hu48_lo consuming [hu32, hs16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
                    ipm have hu48_lo consuming hu48_lo by bupd_intro _
                    ipm have [hu96, hu40] consuming hu48 by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 8 40 (by decide +kernel))
                    rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega]
                    ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
                    dsimp only [idkpErrPushHeap]
                    ipm have exists pa2, exists sa2, [pure hp2s, hheap] from hyp hheap
                    obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp2s
                    v5_ipm_do (prog_enter; prog_steps_block)
                    dsimp only [Val.encodeLE, Val.as64]
                    ipm goal apply by
                      b56_push c ret0 _ _ 11#64 st pa2 sa2
                        (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpaF hsaF hpaM hsaM
                    ipm frame!
                  | some val =>
                    dsimp only; rcases val with ⟨v', nextBs⟩
                    ipm enter as [[exists s', [pure hbmp, [hv2, [hcur, [hslRest, hheap]]]]], [hu32, [hv1, [hu48, [hsret, hslPre]]]]]
                    obtain ⟨hbm_z, hs'inv, hvo⟩ := hbmp
                    ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                    have hnext_suf := mergeBytes_some_suffix hmb
                    have hnext_lt : nextBs.length < curBs.length := by have := hnext_suf.2.1; omega
                    have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                      (drop_chain (by omega) hd_rest (by have := hnext_suf.2.1; omega) hnext_suf.2.2).2
                    have hinv_next : IdentityKeyPairStructure.decode c.bs =
                        decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with privateKey := v' } nextBs := by
                      have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                      have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                          some ({ st with privateKey := v' }, nextBs) := by
                        rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                      rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                    simp only [hbm_z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                        show c.bs.length - rest.length + (rest.length - nextBs.length) =
                            c.bs.length - nextBs.length by have := hnext_suf.2.1; omega, ← hvo]
                    ipm goal apply by hb3_cont { st with privateKey := v' } nextBs s' hnext_lt (by omega) hd_next hinv_next hs'inv
                    ipm frame!
        · have htag2_f : (tag32 == 2#32) = false := beq_false_of_ne htag2
          simp only [htag2_f, Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          by_cases htag1 : tag32 = 1#32
          · simp only [htag1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            v5_ipm_do (prog_enter; prog_steps_block)
            rw [hwt_eq]
            ipm have [hslPre, hslRest] consuming hsl by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest)
            ipm exit
            rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
            prog_ext_call (idkp_call_bytes_merge_1 c s curBs.length wt (c.ab 0 + 48#64) (c.ab 1)
              (c.ab 0 + 32#64) (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) st.publicKey rest
              hsinv hrest_lt hrest_cap) with
              (ptsToUninit (c.ab 0) 32 ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
               ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
               ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - rest.length)))
            · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨rfl, rfl, c.hab1_eq⟩ Entails.rfl))
              sep_perm
            intro rets
            dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
            cases rets with
            | nil => exact pure_sepConj_elim_left False.elim
            | cons r0 rs =>
              cases r0 with
              | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
              | int w ret0 =>
                cases w with
                | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
                | w64 =>
                  cases rs with
                  | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | nil =>
                    dsimp only [ProofLib.Arm64.V5.matchGprList]
                    prog_steps_block
                    cases hmb : mergeBytes wt rest with
                    | none =>
                      dsimp only
                      ipm enter as [[hv1, [hb1, [hs16, [hslRest, [herr0, hheap]]]]], [hu32, [hv2, [hu48, [hsret, hslPre]]]]]
                      ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                      ipm have [pure hbm_nz, herr0] consuming herr0 by prostDecodeErr0Own_peek_nz c.m.Block _
                      have heq_f : (ret0 == 0#64) = false := beq_false_of_ne hbm_nz
                      simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
                      have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                        have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                        rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                      ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
                      ipm have hu48_lo consuming [hu32, hs16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
                      ipm have hu48_lo consuming hu48_lo by bupd_intro _
                      ipm have [hu96, hu40] consuming hu48 by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 8 40 (by decide +kernel))
                      rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega]
                      ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
                      dsimp only [idkpErrPushHeap]
                      ipm have exists pa2, exists sa2, [pure hp2s, hheap] from hyp hheap
                      obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp2s
                      v5_ipm_do (prog_enter; prog_term; prog_term; prog_enter; prog_steps_block)
                      dsimp only [Val.encodeLE, Val.as64]
                      ipm goal apply by
                        b56_push c ret0 _ _ 10#64 st pa2 sa2
                          (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpaF hsaF hpaM hsaM
                      ipm frame!
                    | some val =>
                      dsimp only; rcases val with ⟨v', nextBs⟩
                      ipm enter as [[exists s', [pure hbmp, [hv1, [hcur, [hslRest, hheap]]]]], [hu32, [hv2, [hu48, [hsret, hslPre]]]]]
                      obtain ⟨hbm_z, hs'inv, hvo⟩ := hbmp
                      ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                      have hnext_suf := mergeBytes_some_suffix hmb
                      have hnext_lt : nextBs.length < curBs.length := by have := hnext_suf.2.1; omega
                      have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                        (drop_chain (by omega) hd_rest (by have := hnext_suf.2.1; omega) hnext_suf.2.2).2
                      have hinv_next : IdentityKeyPairStructure.decode c.bs =
                          decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with publicKey := v' } nextBs := by
                        have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                        have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                            some ({ st with publicKey := v' }, nextBs) := by
                          rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                        rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                      simp only [hbm_z, beq_self_eq_true, ↓reduceIte]
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                          show c.bs.length - rest.length + (rest.length - nextBs.length) =
                              c.bs.length - nextBs.length by have := hnext_suf.2.1; omega, ← hvo]
                      ipm goal apply by hb3_cont { st with publicKey := v' } nextBs s' hnext_lt (by omega) hd_next hinv_next hs'inv
                      ipm frame!
          · have htag1_t : (tag32 != 1#32) = true := bne_iff_ne.mpr htag1
            simp only [htag1_t, ↓reduceIte]
            v5_ipm_do (prog_enter; prog_steps_block)
            rw [hwt_eq]
            ipm have [hslPre, hslRest] consuming hsl by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest)
            ipm exit
            rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
            prog_ext_call (idkp_call_skip_field c s curBs.length wt tag32 (c.ab 1) (c.ab 0 + 32#64)
              (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest hsinv hrest_lt hrest_cap) with
              (ptsToUninit (c.ab 0) 32 ∗ c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗
               c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗ ptsToUninit (c.ab 0 + 96#64) 48 ∗
               ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - rest.length)))
            · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨rfl, rfl, c.hab1_eq, rfl⟩ Entails.rfl))
              sep_perm
            intro rets
            dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
            cases rets with
            | nil => exact pure_sepConj_elim_left False.elim
            | cons r0 rs =>
              cases r0 with
              | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
              | int w ret0 =>
                cases w with
                | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
                | w64 =>
                  cases rs with
                  | cons _ _ => exact pure_sepConj_elim_left False.elim
                  | nil =>
                    dsimp only [ProofLib.Arm64.V5.matchGprList]
                    prog_steps_block
                    have hne1 : key.toNat / 8 ≠ 1 := fun h => htag1 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                    have hne2 : key.toNat / 8 ≠ 2 := fun h => htag2 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                    cases hsk : skipField (2 * rest.length + 2) recursionLimit tag32.toNat wt rest with
                    | none =>
                      dsimp only
                      ipm enter as [[hslRest, [hb1, [hs16, [herr0, hheap]]]], [hu32, [hv1, [hv2, [hu48, [hsret, hslPre]]]]]]
                      ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                      ipm have [pure hsk_nz, herr0] consuming herr0 by prostDecodeErr0Own_peek_nz c.m.Block _
                      have heq_f : (ret0 == 0#64) = false := beq_false_of_ne hsk_nz
                      simp only [heq_f, Bool.false_eq_true, ↓reduceIte]
                      v5_ipm_do (prog_enter; prog_term; prog_term; prog_steps_block 3)
                      have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                        unfold IdentityKeyPairStructure.mergeField skipUnknown
                        cases htagv : key.toNat / 8 with
                        | zero => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                        | succ m1 => cases m1 with
                          | zero => exact absurd htagv hne1
                          | succ m2 => cases m2 with
                            | zero => exact absurd htagv hne2
                            | succ _ => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                      ipm have hbox consuming herr0 by prostDecodeErr0Own_to_box4 c.m.Block _
                      ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
                      ipm have hu48_lo consuming [hu32, hs16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
                      ipm have hu48_lo consuming hu48_lo by bupd_intro _
                      ipm have hu48 consuming hu48 by bupd_intro _
                      ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
                      ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
                      dsimp only [idkpErrHeap]
                      ipm have exists pa2, exists sa2, [pure hp2s, hheap] from hyp hheap
                      obtain ⟨hpa2, hsa2⟩ := hp2s
                      ipm goal apply by b36_err c ret0 st pa2 sa2 (hnone_of_mf (key.toNat / 8) wt hdk_some hfail) hpa2 hsa2
                      ipm frame!
                    | some nextBs =>
                      dsimp only
                      ipm enter as [[hslRest, [pure hsk_z, [hcur, hheap]]], [hu32, [hv1, [hv2, [hu48, [hsret, hslPre]]]]]]
                      ipm have hsl consuming [hslPre, hslRest] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd (by omega) hd_rest).symm
                      have hnext_suf := skipField_some_suffix (2 * rest.length + 2) recursionLimit tag32.toNat wt rest nextBs hsk
                      have hnext_lt : nextBs.length < curBs.length := by omega
                      have hd_next : nextBs = c.bs.drop (c.bs.length - nextBs.length) :=
                        (drop_chain (by omega) hd_rest hnext_suf.1 hnext_suf.2).2
                      have hinv_next : IdentityKeyPairStructure.decode c.bs =
                          decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st nextBs := by
                        have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = some (st, nextBs) := by
                          unfold IdentityKeyPairStructure.mergeField skipUnknown
                          cases htagv : key.toNat / 8 with
                          | zero => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                          | succ m1 => cases m1 with
                            | zero => exact absurd htagv hne1
                            | succ m2 => cases m2 with
                              | zero => exact absurd htagv hne2
                              | succ _ => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                        rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                      simp only [hsk_z, beq_self_eq_true, ↓reduceIte]
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                          show c.bs.length - rest.length + (rest.length - nextBs.length) =
                              c.bs.length - nextBs.length by have := hnext_suf.1; omega]
                      ipm goal apply by hb3_cont st nextBs s hnext_lt (by omega) hd_next hinv_next
                        (c.B.inv_shrink hsinv (Nat.le_of_lt hnext_lt))
                      ipm frame!
    · have huge_t : (BitVec.ule 6#64 (key &&& 7#64)) = true := by
        rw [BitVec.ule_iff_le, BitVec.le_def]; change 6 ≤ (key &&& 7#64).toNat; omega
      simp only [huge_t, ↓reduceIte]
      have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
        unfold CryptoVerification.LibsignalProtoCodec.decodeKey
        have hmod8 : key.toNat % 8 = (key &&& 7#64).toNat := by
          rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
            Nat.and_two_pow_sub_one_eq_mod key.toNat 3]
        have hwn : WireType.ofNat? (key &&& 7#64).toNat = none := by
          have hlt8 : (key &&& 7#64).toNat < 8 := by
            rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl]
            exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel)
          interval_cases (key &&& 7#64).toNat <;> rfl
        rw [hdec_v]; dsimp only
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwn]
      ipm have [hu48_lo, ha1] consuming [hu32, hcur] by b4_cur_forget_split c _ rest
      ipm have [hu96, [hu104, hu32p]] consuming hu48 by Entails.of_eq (uninit48_split_8_8_32 (c.ab 0 + 96#64))
      rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega,
          show (c.ab 0 + 96#64) + 16#64 = c.ab 0 + 112#64 by bv_omega]
      ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
      ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
      ipm have hheap consuming hheap by c.B.exit_from s curBs.length hsinv hpos
      dsimp only [idkpErrPushHeap]
      ipm have exists pa1, exists sa1, [pure hp1s, hheap] from hyp hheap
      obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
      v5_ipm_do (prog_enter; prog_steps_block)
      dsimp only [Val.encodeLE, Val.as64]
      rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 3 from rfl]
      ipm goal apply by
        b34_from c 3 (leBytes64 (key &&& 7#64)) st pa1 sa1 (hnone_of_dk hdk_none)
          (by decide +kernel) (by simp) hpaF hsaF hpaM hsaM
      simp only [AtomSep.Pure.leBytes64_length]
      rw [show c.ab 0 + 104#64 + 8#64 = c.ab 0 + 112#64 by bv_omega]
      ipm frame!
  · have hhi_t : (key >>> 32 != 0#64) = true := bne_iff_ne.mpr hhi
    simp only [hhi_t, ↓reduceIte]
    have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
      unfold CryptoVerification.LibsignalProtoCodec.decodeKey
      have hge : 2 ^ 32 ≤ key.toNat := by
        by_contra hlt; apply hhi; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        change key.toNat / 2 ^ 32 = 0; omega
      rw [hdec_v]; dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]
    ipm have [hu48_lo, ha1] consuming [hu32, hcur] by b4_cur_forget_split c _ rest
    ipm have [hu96, [hu104, hu32p]] consuming hu48 by Entails.of_eq (uninit48_split_8_8_32 (c.ab 0 + 96#64))
    rw [show (c.ab 0 + 96#64) + 8#64 = c.ab 0 + 104#64 by bv_omega,
        show (c.ab 0 + 96#64) + 16#64 = c.ab 0 + 112#64 by bv_omega]
    ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
    ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
    ipm have hheap consuming hheap by c.B.exit_from s curBs.length hsinv hpos
    dsimp only [idkpErrPushHeap]
    ipm have exists pa1, exists sa1, [pure hp1s, hheap] from hyp hheap
    obtain ⟨hpaF, hsaF, hpaM, hsaM⟩ := hp1s
    v5_ipm_do (prog_enter; prog_steps_block)
    dsimp only [Val.encodeLE, Val.as64]
    ipm goal apply by
      b34_from c 4 (leBytes64 key) st pa1 sa1 (hnone_of_dk hdk_none)
        (by decide +kernel) (by simp) hpaF hsaF hpaM hsaM
    simp only [AtomSep.Pure.leBytes64_length]
    rw [show c.ab 0 + 104#64 + 8#64 = c.ab 0 + 112#64 by bv_omega]
    ipm frame!

private theorem b8_slice (c : IdkpCtx onExit pl ctx)
    (b0 : BitVec 8) (rest0 : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S)
    (hle_cons : (b0 :: rest0).length ≤ c.bs.length)
    (hd_cons : b0 :: rest0 = c.bs.drop (c.bs.length - (b0 :: rest0).length))
    (hcur_ptr_bd : (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)).toNat +
      (b0 :: rest0).length ≤ 2 ^ 64)
    (hc168 : (c.ab 1).toNat + 8 ≤ 2 ^ 64) (hc32 : (c.ab 0 + 32#64).toNat + 16 ≤ 2 ^ 64)
    (hinv : IdentityKeyPairStructure.decode c.bs =
      decodeFieldsLoop IdentityKeyPairStructure.mergeField (b0 :: rest0).length st (b0 :: rest0))
    (hsinv : c.B.Inv s (b0 :: rest0).length)
    (hb12_disp : ∀ (key : BitVec 64) (rest : List (BitVec 8)),
      rest.length + 1 ≤ (b0 :: rest0).length → rest = c.bs.drop (c.bs.length - rest.length) →
      decodeVarint (b0 :: rest0) = some (key, rest) →
      (ptsToUninit (c.ab 0) 32 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest ∗
        c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 12 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
          .int .w64 (c.ab 0 + 144#64), .int .w64 key, .int .w64 (c.ab 0 + 48#64)])
    (hpre_sl : 11 ≤ (b0 :: rest0).length ∨
      ((b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)).getLsbD 7 = false) :
    (ptsToUninit (c.ab 0) 32 ∗ ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
      ptsToU64 (c.ab 0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) ∗
      ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
      c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
      ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
      ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)) ∗
      ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice (b0 :: rest0) ∗
      c.B.Heap s) ⊢
      c.wp 8 [.int .w64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)),
        .int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64), .int .w64 (c.ab 0 + 144#64),
        .int .w64 (c.ab 0 + 48#64), .int .w64 (c.ab 0 + 40#64), .int .w64 (c.ab 0 + 32#64),
        .int .w64 (BitVec.ofNat 64 (b0 :: rest0).length)] := by
  have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at *; omega
  have h96_24 : (c.ab 0 + 96#64).toNat + 24 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  ipm enter as [hu32, [hb1, [hp, [hlen, [hv1, [hv2, [hu48, [hsret, [hslPre, [hslCur, hheap]]]]]]]]]]
  ipm have [hu24, hu24b] consuming hu48 by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 24 24 (by decide +kernel))
  v5_ipm_do (prog_enter; prog_steps_block)
  ipm exit
  rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
  prog_ext_call (idkp_call_varint_slice c s (b0 :: rest0) (c.ab 0 + 96#64)
    (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) hsinv (by simp)
    ⟨List.cons_ne_nil b0 rest0, hpre_sl⟩ (by have := c.hbs_cap; omega) h96_24 hcur_ptr_bd) with
    (ptsToUninit (c.ab 0) 32 ∗ ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
     ptsToU64 (c.ab 0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) ∗
     ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
     c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
     ptsToUninit (c.ab 0 + 96#64 + 24#64) 24 ∗ ptsTo c.sretPtr .full c.sretInit ∗
     ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)))
  · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by bv_omega, rfl, rfl⟩ Entails.rfl))
    sep_perm
  intro rets
  dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
  cases rets with
  | cons _ _ => exact pure_sepConj_elim_left False.elim
  | nil =>
    dsimp only [ProofLib.Arm64.V5.matchGprList]
    cases hdv : decodeVarint (b0 :: rest0) with
    | none =>
      dsimp only
      ipm enter as [[hslCur, [exists errPtr, [exists pad8, [pure hpad8, [ht1, [heptr, [hp8, [herr0, hheap]]]]]]]],
        [hu32, [hb1, [hp, [hlen, [hv1, [hv2, [hu24b, [hsret, hslPre]]]]]]]]]
      ipm have hsl consuming [hslPre, hslCur] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle_cons hd_cons).symm
      ipm have [ht1a, ht1b] consuming ht1 by Entails.of_eq (ptsToU64_one_split (c.ab 0 + 96#64))
      rw [show c.ab 0 + 96#64 + 8#64 = c.ab 0 + 104#64 by bv_omega]
      v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
      have hnone_bs : IdentityKeyPairStructure.decode c.bs = none := by
        rw [hinv]; unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey; simp [hdv]
      ipm have hbox consuming herr0 by prostDecodeErr0Own_to_box4 c.m.Block errPtr
      have hu48b_pack : (ptsToU32 (c.ab 0 + 96#64) .full 1#32 ∗ ptsToU32 (c.ab 0 + 96#64 + 4#64) .full 0#32 ∗
          ptsToU64 (c.ab 0 + 104#64) .full errPtr ∗ ptsTo (c.ab 0 + 96#64 + 16#64) .full pad8 ∗
          ptsToUninit (c.ab 0 + 96#64 + 24#64) 24) ⊢ |==> ptsToUninit (c.ab 0 + 96#64) 48 := by
        ipm enter as [ht1a, [ht1b, [heptr, [hp8, hu24b]]]]
        ipm have ht1 consuming [ht1a, ht1b] by Entails.of_eq (ptsToU64_one_split (c.ab 0 + 96#64)).symm
        rw [show c.ab 0 + 104#64 = c.ab 0 + 96#64 + 8#64 by bv_omega]
        ipm update u96_16 consuming [ht1, heptr] by ptsToU64_forget_both (c.ab 0 + 96#64) 1#64 errPtr
        ipm update u112_8 consuming hp8 by ptsTo_forget_bytes (c.ab 0 + 96#64 + 16#64) pad8 8 hpad8
        ipm have u96_24 consuming [u96_16, u112_8] by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 16 8 (by decide +kernel)).symm
        ipm have hu48b consuming [u96_24, hu24b] by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 24 24 (by decide +kernel)).symm
        ipm update intro; ipm goal exact hu48b
      have hu48a_pack : (ptsToUninit (c.ab 0) 32 ∗
          ptsToU64 (c.ab 0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) ∗
          ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) ⊢
          |==> ptsToUninit (c.ab 0) 48 := by
        ipm enter as [hu32, [hp, hlen]]
        rw [show c.ab 0 + 40#64 = c.ab 0 + 32#64 + 8#64 by bv_omega]
        ipm update hu16 consuming [hp, hlen] by ptsToU64_forget_both (c.ab 0 + 32#64) _ _
        ipm have hu48a consuming [hu32, hu16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
        ipm update intro; ipm goal exact hu48a
      ipm have hu48b consuming [ht1a, ht1b, heptr, hp8, hu24b] by hu48b_pack
      ipm have hu48a consuming [hu32, hp, hlen] by hu48a_pack
      ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
      ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
      ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
      dsimp only [idkpErrHeap]
      ipm have exists pa2, exists sa2, [pure hp2s, hheap] from hyp hheap
      obtain ⟨hpa2, hsa2⟩ := hp2s
      ipm goal apply by b36_err c errPtr st pa2 sa2 hnone_bs hpa2 hsa2
      ipm frame!
    | some vr =>
      dsimp only; rcases vr with ⟨key, rest⟩
      obtain ⟨k, hk1, hkle, hr_drop⟩ := decodeVarintAux_suffix (b0 :: rest0) 0 0#64 key rest hdv
      have hrest_len : rest.length = (b0 :: rest0).length - k := by rw [hr_drop, List.length_drop]
      have hr_suf := suffix_of_drop_k hkle hr_drop
      ipm enter as [[hslCur, [ht0, [hkv, [hadv, hheap]]]],
        [hu32, [hb1, [hp, [hlen, [hv1, [hv2, [hu24b, [hsret, hslPre]]]]]]]]]
      ipm have hsl consuming [hslPre, hslCur] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle_cons hd_cons).symm
      ipm have [ht0a, ht0b] consuming ht0 by Entails.of_eq (ptsToU64_zero_split (c.ab 0 + 96#64))
      rw [show c.ab 0 + 96#64 + 8#64 = c.ab 0 + 104#64 by bv_omega,
          show c.ab 0 + 96#64 + 16#64 = c.ab 0 + 112#64 by bv_omega]
      v5_ipm_do (prog_steps_block; prog_enter; prog_steps_block)
      have hult_f : (BitVec.ult (BitVec.ofNat 64 (b0 :: rest0).length)
          (BitVec.ofNat 64 ((b0 :: rest0).length - rest.length))) = false := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64,
            Nat.mod_eq_of_lt (by omega : (b0 :: rest0).length - rest.length < 2 ^ 64),
            decide_eq_false_iff_not]; omega
      simp only [hult_f, Bool.false_eq_true, ↓reduceIte]
      v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
      dsimp only [Val.encodeLE, Val.as64]
      rw [show c.ab 0 + 104#64 = c.ab 0 + 96#64 + 8#64 by bv_omega,
          show c.ab 0 + 112#64 = c.ab 0 + 96#64 + 16#64 by bv_omega]
      ipm have ht0 consuming [ht0a, ht0b] by Entails.of_eq (ptsToU64_zero_split (c.ab 0 + 96#64)).symm
      ipm update u96_24 consuming [ht0, hkv, hadv] by rustVec_hdr_forget (c.ab 0 + 96#64) 0#64 key _
      ipm have hu48 consuming [u96_24, hu24b] by Entails.of_eq (uninit_split_2 (c.ab 0 + 96#64) 24 24 (by decide +kernel)).symm
      have hsub_len : BitVec.ofNat 64 (b0 :: rest0).length -
          BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) = BitVec.ofNat 64 rest.length := by
        rw [bv64_ofNat_sub (by omega) hlt64, Nat.sub_sub_self (by omega)]
      have hd_r : rest = c.bs.drop (c.bs.length - rest.length) := (drop_chain hle_cons hd_cons hr_suf.1 hr_suf.2).2
      have hptr_eq : c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) +
          BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) =
          c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
            show c.bs.length - (b0 :: rest0).length + ((b0 :: rest0).length - rest.length) =
              c.bs.length - rest.length by omega]
      rw [hptr_eq, hsub_len]
      have hpack : (ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
          ptsTo (c.ab 0 + 32#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length))) ∗
          ptsTo (c.ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 rest.length))) ⊢
          ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest := by
        unfold ProstBufCursorOwn ptsToU64; rw [show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
        exact pure_sepConj_intro_left ⟨hc168, hc32, by
          have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest.length)
          rwa [Nat.sub_sub_self (by omega)] at h⟩ Entails.rfl
      ipm have hcur consuming [hb1, H1, H] by hpack
      ipm goal apply by hb12_disp key rest (by omega) hd_r hdv
      ipm frame!

private theorem b4_loop (c : IdkpCtx onExit pl ctx) :
    ∀ (curLen : Nat) (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (s : c.B.S),
      curBs.length = curLen → 1 ≤ curBs.length → curBs.length ≤ c.bs.length →
      curBs = c.bs.drop (c.bs.length - curBs.length) →
      IdentityKeyPairStructure.decode c.bs =
        decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
      c.B.Inv s curBs.length →
      (ptsToUninit (c.ab 0) 32 ∗
        ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
          (c.slicePtr + BitVec.ofNat 64 (c.bs.length - curBs.length)) curBs ∗
        c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗ c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗
        ptsToUninit (c.ab 0 + 96#64) 48 ∗ ptsTo c.sretPtr .full c.sretInit ∗
        ptsTo c.slicePtr c.dqSlice c.bs ∗ c.B.Heap s) ⊢
        c.wp 4 [.int .w64 c.sretPtr, .int .w64 (speTagBaseWord + 9#64),
          .int .w64 (c.ab 0 + 144#64), .int .w64 (c.ab 0 + 48#64),
          .int .w64 (c.ab 0 + 40#64), .int .w64 (c.ab 0 + 32#64),
          .int .w64 (BitVec.ofNat 64 curBs.length)] := by
  intro curLen
  induction curLen using Nat.strongRecOn with
  | ind curLen ih =>
    intro curBs st s hclen hpos hle hd_cur hinv hsinv
    subst hclen
    have hb3 := b3_cont c curBs.length ih
    have hb12 := b12_disp c curBs st s hpos hle hinv hsinv hb3
    cases hcb : curBs with
    | nil => simp [hcb] at hpos
    | cons b0 rest0 =>
      subst hcb
      have hcur_ptr_bd : (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)).toNat +
          (b0 :: rest0).length ≤ 2 ^ 64 := by
        have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length (b0 :: rest0).length)
        rwa [Nat.sub_sub_self hle] at h
      have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by have := c.hbs_cap; unfold FILE_CAP at *; omega
      ipm enter as [hu32, [hcur, [hv1, [hv2, [hu48, [hsret, [hsl, hheap]]]]]]]
      unfold ProstBufCursorOwn
      ipm have [pure hcp, [hb1, [hp, hlen]]] from hyp hcur
      obtain ⟨hc168, hc32, hcur_bd⟩ := hcp
      rw [show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
      ipm have [hslPre, hslCur] consuming hsl by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur)
      have hcons_split : ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice (b0 :: rest0) =
          (ptsToU8 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) c.dqSlice b0 ∗
           ptsTo (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) + 1#64) c.dqSlice rest0) := by
        unfold ptsToU8; rw [show b0 :: rest0 = [b0] ++ rest0 from rfl,
          ptsTo_append (by simp only [List.length_singleton]; have : (b0 :: rest0).length = rest0.length + 1 := rfl
                           omega), List.length_singleton]
      ipm have [hb0, hrest0] consuming hslCur by Entails.of_eq hcons_split
      v5_ipm_do (prog_enter; prog_steps_block)
      ipm have hslCur consuming [hb0, hrest0] by Entails.of_eq hcons_split.symm
      rw [sext64_msb_test b0]
      by_cases hb7 : b0.getLsbD 7 = false
      · simp only [hb7, Bool.false_eq_true, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block; prog_enter; prog_steps_block)
        dsimp only [Val.encodeLE, Val.as64]
        ipm have hsl consuming [hslPre, hslCur] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm
        have hse_eq : b0.signExtend 64 = b0.zeroExtend 64 :=
          BitVec.signExtend_eq_setWidth_of_msb_false (by simpa [BitVec.msb_eq_getLsbD_last] using hb7)
        have hdec1 : decodeVarint (b0 :: rest0) = some (b0.zeroExtend 64, rest0) := by
          rw [← hse_eq]; exact decodeVarint_cons_bit7_false hb7
        have hptr_adv : c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) + 1#64 =
            c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length) := by
          rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
          congr 2; simp only [List.length_cons] at hle ⊢; omega
        have hlen_sub : BitVec.ofNat 64 (b0 :: rest0).length - 1#64 = BitVec.ofNat 64 rest0.length := by
          apply BitVec.eq_of_toNat_eq; simp only [List.length_cons] at hle ⊢
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hd_r0 : rest0 = c.bs.drop (c.bs.length - rest0.length) :=
          (drop_chain hle hd_cur (by simp) (by simp)).2
        rw [hptr_adv, hlen_sub, hse_eq]
        have hpack : (ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
            ptsTo (c.ab 0 + 32#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length))) ∗
            ptsTo (c.ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 rest0.length))) ⊢
            ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
              (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest0.length)) rest0 := by
          unfold ProstBufCursorOwn ptsToU64; rw [show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
          exact pure_sepConj_intro_left ⟨hc168, hc32, by
            have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest0.length)
            rwa [Nat.sub_sub_self (by simp at hle; omega)] at h⟩ Entails.rfl
        ipm have hcur consuming [hb1, H1, H] by hpack
        ipm goal apply by hb12 (b0.zeroExtend 64) rest0 (by simp) hd_r0 hdec1
        ipm frame!
      · have hb7t : b0.getLsbD 7 = true := Bool.eq_true_of_not_eq_false hb7
        simp only [hb7t, ↓reduceIte]
        v5_ipm_do (prog_enter; prog_steps_block)
        by_cases hgt10 : 10 < (b0 :: rest0).length
        · have hcond_t : BitVec.ult 10#64 (BitVec.ofNat 64 (b0 :: rest0).length) = true := by
            rw [BitVec.ult_iff_lt, BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
          simp only [hcond_t, ↓reduceIte]
          ipm goal apply by
            b8_slice c b0 rest0 st s hle hd_cur hcur_ptr_bd hc168 hc32 hinv hsinv hb12 (Or.inl (by omega))
          ipm frame!
        · have hcond_f : BitVec.ult 10#64 (BitVec.ofNat 64 (b0 :: rest0).length) = false := by
            simp only [BitVec.ult, show (10#64 : BitVec 64).toNat = 10 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, decide_eq_false_iff_not]; omega
          simp only [hcond_f, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨pLast, hpLast, hlast_split⟩ := ptsTo_split_last_at_m1
            (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length))
            c.dqSlice (b0 :: rest0) (List.cons_ne_nil b0 rest0) hlt64 hcur_ptr_bd
          ipm have [hslInit, hlast] consuming hslCur by Entails.of_eq hlast_split
          have hpLast_eq : pLast = c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length) +
              BitVec.ofNat 64 (b0 :: rest0).length + 18446744073709551615#64 := by
            rw [← hpLast]; bv_omega
          rw [hpLast_eq]
          v5_ipm_do (prog_enter; prog_steps_block)
          rw [← hpLast_eq]
          ipm have hslCur consuming [hslInit, hlast] by Entails.of_eq hlast_split.symm
          set bLast := (b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)
          rw [sext32_zext64_msb_test bLast]
          by_cases hlb7 : bLast.getLsbD 7 = true
          · simp only [hlb7, ↓reduceIte]
            v5_ipm_do (prog_enter; prog_steps_block)
            have hsl_ref : (ptsToU64 (c.ab 0 + 32#64) .full
                (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) ∗
                ptsToU64 (c.ab 0 + 40#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                SliceRefOwn (c.ab 0 + 32#64)
                  (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length)) (b0 :: rest0).length := by
              unfold SliceRefOwn; rw [show c.ab 0 + 32#64 + 8#64 = c.ab 0 + 40#64 by bv_omega]
            ipm have hsr consuming [hp, hlen] by Entails.of_eq hsl_ref
            ipm exit
            rw [show □ (emp : SepProp) = emp from AtomSep.pers_emp, emp_sepConj]
            prog_ext_call (idkp_call_varint_slow c s (b0 :: rest0) (c.ab 1) (c.ab 0 + 32#64)
              (c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest0).length))
              hsinv (by simp) hlt64 hcur_ptr_bd) with
              (ptsToUninit (c.ab 0) 32 ∗ c.B.Vec1 s (c.ab 0 + 48#64) st.publicKey ∗
               c.B.Vec2 s (c.ab 0 + 72#64) st.privateKey ∗ ptsToUninit (c.ab 0 + 96#64) 48 ∗
               ptsTo c.sretPtr .full c.sretInit ∗ ptsTo c.slicePtr c.dqSlice (c.bs.take (c.bs.length - (b0 :: rest0).length)))
            · dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
              refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left c.hab1_eq Entails.rfl))
              sep_perm
            intro rets
            dsimp only [mkV4GprSpec, ProofLib.Arm64.V5.matchGprList]
            cases rets with
            | nil => exact pure_sepConj_elim_left False.elim
            | cons v0 rs =>
              cases v0 with
              | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
              | int w0 r0 =>
                cases w0 with
                | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
                | w64 =>
                  cases rs with
                  | nil => exact pure_sepConj_elim_left False.elim
                  | cons v1 rs2 =>
                    cases v1 with
                    | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim
                    | int w1 r1 =>
                      cases w1 with
                      | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
                      | w64 =>
                        cases rs2 with
                        | cons _ _ => exact pure_sepConj_elim_left False.elim
                        | nil =>
                          dsimp only [ProofLib.Arm64.V5.matchGprList, SliceRefOwn]
                          prog_steps_block
                          cases hvs : CryptoVerification.LibsignalTripleRatchet.varintSlow (b0 :: rest0) with
                          | none =>
                            dsimp only
                            ipm enter as [[hb1, [[hp, hlen], [hslCur, [exists padBs, [pure hvsp, [hinn, hheap]]]]]],
                              [hu32, [hv1, [hv2, [hu48, [hsret, hslPre]]]]]]
                            ipm have hsl consuming [hslPre, hslCur] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm
                            obtain ⟨hr0_1, hpadBs⟩ := hvsp
                            simp only [hr0_1, BitVec.reduceAnd, beq_iff_eq, BitVec.reduceEq, ↓reduceIte]
                            v5_ipm_do (prog_enter; prog_term; prog_term)
                            have hdv : decodeVarint (b0 :: rest0) = none := decodeVarint_none_of_varintSlow_none hvs
                            have hnone_bs : IdentityKeyPairStructure.decode c.bs = none := by
                              rw [hinv]; unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey; simp [hdv]
                            have hkind : ProstKindNonOwning (leBytes64 invalidVarintKindWord ++ padBs) :=
                              prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide +kernel) rfl
                            ipm have hbox consuming hinn by prostDecodeErrInner_to_box4 c.m.Block r1 (c := 0) [] hkind (by decide +kernel)
                            ipm have ha1 consuming hb1 by ptsTo_forget_u64 (c.ab 1) (c.ab 0 + 32#64)
                            have hu48a_pack : ∀ v1 v2 : BitVec 64, (ptsToUninit (c.ab 0) 32 ∗
                                ptsToU64 (c.ab 0 + 32#64) .full v1 ∗ ptsToU64 (c.ab 0 + 32#64 + 8#64) .full v2) ⊢
                                |==> ptsToUninit (c.ab 0) 48 := by
                              intro v1 v2
                              ipm enter as [hu32, [hp, hlen]]
                              ipm update hu16 consuming [hp, hlen] by ptsToU64_forget_both (c.ab 0 + 32#64) v1 v2
                              ipm have hu48a consuming [hu32, hu16] by Entails.of_eq (uninit_split_2 (c.ab 0) 32 16 (by decide +kernel)).symm
                              ipm update intro; ipm goal exact hu48a
                            ipm have hu48a consuming [hu32, hp, hlen] by hu48a_pack _ _
                            ipm have hu48 consuming hu48 by bupd_intro _
                            ipm have hv1 consuming hv1 by c.B.vec1_to_own s _ _
                            ipm have hv2 consuming hv2 by c.B.vec2_to_own s _ _
                            dsimp only [idkpErrHeap]
                            ipm have exists pa2, exists sa2, [pure hp2s, hheap] from hyp hheap
                            obtain ⟨hpa2, hsa2⟩ := hp2s
                            ipm goal apply by b36_err c r1 st pa2 sa2 hnone_bs hpa2 hsa2
                            ipm frame!
                          | some vk =>
                            dsimp only; rcases vk with ⟨key, k⟩
                            ipm enter as [[pure hvsp, [hb1, [[hp, hlen], [hslCur, hheap]]]],
                              [hu32, [hv1, [hv2, [hu48, [hsret, hslPre]]]]]]
                            ipm have hsl consuming [hslPre, hslCur] by Entails.of_eq (ptsTo_split_at_drop c.hs_bd hle hd_cur).symm
                            obtain ⟨hr0_0, hr1_key⟩ := hvsp
                            obtain ⟨hk1, hkle, hdv⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                            set rest := (b0 :: rest0).drop k
                            have hrest_len : rest.length = (b0 :: rest0).length - k := List.length_drop
                            have hr_suf := suffix_of_drop_k hkle (rfl : rest = (b0 :: rest0).drop k)
                            simp only [hr0_0, BitVec.reduceAnd, beq_self_eq_true, ↓reduceIte]
                            have hd_r : rest = c.bs.drop (c.bs.length - rest.length) :=
                              (drop_chain hle hd_cur hr_suf.1 hr_suf.2).2
                            rw [BitVec.add_assoc, ← BitVec.ofNat_add,
                                show c.bs.length - (b0 :: rest0).length + k = c.bs.length - rest.length by omega,
                                ← hrest_len]
                            have hpack : (ptsToU64 (c.ab 1) .full (c.ab 0 + 32#64) ∗
                                ptsToU64 (c.ab 0 + 32#64) .full (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) ∗
                                ptsToU64 (c.ab 0 + 32#64 + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
                                ProstBufCursorOwn (c.ab 1) (c.ab 0 + 32#64)
                                  (c.slicePtr + BitVec.ofNat 64 (c.bs.length - rest.length)) rest :=
                              pure_sepConj_intro_left ⟨hc168, hc32, by
                                have h := cursor_advance_bound c.hs_bd (Nat.sub_le c.bs.length rest.length)
                                rwa [Nat.sub_sub_self (by omega)] at h⟩ Entails.rfl
                            ipm have hcur consuming [hb1, hp, hlen] by hpack
                            rw [hr1_key]
                            ipm goal apply by hb12 key rest (by omega) hd_r hdv
                            ipm frame!
          · have hlb7f : bLast.getLsbD 7 = false := by cases h : bLast.getLsbD 7 <;> simp [h] at hlb7 ⊢
            simp only [hlb7f, Bool.false_eq_true, ↓reduceIte]
            ipm goal apply by
              b8_slice c b0 rest0 st s hle hd_cur hcur_ptr_bd hc168 hc32 hinv hsinv hb12 (Or.inr hlb7f)
            ipm frame!

end Blocks

/-! ## 4. Unified Backend-Parametric Theorem & Standard Instantiations -/

theorem identity_key_pair_try_from_gen_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hB : bs.length ≤ FILE_CAP → physNeed ≤ physAvail → slotsNeed ≤ slotsAvail →
      IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail
        (physAvail - physNeed) (slotsAvail - slotsNeed) (stackNeed - 224)) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers identityKeyPairTryFromAtom.id off))
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun v8 xs =>
    match xs with
    | [v0, v1] =>
      ⌜v8 = sretPtr ∧ v0 = slicePtr ∧ v1 = BitVec.ofNat 64 bs.length ∧
        sretPtr.toNat + 72 ≤ 2 ^ 64 ∧ slicePtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length ≤ FILE_CAP ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
      ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa sa : Nat, ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
      ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 100) (ccId := 0)
    (cc := protoIdentityKeyPairTryFrom_cc) (nArgs := 2)
    (abiSpec := identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
      physAvail slotsAvail physNeed slotsNeed stackNeed)
    (idkpProg_linked onExit pl ctx (stackNeed - 224) hcode hven)
    rfl (by change 224 + (stackNeed - 224) ≤ stackNeed; omega)
    preFn postFn
    (fun rb => by dsimp only [preFn, aapcs64GprVals, identityKeyPairTryFromSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp only [postFn, identityKeyPairTryFromSpec]; exact Entails.rfl)
    (fun v8 xs hLen => by
      rcases xs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
      · simp at hLen
      · simp at hLen
      · dsimp only [preFn, postFn, List.map]
        refine Entails.trans (sepConj_mono_left _ (AtomSep.affine_elim ctx)) ?_
        rw [emp_sepConj]
        refine pure_sepConj_elim_left fun ⟨hv8, hv0, hv1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩ => ?_
        rw [hv8, hv0, hv1]
        prog_materialize sretPtr
        intro sretInit hsret_init
        prog_inline
        intro ab hab
        have hab1_eq := idkp_ab1_eq ab hab
        conv_lhs =>
          change (_ ∗ midAllocaRes arm64V4Arch.logic protoIdentityKeyPairTryFrom_l2.allocas ab)
          rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq, idkp_allocas_eq]
          dsimp only [ProofLib.Arm64.V4.allocaRes, ProofLib.Arm64.V4.allocaResAux]
          rw [show (0 + 1 : Nat) = 1 from rfl]
        ipm enter as [[hsret, [hsl, hheap]], [pure hab0, [ha0, [pure hab1, [ha1, _]]]]]
        let B := hB hbs_cap hpa_need hsa_need
        let c : IdkpCtx onExit pl ctx :=
          ⟨m, sretPtr, sretInit, hsret_init, slicePtr, dqSlice, bs, physAvail, slotsAvail,
           physAvail - physNeed, slotsAvail - slotsNeed, stackNeed - 224, ab,
           hab0, hab1, hab1_eq, hsret_bd, hs_bd, hbs_cap, by omega,
           hpl, halloc, hcore, hrt, hm, hlog, hlog_align, hlog_bnd, hwire, B⟩
        ipm have [hu32, [hcur_p, [hcur_l, [hv12_a, [hv12_b, [hv12_c, hu48]]]]]] consuming ha0 by
          Entails.of_eq (uninit144_split_entry (ab 0))
        rw [← hab1_eq]
        v5_ipm_do (prog_enter; prog_steps_block)
        rw [hab1_eq]
        dsimp only [Val.encodeLE, Val.as64, Val.as128]
        ipm have [hv1_c, hv1_p] consuming H11111 by Entails.of_eq (ptsToU128_split_0_1 (ab 0 + 48#64))
        ipm have [hv1_l, hv2_c] consuming H1 by Entails.of_eq (ptsToU128_split_0_0 (ab 0 + 64#64))
        ipm have [hv2_p, hv2_l] consuming H1111 by Entails.of_eq (ptsToU128_split_1_0 (ab 0 + 80#64))
        by_cases hnil : bs.length = 0
        · rw [hnil]
          simp only [beq_self_eq_true, ↓reduceIte]
          have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hnil
          have hdec_empty : IdentityKeyPairStructure.decode bs = some IdentityKeyPairStructure.empty := by
            rw [hbs_nil]; unfold IdentityKeyPairStructure.decode decodeFieldsLoop; rfl
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm update ha1 consuming H by ptsTo_forget_u64 (ab 1) _
          rw [show ab 0 + 40#64 = ab 0 + 32#64 + 8#64 by bv_omega,
              show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
              show ab 0 + 64#64 = ab 0 + 48#64 + 16#64 by bv_omega,
              show ab 0 + 80#64 + 8#64 = ab 0 + 72#64 + 16#64 by bv_omega,
              show ab 0 + 80#64 = ab 0 + 72#64 + 8#64 by bv_omega]
          ipm update hu16_2 consuming [H111, H11] by ptsToU64_forget_both (ab 0 + 32#64) _ _
          ipm update hu_v1 consuming [hv1_c, hv1_p, hv1_l] by rustVec_hdr_forget (ab 0 + 48#64) _ _ _
          ipm update hu_v2 consuming [hv2_c, hv2_p, hv2_l] by rustVec_hdr_forget (ab 0 + 72#64) _ _ _
          ipm have hu48a consuming [hu32, hu16_2] by Entails.of_eq (uninit_split_2 (ab 0) 32 16 (by decide +kernel)).symm
          have h24_24 : (ptsToUninit (ab 0 + 48#64) 24 ∗ ptsToUninit (ab 0 + 72#64) 24) =
              ptsToUninit (ab 0 + 48#64) 48 := by
            rw [← show (ab 0 + 48#64) + 24#64 = ab 0 + 72#64 by bv_omega]
            exact (uninit_split_2 (ab 0 + 48#64) 24 24 (by decide +kernel)).symm
          ipm have huv consuming [hu_v1, hu_v2] by Entails.of_eq h24_24
          ipm have hu96 consuming [hu48a, huv] by Entails.of_eq (uninit_split_2 (ab 0) 48 48 (by decide +kernel)).symm
          ipm have ha0 consuming [hu96, hu48] by Entails.of_eq (uninit_split_2 (ab 0) 96 48 (by decide +kernel)).symm
          ipm have [ha0, hvb1] consuming ha0 by vecBufOwn_add_empty m.Block 1#64 _
          ipm have [ha0, hvb2] consuming ha0 by vecBufOwn_add_empty m.Block 1#64 _
          ipm goal apply by
            b24_val c 1#64 1#64 0 0 physAvail slotsAvail IdentityKeyPairStructure.empty hdec_empty
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
              (by dsimp [c]; omega) (by dsimp [c]; omega)
          ipm frame!
        · have hne0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
            unfold FILE_CAP at hbs_cap
            cases h : (BitVec.ofNat 64 bs.length == 0#64)
            · rfl
            · exact False.elim (hnil ((ofNat64_eq_zero_iff (by omega)).mp h))
          simp only [hne0, Bool.false_eq_true, ↓reduceIte]
          v5_ipm_do (prog_enter; prog_steps_block)
          ipm have exists s0, [pure hs0p, hheap] consuming hheap by B.enter
          obtain ⟨hs0_inv, hs0_init⟩ := hs0p
          rw [show ab 0 + 64#64 + 8#64 = ab 0 + 72#64 by bv_omega,
              show ab 0 + 64#64 = ab 0 + 48#64 + 16#64 by bv_omega,
              show ab 0 + 80#64 + 8#64 = ab 0 + 72#64 + 16#64 by bv_omega,
              show ab 0 + 80#64 = ab 0 + 72#64 + 8#64 by bv_omega]
          ipm have hv1 consuming [hv1_c, hv1_p, hv1_l] by B.init_vec1 (p := ab 0 + 48#64) hs0_init (by bv_omega)
          ipm have hv2 consuming [hv2_c, hv2_p, hv2_l] by B.init_vec2 (p := ab 0 + 72#64) hs0_init (by bv_omega)
          have hcur : (ptsTo (ab 1) .full (leBytes64 (ab 0 + 32#64)) ∗
              ptsTo (ab 0 + 32#64) .full (leBytes64 slicePtr) ∗
              ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.ofNat 64 bs.length))) ⊢
              ProstBufCursorOwn (ab 1) (ab 0 + 32#64)
                (slicePtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
            unfold ProstBufCursorOwn ptsToU64
            rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                show ab 0 + 32#64 + 8#64 = ab 0 + 40#64 by bv_omega]
            exact pure_sepConj_intro_left ⟨hab1, by bv_omega, hs_bd⟩ Entails.rfl
          ipm have hcur consuming [H, H111, H11] by hcur
          ipm goal apply by
            b4_loop c bs.length bs IdentityKeyPairStructure.empty s0 rfl
              (by omega) (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) rfl hs0_inv
          ipm frame!
      · simp at hLen)
  simpa [idkpExt, idkpSymAddr] using hRes

/-! ## 5. Worst-Case `MallocngIface` Backend & Top-Level Contracts -/

private theorem prostLoopPhys_mono {n m : Nat} (h : n ≤ m) : prostLoopPhys n ≤ prostLoopPhys m := by
  unfold prostLoopPhys; exact Nat.mul_le_mul_right _ (by omega)

private theorem prostLoopPhys_step2 {n m : Nat} (h : n + 2 ≤ m) :
    prostLoopPhys n + 4 * 2200000 ≤ prostLoopPhys m := by
  unfold prostLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

private noncomputable def worstCaseIdkpBackend {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed subStack : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : prostDecodeSubStack m ≤ subStack) (hbs : bs.length ≤ FILE_CAP)
    (hpa_n : physNeed ≤ physAvail) (hsa_n : slotsNeed ≤ slotsAvail)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    IdkpLoopBackend ctx m dqSlice bs physAvail slotsAvail
      (physAvail - physNeed) (slotsAvail - slotsNeed) subStack := by
  have hsb := prostDecodeSubStack_bounds m
  have hc72 := prostCost72_bounds
  obtain ⟨hlp_p, hlp_s⟩ := prostLoop_le_budget hbs
  have hpn' : (2 * 2097152 + 8) * 2200000 ≤ physNeed := hpn
  have hsn' : (2 * 2097152 + 8) * 36 ≤ slotsNeed := hsn
  let physMin := physAvail - physNeed
  let slotsMin := slotsAvail - slotsNeed
  let wcInv : Nat × Nat → Nat → Prop :=
    fun s rem => rem ≤ FILE_CAP ∧ physMin + prostLoopPhys rem ≤ s.1 ∧ slotsMin + prostLoopSlots rem ≤ s.2
  let hbm_ok : ∀ (s : Nat × Nat) (curLen : Nat) (wt : WireType)
      (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (oldBs rest : List (BitVec 8)),
      wcInv s curLen → rest.length + 1 ≤ curLen →
      AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
        (idkpBytesMergeSpec wcInv
          (fun _ p v => RustVecU8Own m.Block p .full v) (fun _ p v => RustVecU8Own m.Block p .full v)
          (fun s => m.Heap s.1 s.2) m.Block (idkpErrPushHeap m physMin slotsMin)
          s wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest subStack) :=
    fun ⟨pa, sa⟩ curLen wt vecPtr bufPtrPtr slicePtr dataPtr oldBs rest ⟨hcapC, hp, hs⟩ hrl =>
      AbiCallOk.conseq
        (spec := prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest pa sa)
        (by dsimp [prostBytesMergeVecSpec, idkpBytesMergeSpec]; omega)
        (fun _ => by
          dsimp only [prostBytesMergeVecSpec, idkpBytesMergeSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => ?_
          have hbm := prostBytesMergeStepPhys_le (n := rest.length) h4
          exact pure_sepConj_intro_left ⟨h1, h2, h3, by unfold FILE_CAP at h4; omega, hbm.2,
            by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [prostBytesMergeVecSpec, idkpBytesMergeSpec, idkpErrPushHeap]
          cases hmb : mergeBytes wt rest with
          | none =>
            refine sepExists_elim fun pa2 => sepExists_elim fun sa2 =>
              pure_sepConj_elim_left fun ⟨hpa_e, hsa_e⟩ => ?_
            have hbm := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hcapC; omega)
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ pa2)
            refine Entails.trans ?_ (sepExists_intro _ sa2)
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega,
               by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl
          | some val =>
            rcases val with ⟨v', nextBs⟩
            refine sepExists_elim fun pa2 => sepExists_elim fun sa2 =>
              pure_sepConj_elim_left fun ⟨hz, hpa_o, hsa_o⟩ => ?_
            have hns := mergeBytes_some_suffix hmb
            have hbm := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hcapC; omega)
            have hs2 := prostLoopPhys_step2 (n := nextBs.length) (m := curLen) (by omega)
            refine Entails.trans ?_ (sepExists_intro _ (pa2, sa2))
            exact pure_sepConj_intro_left
              ⟨hz, ⟨by omega, Nat.le_trans (by have := hbm.1; have := hns.2.1; omega) hpa_o,
                by have := hns.2.1; unfold prostLoopSlots at hs ⊢; omega⟩, rfl⟩ Entails.rfl)
        (hprost.bytes_merge_vec_ok wt vecPtr bufPtrPtr slicePtr dataPtr dqSlice oldBs rest pa sa)
  refine {
    S := Nat × Nat
    IsInit := fun _ => True
    Inv := wcInv
    Vec1 := fun _ p v => RustVecU8Own m.Block p .full v
    Vec2 := fun _ p v => RustVecU8Own m.Block p .full v
    Heap := fun s => m.Heap s.1 s.2
    enter := by
      refine Entails.trans ?_ (sepExists_intro _ (physAvail, slotsAvail))
      exact pure_sepConj_intro_left ⟨⟨hbs, by omega, by omega⟩, trivial⟩ Entails.rfl
    init_vec1 := fun _ hp24 => by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [↓reduceIte, List.length_nil]
      exact pure_sepConj_intro_left ⟨hp24, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by sep_cancel)
    init_vec2 := fun _ hp24 => by
      unfold RustVecU8Own
      refine Entails.trans ?_ (sepExists_intro _ 0)
      refine Entails.trans ?_ (sepExists_intro _ 1#64)
      simp only [↓reduceIte, List.length_nil]
      exact pure_sepConj_intro_left ⟨hp24, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (by sep_cancel)
    vec1_to_own := fun _ _ _ => Entails.rfl
    vec2_to_own := fun _ _ _ => Entails.rfl
    inv_shrink := fun ⟨hcapC, hp, hs⟩ hle =>
      ⟨by omega, Nat.le_trans (Nat.add_le_add_left (prostLoopPhys_mono hle) _) hp,
        by unfold prostLoopSlots at hs ⊢; omega⟩
    exit_ok := fun ⟨pa, sa⟩ _ ⟨_, hp, hs⟩ => by
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl
    exit_from := fun ⟨pa, sa⟩ rem ⟨_, hp, hs⟩ _ => by
      refine Entails.trans ?_ (sepExists_intro _ pa)
      refine Entails.trans ?_ (sepExists_intro _ sa)
      exact pure_sepConj_intro_left
        ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega,
         by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl
    varint_slice_ok := fun ⟨pa, sa⟩ cur sretPtr dataPtr ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dqSlice cur pa sa m.mallocStackNeed)
        (by dsimp [decodeVarintSliceSpec, idkpVarintSliceSpec]; omega)
        (fun _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, h4, by unfold FILE_CAP at h5; omega, h6, h7,
              by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSliceSpec, idkpVarintSliceSpec, idkpErrHeap]
          cases decodeVarint cur with
          | some _ => dsimp only; sep_perm
          | none =>
            dsimp only
            refine sepExists_elim fun boxPtr => sepExists_elim fun pad8 => ?_
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice cur ∗
              (⌜pad8.length = 8⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗ ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
                ptsTo (sretPtr + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
                m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) ?_
            refine sepConj_mono_right _ (Entails.trans ?_ (sepExists_intro _ boxPtr))
            refine Entails.trans ?_ (sepExists_intro _ pad8)
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hprost.decode_varint_slice_ok sretPtr dataPtr dqSlice cur pa sa)
    varint_slow_ok := fun ⟨pa, sa⟩ cur outerPtr sliceCellPtr dataPtr ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr
          .full dqSlice cur (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
          (fun kb bp => ProstDecodeErrorInnerOwn m.Block bp kb 0 [] ∗
            m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)))
        (by dsimp [decodeVarintSlowCallSpec]; omega)
        (fun _ => by
          dsimp only [decodeVarintSlowCallSpec]
          refine pure_sepConj_elim_left fun hx0 => pure_sepConj_intro_left hx0 ?_
          refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
          exact pure_sepConj_intro_left
            ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ _ => by
          dsimp only [decodeVarintSlowCallSpec, DecodeVarintSlowPost, idkpErrHeap]
          cases CryptoVerification.LibsignalTripleRatchet.varintSlow cur with
          | some _ =>
            dsimp only
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl))))
          | none =>
            dsimp only
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (AtomSep.sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ ?_))))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hslow outerPtr sliceCellPtr dataPtr .full dqSlice cur pa sa)
    skip_field_ok := fun ⟨pa, sa⟩ _ wt tag bufPtrPtr slicePtr dataPtr rest ⟨_, hp, hs⟩ _ =>
      AbiCallOk.conseq
        (spec := prostSkipFieldSpec m.Heap m.Block wt tag recursionLimit bufPtrPtr slicePtr dataPtr
          dqSlice rest pa sa m.mallocStackNeed)
        (by dsimp [prostSkipFieldSpec, idkpSkipFieldSpec, recursionLimit]; omega)
        (fun _ => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec]
          refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
            pure_sepConj_intro_left ⟨h1, h2, h3, by rw [h4]; decide +kernel, by decide +kernel,
              by unfold FILE_CAP at h5; omega,
              by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (fun _ rb' => by
          dsimp only [prostSkipFieldSpec, idkpSkipFieldSpec, idkpErrHeap]
          cases skipField (2 * rest.length + 2) recursionLimit tag.toNat wt rest with
          | some _ => dsimp only; sep_perm
          | none =>
            dsimp only
            refine Entails.trans (by sep_perm : _ ⊢ ptsTo dataPtr dqSlice rest ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
              ProstDecodeErr0Own m.Block rb'.x0 ∗ m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) ?_
            refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ ?_)))
            refine Entails.trans ?_ (sepExists_intro _ (pa - mallocPhysCost 72))
            refine Entails.trans ?_ (sepExists_intro _ (sa - mallocSlotsCost 72))
            exact pure_sepConj_intro_left
              ⟨by unfold prostLoopPhys at hp; omega, by unfold prostLoopSlots at hs; omega⟩ Entails.rfl)
        (hprost.skip_field_ok wt tag recursionLimit bufPtrPtr slicePtr dataPtr dqSlice rest pa sa)
    bytes_merge_1_ok := hbm_ok
    bytes_merge_2_ok := hbm_ok
  }

theorem identity_key_pair_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  identity_key_pair_try_from_gen_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed hst hpl halloc hcore hrt hm
    hlog hlog_align hlog_bnd hwire fun hbs hpa hsa =>
      worstCaseIdkpBackend m dqSlice bs physAvail slotsAvail physNeed slotsNeed (stackNeed - 224)
        hpn hsn (by omega) hbs hpa hsa hslow hprost

theorem identity_key_pair_try_from_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  rw [show identityKeyPairTryFromSym =
      "_RNvXs1_NtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB5_15IdentityKeyPairINtNtCs2kXltWtc1W_4core7convert7TryFromRShE8try_from" from rfl,
    hpl.sym_52]
  exact identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_fixed_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_atom_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_fixed_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost

theorem identity_key_pair_try_from_sym_spqr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed) (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  identity_key_pair_try_from_sym_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail physNeed slotsNeed stackNeed
    hpn hsn hst hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire (decodeVarintSlowOk_of_spqr hspqr)
    (protocolProstPrimitives_ok m hpl hcodecs halloc hrt hm hwire (decodeVarintSlowOk_of_spqr hspqr))

theorem identity_key_pair_try_from_fixed_sym_spqr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spqrInitB2A : Bool → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl) (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m) (hspqr : ProtocolExtSpqr onExit pl ctx m spqrInitB2A) :
    AbiCallOk onExit (pl.symAddr identityKeyPairTryFromSym) ctx
      (identityKeyPairTryFromFixedSpec m sretPtr slicePtr dqSlice bs physAvail slotsAvail) :=
  identity_key_pair_try_from_sym_spqr_ok m sretPtr slicePtr dqSlice bs physAvail slotsAvail
    IDKP_TRY_FROM_PHYS IDKP_TRY_FROM_SLOTS (IDKP_TRY_FROM_STACK m) (Nat.le_refl _) (Nat.le_refl _)
    (by unfold prostDecodeSubStack IDKP_TRY_FROM_STACK; omega)
    hpl halloc hcore hcodecs hrt hm hlog hlog_align hlog_bnd hwire hspqr

end LibsignalBinary.Proofs.Protocol.CoreVerify4
