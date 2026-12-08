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
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs -- proof-setup: allow-public-import
import ProofLib.VDec
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.SignalMsgTryFromDecomp

/-!
# `P035` (`SignalMessage::try_from`) Protobuf Decode Loop via VDec (`Protocol.CodecsWireMsg6`)

Proves the strong-induction protobuf decode loop `sm_decode_loop_at_0f0` (`B9..B69`, `+0x0e0..+0x3b8`)
uniformly over `ProtoDeser4LoopIface` on `GeneratedLean.VDec.SignalMsgTryFromDecomp` via
`VDec.Lift.liftFnBlock_reaches_sp_on` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg6

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full Reaches
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_trans
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left pure_elim
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open CryptoVerification.LibsignalProtoCodec (
  WireType decodeVarint decodeVarintAux decodeKey mergeBytes mergeUint32
  skipField recursionLimit mergeField decodeLoop protoSignalCodec
)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord RustVecU8Own OptVecU8Own
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk SliceRefOwn
  prostDecodeErrorFromCallSpec prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
  decodeVarintSliceAtom prostInt32MergeAtom prostBytesMergeVecAtom prostSkipFieldAtom
)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (OptU32WordAt)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  decodeVarint_cons_bit7_false decodeVarintAux_suffix drop_chain suffix_of_drop_k
  mergeBytes_some_suffix skipField_some_suffix
  SmFieldsBounded sm_decodeLoop_fuel_irrel smSubStackNeed
  prostKindNonOwning_of_word prostDecodeErrorBox4_of_inner prostDecodeErrorBox4_of_err0
  prostDecodeErrorInner_peek_nz SmCalleeSavedArea SmProtoFieldsOwn SmLoopRegs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (
  cursor_chain_ptr sub_ptr_bound ptsTo_split_at_drop ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs SmLoopJoinAt3b8 SmErrJoinAt3b8
  SmProtoFieldsL smProtoFieldsL_to_own add_off_bd sm_subStack_bounds
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  smCalleeSavedArea_to_framePrivate framePrivate_to_smCalleeSavedArea
  simdCalleePreservedMask_fe_of_eq simd9To15Eq_of_mask_fe
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S6DeserDefs (
  VecTailOwn ProtoDeser4LoopIface
  deserSubDecodeVarintSliceSpec deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30
  deserSubDecodeVarintSlowSpec deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30
  deserSubSkipFieldSpec deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30
  deserSubInt32MergeSpec deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
  deserSubBytesMergeVecSpec deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30
)
open GeneratedLean.VDec.SignalMsgTryFromDecomp (
  signalMsgTryFromIR signalMsgTryFromMachCFG signalMsgTryFromHints
  signalMsgTryFrom_decompiled signalMsgTryFrom_all64
)
open VDec.IR (
  AllocaId BlockId CalleeEnv IRCallSpec IRReachesExit Ty Val ptsToU64_to_uninit
)
open VDec.Lift (
  CalleeAbiEnv FnBlockInHint FnHints FnLiftState FnStateRel FrameLayout GotSlotsOk SymVal
  abiCallSpec allBlockIn64_withMaxCalleeStack allocaBaseOf
  blockStackArgs blockStackArgsAux calleeAbiEnv_ofList calleeEntryOk_abi
  calleeEntryOk_abi_atom calleeEntryOk_data calleeEnvOfList
  calleePredAt checkFnDecompiled checkFnDecompiledGotAt checkFnDecompiled_withMaxCalleeStack
  checkFnMachAtom_mono_got gotSlotsOk_of_noGot initFnBlockState liftFnBlock_reaches_sp_on
  stackArgsOwn stackArgsOwnAux
)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  prostDecodeErrorPushCallSpec_frameX16 prostDecodeErrorPushCallSpec_frameX30
  deserSubDecodeVarintSliceSpec_frameX16 deserSubDecodeVarintSliceSpec_frameX30
  deserSubDecodeVarintSlowSpec_frameX16 deserSubDecodeVarintSlowSpec_frameX30
  deserSubSkipFieldSpec_frameX16 deserSubSkipFieldSpec_frameX30
  deserSubInt32MergeSpec_frameX16 deserSubInt32MergeSpec_frameX30
  deserSubBytesMergeVecSpec_frameX16 deserSubBytesMergeVecSpec_frameX30

attribute [local irreducible] smSubStackNeed

/-! ## 1. Pure Key-Decode, Cursor, & Spatial Helpers -/

private theorem lsr32_eq_zero_iff (key : BitVec 64) :
    (key >>> 32 == 0#64) = true ↔ key.toNat < 2 ^ 32 := by
  rw [beq_iff_eq]; constructor <;> intro h <;> bv_omega

private theorem and7_toNat (key : BitVec 64) : (key &&& 7#64).toNat = key.toNat % 8 := by
  rw [BitVec.toNat_and]
  change key.toNat &&& (2 ^ 3 - 1) = key.toNat % 8
  exact Nat.and_two_pow_sub_one_eq_mod key.toNat 3

private theorem wireType_of_lt6 {n : Nat} (h : n < 6) :
    ∃ wt : WireType, WireType.ofNat? n = some wt ∧ wt.toNat = n := by
  match n with
  | 0 => exact ⟨.varint, rfl, rfl⟩
  | 1 => exact ⟨.sixtyFourBit, rfl, rfl⟩
  | 2 => exact ⟨.lengthDelimited, rfl, rfl⟩
  | 3 => exact ⟨.startGroup, rfl, rfl⟩
  | 4 => exact ⟨.endGroup, rfl, rfl⟩
  | 5 => exact ⟨.thirtyTwoBit, rfl, rfl⟩
  | _ + 6 => omega

private theorem wireType_none_of_ge6 {n : Nat} (h : 6 ≤ n) : WireType.ofNat? n = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩; rfl

private theorem lsr3_w32_eq_div8 {key : BitVec 64} (hk : key.toNat < 2 ^ 32) :
    ((key.truncate 32) >>> 3).zeroExtend 64 = BitVec.ofNat 64 (key.toNat / 8) ∧
    ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) ∧
    key.toNat / 8 < 2 ^ 29 := by
  have htr : (key.truncate 32).toNat = key.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hk]
  have h29 : key.toNat / 8 < 2 ^ 29 := by omega
  have h32 : ((key.truncate 32) >>> 3) = BitVec.ofNat 32 (key.toNat / 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, htr, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  refine ⟨?_, h32, h29⟩
  rw [h32]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : key.toNat / 8 < 2 ^ 64)]

private theorem decodeKey_of_valid {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (htag : 1 ≤ key.toNat / 8) :
    decodeKey cur = some ((key.toNat / 8, wt), rest) := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  have hn2 : ¬ (key.toNat / 8 < 1) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, hn2]

private theorem decodeKey_none_of_ge32 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hge : 2 ^ 32 ≤ key.toNat) :
    decodeKey cur = none := by
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hge, ↓reduceIte]

private theorem decodeKey_none_of_wt_ge6 {cur rest : List (BitVec 8)} {key : BitVec 64}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hge : 6 ≤ key.toNat % 8) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, wireType_none_of_ge6 hge]

private theorem decodeKey_none_of_tag0 {cur rest : List (BitVec 8)} {key : BitVec 64} {wt : WireType}
    (hdv : decodeVarint cur = some (key, rest)) (hk32 : key.toNat < 2 ^ 32)
    (hwt : WireType.ofNat? (key.toNat % 8) = some wt) (ht0 : key.toNat / 8 = 0) :
    decodeKey cur = none := by
  have hn1 : ¬ (2 ^ 32 ≤ key.toNat) := by omega
  unfold decodeKey; rw [hdv]; dsimp only; simp only [hn1, ↓reduceIte, hwt, ht0]; rfl

private theorem fast1_cursor_advance {protoPtr : BitVec 64} {protoBs rest : List (BitVec 8)} {b0 : BitVec 8}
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

private theorem slice_varint_cursor_advance {protoPtr : BitVec 64} {protoBs cur rest : List (BitVec 8)}
    {key : BitVec 64} (hdv : decodeVarint cur = some (key, rest))
    (hcur_le : cur.length ≤ protoBs.length)
    (hcur_drop : cur = protoBs.drop (protoBs.length - cur.length))
    (hpbs32 : protoBs.length < 2 ^ 32) :
    let k := cur.length - rest.length
    1 ≤ k ∧ k ≤ cur.length ∧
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
  refine ⟨by omega, by omega, ?_, cursor_chain_ptr protoPtr hbs64 hcur_le hs1.1,
    by omega, hdc.1, hdc.2⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem ptsTo_split_last_byte {curPtr : BitVec 64} {dq : Dfrac} {cur : List (BitVec 8)}
    (hne : cur ≠ []) (hcur64 : cur.length < 2 ^ 64) (_hbnd : curPtr.toNat + cur.length ≤ 2 ^ 64) :
    ptsTo curPtr dq cur =
      (ptsTo curPtr dq cur.dropLast ∗
       ptsToU8 ((curPtr + BitVec.ofNat 64 cur.length) - 1#64) dq (cur.getLast hne)) := by
  have h1 : 1 ≤ cur.length := List.length_pos_of_ne_nil hne
  have hcat : cur = cur.dropLast ++ [cur.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hdl : cur.dropLast.length = cur.length - 1 := List.length_dropLast
  have hm1_lt : cur.length - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hcur64
  have hp : curPtr + BitVec.ofNat 64 (cur.length - 1) =
      (curPtr + BitVec.ofNat 64 cur.length) - 1#64 := by
    have hsub1 : BitVec.ofNat 64 cur.length - 1#64 = BitVec.ofNat 64 (cur.length - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64]; omega),
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt hm1_lt]
    rw [← hsub1]; bv_omega
  conv => lhs; rw [hcat]
  rw [ptsTo_append (by rw [hdl]; simp; omega), hdl, hp]; rfl

private theorem cursor_unpack (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur ⊢
      ⌜bufPtrPtr.toNat + 8 ≤ 2 ^ 64 ∧ slicePtr.toNat + 16 ≤ 2 ^ 64 ∧
        dataPtr.toNat + cur.length ≤ 2 ^ 64⌝ ∗
      ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) := by
  unfold ProstBufCursorOwn; exact Entails.rfl

private theorem cursor_repack (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8))
    (h1 : bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (h2 : slicePtr.toNat + 16 ≤ 2 ^ 64)
    (h3 : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsToU64 bufPtrPtr .full slicePtr ∗
      ptsToU64 slicePtr .full dataPtr ∗
      ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length)) ⊢
      ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur := by
  unfold ProstBufCursorOwn; exact pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl

private theorem bupd_pair {A A' B B' : SepProp} (h1 : A ⊢ |==> A') (h2 : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono_left B h1)
    (Entails.trans (bupd_frame_r A' B)
      (Entails.trans (bupd_mono (Entails.trans (sepConj_mono_right A' h2) (bupd_frame_l A' B')))
        (Entails.of_eq (bupd_trans _))))

private theorem cursor_to_uninit (bufPtrPtr slicePtr dataPtr : BitVec 64) (cur : List (BitVec 8)) :
    ProstBufCursorOwn bufPtrPtr slicePtr dataPtr cur ⊢
      |==> (ptsToUninit bufPtrPtr 8 ∗ ptsToUninit slicePtr 16) := by
  unfold ProstBufCursorOwn
  refine pure_sepConj_elim_left fun _ => ?_
  have h1 : ptsToU64 bufPtrPtr .full slicePtr ⊢ |==> ptsToUninit bufPtrPtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full bufPtrPtr (leBytes64 slicePtr)
  have h2 : ptsToU64 slicePtr .full dataPtr ⊢ |==> ptsToUninit slicePtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full slicePtr (leBytes64 dataPtr)
  have h3 : ptsToU64 (slicePtr + 8#64) .full (BitVec.ofNat 64 cur.length) ⊢
      |==> ptsToUninit (slicePtr + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using
      ptsTo_uninit_of_full (slicePtr + 8#64) (leBytes64 (BitVec.ofNat 64 cur.length))
  refine Entails.trans (bupd_pair h1 (bupd_pair h2 h3)) (bupd_mono ?_)
  rw [← ptsToUninit_add (addr := slicePtr) (m := 8) (n := 8) (by decide)]; exact Entails.rfl

private theorem sliceRef_to_uninit (slicePtr dPtr : BitVec 64) (len : Nat) :
    SliceRefOwn slicePtr dPtr len ⊢ |==> ptsToUninit slicePtr 16 := by
  have heq : SliceRefOwn slicePtr dPtr len =
      ptsTo slicePtr .full (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len)) :=
    (ptsToU64_pair_eq slicePtr dPtr (BitVec.ofNat 64 len)).symm
  rw [heq]; simpa [leBytes64] using ptsTo_uninit_of_full slicePtr (leBytes64 dPtr ++ leBytes64 (BitVec.ofNat 64 len))

private theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full addr (leBytes64 v)

private theorem ptsToU64_split_u32 (addr v : BitVec 64) :
    ptsToU64 addr .full v =
      (ptsToU32 addr .full (v.truncate 32) ∗ ptsToU32 (addr + 4#64) .full ((v >>> 32).truncate 32)) := by
  have hb : Arm64.leBytes64 v = Arm64.leBytes32 (v.truncate 32) ++ Arm64.leBytes32 ((v >>> 32).truncate 32) := by
    simp only [Arm64.leBytes64, Arm64.leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
      ext i hi; simp [show i < 32 by omega, show 8 + i < 32 by omega, show 16 + i < 32 by omega, show 24 + i < 32 by omega]
      try (congr 1; omega))
  dsimp only [ptsToU64, ptsToU32]; rw [hb, ptsTo_append (by simp [leBytes32]),
    show (Arm64.leBytes32 (v.truncate 32)).length = 4 from rfl]

private theorem subPState_z_eq_32 (a b : BitVec 32) :
    (AtomSep.subPState a b).z = (a == b) := by
  have hsub : BitVec.truncate 32 (1#(32 + 1) + (BitVec.zeroExtend (32 + 1) (~~~b) + BitVec.zeroExtend (32 + 1) a)) = a - b := by bv_omega
  unfold AtomSep.subPState AtomSep.AddWithCarry
  simp only [ite_true, hsub]
  by_cases h : a = b
  · subst h; simp only [beq_self_eq_true, beq_iff_eq]; bv_omega
  · simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; bv_omega

private theorem subPState_z_eq_64 (a b : BitVec 64) :
    (AtomSep.subPState a b).z = (a == b) := by
  have hsub : BitVec.truncate 64 (1#(64 + 1) + (BitVec.zeroExtend (64 + 1) (~~~b) + BitVec.zeroExtend (64 + 1) a)) = a - b := by bv_omega
  unfold AtomSep.subPState AtomSep.AddWithCarry
  simp only [ite_true, hsub]
  by_cases h : a = b
  · subst h; simp only [beq_self_eq_true, beq_iff_eq]; bv_omega
  · simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]; bv_omega

private theorem v8_after_call_trunc64 {v8 : BitVec 128} (hv8 : v8.truncate 64 = 1#64) (u : BitVec 64) :
    (((v8.truncate 64).zeroExtend 128 &&& 0xffffffffffffffff#128) ||| (u.zeroExtend 128 <<< 64)).truncate 64 = 1#64 := by
  rw [VDec.IR.truncate64_fmovHiD, hv8]; decide

private theorem optVec_to_some {block : BitVec 64 → Nat → SepProp} {slot : BitVec 64} {bs : List (BitVec 8)} :
    RustVecU8Own block slot .full bs ⊢ OptVecU8Own block slot .full (some bs) := Entails.rfl

private theorem pack_optU32_some_at {slot : BitVec 64} {v : BitVec 32} (hbd : slot.toNat + 8 ≤ 2 ^ 64) :
    (ptsToU32 slot .full 1#32 ∗ ptsToU32 (slot + 4#64) .full v) ⊢ OptU32WordAt slot .full (some v) := by
  unfold OptU32WordAt; exact pure_sepConj_intro_left hbd Entails.rfl

/-! ## 2. VDec `B11` / `B70` Harness & Loop `CalleeEnv` -/

private def smLoopHints (mcs : Nat) : FnHints :=
  { signalMsgTryFromHints with layout := { signalMsgTryFromHints.layout with maxCalleeStack := mcs } }

private theorem smLoopDecompGot_ok (mcs : Nat) :
    checkFnDecompiledGotAt smTryFromAtom signalMsgTryFromMachCFG (smLoopHints mcs)
      signalMsgTryFromIR .sysv = true := by
  have h := checkFnDecompiled_withMaxCalleeStack mcs signalMsgTryFrom_decompiled
  unfold checkFnDecompiled at h
  obtain ⟨hm, hl⟩ := Bool.and_eq_true _ _ |>.mp h
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hm, hl⟩

private theorem smLoopGot_ok {pl : LinkPlacement} {ctx : SepProp} :
    GotSlotsOk signalMsgTryFromMachCFG pl ctx :=
  gotSlotsOk_of_noGot (by decide)

private def smBaseLayout : FrameLayout :=
  { frameSize := 432, maxCalleeStack := 0,
    regions := [.alloca 0 0 320, .slot 0 320 8, .alloca 1 328 8,
      .slot 1 336 8, .slot 2 344 8, .slot 3 352 8, .slot 4 360 8,
      .slot 5 368 8, .slot 6 376 8, .slot 7 384 8, .slot 8 392 8,
      .slot 9 400 8, .slot 10 408 8, .slot 11 416 8, .slot 12 424 8] }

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

private theorem smB11_mb :
    ∃ mb, signalMsgTryFromMachCFG.blocks[11]? = some mb ∧ mb.startOff = 0x0f0 :=
  ⟨_, rfl, rfl⟩

private theorem smB11_init (mcs : Nat) :
    (smLoopHints mcs).blockIns[11]? = some smB11Bin ∧
    initFnBlockState (smLoopHints mcs).layout smB11Bin =
      some (smB11St0, [.i64, .i64, .i64, .i64, .i64, .v128, .i64, .i64, .i64]) ∧
    blockStackArgs (smLoopHints mcs).layout smB11Bin = some [] := by
  have hbin : (smLoopHints mcs).blockIns[11]? = some smB11Bin := rfl
  have hlay : (smLoopHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_, ?_⟩
  · rw [hlay]; rfl
  · rw [hlay]; dsimp only [blockStackArgs, blockStackArgsAux, FrameLayout.numStackArgs, smBaseLayout]; rfl

private theorem smB11_slots_eq :
    smB11St0.slots = [some (.savedD .d8), some (.savedCallee .x29), some (.savedCallee .x30),
      some (.savedCallee .x28), some (.savedCallee .x27), some (.savedCallee .x26),
      some (.savedCallee .x25), some (.savedCallee .x24), some (.savedCallee .x23),
      some (.savedCallee .x22), some (.savedCallee .x21), some (.savedCallee .x20),
      some (.savedCallee .x19)] := rfl

private theorem smB11_depth : smB11St0.gpr.HasDepth 5 ∧ smB11St0.vreg.HasDepth 5 := by
  constructor <;> (dsimp only [smB11St0, smBaseLayout, smB11Bin, initFnBlockState]; repeat constructor)

private theorem smB11_gpr_other :
    ∀ i < 31, i ≠ 2 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → i ≠ 23 → i ≠ 25 → i ≠ 26 → i ≠ 27 → i ≠ 29 →
      smB11St0.gpr.get i = none := by
  intro i hi h2 h19 h20 h21 h22 h23 h25 h26 h27 h29
  interval_cases i <;> first | contradiction | rfl

private theorem smB11_vreg_other : ∀ i < 32, i ≠ 8 → smB11St0.vreg.get i = none := by
  intro i hi h8; interval_cases i <;> first | contradiction | rfl

private theorem smB11_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64)
    (bsLen curLen : Nat) (verByte : BitVec 8)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx27 : r.x27 = spF + 0x88#64) (hx25 : r.x25 = spF + 0x90#64)
    (hx2 : r.x2 = BitVec.ofNat 64 curLen) :
    let rb0' : MachineRegs := { rb0 with sp := spF + 432#64 }
    FnStateRel pl (smLoopHints mcs).layout rb0' smB11St0
      ([.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 curLen), .i64 (spF + 0x90#64),
        .i64 sretPtr, .i64 1#64, .v128 r.simd.v8,
        .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)] : List Val).reverse
      r (pl.atomAddr smTryFromAtom.id) := by
  intro rb0'
  rcases hs with ⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx26, _, hsimd⟩
  have hrb0_sp : rb0'.sp.toNat = spF.toNat + 432 := by
    change (spF + 432#64).toNat = spF.toNat + 432
    rw [BitVec.toNat_add, show (432#64 : BitVec 64).toNat = 432 from rfl, Nat.mod_eq_of_lt hspF]
  refine
    { depth := smB11_depth.1
      vdepth := smB11_depth.2
      slots_len := rfl
      len_eq := rfl
      sp_bound := by change 432 ≤ rb0'.sp.toNat; rw [hrb0_sp]; omega
      sp_align := by rw [hrb0_sp]; omega
      sp_eq := by rw [hsp]; change spF = (spF + 432#64) + BitVec.ofInt 64 (-432); bv_omega
      sp_range := by change -Int.ofNat 432 ≤ -432 ∧ (-432 : Int) ≤ 0; decide
      sp_off_align := by decide
      d_saved := simdCalleePreservedMask_fe_of_eq hsimd
      gpr_ok := by
        intro idx sv hlt hget
        by_cases h2 : idx.toNat = 2
        · have hi : idx = 2#5 := BitVec.eq_of_toNat_eq h2; subst hi
          rw [show (2#5 : BitVec 5).toNat = 2 from rfl, show smB11St0.gpr.get 2 = some (.ssa 1 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 1 < 9; omega, by change Val.i64 (BitVec.ofNat 64 curLen) = Val.i64 r.x2; exact congrArg Val.i64 hx2.symm⟩
        by_cases h19 : idx.toNat = 19
        · have hi : idx = 19#5 := BitVec.eq_of_toNat_eq h19; subst hi
          rw [show (19#5 : BitVec 5).toNat = 19 from rfl, show smB11St0.gpr.get 19 = some (.ssa 3 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 3 < 9; omega, by change Val.i64 sretPtr = Val.i64 r.x19; exact congrArg Val.i64 hx19.symm⟩
        by_cases h20 : idx.toNat = 20
        · have hi : idx = 20#5 := BitVec.eq_of_toNat_eq h20; subst hi
          rw [show (20#5 : BitVec 5).toNat = 20 from rfl, show smB11St0.gpr.get 20 = some (.ssa 7 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 7 < 9; omega, by change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 r.x20; exact congrArg Val.i64 hx20.symm⟩
        by_cases h21 : idx.toNat = 21
        · have hi : idx = 21#5 := BitVec.eq_of_toNat_eq h21; subst hi
          rw [show (21#5 : BitVec 5).toNat = 21 from rfl, show smB11St0.gpr.get 21 = some (.ssa 6 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 6 < 9; omega, by change Val.i64 slicePtr = Val.i64 r.x21; exact congrArg Val.i64 hx21.symm⟩
        by_cases h22 : idx.toNat = 22
        · have hi : idx = 22#5 := BitVec.eq_of_toNat_eq h22; subst hi
          rw [show (22#5 : BitVec 5).toNat = 22 from rfl, show smB11St0.gpr.get 22 = some (.entrySp (-280)) from rfl] at hget
          injection hget with h; subst h
          exact ⟨trivial, by change r.x22 = (spF + 432#64) + BitVec.ofInt 64 (-280); rw [hx22]; bv_omega⟩
        by_cases h23 : idx.toNat = 23
        · have hi : idx = 23#5 := BitVec.eq_of_toNat_eq h23; subst hi
          rw [show (23#5 : BitVec 5).toNat = 23 from rfl, show smB11St0.gpr.get 23 = some (.ssa 4 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 4 < 9; omega, by change Val.i64 1#64 = Val.i64 r.x23; exact congrArg Val.i64 hx23.symm⟩
        by_cases h25 : idx.toNat = 25
        · have hi : idx = 25#5 := BitVec.eq_of_toNat_eq h25; subst hi
          rw [show (25#5 : BitVec 5).toNat = 25 from rfl, show smB11St0.gpr.get 25 = some (.ssa 2 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 2 < 9; omega, by change Val.i64 (spF + 0x90#64) = Val.i64 r.x25; exact congrArg Val.i64 hx25.symm⟩
        by_cases h26 : idx.toNat = 26
        · have hi : idx = 26#5 := BitVec.eq_of_toNat_eq h26; subst hi
          rw [show (26#5 : BitVec 5).toNat = 26 from rfl, show smB11St0.gpr.get 26 = some (.ssa 8 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 8 < 9; omega, by change Val.i64 (verByte.zeroExtend 64) = Val.i64 r.x26; exact congrArg Val.i64 hx26.symm⟩
        by_cases h27 : idx.toNat = 27
        · have hi : idx = 27#5 := BitVec.eq_of_toNat_eq h27; subst hi
          rw [show (27#5 : BitVec 5).toNat = 27 from rfl, show smB11St0.gpr.get 27 = some (.ssa 0 .i64) from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 0 < 9; omega, by change Val.i64 (spF + 0x88#64) = Val.i64 r.x27; exact congrArg Val.i64 hx27.symm⟩
        by_cases h29 : idx.toNat = 29
        · have hi : idx = 29#5 := BitVec.eq_of_toNat_eq h29; subst hi
          rw [show (29#5 : BitVec 5).toNat = 29 from rfl, show smB11St0.gpr.get 29 = some (.entrySp (-96)) from rfl] at hget
          injection hget with h; subst h
          exact ⟨trivial, by change r.x29 = (spF + 432#64) + BitVec.ofInt 64 (-96); rw [hx29]; bv_omega⟩
        rw [smB11_gpr_other idx.toNat hlt h2 h19 h20 h21 h22 h23 h25 h26 h27 h29] at hget; cases hget
      vreg_ok := by
        intro idx id hget
        by_cases h8 : idx.toNat = 8
        · have hi : idx = 8#5 := BitVec.eq_of_toNat_eq h8; subst hi
          rw [show (8#5 : BitVec 5).toNat = 8 from rfl, show smB11St0.vreg.get 8 = some 5 from rfl] at hget
          injection hget with h; subst h
          exact ⟨by change 5 < 9; omega, rfl⟩
        rw [smB11_vreg_other idx.toNat idx.isLt h8] at hget; cases hget
      slots_wf := by
        intro id sv hs; rw [smB11_slots_eq] at hs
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

private theorem smB70_of_fnStateRel {pl : LinkPlacement} (mcs : Nat)
    (rb0 rEnd : MachineRegs) (spF sretPtr slicePtr x24Val : BitVec 64)
    (bsLen : Nat) (verByte : BitVec 8)
    (hrel : FnStateRel pl (smLoopHints mcs).layout { rb0 with sp := spF + 432#64 } smB70St0
      ([.i64 x24Val, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
        .i64 (verByte.zeroExtend 64)] : List Val).reverse
      rEnd (pl.atomAddr smTryFromAtom.id)) :
    SmPostLoopRegs rb0 rEnd spF sretPtr slicePtr bsLen verByte ∧ rEnd.x24 = x24Val := by
  have hsp : rEnd.sp = spF := by
    have h := hrel.sp_eq
    change rEnd.sp = (spF + 432#64) + BitVec.ofInt 64 (-432) at h; rw [h]; bv_omega
  have hx19 : rEnd.x19 = sretPtr := by
    have h := (hrel.gpr_ok 19#5 (.ssa 1 .i64) (by decide) rfl).2
    change Val.i64 sretPtr = Val.i64 rEnd.x19 at h; injection h with h'; exact h'.symm
  have hx20 : rEnd.x20 = BitVec.ofNat 64 bsLen := by
    have h := (hrel.gpr_ok 20#5 (.ssa 3 .i64) (by decide) rfl).2
    change Val.i64 (BitVec.ofNat 64 bsLen) = Val.i64 rEnd.x20 at h; injection h with h'; exact h'.symm
  have hx21 : rEnd.x21 = slicePtr := by
    have h := (hrel.gpr_ok 21#5 (.ssa 2 .i64) (by decide) rfl).2
    change Val.i64 slicePtr = Val.i64 rEnd.x21 at h; injection h with h'; exact h'.symm
  have hx24 : rEnd.x24 = x24Val := by
    have h := (hrel.gpr_ok 24#5 (.ssa 0 .i64) (by decide) rfl).2
    change Val.i64 x24Val = Val.i64 rEnd.x24 at h; injection h with h'; exact h'.symm
  have hx26 : rEnd.x26 = verByte.zeroExtend 64 := by
    have h := (hrel.gpr_ok 26#5 (.ssa 4 .i64) (by decide) rfl).2
    change Val.i64 (verByte.zeroExtend 64) = Val.i64 rEnd.x26 at h; injection h with h'; exact h'.symm
  have hsimd := simd9To15Eq_of_mask_fe hrel.d_saved
  exact ⟨⟨hsp, hx19, hx20, hx21, hx26, hsimd⟩, hx24⟩

private theorem ab_eq_spF (mcs : Nat) (rb0 : MachineRegs) (spF : BitVec 64) :
    allocaBaseOf (smLoopHints mcs).layout { rb0 with sp := spF + 432#64 }.sp 0 = spF ∧
    allocaBaseOf (smLoopHints mcs).layout { rb0 with sp := spF + 432#64 }.sp 1 = spF + 0x148#64 := by
  constructor
  · change ((spF + 432#64) - 432#64) + 0#64 = spF; bv_omega
  · change ((spF + 432#64) - 432#64) + 328#64 = spF + 0x148#64; bv_omega

private def smLoopCalleeSpecs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) :
    List (IRCallSpec → Prop) :=
  [ fun s => ∃ bufPtrPtr slicePtr dataPtr dq bs cur st,
      s = abiCallSpec 1 2 (deserSubDecodeVarintSlowSpec L.ops (smSubStackNeed m) errP errS
        bufPtrPtr slicePtr dataPtr dq bs cur st),
    fun _ => False,
    fun s => ∃ selfPtr dq boxPtr kb cap es entry pa sa,
      s = abiCallSpec 5 1 (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr dq boxPtr kb cap es entry pa sa
        (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)),
    fun _ => False,
    fun s => ∃ kindPtr dq kb pa sa,
      s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr dq kb pa sa
        (32 + m.mallocStackNeed)),
    fun _ => False, fun _ => False,
    fun s => ∃ wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st,
      s = abiCallSpec 4 1 (deserSubSkipFieldSpec L.ops (smSubStackNeed m) errP errS
        wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st),
    fun s => ∃ idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st,
      s = abiCallSpec 3 1 (deserSubBytesMergeVecSpec L.ops bsLen (smSubStackNeed m) errP errS
        idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st),
    fun s => ∃ wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st,
      s = abiCallSpec 3 1 (deserSubInt32MergeSpec L.ops (smSubStackNeed m) errP errS
        wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st),
    fun _ => False, fun _ => False,
    fun s => ∃ sretPtr dataPtr dq bs cur st,
      s = abiCallSpec 3 0 (deserSubDecodeVarintSliceSpec L.ops (smSubStackNeed m) errP errS
        sretPtr dataPtr dq bs cur st),
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False,
    fun _ => False, fun _ => False, fun _ => False, fun _ => False ]

private def smLoopCalleeEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS) : CalleeEnv :=
  calleeEnvOfList pl signalMsgTryFromMachCFG.symSigs (smLoopCalleeSpecs L)

private theorem smLoopCalleeEnv_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (hpl : ProtocolPlacementCore pl) (hwire : ProtocolExtWire onExit pl ctx m) :
    CalleeAbiEnv onExit smTryFromAtom pl ctx (smSubStackNeed m)
      signalMsgTryFromMachCFG.symSigs (smLoopCalleeEnv L)
      signalMsgTryFromMachCFG.sretSyms := by
  have hst := sm_subStack_bounds m
  refine calleeAbiEnv_ofList fun i P hP => ?_; dsimp only [smLoopCalleeSpecs] at hP
  match i with
  | 0 =>
    cases hP
    exact calleeEntryOk_abi (symName := decodeVarintSlowSym) (argCount := 1) (retCount := 2)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨bufPtrPtr, slicePtr, dataPtr, dq, bs, cur, st, rfl⟩
          exact ⟨_, rfl, {}, Nat.le_refl _, L.decode_varint_slow_ok bufPtrPtr slicePtr dataPtr dq bs cur st⟩)
  | 2 =>
    cases hP
    exact calleeEntryOk_abi (symName := decodeErrorPushSym) (argCount := 5) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨selfPtr, dq, boxPtr, kb, cap, es, entry, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hst.2.2.2.1, hwire.prost_err_push_ok selfPtr dq boxPtr kb cap es entry pa sa⟩)
  | 4 =>
    cases hP
    exact calleeEntryOk_abi (symName := decodeErrorFromKindSym) (argCount := 1) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨kindPtr, dq, kb, pa, sa, rfl⟩
          exact ⟨_, rfl, {}, hst.1, hwire.prost_err_from_ok kindPtr dq kb pa sa⟩)
  | 7 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := prostSkipFieldAtom.id) (argCount := 4) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨wt, tag, bufPtrPtr, slicePtr, dataPtr, dq, bs, rest, curLen, st, rfl⟩
          exact ⟨_, rfl, {}, Nat.le_refl _, L.skip_field_ok wt tag bufPtrPtr slicePtr dataPtr dq bs rest curLen st⟩)
  | 8 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := prostBytesMergeVecAtom.id) (argCount := 3) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨idx, wt, vecPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldBs, bs, rest, curLen, st, rfl⟩
          exact ⟨_, rfl, {}, Nat.le_refl _, L.bytes_merge_vec_ok idx wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs rest curLen st⟩)
  | 9 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := prostInt32MergeAtom.id) (argCount := 3) (retCount := 1)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨wt, valPtr, bufPtrPtr, slicePtr, dataPtr, dq, oldVal, bs, rest, curLen, st, rfl⟩
          exact ⟨_, rfl, {}, Nat.le_refl _, L.int32_merge_ok wt valPtr bufPtrPtr slicePtr dataPtr dq oldVal bs rest curLen st⟩)
  | 12 =>
    cases hP
    exact calleeEntryOk_abi_atom (calleeId := decodeVarintSliceAtom.id) (argCount := 3) (retCount := 0)
      (by decide) (fun r _ _ _ => hpl.no_veneers smTryFromAtom.id r.offset)
      (by rintro _ ⟨sretPtr, dataPtr, dq, bs, cur, st, rfl⟩
          exact ⟨_, rfl, {}, Nat.le_refl _, L.decode_varint_slice_ok sretPtr dataPtr dq bs cur st⟩)
  | 1 | 3 | 5 | 6 | 10 | 11 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    cases hP; exact calleeEntryOk_data
  | _ + 25 => cases hP

/-! ## 3. Shared Loop Exit Hook & Error Continuations (`B69`, `B59`) -/

private def smLoopExitHook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (bsLen okP okS errP errS : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8))
    (Frame : SepProp) : BlockId → List Val → SepProp → Prop :=
  fun bid args P =>
    bid = 70 ∧ ∃ (x24Val : BitVec 64) (pa sa : Nat) (pEnd : ProtoSignalMessage),
      args = [.i64 x24Val, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
        .i64 (verByte.zeroExtend 64)] ∧
      ((protoSignalCodec.decode protoBs = some pEnd ∧
          x24Val = 0#64 ∧ okP ≤ pa ∧ okS ≤ sa ∧ SmFieldsBounded bsLen pEnd ∧
          (P ⊢ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
               SmProtoFieldsOwn m.Block spF pEnd ∗
               ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
               ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame)) ∨
       (protoSignalCodec.decode protoBs = none ∧
          x24Val ≠ 0#64 ∧ errP ≤ pa ∧ errS ≤ sa ∧
          (P ⊢ ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
               SmProtoFieldsOwn m.Block spF pEnd ∗
               ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
               ProstDecodeErrorBoxOwn m.Block 4 x24Val ∗
               ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame)))

private theorem sm_loop_push_69 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (dqSlice : Dfrac) (pa sa : Nat) (verByte : BitVec 8)
    (protoBs : List (BitVec 8)) (pErr : ProtoSignalMessage) (Frame : SepProp)
    (hab0 : ab 0 = spF)
    (hdec_none : protoSignalCodec.decode protoBs = none)
    (hpa128 : mallocPhysCost 128 ≤ pa) (hsa128 : mallocSlotsCost 128 ≤ sa)
    (hpa_out : errP ≤ pa - mallocPhysCost 128) (hsa_out : errS ≤ sa - mallocSlotsCost 128) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      69 [.i64 msgPtr, .i64 msgLen, .i64 fieldPtr, .i64 fieldLen,
          .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToU64 (spF + 0x108#64) .full boxPtr ∗
        ptsToUninit (spF + 0x110#64) 48 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame) := by
  ir_open_inv (show ProstDecodeErr0Own m.Block boxPtr ⊢
    ∃ₛ kb, ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn m.Block boxPtr kb 0 [] from Entails.rfl) as ⟨kindBytes, hkind⟩
  let entry : ProstStackEntry :=
    { msgPtr := msgPtr, msgLen := msgLen, fieldPtr := fieldPtr, fieldLen := fieldLen }
  have hbud : ProstPushBudgetOk 0 ([] : List ProstStackEntry).length pa sa := by
    unfold ProstPushBudgetOk prostRawVecGrowOneCap ProstGrowBudgetOk MAX_MALLOC_REQ
    simp only [List.length_nil, Nat.lt_irrefl, ite_false]
    exact ⟨by decide, hpa128, hsa128⟩
  ir_enter; rw [hab0]; ir_steps
  ir_call (abiCallSpec 5 1 (prostDecodeErrorPushCallSpec m.Heap m.Block (spF + 0x108#64) .full boxPtr
    kindBytes 0 [] entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)))
  rotate_left 1
  · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
    exact ⟨spF + 0x108#64, .full, boxPtr, kindBytes, 0, [], entry, pa, sa, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
  have hcap_eq : DefsSpecsWire.prostPushCapAfter 0 0 = 4 := by decide
  have hpa_eq : DefsSpecsWire.prostPushPhysAfter 0 0 pa = pa - mallocPhysCost 128 := by
    unfold DefsSpecsWire.prostPushPhysAfter DefsSpecsWire.prostGrowPhysAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]; exact congrArg (fun n => pa - mallocPhysCost n) (by decide)
  have hsa_eq : DefsSpecsWire.prostPushSlotsAfter 0 0 sa = sa - mallocSlotsCost 128 := by
    unfold DefsSpecsWire.prostPushSlotsAfter DefsSpecsWire.prostGrowSlotsAfter
    simp only [Nat.lt_irrefl, ↓reduceIte]; exact congrArg (fun n => sa - mallocSlotsCost n) (by decide)
  simp only [List.length_nil]
  rw [hcap_eq, hpa_eq, hsa_eq]
  ir_steps; rw [hab0]; ir_steps
  ir_open_inv (prostDecodeErrorInner_peek_nz m.Block boxPtr kindBytes 4 [entry]) as hbox_nz
  ir_sep_rw [ptsToU64_to_uninit (spF + 0x108#64) boxPtr]
  have hu56 : (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) =
      ptsToUninit (spF + 0x108#64) 56 := by
    rw [show spF + 0x110#64 = spF + 0x108#64 + 8#64 by bv_omega,
      ← ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)]
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := boxPtr)
    (cap := 4) (es := [entry]) hkind (by decide)
  refine IRReachesExit.exit_hook ⟨rfl, boxPtr, pa - mallocPhysCost 128, sa - mallocSlotsCost 128, pErr, rfl,
    Or.inr ⟨hdec_none, hbox_nz, hpa_out, hsa_out, ?_⟩⟩
  sep_rw [hp_box, Entails.of_eq hu56]; sep_frame

private theorem sm_loop_from_59 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr kindWord : BitVec 64)
    (dqSlice : Dfrac) (pa sa : Nat) (verByte : BitVec 8)
    (protoBs tail40 : List (BitVec 8)) (pErr : ProtoSignalMessage) (Frame : SepProp)
    (hab0 : ab 0 = spF) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hdec_none : protoSignalCodec.decode protoBs = none)
    (ht40 : tail40.length = 40)
    (hkind : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hpa_out : errP ≤ pa - mallocPhysCost 72) (hsa_out : errS ≤ sa - mallocSlotsCost 72) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      59 [.i64 kindWord, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
          .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToUninit (spF + 0x108#64) 8 ∗ ptsTo (spF + 0x110#64) .full tail40 ∗
        ptsToUninit (spF + 0x138#64) 8 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa ∗ Frame) := by
  ir_enter; rw [hab0]; ir_steps
  have h48 : (ptsToU64 (spF + 0x108#64) .full kindWord ∗ ptsTo (spF + 0x110#64) .full tail40) =
      ptsTo (spF + 0x108#64) .full (leBytes64 kindWord ++ tail40) := by
    dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64, ht40]), show (leBytes64 kindWord).length = 8 from rfl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [h48]
  have hk_len : (leBytes64 kindWord ++ tail40).length = 48 := by simp [leBytes64, ht40]
  have hk_bd : (spF + 0x108#64).toNat + 48 ≤ 2 ^ 64 := add_off_bd (off := 0x108) (by omega)
  ir_call (abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block (spF + 0x108#64) .full
    (leBytes64 kindWord ++ tail40) pa sa (32 + m.mallocStackNeed)))
  rotate_left 1
  · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
    exact ⟨spF + 0x108#64, .full, leBytes64 kindWord ++ tail40, pa, sa, rfl⟩
  · exact ⟨by rw [hab0]; rfl, hk_bd, hk_len, hpa72, hsa72⟩
  ir_steps; ir_enter
  ir_open_inv (prostDecodeErrorInner_peek_nz m.Block r0 (leBytes64 kindWord ++ tail40) 0 []) as hbox_nz
  have hf48 : ptsTo (spF + 0x108#64) .full (leBytes64 kindWord ++ tail40) ⊢
      |==> ptsToUninit (spF + 0x108#64) 48 := by
    simpa [hk_len] using ptsTo_uninit_of_full (spF + 0x108#64) (leBytes64 kindWord ++ tail40)
  refine IRReachesExit.bupd (by sep_rw [hf48]; exact bupd_intro _) ?_
  have hu56 : (ptsToUninit (spF + 0x108#64) 48 ∗ ptsToUninit (spF + 0x138#64) 8) =
      ptsToUninit (spF + 0x108#64) 56 := by
    rw [show spF + 0x138#64 = spF + 0x108#64 + 48#64 by bv_omega,
      ← ptsToUninit_add (addr := spF + 0x108#64) (m := 48) (n := 8) (by decide)]
  have hp_box := prostDecodeErrorBox4_of_inner (block := m.Block) (boxPtr := r0) (cap := 0) (es := []) hkind (by decide)
  refine IRReachesExit.exit_hook ⟨rfl, r0, pa - mallocPhysCost 72, sa - mallocSlotsCost 72, pErr,
    rfl, Or.inr ⟨hdec_none, hbox_nz, hpa_out, hsa_out, ?_⟩⟩
  sep_rw [hp_box, Entails.of_eq hu56]; sep_frame

/-! ## 4. Loop Continuation (`B10`) & Field Merge Helpers (`B9`, `B26..B52`) -/

private def SmLoopIRCont {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    (ab : AllocaId → BitVec 64)
    (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (verByte : BitVec 8) (protoBs : List (BitVec 8)) (Frame : SepProp) : Prop :=
  ∀ (v8 : BitVec 128) (pNext : ProtoSignalMessage) (sNext : L.ops.State) (nextBs : List (BitVec 8)),
    v8.truncate 64 = 1#64 →
    nextBs.length < curLen →
    nextBs.length ≤ protoBs.length →
    nextBs = protoBs.drop (protoBs.length - nextBs.length) →
    SmFieldsBounded bsLen pNext →
    decodeLoop nextBs.length pNext nextBs = protoSignalCodec.decode protoBs →
    L.ops.Inv sNext nextBs.length →
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      10 [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 1#64,
          .v128 v8, .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF sNext pNext ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sNext ∗ Frame)

private theorem sm_loop_skip_9 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr wtW tagW : BitVec 64) (dqSlice : Dfrac)
    (curLen tag : Nat) (wt : WireType) (verByte : BitVec 8) (v8 : BitVec 128)
    (protoBs rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State) (Frame : SepProp)
    (_hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64)
    (hv8 : v8.truncate 64 = 1#64)
    (hwtW : wtW.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htagW : tagW.truncate 32 = BitVec.ofNat 32 tag)
    (htag29 : tag < 2 ^ 29)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hskip_eq : (match skipField (2 * rest.length + 2) recursionLimit tag wt rest with
                 | none => none
                 | some nb => decodeLoop (curLen - 1) pCur nb) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s curLen)
    (hcont : SmLoopIRCont L ab spF sretPtr slicePtr protoPtr dqSlice curLen verByte protoBs Frame) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      9 [.i64 wtW, .i64 tagW, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
         .i64 1#64, .i64 (verByte.zeroExtend 64), .v128 v8]
      (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF s pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
  ir_enter; rw [hab1]
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  ir_call (abiCallSpec 4 1 (deserSubSkipFieldSpec L.ops (smSubStackNeed m) errP errS
    wt tag (spF + 0x148#64) (spF + 0x88#64) protoPtr dqSlice protoBs rest curLen s))
  rotate_left 1
  · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
    exact ⟨wt, tag, spF + 0x148#64, spF + 0x88#64, protoPtr, dqSlice, protoBs, rest, curLen, s, rfl⟩
  · exact ⟨hwtW, htagW, rfl, by decide, htag29, hrest_lt, hrest_le, hrest_drop, hpbs32, hslice_bd, hs_inv⟩
  cases hsk : skipField (2 * rest.length + 2) recursionLimit tag wt rest with
  | some nextBs =>
    rw [hsk] at hskip_eq; dsimp only
    ir_open_inv (show ⌜r0 = 0#64 ∧ nextBs.length ≤ protoBs.length ∧
      nextBs = protoBs.drop (protoBs.length - nextBs.length)⌝ ∗ emp ⊢ _ from Entails.rfl)
      as ⟨hr0, hnb_le, hnb_drop⟩
    subst hr0; ir_steps
    ir_branch hne; · simp at hne
    have hnb_lt : nextBs.length < curLen := Nat.lt_of_le_of_lt (skipField_some_suffix _ _ _ _ _ _ hsk).1 hrest_lt
    have hdec_nb : decodeLoop nextBs.length pCur nextBs = protoSignalCodec.decode protoBs := by
      rw [← hskip_eq]; exact sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) pCur nextBs (Nat.le_refl _) (by omega)
    exact IRReachesExit.conseq (by sep_frame)
      (hcont _ pCur s nextBs (v8_after_call_trunc64 hv8 _) hnb_lt hnb_le hnb_drop hp_bnd hdec_nb
        (L.inv_shrink hs_inv (Nat.le_of_lt hnb_lt)))
  | none =>
    rw [hsk] at hskip_eq; dsimp only
    ir_open_inv (show (∃ₛ pa sa : Nat, ⌜r0 ≠ 0#64 ∧ errP ≤ pa ∧ errS ≤ sa⌝ ∗
      ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      ptsTo protoPtr dqSlice protoBs ∗ ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa sa) ⊢ _ from Entails.rfl)
      as ⟨pa, sa, ⟨hr0_nz, hpa_e, hsa_e⟩⟩
    ir_steps
    ir_branch hne; swap; · exfalso; exact hr0_nz (by simpa using hne)
    ir_enter
    refine IRReachesExit.bupd (by sep_rw [ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64)]; exact bupd_intro _) ?_
    refine IRReachesExit.exit_hook ⟨rfl, r0, pa, sa, pCur, rfl,
      Or.inr ⟨hskip_eq.symm, hr0_nz, hpa_e, hsa_e, ?_⟩⟩
    sep_rw [smProtoFieldsL_to_own L spF s pCur, prostDecodeErrorBox4_of_err0 m.Block r0]; sep_frame

private theorem sm_loop_u32_merge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (bidMerge bidErr bidPush : BlockId) (off : BitVec 64)
    (spF sretPtr slicePtr protoPtr wtW : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (wt : WireType) (verByte : BitVec 8) (v8 : BitVec 128)
    (protoBs rest : List (BitVec 8)) (oldVal : BitVec 32)
    (_pCur : ProtoSignalMessage) (s : L.ops.State) (OtherFields Frame : SepProp)
    (mkNext : BitVec 32 → ProtoSignalMessage)
    (hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64) (_hspF : spF.toNat + 432 < 2 ^ 64)
    (hv8 : v8.truncate 64 = 1#64)
    (hwtW : wtW.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hoff_bd : (spF + off).toNat + 8 ≤ 2 ^ 64)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hs_inv : L.ops.Inv s curLen)
    (hmerge_bid : (bidMerge = 47 ∧ off = 0xf8#64 ∧ bidErr = 48 ∧ bidPush = 68) ∨
                  (bidMerge = 28 ∧ off = 0x100#64 ∧ bidErr = 29 ∧ bidPush = 63))
    (hrepack_some : ∀ v, (OptU32WordAt (spF + off) .full (some v) ∗ OtherFields) ⊢
      SmProtoFieldsL L spF s (mkNext v))
    (hrepack_err : (OptU32WordAt (spF + off) .full (some oldVal) ∗ OtherFields) ⊢
      SmProtoFieldsOwn m.Block spF (mkNext oldVal))
    (hbnd_next : ∀ v, SmFieldsBounded bsLen (mkNext v))
    (hmf_eq : (match mergeUint32 wt rest with
               | none => none
               | some (v, nb) => decodeLoop (curLen - 1) (mkNext v) nb) = protoSignalCodec.decode protoBs)
    (hcont : SmLoopIRCont L ab spF sretPtr slicePtr protoPtr dqSlice curLen verByte protoBs Frame) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      bidMerge [.i64 wtW, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
                .i64 1#64, .v128 v8, .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ ptsToU32 (spF + off) .full 1#32 ∗
        ptsToU32 (spF + off + 4#64) .full oldVal ∗ OtherFields ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hval_bd : (spF + off + 4#64).toNat + 4 ≤ 2 ^ 64 := by
    have h4 : (spF + off).toNat + 4 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl, Nat.mod_eq_of_lt h4]; omega
  rcases hmerge_bid with ⟨rfl, hoff, rfl, rfl⟩ | ⟨rfl, hoff, rfl, rfl⟩
  all_goals
    ir_enter; rw [hab0, hab1]; ir_steps
    try rw [show spF + 252#64 = spF + off + 4#64 by rw [hoff]; bv_omega]
    try rw [show spF + 260#64 = spF + off + 4#64 by rw [hoff]; bv_omega]
    ir_call (abiCallSpec 3 1 (deserSubInt32MergeSpec L.ops (smSubStackNeed m) errP errS
      wt (spF + off + 4#64) (spF + 0x148#64) (spF + 0x88#64) protoPtr dqSlice oldVal protoBs rest curLen s))
    rotate_left 1
    · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
      exact ⟨wt, spF + off + 4#64, spF + 0x148#64, spF + 0x88#64, protoPtr, dqSlice, oldVal, protoBs, rest, curLen, s, rfl⟩
    · exact ⟨hwtW, rfl, rfl, hval_bd, hrest_lt, hrest_le, hrest_drop, hpbs32, hslice_bd, hs_inv⟩
    cases hm32 : mergeUint32 wt rest with
    | some pair =>
      rcases pair with ⟨vNew, nextBs⟩; rw [hm32] at hmf_eq; dsimp only
      ir_open_inv (show ⌜r0 = 0#64 ∧ nextBs.length ≤ protoBs.length ∧
        nextBs = protoBs.drop (protoBs.length - nextBs.length)⌝ ∗ emp ⊢ _ from Entails.rfl)
        as ⟨hr0, hnb_le, hnb_drop⟩
      subst hr0; ir_steps
      ir_branch hbz; swap; · simp at hbz
      have hnb_lt : nextBs.length < curLen := by
        have hlen : nextBs.length ≤ rest.length := by
          unfold mergeUint32 at hm32
          cases wt <;> try cases hm32
          cases hdv : decodeVarint rest with
          | none => rw [hdv] at hm32; cases hm32
          | some pr =>
            rw [hdv] at hm32
            rcases hm32 with ⟨_, rfl⟩
            obtain ⟨j, _, hjl, hr⟩ := decodeVarintAux_suffix rest 0 0 pr.1 pr.2 hdv
            rw [hr, List.length_drop]; omega
        omega
      have hdec_nb : decodeLoop nextBs.length (mkNext vNew) nextBs = protoSignalCodec.decode protoBs := by
        rw [← hmf_eq]; exact sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) (mkNext vNew) nextBs (Nat.le_refl _) (by omega)
      refine IRReachesExit.conseq ?_
        (hcont _ (mkNext vNew) s nextBs (v8_after_call_trunc64 hv8 _) hnb_lt hnb_le hnb_drop
          (hbnd_next vNew) hdec_nb (L.inv_shrink hs_inv (Nat.le_of_lt hnb_lt)))
      sep_rw [pack_optU32_some_at hoff_bd, hrepack_some vNew]; sep_frame
    | none =>
      rw [hm32] at hmf_eq; dsimp only
      ir_open_inv (show (∃ₛ pa sa : Nat,
        ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
          errP ≤ pa - mallocPhysCost 128 ∧ errS ≤ sa - mallocSlotsCost 128⌝ ∗
        ptsToU32 (spF + off + 4#64) .full oldVal ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
        ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
        ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa sa) ⊢ _ from Entails.rfl)
        as ⟨pa, sa, ⟨hpa128, hsa128, hpa_out, hsa_out⟩⟩
      ir_open_inv (prostDecodeErr0Own_peek_nz m.Block r0) as herr_nz
      ir_steps
      ir_branch hbz; · exfalso; exact herr_nz (beq_iff_eq.mp hbz)
      ir_enter; ir_enter; rw [hab0]
      ir_sep_rw [show ptsToUninit (spF + 0x108#64) 56 =
          (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) by
        rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]]
      ir_steps
      refine IRReachesExit.bupd (by sep_rw [ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64)]; exact bupd_intro _) ?_
      refine IRReachesExit.conseq ?_
        (sm_loop_push_69 L spF sretPtr slicePtr protoPtr r0 _ _ _ _ dqSlice pa sa verByte
          protoBs (mkNext oldVal) Frame hab0 hmf_eq.symm hpa128 hsa128 hpa_out hsa_out)
      sep_rw [pack_optU32_some_at hoff_bd, hrepack_err]; sep_frame

private theorem sm_loop_vec_field {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (bidEntry bidInit bidMerge bidErr : BlockId) (idx : Fin 4) (off : BitVec 64)
    (spF sretPtr slicePtr protoPtr wtW : BitVec 64) (dqSlice : Dfrac)
    (curLen : Nat) (wt : WireType) (verByte : BitVec 8) (v8 : BitVec 128)
    (protoBs rest : List (BitVec 8)) (optOld : Option (List (BitVec 8)))
    (s : L.ops.State) (OtherL : L.ops.State → SepProp) (OtherOwn Frame : SepProp)
    (mkNext : List (BitVec 8) → ProtoSignalMessage)
    (hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64)
    (hv8 : v8.truncate 64 = 1#64)
    (hwtW : wtW.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hrest_lt : rest.length < curLen) (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hs_inv : L.ops.Inv s curLen)
    (hcfg : (bidEntry = 37 ∧ bidInit = 38 ∧ bidMerge = 39 ∧ bidErr = 40 ∧ idx = 0 ∧ off = 0x98#64) ∨
            (bidEntry = 41 ∧ bidInit = 42 ∧ bidMerge = 43 ∧ bidErr = 44 ∧ idx = 1 ∧ off = 0xb0#64) ∨
            (bidEntry = 49 ∧ bidInit = 50 ∧ bidMerge = 51 ∧ bidErr = 52 ∧ idx = 2 ∧ off = 0xc8#64) ∨
            (bidEntry = 33 ∧ bidInit = 34 ∧ bidMerge = 35 ∧ bidErr = 36 ∧ idx = 3 ∧ off = 0xe0#64))
    (hother_pres : ∀ s', (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) →
      OtherL s = OtherL s')
    (hother_own : OtherL s ⊢ OtherOwn)
    (hrepack_some : ∀ s' v, (L.ops.OptVecSlot idx s' (spF + off) (some v) ∗ OtherL s') ⊢
      SmProtoFieldsL L spF s' (mkNext v))
    (hrepack_err : ∀ v, (OptVecU8Own m.Block (spF + off) .full (some v) ∗ OtherOwn) ⊢
      SmProtoFieldsOwn m.Block spF (mkNext v))
    (hbnd_next : ∀ v, v.length ≤ bsLen → SmFieldsBounded bsLen (mkNext v))
    (hmf_eq : (match mergeBytes wt rest with
               | none => none
               | some (v, nb) => decodeLoop (curLen - 1) (mkNext v) nb) = protoSignalCodec.decode protoBs)
    (hcont : SmLoopIRCont L ab spF sretPtr slicePtr protoPtr dqSlice curLen verByte protoBs Frame) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      bidEntry [.i64 wtW, .i64 1#64, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
                .v128 v8, .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ L.ops.OptVecSlot idx s (spF + off) optOld ∗ OtherL s ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hmerge : ∀ (oldBs : List (BitVec 8)),
      IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
        (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
        bidMerge [.i64 wtW, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
                  .i64 1#64, .v128 v8, .i64 (verByte.zeroExtend 64)]
        (ptsToUninit spF 136 ∗ L.ops.VecSlot idx s (spF + off) oldBs ∗ OtherL s ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
    intro oldBs
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ |
      ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩
    all_goals
      ir_enter; rw [hab0, hab1]; ir_steps
      ir_call (abiCallSpec 3 1 (deserSubBytesMergeVecSpec L.ops bsLen (smSubStackNeed m) errP errS
        idx wt (spF + off) (spF + 0x148#64) (spF + 0x88#64) protoPtr dqSlice oldBs protoBs rest curLen s))
      rotate_left 1
      · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
        exact ⟨idx, wt, spF + off, spF + 0x148#64, spF + 0x88#64, protoPtr, dqSlice, oldBs, protoBs, rest, curLen, s, rfl⟩
      · exact ⟨hwtW, hoff ▸ rfl, rfl, hrest_lt, hrest_le, hrest_drop, hpbs_bs, hbs32, hslice_bd, hs_inv⟩
      cases hmb : mergeBytes wt rest with
      | some pair =>
        rcases pair with ⟨valBs, nextBs⟩; rw [hmb] at hmf_eq; dsimp only
        ir_open_inv (show (∃ₛ s' : L.ops.State,
          ⌜r0 = 0#64 ∧ L.ops.Inv s' nextBs.length ∧
            (∀ j : Fin 4, j ≠ idx → ∀ sl o, L.ops.OptVecSlot j s sl o = L.ops.OptVecSlot j s' sl o) ∧
            nextBs.length ≤ protoBs.length ∧ nextBs = protoBs.drop (protoBs.length - nextBs.length)⌝ ∗
          L.ops.VecSlot idx s' (spF + off) valBs ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s') ⊢ _ from Entails.rfl)
          as ⟨s', ⟨hr0, hs'_inv, hpres, hnb_le, hnb_drop⟩⟩
        subst hr0; ir_steps
        ir_branch hbz; swap; · simp at hbz
        obtain ⟨hval_le, hnb_le_rest, _⟩ := mergeBytes_some_suffix hmb
        have hval_bs : valBs.length ≤ bsLen := Nat.le_trans hval_le (Nat.le_trans hrest_le hpbs_bs)
        have hnb_lt : nextBs.length < curLen := Nat.lt_of_le_of_lt hnb_le_rest hrest_lt
        have hdec_nb : decodeLoop nextBs.length (mkNext valBs) nextBs = protoSignalCodec.decode protoBs := by
          rw [← hmf_eq]; exact sm_decodeLoop_fuel_irrel nextBs.length (curLen - 1) (mkNext valBs) nextBs (Nat.le_refl _) (by omega)
        refine IRReachesExit.conseq ?_
          (hcont _ (mkNext valBs) s' nextBs (v8_after_call_trunc64 hv8 _) hnb_lt hnb_le hnb_drop
            (hbnd_next valBs hval_bs) hdec_nb hs'_inv)
        rw [hother_pres s' hpres]
        sep_rw [L.vecSlot_to_opt_some idx s' (spF + off) valBs, hrepack_some s' valBs]; sep_frame
      | none =>
        rw [hmb] at hmf_eq; dsimp only
        ir_open_inv (show (∃ₛ pa sa : Nat,
          ⌜mallocPhysCost 128 ≤ pa ∧ mallocSlotsCost 128 ≤ sa ∧
            errP ≤ pa - mallocPhysCost 128 ∧ errS ≤ sa - mallocSlotsCost 128⌝ ∗
          RustVecU8Own m.Block (spF + off) .full oldBs ∗ ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToUninit (spF + 0x88#64) 16 ∗ ptsTo protoPtr dqSlice protoBs ∗
          ProstDecodeErr0Own m.Block r0 ∗ m.Heap pa sa) ⊢ _ from Entails.rfl)
          as ⟨pa, sa, ⟨hpa128, hsa128, hpa_out, hsa_out⟩⟩
        ir_open_inv (prostDecodeErr0Own_peek_nz m.Block r0) as herr_nz
        ir_steps
        ir_branch hbz; · exfalso; exact herr_nz (beq_iff_eq.mp hbz)
        ir_enter; ir_enter; rw [hab0]
        ir_sep_rw [show ptsToUninit (spF + 0x108#64) 56 =
            (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 48) by
          rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]]
        ir_steps
        ir_sep_rw [ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64)]
        first
        | (refine IRReachesExit.conseq ?_
            (sm_loop_push_69 L spF sretPtr slicePtr protoPtr r0 _ _ _ _ dqSlice pa sa verByte
              protoBs (mkNext oldBs) Frame hab0 hmf_eq.symm hpa128 hsa128 hpa_out hsa_out)
           sep_rw [optVec_to_some (slot := spF + off), hother_own, hrepack_err oldBs]; sep_frame)
        | (ir_enter; ir_steps
           refine IRReachesExit.conseq ?_
            (sm_loop_push_69 L spF sretPtr slicePtr protoPtr r0 _ _ _ _ dqSlice pa sa verByte
              protoBs (mkNext oldBs) Frame hab0 hmf_eq.symm hpa128 hsa128 hpa_out hsa_out)
           sep_rw [optVec_to_some (slot := spF + off), hother_own, hrepack_err oldBs]; sep_frame)
  cases optOld with
  | none =>
    ir_open_inv (L.optVecSlot_none_unpack idx s (spF + off)) as ⟨t1, t2, ⟨hcap0, hbd24, ht1, ht2⟩⟩
    have h16 : (ptsToU64 (spF + off) .full vecNoneNicheWord ∗ ptsTo (spF + off + 8#64) .full t1) =
        ptsTo (spF + off) .full (leBytes64 vecNoneNicheWord ++ t1) := by
      dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64, ht1]), show (leBytes64 vecNoneNicheWord).length = 8 from rfl]
    have h16_len : (leBytes64 vecNoneNicheWord ++ t1).length = 16 := by simp [leBytes64, ht1]
    have hu1 : ptsTo (spF + off) .full (leBytes64 vecNoneNicheWord ++ t1) ⊢ |==> ptsToUninit (spF + off) 16 := by
      simpa [h16_len] using ptsTo_uninit_of_full (spF + off) (leBytes64 vecNoneNicheWord ++ t1)
    have hu2 : ptsTo (spF + off + 16#64) .full t2 ⊢ |==> ptsToUninit (spF + off + 16#64) 8 := by
      simpa [ht2] using ptsTo_uninit_of_full (spF + off + 16#64) t2
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ |
      ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩
    all_goals
      ir_enter; rw [hab0, hoff]; ir_steps
      ir_branch hne
      · exfalso
        have hfalse : (!(AtomSep.addPState vecNoneNicheWord 1#64).z) = false := by decide
        rw [hfalse] at hne; cases hne
      ir_enter; rw [hab0]
      rw [← hoff]; ir_sep_rw [h16, hu1, hu2]
      have h16_add : spF + off + (16 : BitVec 64) = spF + (off + 16#64) := by bv_omega
      rw [hoff] at h16_add; simp only [BitVec.reduceAdd] at h16_add
      rw [hoff, h16_add]
      ir_steps; rw [hab0]; ir_steps
      rw [← h16_add, ← hoff]
      refine IRReachesExit.conseq ?_ (hmerge [])
      have hp01 := (ptsToU64_pair_eq (spF + off) 0#64 1#64).symm
      dsimp only [ptsToU64] at hp01 ⊢
      sep_rw [Entails.of_eq hp01, L.vecSlot_zero_init idx s (spF + off) hcap0 hbd24]; sep_frame
  | some oldBs =>
    ir_open_inv (L.optVecSlot_some_unpack idx s (spF + off) oldBs) as ⟨cap, ⟨hcap63, hcapEq⟩⟩
    have hcmn_ne : (!(AtomSep.addPState (BitVec.ofNat 64 cap) 1#64).z) = true := by
      have hne0 : BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by bv_omega
      change ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 cap) 1#64) = true
      simp [ConditionHolds, hne0]
    rcases hcfg with ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ |
      ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩ | ⟨rfl, rfl, rfl, rfl, hidx, hoff⟩
    all_goals
      ir_enter; rw [hab0, hoff]; ir_steps
      ir_branch hne; swap; · exfalso; rw [hcmn_ne] at hne; cases hne
      rw [← hoff]
      refine IRReachesExit.conseq ?_ (hmerge oldBs)
      sep_rw [L.vecSlot_repack idx s (spF + off) cap oldBs hcapEq]; sep_frame

/-! ## 5. Key Validation & 6-Tag Dispatch (`B19..B32, B45..B48, B56..B58`) -/

private theorem sm_loop_dispatch_19 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr key : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8) (v8 : BitVec 128)
    (protoBs curTail rest : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State) (Frame : SepProp)
    (hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hv8 : v8.truncate 64 = 1#64)
    (hdv : decodeVarint (b0 :: curTail) = some (key, rest))
    (hrest_lt : rest.length < (b0 :: curTail).length)
    (hrest_le : rest.length ≤ protoBs.length)
    (hrest_drop : rest = protoBs.drop (protoBs.length - rest.length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s (b0 :: curTail).length)
    (hcont : SmLoopIRCont L ab spF sretPtr slicePtr protoPtr dqSlice (b0 :: curTail).length verByte protoBs Frame) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      19 [.i64 key, .i64 1#64, .i64 sretPtr, .v128 v8, .i64 slicePtr,
          .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF s pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
  have hcur_pos : 1 ≤ (b0 :: curTail).length := by simp
  have hsplit56 : ptsToUninit (spF + 0x108#64) 56 =
      (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 8 ∗
       ptsToUninit (spF + 0x118#64) 32 ∗ ptsToUninit (spF + 0x138#64) 8) := by
    rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide),
      ptsToUninit_add (addr := spF + 0x108#64 + 8#64) (m := 8) (n := 40) (by decide),
      ptsToUninit_add (addr := spF + 0x108#64 + 8#64 + 8#64) (m := 32) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_enter; ir_steps
  ir_branch hhi32
  · -- `key >>> 32 ≠ 0`: invalid key (`B56 → B59 → B60 → B70`)
    have hge32 : 2 ^ 32 ≤ key.toNat := by
      have hne : (key >>> 32 == 0#64) = false := by simpa using hhi32
      have := (lsr32_eq_zero_iff key).not.mp (by rw [hne]; decide); omega
    have hdec_none : protoSignalCodec.decode protoBs = none := by
      dsimp only [List.length_cons, decodeLoop] at hdec_eq
      rw [decodeKey_none_of_ge32 hdv hge32] at hdec_eq; exact hdec_eq.symm
    ir_open_inv (L.exit_err_from hcur_pos hs_inv) as ⟨pa, sa, ⟨hpa72, hsa72, hpa_out, hsa_out⟩⟩
    ir_enter; rw [hab0]; ir_sep_rw [hsplit56]; ir_steps
    refine IRReachesExit.conseq (show _ ⊢ ptsToUninit (spF + 0x118#64) 32 ∗ _ by sep_perm) ?_
    refine IRReachesExit.materialize_uninit (spF + 0x118#64) 32 fun pad32 hpad32 => ?_
    refine IRReachesExit.bupd (by sep_rw [cursor_to_uninit (spF + 0x148#64) (spF + 0x88#64) (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest]; exact bupd_intro _) ?_
    have ht40_eq : (ptsToU64 (spF + 0x110#64) .full key ∗ ptsTo (spF + 0x118#64) .full pad32) =
        ptsTo (spF + 0x110#64) .full (leBytes64 key ++ pad32) := by
      dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64, hpad32]), show (leBytes64 key).length = 8 from rfl]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht40_len : (leBytes64 key ++ pad32).length = 40 := by simp [leBytes64, hpad32]
    have hkw_non : ProstKindNonOwning (leBytes64 (((2#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64) + 2#64) ++ (leBytes64 key ++ pad32)) :=
      prostKindNonOwning_of_word (k := 4) (leBytes64 key ++ pad32) ht40_len (by decide) (by decide)
    refine IRReachesExit.conseq ?_
      (sm_loop_from_59 L spF sretPtr slicePtr protoPtr _ dqSlice pa sa verByte
        protoBs (leBytes64 key ++ pad32) pCur Frame hab0 hspF hdec_none ht40_len hkw_non
        hpa72 hsa72 hpa_out hsa_out)
    sep_rw [smProtoFieldsL_to_own L spF s pCur, Entails.of_eq ht40_eq]; sep_frame
  have hk32 : key.toNat < 2 ^ 32 := (lsr32_eq_zero_iff key).mp (by simpa using hhi32)
  have hwt6_c_iff : (AtomSep.subPState (key &&& 7#64) 6#64).c = true ↔ 6 ≤ key.toNat % 8 := by
    have hcs : ConditionHolds .CS (AtomSep.subPState (key &&& 7#64) 6#64) = decide (6#64 ≤ key &&& 7#64) :=
      AtomSep.conditionHolds_CS_subPState (key &&& 7#64) 6#64
    change ConditionHolds .CS (AtomSep.subPState (key &&& 7#64) 6#64) = true ↔ _
    rw [hcs, decide_eq_true_eq, BitVec.le_def, and7_toNat, show (6#64 : BitVec 64).toNat = 6 from rfl]
  ir_enter; ir_steps
  ir_branch hwt6
  · -- `6 ≤ key % 8`: invalid wire type (`B57 → B59 → B60 → B70`)
    have hge6 : 6 ≤ key.toNat % 8 := hwt6_c_iff.mp hwt6
    have hdec_none : protoSignalCodec.decode protoBs = none := by
      dsimp only [List.length_cons, decodeLoop] at hdec_eq
      rw [decodeKey_none_of_wt_ge6 hdv hk32 hge6] at hdec_eq; exact hdec_eq.symm
    ir_open_inv (L.exit_err_from hcur_pos hs_inv) as ⟨pa, sa, ⟨hpa72, hsa72, hpa_out, hsa_out⟩⟩
    ir_enter; rw [hab0]; ir_sep_rw [hsplit56]; ir_steps
    refine IRReachesExit.conseq (show _ ⊢ ptsToUninit (spF + 0x118#64) 32 ∗ _ by sep_perm) ?_
    refine IRReachesExit.materialize_uninit (spF + 0x118#64) 32 fun pad32 hpad32 => ?_
    refine IRReachesExit.bupd (by sep_rw [cursor_to_uninit (spF + 0x148#64) (spF + 0x88#64) (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest]; exact bupd_intro _) ?_
    have ht40_eq : (ptsToU64 (spF + 0x110#64) .full (key &&& 7#64) ∗ ptsTo (spF + 0x118#64) .full pad32) =
        ptsTo (spF + 0x110#64) .full (leBytes64 (key &&& 7#64) ++ pad32) := by
      dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64, hpad32]), show (leBytes64 (key &&& 7#64)).length = 8 from rfl]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht40_len : (leBytes64 (key &&& 7#64) ++ pad32).length = 40 := by simp [leBytes64, hpad32]
    have hkw_non : ProstKindNonOwning (leBytes64 (0#64 ||| 0x8000000000000003#64) ++ (leBytes64 (key &&& 7#64) ++ pad32)) :=
      prostKindNonOwning_of_word (k := 3) (leBytes64 (key &&& 7#64) ++ pad32) ht40_len (by decide) (by decide)
    refine IRReachesExit.conseq ?_
      (sm_loop_from_59 L spF sretPtr slicePtr protoPtr _ dqSlice pa sa verByte
        protoBs (leBytes64 (key &&& 7#64) ++ pad32) pCur Frame hab0 hspF hdec_none ht40_len hkw_non
        hpa72 hsa72 hpa_out hsa_out)
    sep_rw [smProtoFieldsL_to_own L spF s pCur, Entails.of_eq ht40_eq]; sep_frame
  have hlt6 : key.toNat % 8 < 6 := by
    have hnot : ¬ (6 ≤ key.toNat % 8) := fun h => by rw [hwt6_c_iff.mpr h] at hwt6; cases hwt6
    omega
  obtain ⟨wt, hwt_eq, hwt_nat⟩ := wireType_of_lt6 hlt6
  have hwtW : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, and7_toNat, BitVec.toNat_ofNat, ← hwt_nat,
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨htag64, htag32, htag29⟩ := lsr3_w32_eq_div8 hk32
  ir_enter; ir_steps
  ir_branch htag0
  · -- `tag = 0`: invalid tag (`B58 → B59 → B60 → B70`)
    have ht0 : key.toNat / 8 = 0 := by
      rw [htag32, beq_iff_eq] at htag0
      have ht := congrArg BitVec.toNat htag0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    have hdec_none : protoSignalCodec.decode protoBs = none := by
      dsimp only [List.length_cons, decodeLoop] at hdec_eq
      rw [decodeKey_none_of_tag0 hdv hk32 hwt_eq ht0] at hdec_eq; exact hdec_eq.symm
    ir_open_inv (L.exit_err_from hcur_pos hs_inv) as ⟨pa, sa, ⟨hpa72, hsa72, hpa_out, hsa_out⟩⟩
    ir_enter; ir_steps
    ir_sep_rw [show ptsToUninit (spF + 0x108#64) 56 =
        (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 0x110#64) 40 ∗ ptsToUninit (spF + 0x138#64) 8) by
      rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide),
        ptsToUninit_add (addr := spF + 0x108#64 + 8#64) (m := 40) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    refine IRReachesExit.conseq (show _ ⊢ ptsToUninit (spF + 0x110#64) 40 ∗ _ by sep_perm) ?_
    refine IRReachesExit.materialize_uninit (spF + 0x110#64) 40 fun pad40 hpad40 => ?_
    refine IRReachesExit.bupd (by sep_rw [cursor_to_uninit (spF + 0x148#64) (spF + 0x88#64) (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest]; exact bupd_intro _) ?_
    have hkw_non : ProstKindNonOwning (leBytes64 (((2#64 &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64) + 3#64) ++ pad40) :=
      prostKindNonOwning_of_word (k := 5) pad40 hpad40 (by decide) (by decide)
    refine IRReachesExit.conseq ?_
      (sm_loop_from_59 L spF sretPtr slicePtr protoPtr _ dqSlice pa sa verByte
        protoBs pad40 pCur Frame hab0 hspF hdec_none hpad40 hkw_non hpa72 hsa72 hpa_out hsa_out)
    sep_rw [smProtoFieldsL_to_own L spF s pCur]; sep_frame
  have htag_pos : 1 ≤ key.toNat / 8 := by
    rw [htag32, beq_eq_false_iff_ne] at htag0
    have hne : key.toNat / 8 ≠ 0 := fun h0 => htag0 (by rw [h0])
    omega
  have hdk := decodeKey_of_valid hdv hk32 hwt_eq htag_pos
  set tag := key.toNat / 8
  have hmf_eq : (match mergeField pCur tag wt rest with
      | none => none
      | some (p', nb) => decodeLoop ((b0 :: curTail).length - 1) p' nb) =
      protoSignalCodec.decode protoBs := by
    dsimp only [List.length_cons, decodeLoop, Nat.add_sub_cancel] at hdec_eq ⊢
    rw [hdk] at hdec_eq; exact hdec_eq
  -- `B22`: compare `tag` against `3` (`GT` → `B30` (`4, 5, 6, skip`), `LE` → `B23` (`1, 2, 3, skip`))
  have htag_tr : (BitVec.ofNat 64 tag).truncate 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : tag < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32)]
  have htag_beq_iff : ∀ k : Nat, k ≤ 6 →
      ((BitVec.ofNat 32 tag == BitVec.ofNat 32 k) = true ↔ tag = k) := by
    intro k hk6
    rw [beq_iff_eq]
    constructor
    · intro h; have ht := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht; exact ht
    · intro h; subst h; rfl
  have htag_gt3 :
      ((!BitVec.ofNat 32 tag == 3#32) &&
        ((AtomSep.subPState (BitVec.ofNat 32 tag) 3#32).n == (AtomSep.subPState (BitVec.ofNat 32 tag) 3#32).v)) = true ↔
      3 < tag := by
    have htn : (BitVec.ofNat 32 tag).toNat = tag := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hti : (BitVec.ofNat 32 tag).toInt = (tag : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, htn]
      have h2lt : 2 * tag < 4294967296 := by omega
      simp [h2lt]
    have hti3 : (3#32 : BitVec 32).toInt = 3 := rfl
    have hgt : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) 3#32) =
        decide ((3#32 : BitVec 32).toInt < (BitVec.ofNat 32 tag).toInt) := by
      have : BitVec.slt 3#32 (BitVec.ofNat 32 tag) =
          decide ((3#32 : BitVec 32).toInt < (BitVec.ofNat 32 tag).toInt) := rfl
      rw [← this]; exact AtomSep.conditionHolds_GT_subPState (BitVec.ofNat 32 tag) 3#32
    have hgt_simp : ConditionHolds .GT (AtomSep.subPState (BitVec.ofNat 32 tag) 3#32) =
        ((!BitVec.ofNat 32 tag == 3#32) &&
          ((AtomSep.subPState (BitVec.ofNat 32 tag) 3#32).n == (AtomSep.subPState (BitVec.ofNat 32 tag) 3#32).v)) := by
      simp only [ConditionHolds, subPState_z_eq_32]
    rw [← hgt_simp, hgt, hti, hti3, decide_eq_true_eq]; omega
  rw [htag64]
  ir_enter; ir_steps; rw [htag_tr]
  ir_branch hgt
  · -- `tag > 3`: `B30` (`4`), `B31` (`5`), `B32` (`6` vs `skip`)
    have h3lt : 3 < tag := htag_gt3.mp hgt
    ir_enter; ir_steps; rw [htag_tr]
    ir_branch heq4
    · -- Tag `4`: `ciphertext` (`idx = 1`, `0xb0`, `B41..B44`)
      have ht4 : tag = 4 := (htag_beq_iff 4 (by omega)).mp heq4
      have hmf4 : (match mergeBytes wt rest with
          | none => none
          | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with ciphertext := some v } nb) =
          protoSignalCodec.decode protoBs := by
        rw [← hmf_eq]; unfold mergeField; rw [ht4]; dsimp only
        cases mergeBytes wt rest <;> rfl
      refine IRReachesExit.conseq (by unfold SmProtoFieldsL; sep_frame)
        (sm_loop_vec_field L 41 42 43 44 1 0xb0#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
          (b0 :: curTail).length wt verByte v8 protoBs rest pCur.ciphertext s
          (fun st => L.ops.OptVecSlot 0 st (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 2 st (spF + 0xc8#64) pCur.pqRatchet ∗
            L.ops.OptVecSlot 3 st (spF + 0xe0#64) pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
          (OptVecU8Own m.Block (spF + 0x98#64) .full pCur.ratchetKey ∗
            OptVecU8Own m.Block (spF + 0xc8#64) .full pCur.pqRatchet ∗
            OptVecU8Own m.Block (spF + 0xe0#64) .full pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
          Frame (fun v => { pCur with ciphertext := some v }) hab0 hab1 hv8 hwtW
          hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
          (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
          (fun s' hp => by rw [hp 0 (by decide), hp 2 (by decide), hp 3 (by decide)])
          (by sep_rw [L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
              L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
              L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
          (fun s' v => by unfold SmProtoFieldsL; sep_frame)
          (fun v => by unfold SmProtoFieldsOwn; sep_frame)
          (fun v hv => ⟨hp_bnd.1, fun _ h => by injection h with h'; subst h'; exact hv, hp_bnd.2.2.1, hp_bnd.2.2.2⟩)
          hmf4 hcont)
    ir_enter; ir_steps; rw [htag_tr]
    ir_branch heq5
    · -- Tag `5`: `pqRatchet` (`idx = 2`, `0xc8`, `B49..B52`)
      have ht5 : tag = 5 := (htag_beq_iff 5 (by omega)).mp heq5
      have hmf5 : (match mergeBytes wt rest with
          | none => none
          | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with pqRatchet := some v } nb) =
          protoSignalCodec.decode protoBs := by
        rw [← hmf_eq]; unfold mergeField; rw [ht5]; dsimp only
        cases mergeBytes wt rest <;> rfl
      refine IRReachesExit.conseq (by unfold SmProtoFieldsL; sep_frame)
        (sm_loop_vec_field L 49 50 51 52 2 0xc8#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
          (b0 :: curTail).length wt verByte v8 protoBs rest pCur.pqRatchet s
          (fun st => L.ops.OptVecSlot 0 st (spF + 0x98#64) pCur.ratchetKey ∗
            L.ops.OptVecSlot 1 st (spF + 0xb0#64) pCur.ciphertext ∗
            L.ops.OptVecSlot 3 st (spF + 0xe0#64) pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
          (OptVecU8Own m.Block (spF + 0x98#64) .full pCur.ratchetKey ∗
            OptVecU8Own m.Block (spF + 0xb0#64) .full pCur.ciphertext ∗
            OptVecU8Own m.Block (spF + 0xe0#64) .full pCur.addresses ∗
            OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
            OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
          Frame (fun v => { pCur with pqRatchet := some v }) hab0 hab1 hv8 hwtW
          hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          (fun s' hp => by rw [hp 0 (by decide), hp 1 (by decide), hp 3 (by decide)])
          (by sep_rw [L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
              L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
              L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
          (fun s' v => by unfold SmProtoFieldsL; sep_frame)
          (fun v => by unfold SmProtoFieldsOwn; sep_frame)
          (fun v hv => ⟨hp_bnd.1, hp_bnd.2.1, fun _ h => by injection h with h'; subst h'; exact hv, hp_bnd.2.2.2⟩)
          hmf5 hcont)
    ir_enter; ir_steps; rw [htag_tr]
    ir_branch hne6
    · -- `tag ≥ 7`: `skip_field` (`B9`)
      have hne4 : tag ≠ 4 := fun h => by rw [(htag_beq_iff 4 (by omega)).mpr h] at heq4; cases heq4
      have hne5 : tag ≠ 5 := fun h => by rw [(htag_beq_iff 5 (by omega)).mpr h] at heq5; cases heq5
      have hne6' : tag ≠ 6 := fun h => by rw [(htag_beq_iff 6 (by omega)).mpr h] at hne6; simp at hne6
      have hskip : (match skipField (2 * rest.length + 2) recursionLimit tag wt rest with
          | none => none
          | some nb => decodeLoop ((b0 :: curTail).length - 1) pCur nb) =
          protoSignalCodec.decode protoBs := by
        rw [← hmf_eq]; unfold mergeField
        have h7 : 7 ≤ tag := by omega
        obtain ⟨n, hn⟩ : ∃ n, tag = n + 7 := ⟨tag - 7, by omega⟩
        rw [hn]; dsimp only; cases skipField (2 * rest.length + 2) recursionLimit (n + 7) wt rest <;> rfl
      exact sm_loop_skip_9 L spF sretPtr slicePtr protoPtr (key &&& 7#64) (BitVec.ofNat 64 tag) dqSlice
        (b0 :: curTail).length tag wt verByte v8 protoBs rest pCur s Frame hab0 hab1 hv8 hwtW htag_tr
        htag29 hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hp_bnd hskip hs_inv hcont
    -- Tag `6`: `addresses` (`idx = 3`, `0xe0`, `B33..B36`)
    have ht6 : tag = 6 := (htag_beq_iff 6 (by omega)).mp (by simpa using hne6)
    have hmf6 : (match mergeBytes wt rest with
        | none => none
        | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with addresses := some v } nb) =
        protoSignalCodec.decode protoBs := by
      rw [← hmf_eq]; unfold mergeField; rw [ht6]; dsimp only
      cases mergeBytes wt rest <;> rfl
    refine IRReachesExit.conseq (by unfold SmProtoFieldsL; sep_frame)
      (sm_loop_vec_field L 33 34 35 36 3 0xe0#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
        (b0 :: curTail).length wt verByte v8 protoBs rest pCur.addresses s
        (fun st => L.ops.OptVecSlot 0 st (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 st (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 st (spF + 0xc8#64) pCur.pqRatchet ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
        (OptVecU8Own m.Block (spF + 0x98#64) .full pCur.ratchetKey ∗
          OptVecU8Own m.Block (spF + 0xb0#64) .full pCur.ciphertext ∗
          OptVecU8Own m.Block (spF + 0xc8#64) .full pCur.pqRatchet ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
        Frame (fun v => { pCur with addresses := some v }) hab0 hab1 hv8 hwtW
        hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
        (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))
        (fun s' hp => by rw [hp 0 (by decide), hp 1 (by decide), hp 2 (by decide)])
        (by sep_rw [L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
            L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
            L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet]; sep_frame)
        (fun s' v => by unfold SmProtoFieldsL; sep_frame)
        (fun v => by unfold SmProtoFieldsOwn; sep_frame)
        (fun v hv => ⟨hp_bnd.1, hp_bnd.2.1, hp_bnd.2.2.1, fun _ h => by injection h with h'; subst h'; exact hv⟩)
        hmf6 hcont)
  -- `tag ≤ 3`: `B23` (`1`), `B24` (`2`), `B25` (`3` vs `skip` unreachable)
  have hle3 : tag ≤ 3 := by
    have hnot : ¬ (3 < tag) := fun h => by rw [htag_gt3.mpr h] at hgt; cases hgt
    omega
  ir_enter; ir_steps; rw [htag_tr]
  ir_branch heq1
  · -- Tag `1`: `ratchetKey` (`idx = 0`, `0x98`, `B37..B40`)
    have ht1 : tag = 1 := (htag_beq_iff 1 (by omega)).mp heq1
    have hmf1 : (match mergeBytes wt rest with
        | none => none
        | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with ratchetKey := some v } nb) =
        protoSignalCodec.decode protoBs := by
      rw [← hmf_eq]; unfold mergeField; rw [ht1]; dsimp only
      cases mergeBytes wt rest <;> rfl
    refine IRReachesExit.conseq (by unfold SmProtoFieldsL; sep_frame)
      (sm_loop_vec_field L 37 38 39 40 0 0x98#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
        (b0 :: curTail).length wt verByte v8 protoBs rest pCur.ratchetKey s
        (fun st => L.ops.OptVecSlot 1 st (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 st (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 st (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
        (OptVecU8Own m.Block (spF + 0xb0#64) .full pCur.ciphertext ∗
          OptVecU8Own m.Block (spF + 0xc8#64) .full pCur.pqRatchet ∗
          OptVecU8Own m.Block (spF + 0xe0#64) .full pCur.addresses ∗
          OptU32WordAt (spF + 0xf8#64) .full pCur.counter ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
        Frame (fun v => { pCur with ratchetKey := some v }) hab0 hab1 hv8 hwtW
        hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun s' hp => by rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide)])
        (by sep_rw [L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
            L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
            L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
        (fun s' v => by unfold SmProtoFieldsL; sep_frame)
        (fun v => by unfold SmProtoFieldsOwn; sep_frame)
        (fun v hv => ⟨fun _ h => by injection h with h'; subst h'; exact hv, hp_bnd.2.1, hp_bnd.2.2.1, hp_bnd.2.2.2⟩)
        hmf1 hcont)
  ir_enter; ir_steps; rw [htag_tr]
  ir_branch heq2
  · -- Tag `2`: `counter` (`0xf8`, `B45..B48`)
    have ht2 : tag = 2 := (htag_beq_iff 2 (by omega)).mp heq2
    have hmf2 : (match mergeUint32 wt rest with
        | none => none
        | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with counter := some v } nb) =
        protoSignalCodec.decode protoBs := by
      rw [← hmf_eq]; unfold mergeField; rw [ht2]; dsimp only
      cases mergeUint32 wt rest <;> rfl
    have hf8_bd : (spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0xf8) (by omega)
    have hcall47 := fun oldVal =>
      sm_loop_u32_merge L 47 48 68 0xf8#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
        (b0 :: curTail).length wt verByte v8 protoBs rest oldVal pCur s
        (L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter)
        Frame (fun v => { pCur with counter := some v }) hab0 hab1 hspF hv8 hwtW hf8_bd
        hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
        (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        (fun v => by unfold SmProtoFieldsL; sep_frame)
        (by unfold SmProtoFieldsOwn
            sep_rw [L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
              L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
              L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
              L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
        (fun _ => hp_bnd) hmf2 hcont
    ir_enter; rw [hab0]
    cases hc : pCur.counter with
    | none =>
      ir_sep_rw [show SmProtoFieldsL L spF s pCur =
        (OptU32WordAt (spF + 0xf8#64) .full none ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter) by
        unfold SmProtoFieldsL; rw [hc]; sep_perm]
      ir_open_inv (show OptU32WordAt (spF + 0xf8#64) .full none ⊢
        ∃ₛ t4, ⌜(spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64 ∧ t4.length = 4⌝ ∗
        ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xf8#64 + 4#64) .full t4 from Entails.rfl)
        as ⟨t4, ⟨_, ht4⟩⟩
      ir_steps
      ir_branch hbit; · simp at hbit
      ir_enter; rw [hab0]
      have h8 : (ptsToU32 (spF + 0xf8#64) .full 0#32 ∗ ptsTo (spF + 0xf8#64 + 4#64) .full t4) =
          ptsTo (spF + 0xf8#64) .full (leBytes32 0#32 ++ t4) := by
        dsimp only [ptsToU32]; rw [ptsTo_append (by simp [leBytes32, ht4]), show (leBytes32 0#32).length = 4 from rfl]
      have hu8 : ptsTo (spF + 0xf8#64) .full (leBytes32 0#32 ++ t4) ⊢ |==> ptsToUninit (spF + 0xf8#64) 8 := by
        simpa [leBytes32, ht4] using ptsTo_uninit_of_full (spF + 0xf8#64) (leBytes32 0#32 ++ t4)
      ir_sep_rw [h8, hu8]
      ir_steps
      rw [hv8]
      ir_sep_rw [show ptsTo (spF + 0xf8#64) .full (leBytes64 1#64) =
          (ptsToU32 (spF + 0xf8#64) .full 1#32 ∗ ptsToU32 (spF + 0xf8#64 + 4#64) .full 0#32) from
        ptsToU64_split_u32 (spF + 0xf8#64) 1#64]
      exact IRReachesExit.conseq (by sep_frame) (hcall47 0#32)
    | some oldCnt =>
      ir_sep_rw [show SmProtoFieldsL L spF s pCur =
        (OptU32WordAt (spF + 0xf8#64) .full (some oldCnt) ∗
          L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
          L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
          L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
          L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
          OptU32WordAt (spF + 0x100#64) .full pCur.previousCounter) by
        unfold SmProtoFieldsL; rw [hc]; sep_perm]
      ir_open_inv (show OptU32WordAt (spF + 0xf8#64) .full (some oldCnt) ⊢
        ⌜(spF + 0xf8#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
        ptsToU32 (spF + 0xf8#64) .full 1#32 ∗ ptsToU32 (spF + 0xf8#64 + 4#64) .full oldCnt from Entails.rfl) as _
      ir_steps
      ir_branch hbit; swap; · simp at hbit
      exact IRReachesExit.conseq (by sep_frame) (hcall47 oldCnt)
  ir_enter; ir_steps; rw [htag_tr]
  ir_branch hne3
  · exfalso
    have hne1 : tag ≠ 1 := fun h => by rw [(htag_beq_iff 1 (by omega)).mpr h] at heq1; cases heq1
    have hne2 : tag ≠ 2 := fun h => by rw [(htag_beq_iff 2 (by omega)).mpr h] at heq2; cases heq2
    have hne3' : tag ≠ 3 := fun h => by rw [(htag_beq_iff 3 (by omega)).mpr h] at hne3; simp at hne3
    omega
  -- Tag `3`: `previousCounter` (`0x100`, `B26..B29`)
  have ht3 : tag = 3 := (htag_beq_iff 3 (by omega)).mp (by simpa using hne3)
  have hmf3 : (match mergeUint32 wt rest with
      | none => none
      | some (v, nb) => decodeLoop ((b0 :: curTail).length - 1) { pCur with previousCounter := some v } nb) =
      protoSignalCodec.decode protoBs := by
    rw [← hmf_eq]; unfold mergeField; rw [ht3]; dsimp only
    cases mergeUint32 wt rest <;> rfl
  have h100_bd : (spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 := add_off_bd (off := 0x100) (by omega)
  have hcall28 := fun oldVal =>
    sm_loop_u32_merge L 28 29 63 0x100#64 spF sretPtr slicePtr protoPtr (key &&& 7#64) dqSlice
      (b0 :: curTail).length wt verByte v8 protoBs rest oldVal pCur s
      (L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter)
      Frame (fun v => { pCur with previousCounter := some v }) hab0 hab1 hspF hv8 hwtW h100_bd
      hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hs_inv
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      (fun v => by unfold SmProtoFieldsL; sep_frame)
      (by unfold SmProtoFieldsOwn
          sep_rw [L.optVecSlot_to_own 0 s (spF + 0x98#64) pCur.ratchetKey,
            L.optVecSlot_to_own 1 s (spF + 0xb0#64) pCur.ciphertext,
            L.optVecSlot_to_own 2 s (spF + 0xc8#64) pCur.pqRatchet,
            L.optVecSlot_to_own 3 s (spF + 0xe0#64) pCur.addresses]; sep_frame)
      (fun _ => hp_bnd) hmf3 hcont
  ir_enter; rw [hab0]
  cases hp : pCur.previousCounter with
  | none =>
    ir_sep_rw [show SmProtoFieldsL L spF s pCur =
      (OptU32WordAt (spF + 0x100#64) .full none ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter) by
      unfold SmProtoFieldsL; rw [hp]; sep_perm]
    ir_open_inv (show OptU32WordAt (spF + 0x100#64) .full none ⊢
      ∃ₛ t4, ⌜(spF + 0x100#64).toNat + 8 ≤ 2 ^ 64 ∧ t4.length = 4⌝ ∗
      ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x100#64 + 4#64) .full t4 from Entails.rfl)
      as ⟨t4, ⟨_, ht4⟩⟩
    ir_steps
    ir_branch hbit; · simp at hbit
    ir_enter; rw [hab0]
    have h8 : (ptsToU32 (spF + 0x100#64) .full 0#32 ∗ ptsTo (spF + 0x100#64 + 4#64) .full t4) =
        ptsTo (spF + 0x100#64) .full (leBytes32 0#32 ++ t4) := by
      dsimp only [ptsToU32]; rw [ptsTo_append (by simp [leBytes32, ht4]), show (leBytes32 0#32).length = 4 from rfl]
    have hu8 : ptsTo (spF + 0x100#64) .full (leBytes32 0#32 ++ t4) ⊢ |==> ptsToUninit (spF + 0x100#64) 8 := by
      simpa [leBytes32, ht4] using ptsTo_uninit_of_full (spF + 0x100#64) (leBytes32 0#32 ++ t4)
    ir_sep_rw [h8, hu8]
    ir_steps
    rw [hv8]
    ir_sep_rw [show ptsTo (spF + 0x100#64) .full (leBytes64 1#64) =
        (ptsToU32 (spF + 0x100#64) .full 1#32 ∗ ptsToU32 (spF + 0x100#64 + 4#64) .full 0#32) from
      ptsToU64_split_u32 (spF + 0x100#64) 1#64]
    exact IRReachesExit.conseq (by sep_frame) (hcall28 0#32)
  | some oldPrv =>
    ir_sep_rw [show SmProtoFieldsL L spF s pCur =
      (OptU32WordAt (spF + 0x100#64) .full (some oldPrv) ∗
        L.ops.OptVecSlot 0 s (spF + 0x98#64) pCur.ratchetKey ∗
        L.ops.OptVecSlot 1 s (spF + 0xb0#64) pCur.ciphertext ∗
        L.ops.OptVecSlot 2 s (spF + 0xc8#64) pCur.pqRatchet ∗
        L.ops.OptVecSlot 3 s (spF + 0xe0#64) pCur.addresses ∗
        OptU32WordAt (spF + 0xf8#64) .full pCur.counter) by
      unfold SmProtoFieldsL; rw [hp]; sep_perm]
    ir_open_inv (show OptU32WordAt (spF + 0x100#64) .full (some oldPrv) ⊢
      ⌜(spF + 0x100#64).toNat + 8 ≤ 2 ^ 64⌝ ∗
      ptsToU32 (spF + 0x100#64) .full 1#32 ∗ ptsToU32 (spF + 0x100#64 + 4#64) .full oldPrv from Entails.rfl) as _
    ir_steps
    ir_branch hbit; swap; · simp at hbit
    exact IRReachesExit.conseq (by sep_frame) (hcall28 oldPrv)

/-! ## 6. Varint Key Step (`B11..B18, B53..B54, B61`) & Strong-Induction Loop (`B11`, `B10`) -/

private theorem sm_loop_step_11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8) (v8 : BitVec 128)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoSignalMessage) (s : L.ops.State) (Frame : SepProp)
    (hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hv8 : v8.truncate 64 = 1#64)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv s (b0 :: curTail).length)
    (hcont : SmLoopIRCont L ab spF sretPtr slicePtr protoPtr dqSlice (b0 :: curTail).length verByte protoBs Frame) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      11 [.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b0 :: curTail).length), .i64 (spF + 0x90#64),
          .i64 sretPtr, .i64 1#64, .v128 v8, .i64 slicePtr,
          .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF s pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)) (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
  have hpbs32 : protoBs.length < 2 ^ 32 := Nat.lt_of_le_of_lt hpbs_bs hbs32
  have hpbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans hpbs32 (by decide)
  have hcur64 : (b0 :: curTail).length < 2 ^ 64 := Nat.lt_of_le_of_lt hcur_le hpbs64
  have hne : b0 :: curTail ≠ [] := List.cons_ne_nil b0 curTail
  let curPtr := protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)
  ir_open_inv (cursor_unpack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail)) as ⟨hbp_bd, hsl_bd, hcur_bd⟩
  have h88_90 : (spF + 0x88#64) + 8#64 = spF + 0x90#64 := by bv_omega
  simp only [BitVec.add_assoc]
  have hsplit_bs := ptsTo_split_at_drop (dq := dqSlice) hslice_bd hcur_le hcur_drop
  have hsplit_b0 : ptsTo curPtr dqSlice (b0 :: curTail) =
      (ptsToU8 curPtr dqSlice b0 ∗ ptsTo (curPtr + 1#64) dqSlice curTail) := by
    have hc : (b0 :: curTail) = [b0] ++ curTail := rfl
    conv => lhs; rw [hc]
    rw [ptsTo_append (by simp at hcur_bd ⊢; omega), List.length_singleton]; rfl
  -- Shared `B15` (`decode_varint_slice`) helper
  have hslice_15 :
      (11 ≤ (b0 :: curTail).length ∨ ((b0 :: curTail).getLast hne).getLsbD 7 = false) →
      IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
        (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
        15 [.i64 curPtr, .i64 (BitVec.ofNat 64 (b0 :: curTail).length),
            .i64 (spF + 0x90#64), .i64 (spF + 0x88#64), .i64 sretPtr,
            .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 1#64, .v128 v8,
            .i64 (verByte.zeroExtend 64)]
        (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF s pCur ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          ptsToU64 (spF + 0x88#64) .full curPtr ∗
          ptsToU64 (spF + 0x90#64) .full (BitVec.ofNat 64 (b0 :: curTail).length) ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap s ∗ Frame) := by
    intro hcond
    ir_enter; rw [hab0]
    ir_sep_rw [show ptsToUninit (spF + 0x108#64) 56 =
        (ptsToUninit (spF + 0x108#64) 24 ∗ ptsToUninit (spF + 0x120#64) 32) by
      rw [ptsToUninit_add (addr := spF + 0x108#64) (m := 24) (n := 32) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]]
    ir_steps
    ir_call (abiCallSpec 3 0 (deserSubDecodeVarintSliceSpec L.ops (smSubStackNeed m) errP errS
      (spF + 0x108#64) protoPtr dqSlice protoBs (b0 :: curTail) s))
    rotate_left 1
    · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
      exact ⟨spF + 0x108#64, protoPtr, dqSlice, protoBs, b0 :: curTail, s, rfl⟩
    · exact ⟨rfl, rfl, rfl, ⟨hne, hcond⟩, hcur_le, hcur_drop, hpbs32,
        add_off_bd (off := 0x108) (by omega), hslice_bd, hs_inv⟩
    cases hdv : decodeVarint (b0 :: curTail) with
    | some pair =>
      rcases pair with ⟨key, rest⟩; dsimp only
      have htag0 : ptsToU64 (spF + 0x108#64) .full 0#64 =
          (ptsToU32 (spF + 0x108#64) .full 0#32 ∗ ptsToU32 (spF + 0x108#64 + 4#64) .full 0#32) :=
        ptsToU64_split_u32 (spF + 0x108#64) 0#64
      ir_sep_rw [htag0]; ir_steps; rw [hab0]; ir_steps
      ir_branch herr; · simp at herr
      obtain ⟨hk1, hkle, hsub, hptr, hrest_lt, hrest_le, hrest_drop⟩ :=
        slice_varint_cursor_advance (protoPtr := protoPtr) hdv hcur_le hcur_drop hpbs32
      have hcs_true : (AtomSep.subPState (BitVec.ofNat 64 (b0 :: curTail).length)
          (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length))).c = true := by
        have hcs := AtomSep.conditionHolds_CS_subPState
          (BitVec.ofNat 64 (b0 :: curTail).length) (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length))
        change ConditionHolds .CS _ = true
        rw [hcs, decide_eq_true_eq, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcur64, Nat.mod_eq_of_lt (by omega)]; omega
      ir_enter; rw [hab0]; ir_steps
      ir_branch hcc; · exfalso; rw [hcs_true] at hcc; cases hcc
      ir_enter; ir_steps
      rw [hab0, show spF + (264 : BitVec 64) + (8 : BitVec 64) = spF + 272#64 by bv_omega]; ir_steps
      ir_enter; ir_steps
      rw [hptr, hsub]
      have hrest_bd := sub_ptr_bound hpbs64 hslice_bd hrest_le
      have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
        (protoPtr + BitVec.ofNat 64 (protoBs.length - rest.length)) rest hbp_bd hsl_bd hrest_bd
      rw [h88_90] at hrep
      refine IRReachesExit.bupd (by
        sep_rw [Entails.of_eq htag0.symm, ptsToU64_to_uninit (spF + 0x108#64) 0#64,
          ptsToU64_to_uninit (spF + 272#64) key,
          ptsToU64_to_uninit (spF + 0x108#64 + 16#64) (BitVec.ofNat 64 ((b0 :: curTail).length - rest.length))]; exact bupd_intro _) ?_
      have hu56 : (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 272#64) 8 ∗
          ptsToUninit (spF + 0x108#64 + 16#64) 8 ∗ ptsToUninit (spF + 0x120#64) 32) =
          ptsToUninit (spF + 0x108#64) 56 := by
        rw [show spF + 272#64 = spF + 0x108#64 + 8#64 by bv_omega,
          show spF + 0x108#64 + 16#64 = spF + 0x108#64 + 8#64 + 8#64 by bv_omega,
          show spF + 0x120#64 = spF + 0x108#64 + 8#64 + 8#64 + 8#64 by bv_omega]
        rw [← ptsToUninit_add (addr := spF + 0x108#64 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
          ← ptsToUninit_add (addr := spF + 0x108#64 + 8#64) (m := 8) (n := 40) (by decide),
          ← ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)]
      refine IRReachesExit.conseq ?_
        (sm_loop_dispatch_19 L spF sretPtr slicePtr protoPtr key dqSlice verByte b0 _
          protoBs curTail rest pCur s Frame hab0 hab1 hspF (v8_after_call_trunc64 hv8 _)
          hdv hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hcont)
      sep_rw [hrep, Entails.of_eq hu56]; sep_frame
    | none =>
      dsimp only
      ir_open_inv (show (∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8), ∃ₛ pa sa : Nat,
        ⌜pad8.length = 8 ∧ boxPtr ≠ 0#64 ∧ errP ≤ pa ∧ errS ≤ sa⌝ ∗
        ptsToU64 (spF + 0x108#64) .full 1#64 ∗ ptsToU64 (spF + 0x108#64 + 8#64) .full boxPtr ∗
        ptsTo (spF + 0x108#64 + 16#64) .full pad8 ∗ ProstDecodeErr0Own m.Block boxPtr ∗
        ptsTo protoPtr dqSlice protoBs ∗ m.Heap pa sa) ⊢ _ from Entails.rfl)
        as ⟨boxPtr, pad8, pa, sa, ⟨hpad8, hbox_nz, hpa_e, hsa_e⟩⟩
      have htag1 : ptsToU64 (spF + 0x108#64) .full 1#64 =
          (ptsToU32 (spF + 0x108#64) .full 1#32 ∗ ptsToU32 (spF + 0x108#64 + 4#64) .full 0#32) :=
        ptsToU64_split_u32 (spF + 0x108#64) 1#64
      ir_sep_rw [htag1]; ir_steps; rw [hab0]; ir_steps
      ir_branch herr; swap; · simp at herr
      ir_enter; rw [hab0]
      rw [show spF + (264 : BitVec 64) + (8 : BitVec 64) = spF + 272#64 by bv_omega]
      ir_steps
      have hdec_none : protoSignalCodec.decode protoBs = none := by
        dsimp only [List.length_cons, decodeLoop] at hdec_eq
        have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
        rw [hdk] at hdec_eq; exact hdec_eq.symm
      refine IRReachesExit.bupd (by
        have hp8 : ptsTo (spF + 0x108#64 + 16#64) .full pad8 ⊢ |==> ptsToUninit (spF + 0x108#64 + 16#64) 8 := by
          simpa [hpad8] using ptsTo_uninit_of_full (spF + 0x108#64 + 16#64) pad8
        sep_rw [Entails.of_eq htag1.symm, ptsToU64_to_uninit (spF + 0x108#64) 1#64, ptsToU64_to_uninit (spF + 272#64) boxPtr,
          hp8, ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64),
          ptsToU64_to_uninit (spF + 0x88#64) curPtr, ptsToU64_to_uninit (spF + 0x90#64) (BitVec.ofNat 64 (b0 :: curTail).length)]; exact bupd_intro _) ?_
      have hu56 : (ptsToUninit (spF + 0x108#64) 8 ∗ ptsToUninit (spF + 272#64) 8 ∗
          ptsToUninit (spF + 0x108#64 + 16#64) 8 ∗ ptsToUninit (spF + 0x120#64) 32) =
          ptsToUninit (spF + 0x108#64) 56 := by
        rw [show spF + 272#64 = spF + 0x108#64 + 8#64 by bv_omega,
          show spF + 0x108#64 + 16#64 = spF + 0x108#64 + 8#64 + 8#64 by bv_omega,
          show spF + 0x120#64 = spF + 0x108#64 + 8#64 + 8#64 + 8#64 by bv_omega]
        rw [← ptsToUninit_add (addr := spF + 0x108#64 + 8#64 + 8#64) (m := 8) (n := 32) (by decide),
          ← ptsToUninit_add (addr := spF + 0x108#64 + 8#64) (m := 8) (n := 40) (by decide),
          ← ptsToUninit_add (addr := spF + 0x108#64) (m := 8) (n := 48) (by decide)]
      have hu16 : (ptsToUninit (spF + 0x88#64) 8 ∗ ptsToUninit (spF + 0x90#64) 8) =
          ptsToUninit (spF + 0x88#64) 16 := by
        rw [← h88_90, ← ptsToUninit_add (addr := spF + 0x88#64) (m := 8) (n := 8) (by decide)]
      refine IRReachesExit.exit_hook ⟨rfl, boxPtr, pa, sa, pCur, rfl,
        Or.inr ⟨hdec_none, hbox_nz, hpa_e, hsa_e, ?_⟩⟩
      sep_rw [smProtoFieldsL_to_own L spF s pCur, prostDecodeErrorBox4_of_err0 m.Block boxPtr,
        Entails.of_eq hu56, Entails.of_eq hu16]; sep_frame
  -- Now run `B11`!
  ir_sep_rw [hsplit_bs, hsplit_b0]
  ir_enter; ir_steps
  ir_branch hb0
  · -- `b0.getLsbD 7 = true`: multi-byte varint (`B13`)
    ir_sep_rw [hsplit_b0.symm]
    ir_enter; ir_steps
    ir_branch hhi10
    · -- `11 ≤ cur.length` → `B15`
      have h11 : 11 ≤ (b0 :: curTail).length := by
        have hhi : ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 (b0 :: curTail).length) 10#64) =
            decide (10#64 < BitVec.ofNat 64 (b0 :: curTail).length) :=
          AtomSep.conditionHolds_HI_subPState (BitVec.ofNat 64 (b0 :: curTail).length) 10#64
        have hhi_t : ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 (b0 :: curTail).length) 10#64) = true := by
          simpa only [ConditionHolds, subPState_z_eq_64] using hhi10
        have hlt : 10#64 < BitVec.ofNat 64 (b0 :: curTail).length := decide_eq_true_eq.mp (hhi ▸ hhi_t)
        rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur64] at hlt; omega
      ir_sep_rw [hsplit_bs.symm]
      exact IRReachesExit.conseq (by sep_frame) (hslice_15 (Or.inl h11))
    -- `cur.length ≤ 10` → `B14`: load last byte
    have hsplit_last := ptsTo_split_last_byte (dq := dqSlice) hne hcur64 hcur_bd
    ir_sep_rw [hsplit_last]
    ir_enter; ir_steps
    ir_branch hlast
    · -- `lastByte.bit7 = true` → `B53` (`decode_varint_slow`)
      ir_sep_rw [hsplit_last.symm, hsplit_bs.symm]
      have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64) curPtr (b0 :: curTail) hbp_bd hsl_bd hcur_bd
      rw [h88_90] at hrep
      ir_sep_rw [hrep]
      ir_enter; rw [hab1]; ir_steps
      ir_call (abiCallSpec 1 2 (deserSubDecodeVarintSlowSpec L.ops (smSubStackNeed m) errP errS
        (spF + 0x148#64) (spF + 0x88#64) protoPtr dqSlice protoBs (b0 :: curTail) s))
      rotate_left 1
      · dsimp only [calleePredAt, smLoopCalleeEnv, smLoopCalleeSpecs]
        exact ⟨spF + 0x148#64, spF + 0x88#64, protoPtr, dqSlice, protoBs, b0 :: curTail, s, rfl⟩
      · exact ⟨rfl, by simp, hcur_le, hcur_drop, hpbs32, hslice_bd, hs_inv⟩
      cases hdv : decodeVarint (b0 :: curTail) with
      | some pair =>
        rcases pair with ⟨key, rest⟩; dsimp only
        ir_open_inv (show ⌜r0 = 0#64 ∧ r1 = key ∧ rest.length ≤ protoBs.length ∧
          rest = protoBs.drop (protoBs.length - rest.length)⌝ ∗ emp ⊢ _ from Entails.rfl)
          as ⟨hr0, hr1, hrest_le, hrest_drop⟩
        subst hr0; rw [← hr1] at hdv; ir_steps
        ir_branch hbz; swap; · simp at hbz
        have hrest_lt := (slice_varint_cursor_advance (protoPtr := protoPtr) hdv hcur_le hcur_drop hpbs32).2.2.2.2.1
        exact IRReachesExit.conseq (by sep_cancel)
          (sm_loop_dispatch_19 L spF sretPtr slicePtr protoPtr r1 dqSlice verByte b0 _
            protoBs curTail rest pCur s Frame hab0 hab1 hspF (v8_after_call_trunc64 hv8 _)
            hdv hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hcont)
      | none =>
        dsimp only
        let errSlicePtr := protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length) +
          BitVec.ofNat 64 (min 10 (b0 :: curTail).length)
        let errSliceLen := (b0 :: curTail).length - min 10 (b0 :: curTail).length
        ir_open_inv (show (∃ₛ pa sa : Nat,
          ⌜r0 = 1#64 ∧ r1 ≠ 0#64 ∧ errP ≤ pa ∧ errS ≤ sa⌝ ∗
          ptsToU64 (spF + 0x148#64) .full (spF + 0x88#64) ∗
          SliceRefOwn (spF + 0x88#64) errSlicePtr errSliceLen ∗
          ptsTo protoPtr dqSlice protoBs ∗
          ProstDecodeErr0Own m.Block r1 ∗ m.Heap pa sa) ⊢ _ from Entails.rfl)
          as ⟨pa, sa, ⟨hr0, hr1_nz, hpa_e, hsa_e⟩⟩
        subst hr0; ir_steps
        ir_branch hbz; · simp at hbz
        ir_enter
        have hdec_none : protoSignalCodec.decode protoBs = none := by
          dsimp only [List.length_cons, decodeLoop] at hdec_eq
          have hdk : decodeKey (b0 :: curTail) = none := by unfold decodeKey; rw [hdv]
          rw [hdk] at hdec_eq; exact hdec_eq.symm
        refine IRReachesExit.bupd (by
          sep_rw [ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64),
            sliceRef_to_uninit (spF + 0x88#64) errSlicePtr errSliceLen]; exact bupd_intro _) ?_
        refine IRReachesExit.exit_hook ⟨rfl, r1, pa, sa, pCur, rfl,
          Or.inr ⟨hdec_none, hr1_nz, hpa_e, hsa_e, ?_⟩⟩
        sep_rw [smProtoFieldsL_to_own L spF s pCur, prostDecodeErrorBox4_of_err0 m.Block r1]; sep_frame
    · -- `lastByte.bit7 = false` → `B15`
      have hlast_f : ((b0 :: curTail).getLast hne).getLsbD 7 = false := by
        clear *- hlast; generalize (b0 :: curTail).getLast hne = bl at hlast ⊢; revert bl hlast; decide
      ir_sep_rw [hsplit_last.symm, hsplit_bs.symm]
      exact IRReachesExit.conseq (by sep_frame) (hslice_15 (Or.inr hlast_f))
  · -- `b0.getLsbD 7 = false`: 1-byte fast path (`B12 → B18 → B19`)
    have hb0_f : b0.getLsbD 7 = false := by
      clear *- hb0; revert b0 hb0; decide
    obtain ⟨hdv, hptr1, hsub1, hrest_lt, hrest_le, hrest_drop⟩ :=
      fast1_cursor_advance (protoPtr := protoPtr) hcur_le hcur_drop hpbs32 hb0_f
    ir_sep_rw [hsplit_b0.symm, hsplit_bs.symm]
    ir_enter; ir_steps; ir_enter; ir_steps
    rw [hptr1, hsub1]
    have hrest_bd := sub_ptr_bound hpbs64 hslice_bd hrest_le
    have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
      (protoPtr + BitVec.ofNat 64 (protoBs.length - curTail.length)) curTail hbp_bd hsl_bd hrest_bd
    rw [h88_90] at hrep
    refine IRReachesExit.conseq ?_
      (sm_loop_dispatch_19 L spF sretPtr slicePtr protoPtr (b0.signExtend 64) dqSlice verByte b0 v8
        protoBs curTail curTail pCur s Frame hab0 hab1 hspF hv8
        hdv hrest_lt hrest_le hrest_drop hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv hcont)
    sep_rw [hrep]; sep_frame

private theorem sm_loop_ir_11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okP okS errP errS : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okP okS errP errS)
    {ab : AllocaId → BitVec 64}
    (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8) (v8 : BitVec 128)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoSignalMessage) (sCur : L.ops.State) (Frame : SepProp)
    (hab0 : ab 0 = spF) (hab1 : ab 1 = spF + 0x148#64) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hv8 : v8.truncate 64 = 1#64)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) = protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv sCur (b0 :: curTail).length) :
    IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
      (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
      (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
      11 [.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b0 :: curTail).length), .i64 (spF + 0x90#64),
          .i64 sretPtr, .i64 1#64, .v128 v8, .i64 slicePtr,
          .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
      (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF sCur pCur ∗
        ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length)) (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sCur ∗ Frame) := by
  have hpbs64 : protoBs.length < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_le_of_lt hpbs_bs hbs32) (by decide)
  suffices hmain : ∀ (n : Nat) (b : BitVec 8) (tl : List (BitVec 8))
      (v8c : BitVec 128) (p : ProtoSignalMessage) (st : L.ops.State),
      (b :: tl).length = n → v8c.truncate 64 = 1#64 →
      (b :: tl).length ≤ protoBs.length →
      b :: tl = protoBs.drop (protoBs.length - (b :: tl).length) →
      SmFieldsBounded bsLen p →
      decodeLoop (b :: tl).length p (b :: tl) = protoSignalCodec.decode protoBs →
      L.ops.Inv st (b :: tl).length →
      IRReachesExit signalMsgTryFromIR (smLoopCalleeEnv L) ab
        (fun _ => ⌜False⌝) (fun _ => ⌜False⌝)
        (smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen okP okS errP errS verByte protoBs Frame)
        11 [.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b :: tl).length), .i64 (spF + 0x90#64),
            .i64 sretPtr, .i64 1#64, .v128 v8c, .i64 slicePtr,
            .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)]
        (ptsToUninit spF 136 ∗ SmProtoFieldsL L spF st p ∗
          ptsToUninit (spF + 0x108#64) 56 ∗
          ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
            (protoPtr + BitVec.ofNat 64 (protoBs.length - (b :: tl).length)) (b :: tl) ∗
          ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap st ∗ Frame) from
    hmain (b0 :: curTail).length b0 curTail v8 pCur sCur rfl hv8 hcur_le hcur_drop hp_bnd hdec_eq hs_inv
  intro n
  refine Nat.strongRecOn n fun n ih b tl v8c p st hn hv8c hle hdrop hpb hdec hst_inv => ?_
  refine sm_loop_step_11 L spF sretPtr slicePtr protoPtr dqSlice verByte b v8c protoBs tl p st Frame
    hab0 hab1 hspF hv8c hle hdrop hpbs_bs hbs32 hslice_bd hpb hdec hst_inv ?_
  intro v8n pNext sNext nextBs hv8n hnb_lt hnb_le hnb_drop hpb_next hdec_next hs_next_inv
  have hnb_n : nextBs.length < n := hn ▸ hnb_lt
  ir_open_inv (cursor_unpack (spF + 0x148#64) (spF + 0x88#64)
    (protoPtr + BitVec.ofNat 64 (protoBs.length - nextBs.length)) nextBs) as ⟨hbp_bd, hsl_bd, hnb_bd⟩
  have h88_90 : (spF + 0x88#64) + 8#64 = spF + 0x90#64 := by bv_omega
  simp only [BitVec.add_assoc]
  ir_enter; rw [hab1]
  rw [show (spF + 0x148#64) + 8#64 + 0xfffffffffffffff8#64 = spF + 0x148#64 by bv_omega]
  ir_steps
  cases nextBs with
  | nil =>
    dsimp only [List.length_nil] at hdec_next hs_next_inv hnb_bd ⊢
    ir_branch hcbz; swap; · simp at hcbz
    ir_enter; ir_steps
    ir_open_inv (L.exit_ok hs_next_inv) as ⟨paOut, saOut, ⟨hpa_ok, hsa_ok⟩⟩
    refine IRReachesExit.bupd (by
      rw [show ((136 : BitVec 64) + (8 : BitVec 64)) = 0x90#64 by decide]
      sep_rw [ptsToU64_to_uninit (spF + 0x148#64) (spF + 0x88#64),
        ptsToU64_to_uninit (spF + 0x88#64) (protoPtr + BitVec.ofNat 64 (protoBs.length - 0)),
        ptsToU64_to_uninit (spF + 0x90#64) 0#64]; exact bupd_intro _) ?_
    have hu16 : (ptsToUninit (spF + 0x88#64) 8 ∗ ptsToUninit (spF + 0x90#64) 8) =
        ptsToUninit (spF + 0x88#64) 16 := by
      rw [← h88_90, ← ptsToUninit_add (addr := spF + 0x88#64) (m := 8) (n := 8) (by decide)]
    refine IRReachesExit.exit_hook ⟨rfl, 0#64, paOut, saOut, pNext, by simp,
      Or.inl ⟨hdec_next.symm, rfl, hpa_ok, hsa_ok, hpb_next, ?_⟩⟩
    sep_rw [smProtoFieldsL_to_own L spF sNext pNext, Entails.of_eq hu16]; sep_frame
  | cons bNext tlNext =>
    ir_branch hcbz
    · exfalso; rw [beq_iff_eq] at hcbz
      have ht := congrArg BitVec.toNat hcbz
      have hlen64 : (bNext :: tlNext).length < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64] at ht; simp at ht
    have hrep := cursor_repack (spF + 0x148#64) (spF + 0x88#64)
      (protoPtr + BitVec.ofNat 64 (protoBs.length - (bNext :: tlNext).length)) (bNext :: tlNext)
      hbp_bd hsl_bd hnb_bd
    rw [h88_90] at hrep
    rw [show spF + (136 : BitVec 64) + 8#64 = spF + 0x90#64 by bv_omega,
      show ((136 : BitVec 64) + (8 : BitVec 64)) = 0x90#64 by decide]
    refine IRReachesExit.conseq ?_
      (ih (bNext :: tlNext).length hnb_n bNext tlNext v8n pNext sNext rfl hv8n
        hnb_le hnb_drop hpb_next hdec_next hs_next_inv)
    sep_rw [hrep]; sep_frame

/-! ## 7. Public Machine-Level Decode Loop Theorem (`sm_decode_loop_at_0f0`) -/

private theorem smB70_init (mcs : Nat) :
    (smLoopHints mcs).blockIns[70]? = some smB70Bin ∧
    initFnBlockState (smLoopHints mcs).layout smB70Bin =
      some (smB70St0, [Ty.i64, Ty.i64, Ty.i64, Ty.i64, Ty.i64]) := by
  have hbin : (smLoopHints mcs).blockIns[70]? = some smB70Bin := rfl
  have hlay : (smLoopHints mcs).layout = { smBaseLayout with maxCalleeStack := mcs } := rfl
  refine ⟨hbin, ?_⟩; rw [hlay]; rfl

/-- Complete `SignalMessage` protobuf decode loop (`+0x0f0..+0x3b8`), proved by strong induction
on the remaining byte count `(b0 :: curTail).length` uniformly over `ProtoDeser4LoopIface`. -/
theorem sm_decode_loop_at_0f0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {bsLen okPhysOut okSlotsOut errPhysOut errSlotsOut : Nat}
    (L : ProtoDeser4LoopIface ctx m bsLen (smSubStackNeed m) okPhysOut okSlotsOut errPhysOut errSlotsOut)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr protoPtr : BitVec 64) (dqSlice : Dfrac)
    (verByte b0 : BitVec 8)
    (protoBs curTail : List (BitVec 8)) (pCur : ProtoSignalMessage) (sCur : L.ops.State)
    (Frame : SepProp) (finalPost : BitVec 64 → SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hsp_al : spF.toNat % 16 = 0) (hspF : spF.toNat + 432 < 2 ^ 64)
    (hcur_le : (b0 :: curTail).length ≤ protoBs.length)
    (hcur_drop : b0 :: curTail = protoBs.drop (protoBs.length - (b0 :: curTail).length))
    (hpbs_bs : protoBs.length ≤ bsLen) (hbs32 : bsLen < 2 ^ 32)
    (hslice_bd : protoPtr.toNat + protoBs.length ≤ 2 ^ 64)
    (hp_bnd : SmFieldsBounded bsLen pCur)
    (hdec_eq : decodeLoop (b0 :: curTail).length pCur (b0 :: curTail) =
      protoSignalCodec.decode protoBs)
    (hs_inv : L.ops.Inv sCur (b0 :: curTail).length)
    (hs : SmLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx27 : r.x27 = spF + 0x88#64) (hx25 : r.x25 = spF + 0x90#64)
    (hx2 : r.x2 = BitVec.ofNat 64 (b0 :: curTail).length)
    (hjoin : SmLoopJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs okPhysOut okSlotsOut Frame finalPost)
    (herr : SmErrJoinAt3b8 ctx m rb0 spF sretPtr slicePtr protoPtr dqSlice bsLen verByte
      protoBs errPhysOut errSlotsOut Frame finalPost) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x0f0#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 136 ∗
        SmProtoFieldsL L spF sCur pCur ∗ ptsToUninit (spF + 0x108#64) 56 ∗
        ProstBufCursorOwn (spF + 0x148#64) (spF + 0x88#64)
          (protoPtr + BitVec.ofNat 64 (protoBs.length - (b0 :: curTail).length))
          (b0 :: curTail) ∗
        ptsTo protoPtr dqSlice protoBs ∗ L.ops.LoopHeap sCur ∗ Frame)
      finalPost := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreCtx; sep_cancel)
  let rb0' : MachineRegs := { rb0 with sp := spF + 432#64 }
  have hspF_def : spF = rb0'.sp - 432#64 := by change spF = (spF + 432#64) - 432#64; bv_omega
  have h432_le : 432 ≤ rb0'.sp.toNat := by
    change 432 ≤ (spF + 432#64).toNat
    rw [BitVec.toNat_add, show (432#64 : BitVec 64).toNat = 432 from rfl, Nat.mod_eq_of_lt hspF]; omega
  obtain ⟨mb, hmb, hoff⟩ := smB11_mb
  obtain ⟨hbin, hinit, hba⟩ := smB11_init (smSubStackNeed m)
  have ⟨ha0, ha1⟩ := ab_eq_spF (smSubStackNeed m) rb0 spF
  have hcallees :=
    ((smLoopCalleeEnv_ok L hpl hwire).toOn (· ∈ signalMsgTryFromMachCFG.liveCallOffsets)).toTail
      (tailMaxCalleeStack := 432 + smSubStackNeed m) (Nat.le_add_left _ _) |>.toSp (rb0'.sp - 432#64) rb0'.sp
  have hir := sm_loop_ir_11 L (ab := allocaBaseOf (smLoopHints (smSubStackNeed m)).layout rb0'.sp)
    spF sretPtr slicePtr protoPtr dqSlice verByte b0 r.simd.v8 protoBs curTail pCur sCur Frame
    ha0 ha1 hspF hs.2.2.2.2.2.2.2.2.1 hcur_le hcur_drop hpbs_bs hbs32 hslice_bd hp_bnd hdec_eq hs_inv
  have hlift := liftFnBlock_reaches_sp_on (flavor := .sysv) (m := signalMsgTryFromMachCFG)
    (hints := smLoopHints (smSubStackNeed m)) (fn := signalMsgTryFromIR) (dq := .discarded) (stackVals := [])
    (irPost := fun _ => ⌜False⌝) (irTailPost := fun _ => ⌜False⌝)
    (exitHook := smLoopExitHook m spF sretPtr slicePtr protoPtr dqSlice bsLen
      okPhysOut okSlotsOut errPhysOut errSlotsOut verByte protoBs Frame)
    (finalPost := finalPost)
    hcode smLoopGot_ok (smLoopDecompGot_ok (smSubStackNeed m))
    (allBlockIn64_withMaxCalleeStack (smSubStackNeed m) signalMsgTryFrom_all64) h432_le hcallees hir
    (fun _ => pure_elim False.elim)
    (fun _ _ _ _ => by split <;> exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim))
    (fun bid args P mbE binE stE _ _ rbE hexit hmbE hbinE hinitE _ hrelE _ => by
      rcases hexit with ⟨rfl, x24Val, pa, sa, pEnd, rfl, hcase⟩
      have hmb70 : mbE.startOff = 0x3b8 := by
        have : some mbE = signalMsgTryFromMachCFG.blocks[70]? := hmbE.symm
        change some mbE = some _ at this; injection this with h; subst h; rfl
      obtain ⟨hbin70_eq, hinit70_eq⟩ := smB70_init (smSubStackNeed m)
      have hbin70 : binE = smB70Bin := Option.some.inj (hbinE.symm.trans hbin70_eq)
      subst hbin70
      have hst70 : stE = smB70St0 := congrArg Prod.fst (Option.some.inj (hinitE.symm.trans hinit70_eq))
      subst hst70
      obtain ⟨hpost_regs, hx24_end⟩ := smB70_of_fnStateRel (smSubStackNeed m) rb0 rbE spF sretPtr slicePtr
        x24Val bsLen verByte hrelE
      have hfp_out := framePrivate_to_smCalleeSavedArea pl rb0'
        ([.i64 x24Val, .i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen),
          .i64 (verByte.zeroExtend 64)] : List Val).reverse
        smB70St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB70St0.slots rfl
        (smLoopHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
      have hcs_eq : SmCalleeSavedArea spF rb0' = SmCalleeSavedArea spF rb0 := rfl
      rw [hcs_eq] at hfp_out
      rw [hmb70, show (smLoopHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
        show (smLoopHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
      rcases hcase with ⟨hdec_some, hx24_0, hpa_ok, hsa_ok, hpb_end, hP⟩ |
                        ⟨hdec_none, hx24_nz, hpa_err, hsa_err, hP⟩
      · have hj := hjoin rbE pa sa hpost_regs hpa_ok hsa_ok
        rw [hdec_some] at hj
        refine Reaches.mono_pre ?_ (hj (hx24_end.trans hx24_0) hpb_end)
        dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp_out, hP]; sep_frame
      · have hj := herr hdec_none rbE pa sa hpost_regs hpa_err hsa_err (hx24_end ▸ hx24_nz) pEnd
        rw [hx24_end] at hj
        refine Reaches.mono_pre ?_ hj
        dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp_out, hP]; sep_frame)
    hmb hbin hinit hba
    (smB11_fnStateRel (smSubStackNeed m) rb0 r spF sretPtr slicePtr bsLen (b0 :: curTail).length
      verByte hsp_al hspF hs hx27 hx25 hx2)
    ⟨by dsimp only [smLoopHints, FrameLayout.numStackArgs]; rfl, fun _ _ h => by cases h⟩
  rw [hoff] at hlift
  refine Reaches.mono_pre ?_ hlift
  have hfp := smCalleeSavedArea_to_framePrivate pl rb0'
    ([.i64 (spF + 0x88#64), .i64 (BitVec.ofNat 64 (b0 :: curTail).length), .i64 (spF + 0x90#64),
      .i64 sretPtr, .i64 1#64, .v128 r.simd.v8,
      .i64 slicePtr, .i64 (BitVec.ofNat 64 bsLen), .i64 (verByte.zeroExtend 64)] : List Val).reverse
    smB11St0.nextId spF (pl.atomAddr smTryFromAtom.id) hspF_def smB11St0.slots smB11_slots_eq
    (smLoopHints (smSubStackNeed m)).layout ⟨rfl, rfl⟩
  have hcs_eq : SmCalleeSavedArea spF rb0' = SmCalleeSavedArea spF rb0 := rfl
  rw [hcs_eq] at hfp
  rw [show (smLoopHints (smSubStackNeed m)).layout.frameSize = 432 from rfl,
    show (smLoopHints (smSubStackNeed m)).layout.maxCalleeStack = smSubStackNeed m from rfl, ← hspF_def]
  dsimp only [stackArgsOwn, stackArgsOwnAux]; sep_rw [hfp]; sep_frame

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg6
