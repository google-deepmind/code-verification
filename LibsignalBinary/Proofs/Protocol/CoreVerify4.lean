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
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CoreCurve
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProst
import LibsignalBinary.Proofs.Protocol.CoreVerify4a

/-!
# `P002` `IdentityKeyPair::try_from` End-to-End VDec Verification (`Protocol.CoreVerify4`)

Proves the `0-sorry` `AbiCallOk` contracts (`identity_key_pair_try_from_atom_ok`,
`identity_key_pair_try_from_sym_ok`, `identity_key_pair_try_from_fixed_atom_ok`,
`identity_key_pair_try_from_fixed_sym_ok`, and `ProtocolCodecsCoreNoTryFromCtx` + `ProtocolExtSpqr` corollaries)
for `IdentityKeyPair::try_from` via `ProofLib.VDec` over
`GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CoreVerify4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails MachineRegs SepPersistent SepProp
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
  bupd_intro bupd_mono bupd_frame_r
  emp_sepConj sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (IdentityKey PrivateKey PublicKey SignalProtocolError)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes recursionLimit skipField)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure decodeFieldsLoop skipUnknown)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolAllocDropCtx ProtocolCoreCtx ProtocolPlacementCore maxLogLevelFilterSym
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
  CurvePubKeyResultOwn publicKeyDeserializeSpec public_key_try_from_sym_ok
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  drop_glue_decode_error_box_atom_ok dropGlueDecodeErrorBoxSpec freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
  bytesMergeStepPhys decodeVarintSliceSpec prostBytesMergeVecSpec prostSkipFieldSpec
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
  IdentityKeyPairResultOwn IdkpFieldsStackOwn identityKeyPairTryFromAtom
  identityKeyPairTryFromFixedSpec identityKeyPairTryFromSpec identityKeyPairTryFromSym
  dealloc_no_refund_in_runtime_ctx deserializePrivateKey idkp_spe_copy_pack ofNat64_eq_zero_iff
  tryFromIdentityKeyPair
)
open LibsignalBinary.Proofs.Protocol.CoreVerify4a (
  wt_ofNat64_trunc8 tag_ze64_trunc32 idkp_err_of_decode_none
)
open GeneratedLean.VDec.ProtoIdentityKeyPairTryFromDecomp (
  protoIdentityKeyPairTryFromMachCFG protoIdentityKeyPairTryFromHints protoIdentityKeyPairTryFromIR
  protoIdentityKeyPairTryFrom_decompiled protoIdentityKeyPairTryFrom_all64 protoIdentityKeyPairTryFrom_noVen
  protoIdentityKeyPairTryFrom_ir_0 protoIdentityKeyPairTryFrom_ir_1 protoIdentityKeyPairTryFrom_ir_2 protoIdentityKeyPairTryFrom_ir_3 protoIdentityKeyPairTryFrom_ir_4 protoIdentityKeyPairTryFrom_ir_5 protoIdentityKeyPairTryFrom_ir_6 protoIdentityKeyPairTryFrom_ir_7
  protoIdentityKeyPairTryFrom_ir_8 protoIdentityKeyPairTryFrom_ir_9 protoIdentityKeyPairTryFrom_ir_10 protoIdentityKeyPairTryFrom_ir_11 protoIdentityKeyPairTryFrom_ir_12 protoIdentityKeyPairTryFrom_ir_13 protoIdentityKeyPairTryFrom_ir_14 protoIdentityKeyPairTryFrom_ir_15
  protoIdentityKeyPairTryFrom_ir_16 protoIdentityKeyPairTryFrom_ir_17 protoIdentityKeyPairTryFrom_ir_18 protoIdentityKeyPairTryFrom_ir_19 protoIdentityKeyPairTryFrom_ir_20 protoIdentityKeyPairTryFrom_ir_21 protoIdentityKeyPairTryFrom_ir_22 protoIdentityKeyPairTryFrom_ir_23
  protoIdentityKeyPairTryFrom_ir_24 protoIdentityKeyPairTryFrom_ir_25 protoIdentityKeyPairTryFrom_ir_26 protoIdentityKeyPairTryFrom_ir_27 protoIdentityKeyPairTryFrom_ir_28 protoIdentityKeyPairTryFrom_ir_29 protoIdentityKeyPairTryFrom_ir_30 protoIdentityKeyPairTryFrom_ir_31
  protoIdentityKeyPairTryFrom_ir_32 protoIdentityKeyPairTryFrom_ir_33 protoIdentityKeyPairTryFrom_ir_34 protoIdentityKeyPairTryFrom_ir_35 protoIdentityKeyPairTryFrom_ir_36 protoIdentityKeyPairTryFrom_ir_37 protoIdentityKeyPairTryFrom_ir_38 protoIdentityKeyPairTryFrom_ir_39
  protoIdentityKeyPairTryFrom_ir_40 protoIdentityKeyPairTryFrom_ir_41 protoIdentityKeyPairTryFrom_ir_42 protoIdentityKeyPairTryFrom_ir_43 protoIdentityKeyPairTryFrom_ir_44 protoIdentityKeyPairTryFrom_ir_45 protoIdentityKeyPairTryFrom_ir_46 protoIdentityKeyPairTryFrom_ir_47
  protoIdentityKeyPairTryFrom_ir_48 protoIdentityKeyPairTryFrom_ir_49 protoIdentityKeyPairTryFrom_ir_50 protoIdentityKeyPairTryFrom_ir_51 protoIdentityKeyPairTryFrom_ir_52 protoIdentityKeyPairTryFrom_ir_53 protoIdentityKeyPairTryFrom_ir_54 protoIdentityKeyPairTryFrom_ir_55
  protoIdentityKeyPairTryFrom_ir_56 protoIdentityKeyPairTryFrom_ir_57
)
open VDec.IR (CalleeEnv IRReaches Val)
open VDec.Lift (
  abiCallPreSret abiCallPostSret abiCallSpec abiCallSpecSret
  calleeEnvOfList calleeAbiEnv_ofList CalleeAbiEnv
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_abi_sret calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
)

attribute [local irreducible]
  prostDecodeSubStack bytesMergeStepPhys decodeFieldsLoop skipField
  RustVecU8Own IdentityKeyPairResultOwn ProstDecodeErr0Own
  ProstDecodeErrorInnerOwn ProstDecodeErrorBoxOwn

local macro "ir_blk" b:term : tactic => `(tactic| (
  refine IRReaches.step rfl ?_
  dsimp only [VDec.IR.wpBlock, $b:term]
  ir_steps))

/-! ## 1. Pure & Spatial Helpers -/

private def VecBufOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8)) : SepProp :=
  ptsTo ptr .full v ∗
  (if cap = 0 then emp else ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap)

private theorem vecBufOwn_of_empty (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    emp ⊢ VecBufOwn block ptr 0 [] := by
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

private theorem rustVec_clear (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (v : List (BitVec 8))
    (hle : v.length ≤ cap) (hbd : ptr.toNat + cap ≤ 2 ^ 64) :
    (if cap = 0 then emp else ptsTo ptr .full v ∗
      (if (Dfrac.full : Dfrac) = .full then
        ptsToUninit (ptr + BitVec.ofNat 64 v.length) (cap - v.length) ∗ block ptr cap else emp)) ⊢
      |==> (if cap = 0 then emp else ptsToUninit ptr cap ∗ block ptr cap) :=
  Entails.trans (vecBufOwn_of_rustVec block ptr cap v hle) (vecBufOwn_clear block ptr cap v hle hbd)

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
  · intro i hi1 hi2
    have hi32 : i < 32 := by simpa using hi1
    simp only [CryptoGames.Ratchet.clampScalar, List.Vector.set, List.Vector.get]
    rcases i with _ | i'
    · simp [List.getElem_set_ne, List.getElem_set_self]
    · by_cases h31 : i' = 30
      · subst h31; simp [List.getElem_set_self, h32]
      · have hlt : i' < 30 := by omega
        simp [List.getElem_set_ne (by omega : 31 ≠ i' + 1),
          List.getElem_set_ne (by omega : 0 ≠ i' + 1), hlt, h32]

private theorem ofNat64_ne_zero {n : Nat} (h64 : n < 2 ^ 64) (hne : n ≠ 0) :
    (BitVec.ofNat 64 n == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro hz; exact hne ((ofNat64_eq_zero_iff h64).mp hz)

private theorem ptsTo_to_uninit {p q : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hp : p = q) (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit q n := by
  rw [hp, ← hl]; exact ptsTo_uninit_of_full q bs

private theorem ptsToU64_join {p q : BitVec 64} {v : BitVec 64} (bs : List (BitVec 8))
    (hp : p + 8#64 = q) (hb : 8 + bs.length ≤ 2 ^ 64) :
    (ptsToU64 p .full v ∗ ptsTo q .full bs) = ptsTo p .full (leBytes64 v ++ bs) := by
  unfold ptsToU64; rw [← hp, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]; omega), AtomSep.Pure.leBytes64_length]

private theorem ptsToU64_split_u32 (p : BitVec 64) (lo hi : BitVec 32) (v : BitVec 64)
    (hv : leBytes64 v = leBytes32 lo ++ leBytes32 hi) :
    ptsToU64 p .full v = (ptsToU32 p .full lo ∗ ptsToU32 (p + 4#64) .full hi) := by
  unfold ptsToU64 ptsToU32; rw [hv, ptsTo_append (by simp [AtomSep.Pure.leBytes32_length]), AtomSep.Pure.leBytes32_length]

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
  have hcat : bs = (bs.drop 0).take 8 ++ [bs[8]'(by omega)] ++ (bs.drop 9).take 4 ++
      (bs.drop 13).take 2 ++ (bs.drop 15).take 8 ++ (bs.drop 23).take 8 ++ [bs[31]'(by omega)] := by
    apply List.ext_getElem; · simp [h32]
    · intro i hi _; have hi32 : i < 32 := by omega
      interval_cases i <;> simp [h32]
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, sepConj_assoc]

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
  have hcat : bs = [bs[0]'(by omega)] ++ (bs.drop 1).take 4 ++ (bs.drop 5).take 4 ++
      (bs.drop 9).take 4 ++ (bs.drop 13).take 2 ++ (bs.drop 15).take 16 ++ [bs[31]'(by omega)] := by
    apply List.ext_getElem; · simp [h32]
    · intro i hi _; have hi32 : i < 32 := by omega
      interval_cases i <;> simp [h32]
  conv_lhs => rw [hcat]
  repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, sepConj_assoc]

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
  have hmid : (bs.drop 1).take 30 = (bs.drop 1).take 4 ++ (bs.drop 5).take 4 ++
      (bs.drop 9).take 4 ++ (bs.drop 13).take 2 ++ (bs.drop 15).take 16 := by
    apply List.ext_getElem; · simp [h32]
    · intro i hi _; have hi30 : i < 30 := by simp [h32] at hi; exact hi
      interval_cases i <;> simp [h32]
  rw [hmid]; repeat rw [ptsTo_append (by simp [h32])]
  simp [h32, sepConj_assoc]

private theorem clamp_lo_trunc (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 32 b &&& 0xf8#32) = b &&& 0xf8#8 := by revert b; decide

/-! ## 2. Callee Environment for `ProtoIdentityKeyPairTryFromIR` -/

private def idkpCallees {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CalleeEnv :=
  calleeEnvOfList pl protoIdentityKeyPairTryFromMachCFG.symSigs [
    fun s => ∃ outerPtr sliceCellPtr dataPtr dqOuter dqData bs pa sa,
      s = abiCallSpec 1 2 (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) outerPtr sliceCellPtr dataPtr
        dqOuter dqData bs
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))),
    fun s => ∃ ptr cap pa sa,
      s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr cap pa sa m.freeStackNeed),
    fun s => ∃ selfPtr dq boxPtr kindBytes cap es entry pa sa,
      s = abiCallSpec 5 0 (prostDecodeErrorPushCallSpec m.Heap m.Block selfPtr dq boxPtr kindBytes
        cap es entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed)),
    fun s => ∃ kindPtr dq kindBytes pa sa,
      s = abiCallSpec 1 1 (prostDecodeErrorFromCallSpec m.Heap m.Block kindPtr dq kindBytes
        pa sa (32 + m.mallocStackNeed)),
    fun s => ∃ sretPtr slicePtr dqSlice bs,
      s = abiCallSpecSret 2 0 (publicKeyDeserializeSpec sretPtr slicePtr dqSlice bs),
    fun s => ∃ errPtr maxCap pa sa,
      s = abiCallSpec 1 0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr maxCap pa sa m.freeStackNeed),
    fun s => ∃ wt tag bufPtrPtr slicePtr dataPtr dq bs pa sa,
      s = abiCallSpec 4 1 (prostSkipFieldSpec m.Heap m.Block wt tag recursionLimit bufPtrPtr slicePtr dataPtr
        dq bs pa sa m.mallocStackNeed),
    fun s => ∃ wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa,
      s = abiCallSpec 3 1 (prostBytesMergeVecSpec m wt vecPtr bufPtrPtr slicePtr dataPtr
        dq oldBs bs pa sa),
    fun s => ∃ sretPtr dataPtr dq bs pa sa,
      s = abiCallSpec 3 0 (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs pa sa m.mallocStackNeed),
    fun _ => False, fun _ => False, fun _ => False
  ]

private theorem idkpCallees_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (subStack : Nat)
    (hstack : prostDecodeSubStack m ≤ subStack)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    CalleeAbiEnv onExit identityKeyPairTryFromAtom pl ctx subStack
      protoIdentityKeyPairTryFromMachCFG.symSigs (idkpCallees m)
      protoIdentityKeyPairTryFromMachCFG.sretSyms := by
  have hnoVen : ∀ r, r ∈ identityKeyPairTryFromAtom.relocs →
      r.kind = Arm64.Obj.RelocKind.call26 ∨ r.kind = Arm64.Obj.RelocKind.jump26 →
      pl.veneerAt identityKeyPairTryFromAtom.id r.offset = none :=
    fun r _ _ => hpl.no_veneers identityKeyPairTryFromAtom.id r.offset
  have hb := prostDecodeSubStack_bounds m
  refine calleeAbiEnv_ofList fun i _ h => ?_
  match i with
  | 0 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨o, sc, d, dqO, dqD, bs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [decodeVarintSlowCallSpec]; omega, hslow o sc d dqO dqD bs pa sa⟩
  | 1 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨ptr, cap, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [freeBlockNoRefundSpec]; omega, dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl hrt hm⟩
  | 2 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sp, dq, bp, kb, cap, es, ent, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostDecodeErrorPushCallSpec]; omega, hwire.prost_err_push_ok sp dq bp kb cap es ent pa sa⟩
  | 3 => cases h; exact calleeEntryOk_abi rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨kp, dq, kb, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostDecodeErrorFromCallSpec]; omega, hwire.prost_err_from_ok kp dq kb pa sa⟩
  | 4 => cases h; exact calleeEntryOk_abi_sret rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sr, sl, dq, bs, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [publicKeyDeserializeSpec]; omega, public_key_try_from_sym_ok sr sl dq bs hpl hcore hlog hlog_align hlog_bnd⟩
  | 5 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨ep, mc, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [dropGlueDecodeErrorBoxSpec]; omega, drop_glue_decode_error_box_atom_ok m ep mc pa sa hpl halloc hrt hm⟩
  | 6 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨wt, tag, bp, sp, dp, dq, bs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostSkipFieldSpec, recursionLimit]; omega, hprost.skip_field_ok wt tag recursionLimit bp sp dp dq bs pa sa⟩
  | 7 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨wt, vp, bp, sp, dp, dq, old, bs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [prostBytesMergeVecSpec]; omega, hprost.bytes_merge_vec_ok wt vp bp sp dp dq old bs pa sa⟩
  | 8 => cases h; exact calleeEntryOk_abi_atom rfl (fun r hr hk _ => hnoVen r hr hk) fun _ ⟨sr, dp, dq, bs, pa, sa, hs⟩ =>
      ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩, by dsimp [decodeVarintSliceSpec]; omega, hprost.decode_varint_slice_ok sr dp dq bs pa sa⟩
  | 9 | 10 | 11 => cases h; exact calleeEntryOk_data
  | _ + 12 => simp at h

private theorem ir_pack_sret2 {fn : VDec.IR.IRFn} {callees : CalleeEnv} {spec : AbiSpec}
    {ab : VDec.IR.AllocaId → BitVec 64} {args : List Val}
    (h : ∀ v8 v0 v1 : BitVec 64,
      let vargs : List Val := [.i64 v8, .i64 v0, .i64 v1]
      IRReaches fn callees ab
        (fun rv => abiCallPostSret spec vargs 0 rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        fn.entry vargs
        (abiCallPreSret spec 2 vargs ∗ VDec.IR.allocasUninit ab fn.allocas 0)
        (tailPost := abiCallPostSret spec vargs 0)) :
    IRReaches fn callees ab
      (fun rv => abiCallPostSret spec args 0 rv ∗ VDec.IR.allocasUninit ab fn.allocas 0)
      fn.entry args
      (abiCallPreSret spec 2 args ∗ VDec.IR.allocasUninit ab fn.allocas 0)
      (tailPost := abiCallPostSret spec args 0) := by
  cases hp : VDec.Lift.packArgsSret 2 args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (VDec.Lift.packArgsSret 2 args) ⌜False⌝ spec.pre ∗ _) _
    rw [hp]; exact IRReaches.pure_left fun hf => False.elim hf
  | some rb =>
    rcases args with _ | ⟨a8, r8⟩; · simp [VDec.Lift.packArgsSret] at hp
    cases a8 <;> try simp [VDec.Lift.packArgsSret] at hp
    rcases r8 with _ | ⟨a0, r0⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a0 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r0 with _ | ⟨a1, r1⟩; · simp [VDec.Lift.packArgsAux] at hp
    cases a1 <;> try simp [VDec.Lift.packArgsAux] at hp
    rcases r1 with _ | ⟨_, _⟩; · exact h _ _ _
    simp [VDec.Lift.packArgsAux] at hp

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
  | cons b tl =>
    simp only [List.length_cons, decodeFieldsLoop, hdk, hmf]
    exact decodeFieldsLoop_fuel_irrel IdentityKeyPairStructure.mergeField idkp_mergeField_le
      tl.length nextBs.length nextBs st' (by simp at hnext_lt; omega) (Nat.le_refl _)

/-! ## 3. Top-Level `AbiCallOk` Contracts -/

private theorem prostLoopPhys_mono {n m : Nat} (h : n ≤ m) :
    prostLoopPhys n ≤ prostLoopPhys m := by
  unfold prostLoopPhys; exact Nat.mul_le_mul_right _ (by omega)

private theorem prostLoopPhys_step2 {n m : Nat} (h : n + 2 ≤ m) :
    prostLoopPhys n + 4 * 2200000 ≤ prostLoopPhys m := by
  unfold prostLoopPhys; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)

set_option maxHeartbeats 1600000 in
/-- Budget-parameterized `[EXTDEPS-CONTRACT-SYNC-2+3]` contract for `P002`
`IdentityKeyPair::try_from` at `pl.atomAddr identityKeyPairTryFromAtom.id`. -/
theorem identity_key_pair_try_from_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64)
    (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hpn : IDKP_TRY_FROM_PHYS ≤ physNeed)
    (hsn : IDKP_TRY_FROM_SLOTS ≤ slotsNeed)
    (hst : 224 + prostDecodeSubStack m ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64)
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hslow : DecodeVarintSlowOk onExit pl ctx m)
    (hprost : ProtocolProstPrimitives onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr identityKeyPairTryFromAtom.id) ctx
      (identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded identityKeyPairTryFromAtom pl :=
    Entails.trans hcore (by unfold ProtocolCoreCtx; sep_cancel)
  set spec := identityKeyPairTryFromSpec m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail physNeed slotsNeed stackNeed
  set subStack := stackNeed - 224
  refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    identityKeyPairTryFromAtom protoIdentityKeyPairTryFromMachCFG
    protoIdentityKeyPairTryFromHints protoIdentityKeyPairTryFromIR
    (idkpCallees m) spec 2 0 subStack
    hcode protoIdentityKeyPairTryFrom_decompiled protoIdentityKeyPairTryFrom_all64
    rfl rfl rfl (by dsimp only [spec, identityKeyPairTryFromSpec, subStack, protoIdentityKeyPairTryFromHints]; omega)
    ⟨fun _ => rfl, fun _ _ => rfl⟩
    (idkpCallees_ok m subStack (by omega) hpl halloc hcore hrt hm hlog hlog_align hlog_bnd hwire hslow hprost) ?_
    (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
  intro ab args hab
  refine ir_pack_sret2 fun v8 v0 v1 => ?_
  ir_abi_simp
  rw [show VDec.IR.allocasUninit ab protoIdentityKeyPairTryFromIR.allocas 0 =
    ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗ emp from rfl]
  dsimp only [spec, identityKeyPairTryFromSpec]
  ir_pure_left ⟨hv8, hv0, hv1, hsret_bd, hs_bd, hbs_cap, hpa_need, hsa_need⟩
  subst v8 v0 v1
  have hab0_bd : (ab 0).toNat + 128 ≤ 2 ^ 64 := by
    have h := (hab 0 128 (by simp [protoIdentityKeyPairTryFromIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  have hab1_bd : (ab 1).toNat + 8 ≤ 2 ^ 64 := by
    have h := (hab 1 8 (by simp [protoIdentityKeyPairTryFromIR])).2
    dsimp [Arm64.USER_VA_LIMIT] at h; omega
  set physMin := physAvail - physNeed
  set slotsMin := slotsAvail - slotsNeed
  set vargs : List Val := [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 bs.length)]
  let postGoal := fun rv => abiCallPostSret spec vargs 0 rv ∗ VDec.IR.allocasUninit ab protoIdentityKeyPairTryFromIR.allocas 0
  let tailGoal := abiCallPostSret spec vargs 0
  -- Helper: finish at B53 (ret []) given IdentityKeyPairResultOwn at sretPtr
  have hret_b53 : ∀ (pa sa : Nat), physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 53 []
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
          IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro pa sa hpa hsa
    ir_blk protoIdentityKeyPairTryFrom_ir_53
    dsimp only [postGoal, spec, identityKeyPairTryFromSpec, VDec.IR.allocasUninit, protoIdentityKeyPairTryFromIR]
    ir_abi_simp; simp only [Nat.zero_add]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ pa))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ sa))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
    sep_cancel
  -- Helper: B51 (free privCap if nonzero -> B53)
  have hb51_free : ∀ (privPtr : BitVec 64) (privCap pa sa : Nat),
      privCap < 2 ^ 63 → privPtr ≠ 0#64 → physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 51
        [.i64 (BitVec.ofNat 64 privCap), .i64 privPtr]
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
          (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
          IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro privPtr privCap pa sa hc63 hne hpa hsa
    ir_blk protoIdentityKeyPairTryFrom_ir_51
    by_cases hc : privCap = 0
    · subst hc; simp only [↓reduceIte]; ir_branch hb
      · exact IRReaches.conseq (by sep_cancel) (hret_b53 pa sa hpa hsa)
      · exfalso; simp at hb
    · simp only [hc, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hc
      ir_branch hb
      · exfalso; rw [hnz] at hb; cases hb
      · ir_blk protoIdentityKeyPairTryFrom_ir_52
        ir_call (freeBlockNoRefundSpec m.Heap m.Block privPtr privCap pa sa m.freeStackNeed)
        ir_steps; exact IRReaches.conseq (by sep_cancel) (hret_b53 pa sa hpa hsa)
  -- Helper: B50 (free pubCap -> B51)
  have hb50_free : ∀ (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat),
      pubCap < 2 ^ 63 → pubPtr ≠ 0#64 → privCap < 2 ^ 63 → privPtr ≠ 0#64 →
      physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 50
        [.i64 pubPtr, .i64 (BitVec.ofNat 64 pubCap), .i64 (BitVec.ofNat 64 privCap), .i64 privPtr]
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
          ptsToUninit pubPtr pubCap ∗ m.Block pubPtr pubCap ∗
          (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
          IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro pubPtr privPtr pubCap privCap pa sa hcPub hpPub hcPriv hpPriv hpa hsa
    ir_blk protoIdentityKeyPairTryFrom_ir_50
    ir_call (freeBlockNoRefundSpec m.Heap m.Block pubPtr pubCap pa sa m.freeStackNeed)
    ir_steps; exact IRReaches.conseq (by sep_cancel) (hb51_free privPtr privCap pa sa hcPriv hpPriv hpa hsa)
  -- Helper: B49 (write SPE copy error to sretPtr, free pub & priv -> B53)
  have hb49_spe : ∀ (tag : Nat) (err : SignalProtocolError) (w2 : BitVec 64)
      (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat),
      tryFromIdentityKeyPair bs = .error err →
      DefsLayout.isSpeCopyTag tag = true → tag ≠ 23 →
      (∀ rv, (∀ pl40, rv ≠ .copy 23 pl40) → DefsLayout.SpeMatchesModel rv err) →
      pubCap < 2 ^ 63 → pubPtr ≠ 0#64 → privCap < 2 ^ 63 → privPtr ≠ 0#64 →
      physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 49
        [.i64 sretPtr, .i64 (speTagBaseWord + BitVec.ofNat 64 tag), .i64 w2, .i64 (BitVec.ofNat 64 pubCap),
         .i64 (BitVec.ofNat 64 privCap), .i64 pubPtr, .i64 privPtr]
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 72 ∗
          (if pubCap = 0 then emp else ptsToUninit pubPtr pubCap ∗ m.Block pubPtr pubCap) ∗
          (if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro tag err w2 pubPtr privPtr pubCap privCap pa sa herr htag hne23 hm_err hcPub hpPub hcPriv hpPriv hpa hsa
    ir_alloca_split sretPtr, [1, 7, 16, 32, 16]
    ir_materialize_uninit (sretPtr + 1#64), pad7, hpad7
    ir_materialize_uninit (sretPtr + 24#64), mid32, hmid32
    ir_materialize_uninit (sretPtr + 56#64), tail16, htail16
    ir_blk protoIdentityKeyPairTryFrom_ir_49
    have hres : (ptsToU8 sretPtr .full 1#8 ∗ ptsTo (sretPtr + 1#64) .full pad7 ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsToU64 (sretPtr + 8#64 + 8#64) .full w2 ∗
        ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail16) ⊢
        IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) := by
      rw [herr]
      have hp16 := ptsToU64_join (p := sretPtr + 8#64) (q := sretPtr + 8#64 + 8#64)
        (v := speTagBaseWord + BitVec.ofNat 64 tag) (bs := leBytes64 w2) rfl (by simp [AtomSep.Pure.leBytes64_length])
      have hpack := idkp_spe_copy_pack (block := m.Block) sretPtr w2 tag err pad7 mid32 tail16
        hsret_bd hpad7 hmid32 htail16 htag hne23 hm_err
      unfold ptsToU8; sep_rw [Entails.of_eq hp16]; exact Entails.trans (by sep_perm) hpack
    rw [show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
    by_cases hcb : pubCap = 0
    · subst hcb; simp only [↓reduceIte]; ir_branch hb
      · exact IRReaches.conseq (by sep_rw [hres]; sep_cancel) (hb51_free privPtr privCap pa sa hcPriv hpPriv hpa hsa)
      · exfalso; simp at hb
    · simp only [hcb, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hcb
      ir_branch hb
      · exfalso; rw [hnz] at hb; cases hb
      · exact IRReaches.conseq (by sep_rw [hres]; sep_cancel)
          (hb50_free pubPtr privPtr pubCap privCap pa sa hcPub hpPub hcPriv hpPriv hpa hsa)
  -- Helper: B41 -> B53 (drop decode error box, write .error .invalidProtobufEncoding)
  have hb41_err : ∀ (errPtr : BitVec 64) (pa sa : Nat),
      IdentityKeyPairStructure.decode bs = none → physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 41
        [.i64 errPtr, .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 72 ∗
          ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
    intro errPtr pa sa hnone hpa hsa
    ir_blk protoIdentityKeyPairTryFrom_ir_41
    ir_call (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr 4 pa sa m.freeStackNeed)
    ir_alloca_split sretPtr, [1, 7, 8, 8, 32, 16]
    ir_materialize_uninit (sretPtr + 1#64), pad7, hpad7
    ir_materialize_uninit (sretPtr + 16#64), w2bs, hw2bs
    ir_materialize_uninit (sretPtr + 24#64), mid32, hmid32
    ir_materialize_uninit (sretPtr + 56#64), tail16, htail16
    ir_steps
    rw [show (speTagBaseWord + 9#64) - 7#64 = speTagBaseWord + 2#64 from rfl,
        show BitVec.truncate 8 (1#32 : BitVec 32) = 1#8 from rfl]
    have hw2_rt : w2bs = leBytes64 (word64OfBytesLE w2bs 0) := by
      simpa [List.take_of_length_le (Nat.le_of_eq hw2bs)] using
        (AtomSep.Pure.leBytes64_word64OfBytesLE (xs := w2bs) (off := 0) (by omega)).symm
    have hp8_16 : (ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 2#64) ∗ ptsTo (sretPtr + 16#64) .full w2bs) =
        ptsTo (sretPtr + 8#64) .full (leBytes64 (speTagBaseWord + 2#64) ++ leBytes64 (word64OfBytesLE w2bs 0)) := by
      rw [← hw2_rt]; exact ptsToU64_join w2bs (by bv_omega) (by omega)
    have hres : (ptsToU8 sretPtr .full 1#8 ∗ ptsTo (sretPtr + 1#64) .full pad7 ∗
        ptsToU64 (sretPtr + 8#64) .full (speTagBaseWord + 2#64) ∗ ptsTo (sretPtr + 16#64) .full w2bs ∗
        ptsTo (sretPtr + 24#64) .full mid32 ∗ ptsTo (sretPtr + 56#64) .full tail16) ⊢
        IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) := by
      rw [idkp_err_of_decode_none hnone]
      have hpack := idkp_spe_copy_pack (block := m.Block) sretPtr (word64OfBytesLE w2bs 0) 2
        .invalidProtobufEncoding pad7 mid32 tail16 hsret_bd hpad7 hmid32 htail16 (by decide) (by decide) (fun _ h => h)
      unfold ptsToU8; sep_rw [Entails.of_eq hp8_16]; exact Entails.trans (by sep_perm) hpack
    exact IRReaches.conseq (by sep_rw [hres]; sep_cancel) (hret_b53 pa sa hpa hsa)
  -- Helper: B37 -> B41 (free pub & priv vecs on decode error)
  have hb37_err : ∀ (errPtr : BitVec 64) (st : IdentityKeyPairStructure) (pa sa : Nat),
      IdentityKeyPairStructure.decode bs = none → physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 37
        [.i64 errPtr, .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
        (ptsToUninit (ab 0) 32 ∗ RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
          RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗ ptsToUninit (ab 0 + 80#64) 48 ∗
          ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 72 ∗ ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗
          ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro errPtr st pa sa hnone hpa hsa
    unfold RustVecU8Own
    ir_exists pubCap; ir_exists pubPtr; ir_pure_left ⟨_, hlePub, hcPub63, hpPubNe, hbdPub⟩
    ir_exists privCap; ir_exists privPtr; ir_pure_left ⟨_, hlePriv, hcPriv63, hpPrivNe, hbdPriv⟩
    ir_sep_apply (rustVec_clear m.Block pubPtr pubCap st.publicKey hlePub hbdPub)
    ir_sep_apply (rustVec_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
    rw [show ab 0 + (32 : BitVec 64) + (8 : BitVec 64) = ab 0 + 40#64 by bv_omega,
        show ab 0 + (32 : BitVec 64) + (16 : BitVec 64) = ab 0 + 48#64 by bv_omega,
        show ab 0 + (56 : BitVec 64) + (8 : BitVec 64) = ab 0 + 64#64 by bv_omega,
        show ab 0 + (56 : BitVec 64) + (16 : BitVec 64) = ab 0 + 72#64 by bv_omega]
    have hb39 : IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 39
        [.i64 (BitVec.ofNat 64 privCap), .i64 errPtr, .i64 (speTagBaseWord + 9#64), .i64 sretPtr, .i64 privPtr]
        ((if privCap = 0 then emp else ptsToUninit privPtr privCap ∗ m.Block privPtr privCap) ∗
          ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 72 ∗
          ProstDecodeErrorBoxOwn m.Block 4 errPtr ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
      ir_blk protoIdentityKeyPairTryFrom_ir_39
      by_cases hcp : privCap = 0
      · subst hcp; simp only [↓reduceIte]; ir_branch hb
        · exact IRReaches.conseq (by sep_cancel) (hb41_err errPtr pa sa hnone hpa hsa)
        · exfalso; simp at hb
      · simp only [hcp, ↓reduceIte]
        have hnz := ofNat64_ne_zero (by omega) hcp
        ir_branch hb
        · exfalso; rw [hnz] at hb; cases hb
        · ir_blk protoIdentityKeyPairTryFrom_ir_40
          ir_call (freeBlockNoRefundSpec m.Heap m.Block privPtr privCap pa sa m.freeStackNeed)
          ir_steps; exact IRReaches.conseq (by sep_cancel) (hb41_err errPtr pa sa hnone hpa hsa)
    ir_blk protoIdentityKeyPairTryFrom_ir_37
    by_cases hcb : pubCap = 0
    · subst hcb; simp only [↓reduceIte]; ir_branch hb
      · ir_alloca_reclaim (ab 0), 128; exact IRReaches.conseq (by sep_cancel) hb39
      · exfalso; simp at hb
    · simp only [hcb, ↓reduceIte]
      have hnz := ofNat64_ne_zero (by omega) hcb
      ir_branch hb
      · exfalso; rw [hnz] at hb; cases hb
      · ir_blk protoIdentityKeyPairTryFrom_ir_38
        ir_call (freeBlockNoRefundSpec m.Heap m.Block pubPtr pubCap pa sa m.freeStackNeed)
        ir_steps; ir_alloca_reclaim (ab 0), 128; exact IRReaches.conseq (by sep_cancel) hb39
  -- Helper: B35 -> B37 (`DecodeError::from`)
  have hb35_from : ∀ (k : Nat) (pad40 : List (BitVec 8)) (st : IdentityKeyPairStructure) (pa sa : Nat),
      IdentityKeyPairStructure.decode bs = none → k < 11 → pad40.length = 40 →
      2200000 ≤ pa → 36 ≤ sa → physMin ≤ pa - 2200000 → slotsMin ≤ sa - 36 →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 35
        [.i64 (speTagBaseWord + BitVec.ofNat 64 k), .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
        (ptsToUninit (ab 0) 32 ∗ RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
          RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗
          ptsToUninit (ab 0 + 80#64) 8 ∗ ptsTo (ab 0 + 88#64) .full pad40 ∗
          ptsToUninit (ab 1) 8 ∗ ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa)
        (tailPost := tailGoal) := by
    intro k pad40 st pa sa hnone hk11 hpad40 hpaF hsaF hpaM hsaM
    have hc72 := prostCost72_bounds
    let kindBs := leBytes64 (speTagBaseWord + BitVec.ofNat 64 k) ++ pad40
    have hkl : kindBs.length = 48 := by simp [kindBs, hpad40]
    have hkno : ProstKindNonOwning kindBs := prostKindNonOwning_of_word pad40 hpad40 hk11 rfl
    ir_blk protoIdentityKeyPairTryFrom_ir_35
    rw [show ab 0 + BitVec.ofInt 64 128 + 18446744073709551568#64 = ab 0 + 80#64 by bv_omega]
    ir_sep_rw [ptsToU64_join (p := ab 0 + 80#64) (q := ab 0 + 88#64) pad40 (by bv_omega) (by omega)]
    rw [show BitVec.ofInt 64 80 = 80#64 from rfl]
    ir_call (prostDecodeErrorFromCallSpec m.Heap m.Block (ab 0 + 80#64) .full kindBs pa sa (32 + m.mallocStackNeed)) with errPtr
    swap; · exact ⟨rfl, by bv_omega, hkl, by omega, by omega⟩
    ir_steps; ir_blk protoIdentityKeyPairTryFrom_ir_36
    ir_sep_apply (prostDecodeErrInner_to_box4 m.Block errPtr (c := 0) [] hkno (by decide))
    ir_sep_apply (ptsTo_to_uninit rfl hkl)
    exact IRReaches.conseq (by sep_cancel) (hb37_err errPtr st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hnone (by omega) (by omega))
  -- Helper: B57 -> B37 (`DecodeError::push`)
  have hb57_push : ∀ (errPtr msgPtr fieldPtr fieldLen : BitVec 64)
      (st : IdentityKeyPairStructure) (pa sa : Nat),
      IdentityKeyPairStructure.decode bs = none →
      2200000 ≤ pa → 36 ≤ sa → physMin ≤ pa - 2200000 → slotsMin ≤ sa - 36 →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 57
        [.i64 msgPtr, .i64 24#64, .i64 fieldPtr, .i64 fieldLen, .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
        (ptsToUninit (ab 0) 32 ∗ RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
          RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗
          ptsToU64 (ab 0 + 80#64) .full errPtr ∗ ptsToUninit (ab 0 + 88#64) 40 ∗
          ptsToUninit (ab 1) 8 ∗ ProstDecodeErr0Own m.Block errPtr ∗
          ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro errPtr msgPtr fieldPtr fieldLen st pa sa hnone hpaP hsaP hpaM hsaM
    obtain ⟨hbud, hcap4, hpa_af, hsa_af⟩ := prostPush0_facts hpaP hsaP
    unfold ProstDecodeErr0Own; ir_exists kindBytes; ir_pure_left hkind
    let entry : ProstStackEntry := ⟨msgPtr, 24#64, fieldPtr, fieldLen⟩
    ir_blk protoIdentityKeyPairTryFrom_ir_57
    rw [show BitVec.ofInt 64 80 = 80#64 from rfl]
    ir_call (prostDecodeErrorPushCallSpec m.Heap m.Block (ab 0 + 80#64) .full errPtr kindBytes
      0 [] entry pa sa (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    swap; · exact ⟨rfl, rfl, rfl, rfl, rfl, hbud⟩
    ir_steps
    ir_sep_apply (prostDecodeErrInner_to_box4 m.Block errPtr [entry] hkind
      (by rw [hcap4] : prostPushCapAfter 0 0 ≤ 4))
    ir_alloca_reclaim (ab 0 + 80#64), 48
    exact IRReaches.conseq (by sep_cancel) (hb37_err errPtr st
      (prostPushPhysAfter 0 0 pa) (prostPushSlotsAfter 0 0 sa) hnone (by omega) (by omega))
  -- Helper: B24 -> B53 (post-loop PublicKey::try_from + PrivateKey 32-byte clamp)
  have hb24_val : ∀ (pubPtr privPtr : BitVec 64) (pubCap privCap pa sa : Nat)
      (st : IdentityKeyPairStructure),
      IdentityKeyPairStructure.decode bs = some st →
      st.publicKey.length ≤ pubCap → pubCap < 2 ^ 63 → pubPtr ≠ 0#64 → pubPtr.toNat + pubCap ≤ 2 ^ 64 →
      st.privateKey.length ≤ privCap → privCap < 2 ^ 63 → privPtr ≠ 0#64 → privPtr.toNat + privCap ≤ 2 ^ 64 →
      physMin ≤ pa → slotsMin ≤ sa →
      IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 24
        [.i64 pubPtr, .i64 (BitVec.ofNat 64 st.publicKey.length), .i64 (BitVec.ofNat 64 st.privateKey.length),
         .i64 sretPtr, .i64 (speTagBaseWord + 9#64), .i64 (BitVec.ofNat 64 pubCap),
         .i64 privPtr, .i64 (BitVec.ofNat 64 privCap)]
        (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab 1) 8 ∗
          VecBufOwn m.Block pubPtr pubCap st.publicKey ∗ VecBufOwn m.Block privPtr privCap st.privateKey ∗
          ptsToUninit sretPtr 72 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro pubPtr privPtr pubCap privCap pa sa st hdec hlePub hcPub hpPub hbdPub
      hlePriv hcPriv hpPriv hbdPriv hpa hsa
    ir_alloca_split (ab 0), [80, 40, 8]
    ir_blk protoIdentityKeyPairTryFrom_ir_24
    have h80_40 : (ab 0 + 80#64).toNat + 40 ≤ 2 ^ 64 := by bv_omega
    have hpub_bd : pubPtr.toNat + st.publicKey.length ≤ 2 ^ 64 := by omega
    rw [show BitVec.ofInt 64 80 = 80#64 from rfl]
    ir_sep_rw [show VecBufOwn m.Block pubPtr pubCap st.publicKey =
      (ptsTo pubPtr .full st.publicKey ∗
        (if pubCap = 0 then emp else ptsToUninit (pubPtr + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ m.Block pubPtr pubCap)) from rfl]
    ir_call (publicKeyDeserializeSpec (ab 0 + 80#64) pubPtr .full st.publicKey)
    swap; · exact ⟨rfl, rfl, rfl, by omega, h80_40, hpub_bd⟩
    ir_sep_rw [show (ptsTo pubPtr .full st.publicKey ∗
        (if pubCap = 0 then emp else ptsToUninit (pubPtr + BitVec.ofNat 64 st.publicKey.length) (pubCap - st.publicKey.length) ∗ m.Block pubPtr pubCap)) =
      VecBufOwn m.Block pubPtr pubCap st.publicKey from rfl]
    ir_sep_apply (vecBufOwn_clear m.Block pubPtr pubCap st.publicKey hlePub hbdPub)
    rcases pubKeyDeser_exhaustive st.publicKey with hnk | ⟨t, hbt⟩ | ⟨n, hbl⟩ | ⟨pk, hpk⟩
    · -- noKeyTypeIdentifier
      ir_sep_rw [show CurvePubKeyResultOwn (ab 0 + 80#64) .full (PublicKey.deserialize st.publicKey) =
          CurvePubKeyResultOwn (ab 0 + 80#64) .full (.error .noKeyTypeIdentifier) by rw [hnk]]
      dsimp only [CurvePubKeyResultOwn]
      ir_exists pad7; ir_exists tail24; ir_pure_left ⟨_, hpad7, htail24⟩
      ir_sep_rw [show ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 0#64) =
          (ptsToU8 (ab 0 + 88#64) .full 0#8 ∗ ptsToU8 (ab 0 + 89#64) .full 0#8 ∗ ptsTo (ab 0 + 90#64) .full (List.replicate 6 0#8)) by
        rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by bv_omega,
            show leBytes64 0#64 = [0#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]; unfold ptsToU8
        rw [ptsTo_append (by decide), ptsTo_append (by decide)]
        simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]]
      ir_steps; ir_branch hb; · exfalso; revert hb; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_25
      ir_branch hb2; · exfalso; revert hb2; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_26
      ir_branch hb3; · exfalso; revert hb3; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_27; ir_blk protoIdentityKeyPairTryFrom_ir_48
      ir_sep_apply (vecBufOwn_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
      ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 1#64 = ab 0 + 81#64) hpad7)
      ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 16#64 = ab 0 + 96#64) htail24)
      ir_sep_apply (ptsTo_to_uninit (q := ab 0 + 90#64) rfl (by decide : (List.replicate 6 (0#8)).length = 6))
      ir_alloca_reclaim (ab 0), 128
      have herr : tryFromIdentityKeyPair bs = .error .noKeyTypeIdentifier := by
        unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hnk]; rfl
      exact IRReaches.conseq (by sep_cancel)
        (hb49_spe 7 .noKeyTypeIdentifier 0#64 pubPtr privPtr pubCap privCap pa sa herr
          (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa)
    · -- badKeyType t
      ir_sep_rw [show CurvePubKeyResultOwn (ab 0 + 80#64) .full (PublicKey.deserialize st.publicKey) =
          CurvePubKeyResultOwn (ab 0 + 80#64) .full (.error (.badKeyType t)) by rw [hbt]]
      dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail30; ir_pure_left ⟨_, hpad7, htail30⟩
      ir_sep_rw [show ptsTo (ab 0 + 80#64 + 8#64) .full [1#8, t] =
          (ptsToU8 (ab 0 + 88#64) .full 1#8 ∗ ptsToU8 (ab 0 + 89#64) .full t) by
        rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by bv_omega]; unfold ptsToU8
        rw [show [1#8, t] = [1#8] ++ [t] from rfl, ptsTo_append (by simp), List.length_singleton, BitVec.add_assoc]; rfl]
      ir_steps; ir_branch hb; · exfalso; revert hb; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_25; ir_branch hb2; · exfalso; revert hb2; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_26; ir_branch hb3
      · ir_blk protoIdentityKeyPairTryFrom_ir_46; ir_blk protoIdentityKeyPairTryFrom_ir_48
        ir_sep_apply (vecBufOwn_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
        ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 1#64 = ab 0 + 81#64) hpad7)
        ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 10#64 = ab 0 + 90#64) htail30)
        ir_alloca_reclaim (ab 0), 128
        have herr : tryFromIdentityKeyPair bs = .error (.badKeyType t) := by
          unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbt]; rfl
        rw [show (speTagBaseWord + 9#64) - 1#64 = speTagBaseWord + 8#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 t) &&& 0xff#64 = BitVec.zeroExtend 64 t by generalize t = b; revert b; decide]
        exact IRReaches.conseq (by sep_cancel)
          (hb49_spe 8 (.badKeyType t) (BitVec.zeroExtend 64 t) pubPtr privPtr pubCap privCap pa sa herr
            (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa)
      · exfalso; revert hb3; decide
    · -- badKeyLength n
      ir_sep_rw [show CurvePubKeyResultOwn (ab 0 + 80#64) .full (PublicKey.deserialize st.publicKey) =
          CurvePubKeyResultOwn (ab 0 + 80#64) .full (.error (.badKeyLength n)) by rw [hbl]]
      dsimp only [CurvePubKeyResultOwn]; ir_exists pad7; ir_exists tail16; ir_pure_left ⟨_, hpad7, htail16⟩
      ir_sep_rw [show ptsTo (ab 0 + 80#64 + 8#64) .full (leBytes64 2#64) =
          (ptsToU8 (ab 0 + 88#64) .full 2#8 ∗ ptsToU8 (ab 0 + 89#64) .full 0#8 ∗ ptsTo (ab 0 + 90#64) .full (List.replicate 6 0#8)) by
        rw [show (ab 0 + 80#64) + 8#64 = ab 0 + 88#64 by bv_omega,
            show leBytes64 2#64 = [2#8] ++ [0#8] ++ List.replicate 6 0#8 from rfl]; unfold ptsToU8
        rw [ptsTo_append (by decide), ptsTo_append (by decide)]; simp [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]]
      ir_steps; ir_branch hb; · exfalso; revert hb; decide
      ir_blk protoIdentityKeyPairTryFrom_ir_25; ir_branch hb2
      · ir_blk protoIdentityKeyPairTryFrom_ir_42; ir_branch hb3; · exfalso; revert hb3; decide
        ir_blk protoIdentityKeyPairTryFrom_ir_43; ir_blk protoIdentityKeyPairTryFrom_ir_48
        ir_sep_apply (vecBufOwn_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
        ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 1#64 = ab 0 + 81#64) hpad7)
        ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 24#64 = ab 0 + 104#64) htail16)
        ir_sep_apply (ptsTo_to_uninit (q := ab 0 + 90#64) rfl (by decide : (List.replicate 6 (0#8)).length = 6))
        ir_alloca_reclaim (ab 0), 128
        have herr : tryFromIdentityKeyPair bs = .error (.badKeyLength n) := by
          unfold tryFromIdentityKeyPair decodeIdentityKey; rw [hdec]; dsimp only; rw [hbl]; rfl
        rw [show (BitVec.ofNat 64 n &&& 0xffffffffffffff00#64) ||| (BitVec.ofNat 64 n &&& 0xff#64) = BitVec.ofNat 64 n by
          rw [← BitVec.and_or_distrib_left, show (0xffffffffffffff00#64 : BitVec 64) ||| 0xff#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]]
        exact IRReaches.conseq (by sep_cancel)
          (hb49_spe 9 (.badKeyLength n) (BitVec.ofNat 64 n) pubPtr privPtr pubCap privCap pa sa herr
            (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa)
      · exfalso; revert hb2; decide
    · -- PublicKey.deserialize st.publicKey = .ok pk
      ir_sep_rw [show CurvePubKeyResultOwn (ab 0 + 80#64) .full (PublicKey.deserialize st.publicKey) =
          CurvePubKeyResultOwn (ab 0 + 80#64) .full (.ok pk) by rw [hpk]]
      dsimp only [CurvePubKeyResultOwn, PublicKeyAt]
      ir_exists pad7; ir_pure_left ⟨_, hpad7⟩
      have hpk32 : pk.bytes.toList.length = 32 := pk.bytes.toList_length
      ir_sep_rw [ptsTo_split32_pk (ab 0 + 80#64 + 1#64) pk.bytes.toList hpk32]
      ir_steps; ir_branch hb
      · -- B28: load pk parts, test privLen == 32
        ir_alloca_split (ab 0), [1, 7, 4, 2, 66]
        ir_blk protoIdentityKeyPairTryFrom_ir_28
        by_cases hp32 : st.privateKey.length = 32
        · ir_branch hb32
          · exfalso; simp [hp32] at hb32
          · -- B29 + B30: write pk + clamped priv to sretPtr, free pub & priv -> B53
            ir_sep_rw [show VecBufOwn m.Block privPtr privCap st.privateKey =
              (ptsTo privPtr .full st.privateKey ∗
                (if privCap = 0 then emp else ptsToUninit (privPtr + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ m.Block privPtr privCap)) from rfl]
            ir_sep_rw [ptsTo_split32_priv privPtr st.privateKey hp32]
            ir_alloca_split sretPtr, [1, 8, 1, 4, 2, 16, 1, 1, 4, 4, 4, 2, 16, 1, 7]
            ir_materialize_uninit (sretPtr + 65#64), pad7Out, hpad7Out
            ir_blk protoIdentityKeyPairTryFrom_ir_29
            ir_sep_rw [← ptsTo_split32_priv privPtr st.privateKey hp32]
            ir_sep_rw [show (ptsTo privPtr .full st.privateKey ∗
                (if privCap = 0 then emp else ptsToUninit (privPtr + BitVec.ofNat 64 st.privateKey.length) (privCap - st.privateKey.length) ∗ m.Block privPtr privCap)) =
              VecBufOwn m.Block privPtr privCap st.privateKey from rfl]
            ir_sep_apply (vecBufOwn_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
            ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 33#64 = ab 0 + 113#64) hpad7)
            ir_alloca_reclaim (ab 0), 128
            ir_blk protoIdentityKeyPairTryFrom_ir_30
            have ht8_64 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) = b := by revert b; decide
            have ht8_32 (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 32 (BitVec.truncate 8 (BitVec.zeroExtend 32 b))) = b := by revert b; decide
            have ht16_32 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 w) = w := by bv_omega
            have ht16_32_2 (w : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 32 (BitVec.truncate 16 (BitVec.zeroExtend 32 w))) = w := by bv_omega
            have hbfm (b : BitVec 8) : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
                (evalBitfield RegWidth.W32 BitfieldOp.BFM (BitVec.zeroExtend 64 64#32)
                  (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b)) 0 5))) = (b &&& 0x7f#8) ||| 0x40#8 := by revert b; decide
            rw [ht8_64, ht8_32, ht16_32_2, ht16_32, clamp_lo_trunc, hbfm, show BitVec.truncate 8 (0#32 : BitVec 32) = 0#8 from rfl]
            let skVec : List.Vector (BitVec 8) 32 := ⟨st.privateKey, hp32⟩
            have hok_eq : tryFromIdentityKeyPair bs = .ok (⟨pk⟩, ⟨CryptoGames.Ratchet.clampScalar skVec⟩) := by
              unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey
              rw [hdec]; dsimp only; rw [hpk]; simp only [hp32, ↓reduceDIte]; rfl
            have hpk_join : (ptsToU64 (sretPtr + 1#64) .full (word64OfBytesLE pk.bytes.toList 0) ∗
                ptsToU8 (sretPtr + 9#64) .full (pk.bytes.toList[8]'(by omega)) ∗ ptsToU32 (sretPtr + 10#64) .full (word32OfBytesLE pk.bytes.toList 9) ∗
                ptsToU16 (sretPtr + 14#64) .full (word16OfBytesLE pk.bytes.toList 13) ∗ ptsToU64 (sretPtr + 16#64) .full (word64OfBytesLE pk.bytes.toList 15) ∗
                ptsToU64 (sretPtr + 24#64) .full (word64OfBytesLE pk.bytes.toList 23) ∗ ptsToU8 (sretPtr + 32#64) .full (pk.bytes.toList[31]'(by omega))) =
                ptsTo (sretPtr + 1#64) .full pk.bytes.toList := by
              rw [ptsTo_split32_pk (sretPtr + 1#64) pk.bytes.toList hpk32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hsk_join : (ptsToU8 (sretPtr + 33#64) .full (st.privateKey[0]'(by omega) &&& 0xf8#8) ∗
                ptsToU32 (sretPtr + 34#64) .full (word32OfBytesLE st.privateKey 1) ∗ ptsToU32 (sretPtr + 38#64) .full (word32OfBytesLE st.privateKey 5) ∗
                ptsToU32 (sretPtr + 42#64) .full (word32OfBytesLE st.privateKey 9) ∗ ptsToU16 (sretPtr + 46#64) .full (word16OfBytesLE st.privateKey 13) ∗
                ptsToU128 (sretPtr + 48#64) .full (word128OfBytesLE st.privateKey 15) ∗
                ptsToU8 (sretPtr + 64#64) .full ((st.privateKey[31]'(by omega) &&& 0x7f#8) ||| 0x40#8)) =
                ptsTo (sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList := by
              rw [← ptsTo_join32_clamped (sretPtr + 33#64) st.privateKey hp32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hres_ok : (ptsToU8 sretPtr .full 0#8 ∗ ptsTo (sretPtr + 1#64) .full pk.bytes.toList ∗
                ptsTo (sretPtr + 33#64) .full (CryptoGames.Ratchet.clampScalar skVec).toList ∗ ptsTo (sretPtr + 65#64) .full pad7Out) ⊢
                IdentityKeyPairResultOwn m.Block sretPtr (tryFromIdentityKeyPair bs) := by
              rw [hok_eq]; unfold IdentityKeyPairResultOwn IdentityKeyPairAt IdentityKeyAt PublicKeyAt PrivateKeyAt
              refine Entails.trans ?_ (sepExists_intro _ pad7Out); refine pure_sepConj_intro_left ⟨hsret_bd, hpad7Out⟩ ?_
              rw [show (sretPtr + 1#64) + 32#64 = sretPtr + 33#64 by bv_omega]
              refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left (by bv_omega)
                (AtomSep.sepConj_mono (pure_sepConj_intro_left (by bv_omega) Entails.rfl) (pure_sepConj_intro_left (by bv_omega) Entails.rfl)))))
              sep_perm
            by_cases hcb : pubCap = 0
            · subst hcb; simp only [↓reduceIte]; ir_branch hbpub
              · exfalso; simp at hbpub
              · ir_blk protoIdentityKeyPairTryFrom_ir_31
                exact IRReaches.conseq (by sep_rw [Entails.of_eq hpk_join, Entails.of_eq hsk_join, hres_ok]; sep_cancel)
                  (hb51_free privPtr privCap pa sa hcPriv hpPriv hpa hsa)
            · simp only [hcb, ↓reduceIte]; ir_branch hbpub
              · exact IRReaches.conseq (by sep_rw [Entails.of_eq hpk_join, Entails.of_eq hsk_join, hres_ok]; sep_cancel)
                  (hb50_free pubPtr privPtr pubCap privCap pa sa hcPub hpPub hcPriv hpPriv hpa hsa)
              · exfalso; exact hcb ((ofNat64_eq_zero_iff (by omega)).mp (by simpa [bne_iff_ne] using hbpub))
        · -- privLen ≠ 32 -> B49 (.error (.badKeyLength st.privateKey.length))
          have hne32 : BitVec.ofNat 64 st.privateKey.length ≠ 32#64 := by
            intro heq; have ht := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact hp32 ht
          ir_branch hb32
          · ir_sep_apply (vecBufOwn_clear m.Block privPtr privCap st.privateKey hlePriv hbdPriv)
            ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 33#64 = ab 0 + 113#64) hpad7)
            ir_alloca_reclaim (ab 0), 128
            have herr : tryFromIdentityKeyPair bs = .error (.badKeyLength st.privateKey.length) := by
              unfold tryFromIdentityKeyPair decodeIdentityKey deserializePrivateKey; rw [hdec]; dsimp only; rw [hpk]; simp [hp32]; rfl
            exact IRReaches.conseq (by sep_cancel)
              (hb49_spe 9 (.badKeyLength st.privateKey.length) (BitVec.ofNat 64 st.privateKey.length) pubPtr privPtr pubCap privCap pa sa herr
                (by decide) (by decide) (fun _ h => h) hcPub hpPub hcPriv hpPriv hpa hsa)
          · exfalso; simp [hne32] at hb32
      · exfalso; revert hb; decide
  -- Main protobuf decode loop at B4 by strong induction on curBs.length
  have hb4_loop :
      ∀ (curLen : Nat) (curBs : List (BitVec 8)) (st : IdentityKeyPairStructure) (pa sa : Nat),
        curBs.length = curLen → 1 ≤ curBs.length → curBs.length ≤ bs.length →
        curBs = bs.drop (bs.length - curBs.length) →
        IdentityKeyPairStructure.decode bs =
          decodeFieldsLoop IdentityKeyPairStructure.mergeField curBs.length st curBs →
        physMin + prostLoopPhys curBs.length ≤ pa → slotsMin + prostLoopSlots curBs.length ≤ sa →
        IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 4
          [.i64 (ab 0 + 16#64), .i64 (BitVec.ofNat 64 curBs.length), .i64 (ab 0 + 24#64),
           .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
          (ptsToUninit (ab 0) 16 ∗
            ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - curBs.length)) curBs ∗
            RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
            RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗
            ptsToUninit (ab 0 + 80#64) 48 ∗ ptsToUninit sretPtr 72 ∗
            ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa) (tailPost := tailGoal) := by
    intro curLen
    induction curLen using Nat.strongRecOn with
    | ind curLen ih =>
      intro curBs st pa sa hclen hpos hle hd_cur hinv hpa hsa
      subst hclen
      -- Continuation at B3 (after merging a field, check remaining cursor length)
      have hb3_cont : ∀ (st' : IdentityKeyPairStructure) (nextBs : List (BitVec 8)) (pa' sa' : Nat),
          nextBs.length < curBs.length → nextBs.length ≤ bs.length →
          nextBs = bs.drop (bs.length - nextBs.length) →
          IdentityKeyPairStructure.decode bs =
            decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st' nextBs →
          physMin + prostLoopPhys nextBs.length ≤ pa' → slotsMin + prostLoopSlots nextBs.length ≤ sa' →
          IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 3
            [.i64 (speTagBaseWord + 9#64), .i64 sretPtr]
            (ptsToUninit (ab 0) 16 ∗
              ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs ∗
              RustVecU8Own m.Block (ab 0 + 32#64) .full st'.publicKey ∗
              RustVecU8Own m.Block (ab 0 + 56#64) .full st'.privateKey ∗
              ptsToUninit (ab 0 + 80#64) 48 ∗ ptsToUninit sretPtr 72 ∗
              ptsTo slicePtr dqSlice bs ∗ m.Heap pa' sa') (tailPost := tailGoal) := by
        intro st' nextBs pa' sa' hlt hle' hd' hinv' hpa' hsa'
        unfold ProstBufCursorOwn; ir_pure_left ⟨hc168, hc32, hcur_bd⟩
        ir_blk protoIdentityKeyPairTryFrom_ir_3
        by_cases hne : nextBs.length = 0
        · rw [hne]; ir_branch hb
          · -- B44 -> B45 -> B24 (loop done!)
            have hnil : nextBs = [] := List.eq_nil_of_length_eq_zero hne
            have hdec : IdentityKeyPairStructure.decode bs = some st' := by
              rw [hinv', hnil]; unfold decodeFieldsLoop; rfl
            unfold RustVecU8Own
            ir_exists pubCap; ir_exists pubPtr; ir_pure_left ⟨_, hlePub, hcPub, hpPub, hbdPub⟩
            ir_exists privCap; ir_exists privPtr; ir_pure_left ⟨_, hlePriv, hcPriv, hpPriv, hbdPriv⟩
            rw [show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 by bv_omega,
                show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by bv_omega,
                show (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 by bv_omega,
                show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 by bv_omega]
            ir_blk protoIdentityKeyPairTryFrom_ir_44
            have hcmn : (BitVec.ofNat 64 pubCap + 1#64 == 0#64) = false := by
              rw [Bool.eq_false_iff]; intro heq
              have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pubCap < 2 ^ 64)] at ht
              have : (1#64 : BitVec 64).toNat = 1 := rfl
              have : (0#64 : BitVec 64).toNat = 0 := rfl
              omega
            ir_branch hbniche
            · exfalso; simp [hcmn] at hbniche
            · ir_blk protoIdentityKeyPairTryFrom_ir_45
              ir_sep_apply (vecBufOwn_of_rustVec m.Block pubPtr pubCap st'.publicKey hlePub)
              ir_sep_apply (vecBufOwn_of_rustVec m.Block privPtr privCap st'.privateKey hlePriv)
              ir_alloca_reclaim (ab 0), 128
              ir_alloca_reclaim (ab 1), 8
              exact IRReaches.conseq (by sep_cancel)
                (hb24_val pubPtr privPtr pubCap privCap pa' sa' st' hdec
                  hlePub hcPub hpPub hbdPub hlePriv hcPriv hpPriv hbdPriv (by omega) (by omega))
          · exfalso; simp at hb
        · have hne_bv : (BitVec.ofNat 64 nextBs.length == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro hz; exact hne ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hz)
          ir_branch hb
          · exfalso; rw [hne_bv] at hb; cases hb
          · have hpack : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
                ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) ∗
                ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 nextBs.length)) ⊢
                ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - nextBs.length)) nextBs :=
              pure_sepConj_intro_left ⟨hc168, hc32, hcur_bd⟩ Entails.rfl
            rw [show (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 by bv_omega]
            exact IRReaches.conseq (by sep_rw [hpack]; sep_cancel)
              (ih nextBs.length hlt nextBs st' pa' sa' rfl (by omega) hle' hd' hinv' hpa' hsa')
      -- Key dispatch at B12 given decoded key and remaining bytes `rest`
      have hb12_disp : ∀ (key : BitVec 64) (rest : List (BitVec 8)) (pa1 sa1 : Nat),
          rest.length + 1 ≤ curBs.length → rest = bs.drop (bs.length - rest.length) →
          decodeVarint curBs = some (key, rest) →
          physMin + prostLoopPhys curBs.length ≤ pa1 →
          slotsMin + prostLoopSlots curBs.length ≤ sa1 →
          IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 12
            [.i64 key, .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
            (ptsToUninit (ab 0) 16 ∗
              ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest ∗
              RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
              RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗
              ptsToUninit (ab 0 + 80#64) 48 ∗ ptsToUninit sretPtr 72 ∗
              ptsTo slicePtr dqSlice bs ∗ m.Heap pa1 sa1) (tailPost := tailGoal) := by
        intro key rest pa1 sa1 hrest_lt hd_rest hdec_v hpa1 hsa1
        have hpa_from : 2200000 ≤ pa1 := by unfold prostLoopPhys at hpa1; omega
        have hsa_from : 36 ≤ sa1 := by unfold prostLoopSlots at hsa1; omega
        have hpa_min_f : physMin ≤ pa1 - 2200000 := by unfold prostLoopPhys at hpa1; omega
        have hsa_min_f : slotsMin ≤ sa1 - 36 := by unfold prostLoopSlots at hsa1; omega
        -- Helper to discard cursor before error paths
        have hcur_forget : ∀ (p : BitVec 64) (xs : List (BitVec 8)),
            ProstBufCursorOwn (ab 1) (ab 0 + 16#64) p xs ⊢
              |==> (ptsToUninit (ab 1) 8 ∗ ptsToUninit (ab 0 + 16#64) 16) := by
          intro p xs; unfold ProstBufCursorOwn; refine pure_sepConj_elim_left fun _ => ?_
          have h1 := ptsTo_uninit_of_full (ab 1) (leBytes64 (ab 0 + 16#64))
          have h2 := ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 p)
          have h3 := ptsTo_uninit_of_full (ab 0 + 16#64 + 8#64) (leBytes64 (BitVec.ofNat 64 xs.length))
          have hm : (ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 16#64 + 8#64) 8) ⊢
              ptsToUninit (ab 0 + 16#64) 16 :=
            Entails.of_eq (ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 8) (by decide)).symm
          have h23 : (ptsToU64 (ab 0 + 16#64) .full p ∗ ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 xs.length)) ⊢
              |==> ptsToUninit (ab 0 + 16#64) 16 :=
            Entails.trans (AtomSep.sepConj_mono h2 h3) (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono hm))
          exact Entails.trans (AtomSep.sepConj_mono h1 h23) (AtomSep.bupd_sepConj _ _)
        have hnone_of_dk : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none →
            IdentityKeyPairStructure.decode bs = none := by
          intro hfail
          rw [hinv]; cases hc : curBs.length with
          | zero => omega
          | succ n =>
            unfold decodeFieldsLoop
            cases hcb : curBs with
            | nil => simp [hcb] at hc
            | cons _ _ => simp [hcb] at hfail ⊢; rw [hfail]
        have hnone_of_mf : ∀ (tag : Nat) (wt : WireType),
            CryptoVerification.LibsignalProtoCodec.decodeKey curBs = some ((tag, wt), rest) →
            IdentityKeyPairStructure.mergeField st tag wt rest = none →
            IdentityKeyPairStructure.decode bs = none := by
          intro tag wt hdk hfail
          rw [hinv]; cases hc : curBs.length with
          | zero => omega
          | succ n =>
            unfold decodeFieldsLoop
            cases hcb : curBs with
            | nil => simp [hcb] at hc
            | cons _ _ => simp only [hcb] at hdk ⊢; simp only [hdk, hfail]
        have h16_16 : (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16) = ptsToUninit (ab 0) 32 :=
          (ptsToUninit_add (addr := ab 0) (m := 16) (n := 16) (by decide)).symm
        ir_blk protoIdentityKeyPairTryFrom_ir_12
        by_cases hhi : key >>> 32 = 0#64
        · ir_branch hb_hi
          · exfalso; simp [hhi] at hb_hi
          · -- key < 2^32 -> B13: check wire type (key &&& 7 < 6)
            have hkey_lt32 : key.toNat < 2 ^ 32 := by
              have h := congrArg BitVec.toNat hhi
              simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
              change key.toNat / 2 ^ 32 = 0 at h; omega
            ir_blk protoIdentityKeyPairTryFrom_ir_13
            by_cases hwt6 : (key &&& 7#64).toNat < 6
            · ir_branch hb_wt
              · exfalso
                rw [VDec.IR.subPState_c_eq_decide, decide_eq_true_eq] at hb_wt
                have : (6#64 : BitVec 64).toNat = 6 := rfl
                omega
              · -- Valid wire type wt -> B14: check tag != 0
                have hwt_ex : ∃ wt : WireType, WireType.ofNat? (key &&& 7#64).toNat = some wt ∧
                    (key &&& 7#64) = BitVec.ofNat 64 wt.toNat := by
                  have hlt : (key &&& 7#64).toNat < 6 := hwt6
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
                ir_blk protoIdentityKeyPairTryFrom_ir_14
                set tag32 := (key.truncate 32) >>> 3
                have htag_toNat : tag32.toNat = key.toNat / 8 := by
                  dsimp only [tag32]
                  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
                    Nat.mod_eq_of_lt hkey_lt32, Nat.shiftRight_eq_div_pow]
                by_cases htag0 : tag32 = 0#32
                · ir_branch hb_t0
                  · -- B34 -> B35 (tag == 0 -> DecodeError::from 5)
                    have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
                      unfold CryptoVerification.LibsignalProtoCodec.decodeKey
                      rw [hdec_v]; dsimp only
                      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
                      have hz : key.toNat / 8 = 0 := by rw [← htag_toNat, htag0]; rfl
                      simp [hz]
                    ir_sep_apply (hcur_forget (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest)
                    ir_sep_rw [h16_16]
                    ir_alloca_split (ab 0 + 80#64), [8, 40]
                    ir_materialize_uninit (ab 0 + 88#64), pad40, hpad40
                    ir_blk protoIdentityKeyPairTryFrom_ir_34
                    rw [show (speTagBaseWord + 9#64) - 4#64 = speTagBaseWord + BitVec.ofNat 64 5 from rfl]
                    exact IRReaches.conseq (by sep_cancel)
                      (hb35_from 5 pad40 st pa1 sa1 (hnone_of_dk hdk_none) (by decide) hpad40
                        hpa_from hsa_from hpa_min_f hsa_min_f)
                  · exfalso; simp [htag0] at hb_t0
                · ir_branch hb_t0
                  · exfalso; simp [htag0] at hb_t0
                  · -- Nonzero tag -> B15 (check tag == 2: private_key)
                    have htag_pos : 0 < key.toNat / 8 := by
                      by_contra hz
                      apply htag0; apply BitVec.eq_of_toNat_eq
                      rw [htag_toNat]; change key.toNat / 8 = 0; omega
                    have hdk_some : CryptoVerification.LibsignalProtoCodec.decodeKey curBs =
                        some ((key.toNat / 8, wt), rest) := by
                      unfold CryptoVerification.LibsignalProtoCodec.decodeKey
                      rw [hdec_v]; dsimp only
                      rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwt_of]
                      simp [show ¬(key.toNat / 8 < 1) by omega]
                    ir_blk protoIdentityKeyPairTryFrom_ir_15
                    rw [tag_ze64_trunc32 tag32]
                    by_cases htag2 : tag32 = 2#32
                    · -- Tag 2: private_key -> B2
                      ir_branch hb_t2
                      · ir_blk protoIdentityKeyPairTryFrom_ir_2
                        have hbm_phys := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hbs_cap; omega)
                        have hsub_pa : 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ pa1 := by
                          unfold prostLoopPhys at hpa1; omega
                        have hsub_sa : 72 ≤ sa1 := by unfold prostLoopSlots at hsa1; omega
                        rw [hwt_eq, show BitVec.ofInt 64 56 = 56#64 from rfl]
                        ir_sep_rw [ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                        ir_call (prostBytesMergeVecSpec m wt (ab 0 + 56#64) (ab 1) (ab 0 + 16#64)
                          (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice st.privateKey rest pa1 sa1) with bmRet
                        swap; · exact ⟨wt_ofNat64_trunc8 wt, rfl, rfl, by unfold FILE_CAP at hbs_cap; omega, hbm_phys.2, hsub_pa, hsub_sa⟩
                        cases hmb : mergeBytes wt rest with
                        | none =>
                          dsimp only
                          ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa_err, hsa_err⟩
                          ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                          ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block bmRet)
                          ir_pure_left hbm_nz
                          ir_steps; ir_branch hb_err
                          · -- B56 -> B57 -> B37
                            have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                              have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                              rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                            ir_alloca_reclaim (ab 1), 8
                            ir_sep_rw [h16_16]
                            ir_alloca_split (ab 0 + 80#64), [8, 40]
                            ir_blk protoIdentityKeyPairTryFrom_ir_56
                            have hpa2 : 2200000 ≤ pa2 ∧ physMin ≤ pa2 - 2200000 := by
                              have := hbm_phys.1; unfold prostLoopPhys at hpa1; omega
                            exact IRReaches.conseq (by sep_cancel)
                              (hb57_push bmRet _ _ 11#64 st pa2 sa2
                                (hnone_of_mf (key.toNat / 8) wt hdk_some hfail)
                                hpa2.1
                                (by unfold prostLoopSlots at hsa1; omega)
                                hpa2.2
                                (by unfold prostLoopSlots at hsa1; omega))
                          · exfalso; exact hbm_nz (by simpa [bne_iff_ne] using hb_err)
                        | some val =>
                          dsimp only
                          rcases val with ⟨v', nextBs⟩
                          ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hbm_z, hpa_ok, hsa_ok⟩
                          ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                          have hnext_suf := mergeBytes_some_suffix hmb
                          have hnext_lt : nextBs.length < curBs.length := by omega
                          have hd_next : nextBs = bs.drop (bs.length - nextBs.length) :=
                            (drop_chain (by omega) hd_rest (by omega) hnext_suf.2.2).2
                          have hinv_next : IdentityKeyPairStructure.decode bs =
                              decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with privateKey := v' } nextBs := by
                            have h2 : key.toNat / 8 = 2 := by rw [← htag_toNat, htag2]; rfl
                            have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                                some ({ st with privateKey := v' }, nextBs) := by
                              rw [h2]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                            rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                          ir_steps; ir_branch hb_err
                          · exfalso; simp [hbm_z] at hb_err
                          · rw [cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by omega) (by omega)]
                            exact IRReaches.conseq (by sep_cancel)
                              (hb3_cont { st with privateKey := v' } nextBs pa2 sa2
                                hnext_lt (by omega) hd_next hinv_next
                                (by have h1 := hbm_phys.1; have h2 := hnext_suf.2.1
                                    have h3 := prostLoopPhys_step2 (n := nextBs.length) (m := curBs.length) (by omega)
                                    exact Nat.le_trans (by omega) hpa_ok)
                                (by have := hnext_suf.2.1; unfold prostLoopSlots at hsa1 ⊢; omega))
                      · exfalso; simp [htag2] at hb_t2
                    · -- tag ≠ 2 -> B16 (check tag == 1: public_key vs skip_field)
                      ir_branch hb_t2
                      · exfalso; simp [htag2] at hb_t2
                      · ir_blk protoIdentityKeyPairTryFrom_ir_16
                        rw [tag_ze64_trunc32 tag32]
                        by_cases htag1 : tag32 = 1#32
                        · -- Tag 1: public_key -> B17
                          ir_branch hb_t1
                          · exfalso; simp [htag1] at hb_t1
                          · ir_blk protoIdentityKeyPairTryFrom_ir_17
                            have hbm_phys := prostBytesMergeStepPhys_le (n := rest.length) (by unfold FILE_CAP at hbs_cap; omega)
                            have hsub_pa : 2 * bytesMergeStepPhys (Nat.max 72 (2 * rest.length)) ≤ pa1 := by
                              unfold prostLoopPhys at hpa1; omega
                            have hsub_sa : 72 ≤ sa1 := by unfold prostLoopSlots at hsa1; omega
                            rw [hwt_eq, show BitVec.ofInt 64 32 = 32#64 from rfl]
                            ir_sep_rw [ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                            ir_call (prostBytesMergeVecSpec m wt (ab 0 + 32#64) (ab 1) (ab 0 + 16#64)
                              (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice st.publicKey rest pa1 sa1) with bmRet
                            swap; · exact ⟨wt_ofNat64_trunc8 wt, rfl, rfl, by unfold FILE_CAP at hbs_cap; omega, hbm_phys.2, hsub_pa, hsub_sa⟩
                            cases hmb : mergeBytes wt rest with
                            | none =>
                              dsimp only
                              ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hpa_err, hsa_err⟩
                              ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                              ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block bmRet)
                              ir_pure_left hbm_nz
                              ir_steps; ir_branch hb_err
                              · exfalso; exact hbm_nz (by simpa [bne_iff_ne] using hb_err)
                              · ir_blk protoIdentityKeyPairTryFrom_ir_18
                                have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                                  have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                                  rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                                ir_alloca_reclaim (ab 1), 8
                                ir_sep_rw [h16_16]
                                ir_alloca_split (ab 0 + 80#64), [8, 40]
                                ir_blk protoIdentityKeyPairTryFrom_ir_55
                                have hpa2 : 2200000 ≤ pa2 ∧ physMin ≤ pa2 - 2200000 := by
                                  have := hbm_phys.1; unfold prostLoopPhys at hpa1; omega
                                exact IRReaches.conseq (by sep_cancel)
                                  (hb57_push bmRet _ _ 10#64 st pa2 sa2
                                    (hnone_of_mf (key.toNat / 8) wt hdk_some hfail)
                                    hpa2.1
                                    (by unfold prostLoopSlots at hsa1; omega)
                                    hpa2.2
                                    (by unfold prostLoopSlots at hsa1; omega))
                            | some val =>
                              dsimp only
                              rcases val with ⟨v', nextBs⟩
                              ir_exists pa2; ir_exists sa2; ir_pure_left ⟨hbm_z, hpa_ok, hsa_ok⟩
                              ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                              have hnext_suf := mergeBytes_some_suffix hmb
                              have hnext_lt : nextBs.length < curBs.length := by omega
                              have hd_next : nextBs = bs.drop (bs.length - nextBs.length) :=
                                (drop_chain (by omega) hd_rest (by omega) hnext_suf.2.2).2
                              have hinv_next : IdentityKeyPairStructure.decode bs =
                                  decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length { st with publicKey := v' } nextBs := by
                                have h1 : key.toNat / 8 = 1 := by rw [← htag_toNat, htag1]; rfl
                                have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                                    some ({ st with publicKey := v' }, nextBs) := by
                                  rw [h1]; unfold IdentityKeyPairStructure.mergeField; simp [hmb]
                                rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                              ir_steps; ir_branch hb_err
                              · rw [cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by omega) (by omega)]
                                exact IRReaches.conseq (by sep_cancel)
                                  (hb3_cont { st with publicKey := v' } nextBs pa2 sa2
                                    hnext_lt (by omega) hd_next hinv_next
                                    (by have h1 := hbm_phys.1; have h2 := hnext_suf.2.1
                                        have h3 := prostLoopPhys_step2 (n := nextBs.length) (m := curBs.length) (by omega)
                                        exact Nat.le_trans (by omega) hpa_ok)
                                    (by have := hnext_suf.2.1; unfold prostLoopSlots at hsa1 ⊢; omega))
                              · exfalso; simp [hbm_z] at hb_err
                        · -- Unknown tag -> B19 (`skip_field`)
                          ir_branch hb_t1
                          · ir_blk protoIdentityKeyPairTryFrom_ir_19
                            have hc72 := prostCost72_bounds
                            rw [hwt_eq, show BitVec.zeroExtend 64 100#32 = 100#64 from rfl]
                            ir_sep_rw [ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                            ir_call (prostSkipFieldSpec m.Heap m.Block wt tag32 recursionLimit (ab 1) (ab 0 + 16#64)
                              (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) dqSlice rest pa1 sa1 m.mallocStackNeed) with skRet
                            swap; · exact ⟨wt_ofNat64_trunc8 wt, tag_ze64_trunc32 tag32, rfl, rfl, by decide,
                              by unfold FILE_CAP at hbs_cap; omega,
                              by unfold prostLoopPhys at hpa1; omega, by unfold prostLoopSlots at hsa1; omega⟩
                            have hne1 : key.toNat / 8 ≠ 1 := fun h => htag1 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                            have hne2 : key.toNat / 8 ≠ 2 := fun h => htag2 (BitVec.eq_of_toNat_eq (by rw [htag_toNat, h]; rfl))
                            cases hsk : skipField (2 * rest.length + 2) recursionLimit tag32.toNat wt rest with
                            | none =>
                              dsimp only
                              ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                              ir_sep_apply (prostDecodeErr0Own_peek_nz m.Block skRet)
                              ir_pure_left hsk_nz
                              ir_steps; ir_branch hb_err
                              · exfalso; exact hsk_nz (by simpa [bne_iff_ne] using hb_err)
                              · ir_blk protoIdentityKeyPairTryFrom_ir_20; ir_blk protoIdentityKeyPairTryFrom_ir_36
                                have hfail : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest = none := by
                                  unfold IdentityKeyPairStructure.mergeField skipUnknown
                                  split
                                  · exfalso; exact hne1 ‹_›
                                  · exfalso; exact hne2 ‹_›
                                  · rw [← htag_toNat, hsk]; rfl
                                ir_sep_apply (prostDecodeErr0Own_to_box4 m.Block skRet)
                                ir_alloca_reclaim (ab 1), 8
                                ir_sep_rw [h16_16]
                                exact IRReaches.conseq (by sep_cancel)
                                  (hb37_err skRet st (pa1 - mallocPhysCost 72) (sa1 - mallocSlotsCost 72)
                                    (hnone_of_mf (key.toNat / 8) wt hdk_some hfail)
                                    (by unfold prostLoopPhys at hpa1; omega) (by unfold prostLoopSlots at hsa1; omega))
                            | some nextBs =>
                              dsimp only
                              ir_pure_left hsk_z
                              ir_sep_rw [← ptsTo_split_at_drop hs_bd (by omega) hd_rest]
                              have hnext_suf := skipField_some_suffix (2 * rest.length + 2) recursionLimit tag32.toNat wt rest nextBs hsk
                              have hnext_lt : nextBs.length < curBs.length := by omega
                              have hd_next : nextBs = bs.drop (bs.length - nextBs.length) :=
                                (drop_chain (by omega) hd_rest hnext_suf.1 hnext_suf.2).2
                              have hinv_next : IdentityKeyPairStructure.decode bs =
                                  decodeFieldsLoop IdentityKeyPairStructure.mergeField nextBs.length st nextBs := by
                                have hmf : IdentityKeyPairStructure.mergeField st (key.toNat / 8) wt rest =
                                    some (st, nextBs) := by
                                  unfold IdentityKeyPairStructure.mergeField skipUnknown
                                  cases htagv : key.toNat / 8 with
                                  | zero => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                                  | succ m =>
                                    cases m with
                                    | zero => exact absurd htagv hne1
                                    | succ m2 =>
                                      cases m2 with
                                      | zero => exact absurd htagv hne2
                                      | succ _ => rw [← htag_toNat] at htagv; rw [htagv] at hsk; simp [hsk]
                                rw [hinv]; exact idkp_decodeFieldsLoop_step (by omega) hdk_some hmf hnext_lt
                              ir_steps; ir_branch hb_err
                              · rw [cursor_chain_ptr slicePtr (by unfold FILE_CAP at hbs_cap; omega) (by omega) hnext_suf.1]
                                exact IRReaches.conseq (by sep_cancel)
                                  (hb3_cont st nextBs pa1 sa1 hnext_lt (by omega) hd_next hinv_next
                                    (Nat.le_trans (Nat.add_le_add_left (prostLoopPhys_mono (Nat.le_of_lt hnext_lt)) _) hpa1)
                                    (by unfold prostLoopSlots at hsa1 ⊢; omega))
                              · exfalso; simp [hsk_z] at hb_err
                          · exfalso; simp [htag1] at hb_t1
            · -- wire type >= 6 -> B33 -> B35 (DecodeError::from 3)
              ir_branch hb_wt
              · have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
                  unfold CryptoVerification.LibsignalProtoCodec.decodeKey
                  have hmod8 : key.toNat % 8 = (key &&& 7#64).toNat := by
                    rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl,
                      Nat.and_two_pow_sub_one_eq_mod key.toNat 3]
                  have hwn : WireType.ofNat? (key &&& 7#64).toNat = none := by
                    have hlt8 : (key &&& 7#64).toNat < 8 := by
                      rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl]
                      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
                    interval_cases (key &&& 7#64).toNat <;> rfl
                  rw [hdec_v]; dsimp only
                  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), hmod8, hwn]
                ir_sep_apply (hcur_forget (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest)
                ir_sep_rw [h16_16]; ir_alloca_split (ab 0 + 80#64), [8, 8, 32]
                ir_materialize_uninit (ab 0 + 96#64), pad32, hpad32
                ir_blk protoIdentityKeyPairTryFrom_ir_33
                rw [show (0x8000000000000003#64 : BitVec 64) = speTagBaseWord + BitVec.ofNat 64 3 from rfl]
                ir_sep_rw [ptsToU64_join (p := ab 0 + 88#64) (q := ab 0 + 96#64) pad32 (by bv_omega) (by omega)]
                exact IRReaches.conseq (by sep_cancel)
                  (hb35_from 3 (leBytes64 (key &&& 7#64) ++ pad32) st pa1 sa1 (hnone_of_dk hdk_none)
                    (by decide) (by simp [hpad32]) hpa_from hsa_from hpa_min_f hsa_min_f)
              · exfalso; rw [VDec.IR.subPState_c_eq_decide, decide_eq_false_iff_not] at hb_wt
                have : (6#64 : BitVec 64).toNat = 6 := rfl; omega
        · -- key >= 2^32 -> B32 -> B35 (DecodeError::from 4)
          ir_branch hb_hi
          · have hdk_none : CryptoVerification.LibsignalProtoCodec.decodeKey curBs = none := by
              unfold CryptoVerification.LibsignalProtoCodec.decodeKey
              have hge : 2 ^ 32 ≤ key.toNat := by
                by_contra hlt; apply hhi; apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; change key.toNat / 2 ^ 32 = 0; omega
              rw [hdec_v]; dsimp only; rw [ite_eq_left_iff.mpr (fun h => absurd hge h)]
            ir_sep_apply (hcur_forget (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest)
            ir_sep_rw [h16_16]; ir_alloca_split (ab 0 + 80#64), [8, 8, 32]
            ir_materialize_uninit (ab 0 + 96#64), pad32, hpad32
            ir_blk protoIdentityKeyPairTryFrom_ir_32
            rw [show (speTagBaseWord + 9#64) - 5#64 = speTagBaseWord + BitVec.ofNat 64 4 from rfl]
            ir_sep_rw [ptsToU64_join (p := ab 0 + 88#64) (q := ab 0 + 96#64) pad32 (by bv_omega) (by omega)]
            exact IRReaches.conseq (by sep_cancel)
              (hb35_from 4 (leBytes64 key ++ pad32) st pa1 sa1 (hnone_of_dk hdk_none)
                (by decide) (by simp [hpad32]) hpa_from hsa_from hpa_min_f hsa_min_f)
          · exfalso; simp [hhi] at hb_hi
      -- B4: decode key varint (fast 1-byte vs decode_varint_slice vs decode_varint_slow)
      cases hcb : curBs with
      | nil => simp [hcb] at hpos
      | cons b0 rest0 =>
        have hle_cons : (b0 :: rest0).length ≤ bs.length := by rw [← hcb]; exact hle
        have hd_cons : b0 :: rest0 = bs.drop (bs.length - (b0 :: rest0).length) := by rw [← hcb]; exact hd_cur
        have hcur_ptr_bd : (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)).toNat + (b0 :: rest0).length ≤ 2 ^ 64 := by
          have h := cursor_advance_bound hs_bd (Nat.sub_le bs.length (b0 :: rest0).length)
          rwa [Nat.sub_sub_self hle_cons] at h
        unfold ProstBufCursorOwn; ir_pure_left ⟨hc168, hc32, hcur_bd⟩
        ir_sep_rw [ptsTo_split_at_drop hs_bd hle_cons hd_cons]
        have hcons_split : ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) dqSlice (b0 :: rest0) =
            (ptsToU8 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) dqSlice b0 ∗
             ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length) + 1#64) dqSlice rest0) := by
          unfold ptsToU8; rw [show b0 :: rest0 = [b0] ++ rest0 from rfl,
            ptsTo_append (by simp only [List.length_singleton]; have : (b0 :: rest0).length = rest0.length + 1 := rfl; unfold FILE_CAP at hbs_cap; omega),
            List.length_singleton]
        ir_sep_rw [hcons_split]
        ir_blk protoIdentityKeyPairTryFrom_ir_4
        by_cases hb7 : b0.getLsbD 7 = false
        · -- Fast 1-byte varint -> B5 -> B11 -> B12
          ir_branch hbit
          · exfalso; rw [signExtend64_bit63 b0, hb7] at hbit; cases hbit
          · ir_sep_rw [← hcons_split]
            ir_blk protoIdentityKeyPairTryFrom_ir_5; ir_blk protoIdentityKeyPairTryFrom_ir_11
            ir_sep_rw [← ptsTo_split_at_drop hs_bd hle_cons hd_cons]
            have hse_eq : b0.signExtend 64 = b0.zeroExtend 64 :=
              BitVec.signExtend_eq_setWidth_of_msb_false (by simpa [BitVec.msb_eq_getLsbD_last] using hb7)
            have hdec1 : decodeVarint (b0 :: rest0) = some (b0.zeroExtend 64, rest0) := by
              rw [← hse_eq]; exact decodeVarint_cons_bit7_false hb7
            have hptr_adv : slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length) + 1 =
                slicePtr + BitVec.ofNat 64 (bs.length - rest0.length) := by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              simp only [List.length_cons] at hle_cons ⊢
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold FILE_CAP at hbs_cap; omega
            have hlen_sub : BitVec.ofNat 64 (b0 :: rest0).length - 1 = BitVec.ofNat 64 rest0.length := by
              apply BitVec.eq_of_toNat_eq
              simp only [List.length_cons] at hle_cons ⊢
              simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; unfold FILE_CAP at hbs_cap; omega
            have hd_r0 : rest0 = bs.drop (bs.length - rest0.length) :=
              (drop_chain hle_cons hd_cons (by simp) (by simp)).2
            have hpack : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
                ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - rest0.length)) ∗
                ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 rest0.length)) ⊢
                ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest0.length)) rest0 :=
              pure_sepConj_intro_left ⟨hc168, hc32, by
                have h := cursor_advance_bound hs_bd (Nat.sub_le bs.length rest0.length)
                rwa [Nat.sub_sub_self (by simp [hcb] at hle; omega)] at h⟩ Entails.rfl
            rw [hse_eq, hptr_adv, hlen_sub]
            exact IRReaches.conseq (by sep_rw [hpack]; sep_cancel)
              (hb12_disp (b0.zeroExtend 64) rest0 pa sa (by simp [hcb]) hd_r0 (by simpa [hcb] using hdec1)
                (by omega) (by omega))
        · -- Multi-byte varint (b0.getLsbD 7 = true) -> B6 -> (B8 | B7 -> (B21 | B8))
          have hb7t : b0.getLsbD 7 = true := Bool.eq_true_of_not_eq_false hb7
          -- Shared helper for B8 (`decodeVarintSliceSpec`)
          have hb8_slice : ∀ (hpre_sl : 11 ≤ (b0 :: rest0).length ∨
              ((b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)).getLsbD 7 = false),
              IRReaches protoIdentityKeyPairTryFromIR (idkpCallees m) ab postGoal 8
                [.i64 (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)),
                 .i64 (BitVec.ofNat 64 (b0 :: rest0).length),
                 .i64 (ab 0 + 24#64), .i64 (ab 0 + 16#64),
                 .i64 (speTagBaseWord + 9#64), .i64 sretPtr]
                (ptsToUninit (ab 0) 16 ∗ ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
                  ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) ∗
                  ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length) ∗
                  RustVecU8Own m.Block (ab 0 + 32#64) .full st.publicKey ∗
                  RustVecU8Own m.Block (ab 0 + 56#64) .full st.privateKey ∗
                  ptsToUninit (ab 0 + 80#64) 48 ∗ ptsToUninit sretPtr 72 ∗
                  ptsTo slicePtr dqSlice (bs.take (bs.length - (b0 :: rest0).length)) ∗
                  ptsTo (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) dqSlice (b0 :: rest0) ∗
                  m.Heap pa sa) (tailPost := tailGoal) := by
            intro hpre_sl
            have hc72 := prostCost72_bounds
            ir_alloca_split (ab 0 + 80#64), [24, 24]
            ir_blk protoIdentityKeyPairTryFrom_ir_8
            rw [show BitVec.ofInt 64 80 = 80#64 from rfl]
            ir_call (decodeVarintSliceSpec m.Heap m.Block (ab 0 + 80#64)
              (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) dqSlice (b0 :: rest0)
              pa sa m.mallocStackNeed)
            swap; · exact ⟨rfl, rfl, rfl, ⟨List.cons_ne_nil b0 rest0, hpre_sl⟩, by unfold FILE_CAP at hbs_cap; omega, by bv_omega,
              hcur_ptr_bd, by unfold prostLoopPhys at hpa; omega, by unfold prostLoopSlots at hsa; omega⟩
            cases hdv : decodeVarint (b0 :: rest0) with
            | none =>
              dsimp only
              ir_exists errPtr; ir_exists pad8; ir_pure_left hpad8
              ir_sep_rw [← ptsTo_split_at_drop hs_bd hle_cons hd_cons, ptsToU64_split_u32 (ab 0 + 80#64) 1#32 0#32 1#64 rfl]
              ir_steps; ir_branch hb_dv
              · ir_blk protoIdentityKeyPairTryFrom_ir_54
                have hnone_bs : IdentityKeyPairStructure.decode bs = none := by
                  rw [hinv]; cases hc : curBs.length with
                  | zero => omega
                  | succ n => subst hcb; unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey; simp [hdv]
                ir_sep_apply (prostDecodeErr0Own_to_box4 m.Block errPtr)
                ir_sep_apply (ptsTo_to_uninit (by bv_omega : ab 0 + 80#64 + 16#64 = ab 0 + 96#64) hpad8)
                ir_alloca_reclaim (ab 0 + 80#64), 48; ir_alloca_reclaim (ab 0), 32; ir_alloca_reclaim (ab 1), 8
                exact IRReaches.conseq (by sep_cancel)
                  (hb37_err errPtr st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hnone_bs
                    (by unfold prostLoopPhys at hpa; omega) (by unfold prostLoopSlots at hsa; omega))
              · exfalso; revert hb_dv; decide
            | some vr =>
              dsimp only; rcases vr with ⟨key, rest⟩
              obtain ⟨k, hk1, hkle, hr_drop⟩ := decodeVarintAux_suffix (b0 :: rest0) 0 0#64 key rest hdv
              have hrest_len : rest.length = (b0 :: rest0).length - k := by rw [hr_drop, List.length_drop]
              have hr_suf := suffix_of_drop_k hkle hr_drop
              ir_sep_rw [← ptsTo_split_at_drop hs_bd hle_cons hd_cons, ptsToU64_split_u32 (ab 0 + 80#64) 0#32 0#32 0#64 rfl]
              ir_steps; ir_branch hb_dv
              · exfalso; revert hb_dv; decide
              · ir_blk protoIdentityKeyPairTryFrom_ir_9; ir_branch hb_uf
                · exfalso
                  have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
                  rw [VDec.IR.subPState_c_eq_decide, BitVec.toNat_ofNat (x := (b0 :: rest0).length),
                    BitVec.toNat_ofNat (x := (b0 :: rest0).length - rest.length),
                    Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega)] at hb_uf
                  simp at hb_uf
                · ir_blk protoIdentityKeyPairTryFrom_ir_10; ir_blk protoIdentityKeyPairTryFrom_ir_11
                  ir_alloca_reclaim (ab 0 + 80#64), 48
                  have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
                  have hsub_len : BitVec.ofNat 64 (b0 :: rest0).length - BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) =
                      BitVec.ofNat 64 rest.length := by
                    rw [bv64_ofNat_sub (by omega) hlt64, Nat.sub_sub_self (by omega)]
                  have hptr_adv : slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length) +
                      BitVec.ofNat 64 ((b0 :: rest0).length - rest.length) = slicePtr + BitVec.ofNat 64 (bs.length - rest.length) := by
                    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
                    unfold FILE_CAP at hbs_cap; omega
                  have hd_r : rest = bs.drop (bs.length - rest.length) := (drop_chain hle_cons hd_cons hr_suf.1 hr_suf.2).2
                  have hpack : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
                      ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
                      ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
                      ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest :=
                    pure_sepConj_intro_left ⟨hc168, hc32, by
                      have h := cursor_advance_bound hs_bd (Nat.sub_le bs.length rest.length)
                      rwa [Nat.sub_sub_self (by simp [hcb] at hle; omega)] at h⟩ Entails.rfl
                  rw [hsub_len, hptr_adv]
                  exact IRReaches.conseq (by sep_rw [hpack]; sep_cancel)
                    (hb12_disp key rest pa sa (by rw [hcb]; omega) hd_r (by simpa [hcb] using hdv) (by omega) (by omega))
          ir_branch hbit
          · ir_sep_rw [← hcons_split]
            ir_blk protoIdentityKeyPairTryFrom_ir_6
            have hlt64 : (b0 :: rest0).length < 2 ^ 64 := by unfold FILE_CAP at hbs_cap; omega
            have heq10_iff : (BitVec.ofNat 64 (b0 :: rest0).length == 10#64) = decide ((b0 :: rest0).length = 10) := by
              rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro h; have ht := congrArg BitVec.toNat h
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
              · intro h; rw [h]
            have hc10_eq : (AtomSep.subPState (BitVec.ofNat 64 (b0 :: rest0).length) 10#64).c =
                decide (10 ≤ (b0 :: rest0).length) := by
              rw [VDec.IR.subPState_c_eq_decide, show (10#64 : BitVec 64).toNat = 10 from rfl,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
            by_cases hgt10 : 10 < (b0 :: rest0).length
            · ir_branch hb_gt10
              · exact IRReaches.conseq (by sep_cancel) (hb8_slice (Or.inl (by omega)))
              · exfalso
                rw [hc10_eq, heq10_iff] at hb_gt10
                simp [List.length_cons] at hb_gt10 hgt10; omega
            · ir_branch hb_gt10
              · exfalso
                rw [hc10_eq, heq10_iff] at hb_gt10
                simp [List.length_cons] at hb_gt10 hgt10; omega
              · -- curBs.length ≤ 10 -> B7: inspect last byte
                obtain ⟨pLast, hpLast, hlast_split⟩ := ptsTo_split_last_at_m1
                  (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length))
                  dqSlice (b0 :: rest0) (List.cons_ne_nil b0 rest0)
                  (by unfold FILE_CAP at hbs_cap; omega) hcur_ptr_bd
                ir_sep_rw [hlast_split]
                ir_blk protoIdentityKeyPairTryFrom_ir_7
                set bLast := (b0 :: rest0).getLast (List.cons_ne_nil b0 rest0)
                by_cases hlb7 : bLast.getLsbD 7 = true
                · -- Slow path -> B21 (`decode_varint_slow`)
                  ir_branch hb_lb
                  · ir_sep_rw [← hlast_split]
                    ir_blk protoIdentityKeyPairTryFrom_ir_21
                    have hc72 := prostCost72_bounds
                    ir_sep_rw [show (ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) ∗
                        ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 (b0 :: rest0).length)) =
                        SliceRefOwn (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) (b0 :: rest0).length from rfl]
                    ir_call (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) (ab 1) (ab 0 + 16#64)
                      (slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length)) .full dqSlice (b0 :: rest0)
                      (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
                      (fun kindBs boxPtr => ProstDecodeErrorInnerOwn m.Block boxPtr kindBs 0 [] ∗
                        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))) with r0 r1
                    swap; · exact ⟨by unfold prostLoopPhys at hpa; omega, by unfold prostLoopSlots at hsa; omega⟩
                    dsimp only [DecodeVarintSlowPost, SliceRefOwn]
                    cases hvs : CryptoVerification.LibsignalTripleRatchet.varintSlow (b0 :: rest0) with
                    | none =>
                      dsimp only
                      ir_exists padBs; ir_pure_left ⟨hr0_1, hpadBs⟩
                      ir_sep_rw [← ptsTo_split_at_drop hs_bd hle_cons hd_cons]
                      ir_steps; ir_branch hb_slow
                      · exfalso; simp [hr0_1] at hb_slow
                      · ir_blk protoIdentityKeyPairTryFrom_ir_22
                        have hdv : decodeVarint (b0 :: rest0) = none := decodeVarint_none_of_varintSlow_none hvs
                        have hnone_bs : IdentityKeyPairStructure.decode bs = none := by
                          rw [hinv]; cases hc : curBs.length with
                          | zero => omega
                          | succ n =>
                            subst hcb
                            unfold decodeFieldsLoop CryptoVerification.LibsignalProtoCodec.decodeKey
                            simp [hdv]
                        have hkind : ProstKindNonOwning (leBytes64 invalidVarintKindWord ++ padBs) :=
                          prostKindNonOwning_of_word (k := 1) padBs hpadBs (by decide) rfl
                        ir_sep_apply (prostDecodeErrInner_to_box4 m.Block r1 (c := 0) [] hkind (by decide))
                        ir_alloca_reclaim (ab 0), 32
                        ir_alloca_reclaim (ab 1), 8
                        exact IRReaches.conseq (by sep_cancel)
                          (hb37_err r1 st (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) hnone_bs
                            (by unfold prostLoopPhys at hpa; omega) (by unfold prostLoopSlots at hsa; omega))
                    | some vk =>
                      dsimp only
                      rcases vk with ⟨key, k⟩
                      ir_pure_left ⟨hr0_0, hr1_key⟩
                      ir_sep_rw [← ptsTo_split_at_drop hs_bd hle_cons hd_cons]
                      obtain ⟨hk1, hkle, hdv⟩ := (varintSlow_some_iff (b0 :: rest0) key k).mp hvs
                      set rest := (b0 :: rest0).drop k
                      have hrest_len : rest.length = (b0 :: rest0).length - k := List.length_drop
                      have hr_suf := suffix_of_drop_k hkle (rfl : rest = (b0 :: rest0).drop k)
                      ir_steps; ir_branch hb_slow
                      · have hd_r : rest = bs.drop (bs.length - rest.length) :=
                          (drop_chain hle_cons hd_cons hr_suf.1 hr_suf.2).2
                        have hptr_adv : slicePtr + BitVec.ofNat 64 (bs.length - (b0 :: rest0).length) +
                            BitVec.ofNat 64 k =
                            slicePtr + BitVec.ofNat 64 (bs.length - rest.length) := by
                          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                            Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega),
                            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega),
                            show bs.length - (b0 :: rest0).length + k = bs.length - rest.length by omega,
                            Nat.mod_eq_of_lt (by unfold FILE_CAP at hbs_cap; omega)]
                        have hpack : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
                            ptsToU64 (ab 0 + 16#64) .full (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) ∗
                            ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 rest.length)) ⊢
                            ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - rest.length)) rest :=
                          pure_sepConj_intro_left ⟨hc168, hc32, by
                            have h := cursor_advance_bound hs_bd (Nat.sub_le bs.length rest.length)
                            rwa [Nat.sub_sub_self (by simp [hcb] at hle; omega)] at h⟩ Entails.rfl
                        rw [hr1_key, ← hrest_len, hptr_adv]
                        exact IRReaches.conseq (by sep_rw [hpack]; sep_cancel)
                          (hb12_disp key rest pa sa (by rw [hcb]; omega) hd_r (by simpa [hcb] using hdv)
                            (by omega) (by omega))
                      · exfalso; simp [hr0_0] at hb_slow
                  · exfalso; rw [signExtend32_ze64_bit31 bLast, hlb7] at hb_lb; cases hb_lb
                · have hlb7f : bLast.getLsbD 7 = false := by cases h : bLast.getLsbD 7 <;> simp [h] at hlb7 ⊢
                  ir_branch hb_lb
                  · exfalso; rw [signExtend32_ze64_bit31 bLast, hlb7f] at hb_lb; cases hb_lb
                  · ir_sep_rw [← hlast_split]
                    exact IRReaches.conseq (by sep_cancel) (hb8_slice (Or.inr hlb7f))
          · exfalso; rw [signExtend64_bit63 b0, hb7t] at hbit; cases hbit
  -- Entry B0: initialize empty Vecs & cursor, branch on bs.length == 0
  ir_alloca_split (ab 0), [16, 16, 16, 16, 16, 48]
  dsimp only [vargs]
  ir_blk protoIdentityKeyPairTryFrom_ir_0
  have hspe9 : ((0x9#64 : BitVec 64) &&& 0x0000ffffffffffff#64) ||| 0x8000000000000000#64 =
      speTagBaseWord + 9#64 := rfl
  rw [hspe9]
  by_cases hnil : bs.length = 0
  · have hlen0 : BitVec.ofNat 64 bs.length = 0#64 := by rw [hnil]
    ir_branch hb0
    · -- Empty slice -> B23 -> B24
      have hbs_nil : bs = [] := List.eq_nil_of_length_eq_zero hnil
      have hdec_empty : IdentityKeyPairStructure.decode bs = some IdentityKeyPairStructure.empty := by
        rw [hbs_nil]; unfold IdentityKeyPairStructure.decode decodeFieldsLoop; rfl
      ir_blk protoIdentityKeyPairTryFrom_ir_23
      ir_alloca_reclaim (ab 0), 128
      ir_alloca_reclaim (ab 1), 8
      have he1 := vecBufOwn_of_empty m.Block 1#64
      rw [show BitVec.zeroExtend 64 1#32 = 1#64 from rfl, hlen0]
      exact IRReaches.conseq (by
        change _ ⊢ _ ∗ _ ∗ VecBufOwn m.Block 1#64 0 [] ∗ VecBufOwn m.Block 1#64 0 [] ∗ _ ∗ _ ∗ _
        refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_left _ he1)))
        refine Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
          (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ he1))))
        simp only [AtomSep.emp_sepConj]; sep_cancel)
        (hb24_val 1#64 1#64 0 0 physAvail slotsAvail IdentityKeyPairStructure.empty hdec_empty
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
    · exfalso; simp [hlen0] at hb0
  · ir_branch hb0
    · exfalso
      exact hnil ((ofNat64_eq_zero_iff (by unfold FILE_CAP at hbs_cap; omega)).mp hb0)
    · -- Non-empty slice -> B1 -> B4
      ir_blk protoIdentityKeyPairTryFrom_ir_1
      have hv_empty : ∀ p : BitVec 64, p.toNat + 24 ≤ 2 ^ 64 →
          (ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 ∗ ptsToU64 (p + 16#64) .full 0#64) ⊢
          RustVecU8Own m.Block p .full [] := by
        intro p hp24; unfold RustVecU8Own
        refine Entails.trans ?_ (sepExists_intro _ 0)
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        simp only [↓reduceIte, List.length_nil]
        refine pure_sepConj_intro_left ⟨hp24, by decide, by decide, by decide, by decide⟩ ?_; sep_cancel
      have hv1 := hv_empty (ab 0 + 32#64) (by bv_omega)
      have hv2 : (ptsToU64 (ab 0 + 48#64 + 8#64) .full 0#64 ∗ ptsToU64 (ab 0 + 64#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 64#64 + 8#64) .full 0#64) ⊢ RustVecU8Own m.Block (ab 0 + 56#64) .full [] := by
        rw [show ab 0 + 48#64 + 8#64 = ab 0 + 56#64 by bv_omega,
            show ab 0 + 64#64 = (ab 0 + 56#64) + 8#64 by bv_omega,
            show ((ab 0 + 56#64) + 8#64) + 8#64 = (ab 0 + 56#64) + 16#64 by bv_omega]
        exact hv_empty (ab 0 + 56#64) (by bv_omega)
      rw [show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by bv_omega] at hv1
      have hcur : (ptsToU64 (ab 1) .full (ab 0 + 16#64) ∗
          ptsToU64 (ab 0 + 16#64) .full slicePtr ∗
          ptsToU64 (ab 0 + 16#64 + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
          ProstBufCursorOwn (ab 1) (ab 0 + 16#64) (slicePtr + BitVec.ofNat 64 (bs.length - bs.length)) bs := by
        rw [Nat.sub_self, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact pure_sepConj_intro_left ⟨by bv_omega, by bv_omega, hs_bd⟩ Entails.rfl
      obtain ⟨hlp_p, hlp_s⟩ := prostLoop_le_budget hbs_cap
      have hpn' : (2 * 2097152 + 8) * 2200000 ≤ physNeed := hpn
      have hsn' : (2 * 2097152 + 8) * 36 ≤ slotsNeed := hsn
      exact IRReaches.conseq (by
        rw [show BitVec.ofInt 64 16 = 16#64 from rfl,
            show BitVec.zeroExtend 64 1#32 = 1#64 from rfl]
        sep_rw [hv1, hv2, hcur]; sep_cancel)
        (hb4_loop bs.length bs IdentityKeyPairStructure.empty physAvail slotsAvail rfl
          (by omega) (Nat.le_refl _) (by rw [Nat.sub_self]; rfl) rfl (by omega) (by omega))

/-- Budget-parameterized `[EXTDEPS-CONTRACT-SYNC-2+3]` contract for `P002`
`IdentityKeyPair::try_from` at `pl.symAddr identityKeyPairTryFromSym`. -/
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

/-- Concrete instantiation of `identity_key_pair_try_from_atom_ok` at explicit
`IDKP_TRY_FROM_PHYS`, `IDKP_TRY_FROM_SLOTS`, and `IDKP_TRY_FROM_STACK m` (`>= 32768`, covering
`skip_field` depth `100`). -/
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

/-- Concrete instantiation of `identity_key_pair_try_from_sym_ok` at explicit
`IDKP_TRY_FROM_PHYS`, `IDKP_TRY_FROM_SLOTS`, and `IDKP_TRY_FROM_STACK m` (`>= 32768`, covering
`skip_field` depth `100`). -/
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

/-- Turnkey discharge of `identity_key_pair_try_from_sym_ok` directly from `ProtocolCodecsCoreNoTryFromCtx` and
`ProtocolExtSpqr` (via `protocolProstPrimitives_ok`). -/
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

/-- Turnkey discharge of `identity_key_pair_try_from_fixed_sym_ok` directly from
`ProtocolCodecsCoreNoTryFromCtx` and `ProtocolExtSpqr`. -/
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
