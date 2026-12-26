/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5Keygen04Decomp
import VerifiedLibraries.RustStd
import VerifiedLibraries.RustStd.Proofs.CompilerBuiltins.U128DivLoop
import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.CodecsProst1
import LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a
import LibsignalBinary.Proofs.Protocol.SessionEncode1
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `PreKeyRecord::serialize` Pooled Proof (`Protocol.KeygenPreKeySer`)

Proves `pre_key_record_serialize_deser_atom_ok` and `pre_key_record_serialize_deser_sym_ok`
(`203` insns) for `PreKeyRecord::serialize` returning `Result<Vec<u8>, SPE>` (`48` B via `x8`)
over full-range `.gib2` `DeserHeap0` via ProofLib V5 Tier-0 `MidProg` over the certified
`GeneratedLean.VDec.ProtoV5Keygen04Decomp.protoKeygen04_l2` IR:
1. Computes `encoded_len` across the three proto3 fields (`id`, `public_key`, `private_key`)
   through blocks `0 → (1|11) → (2|12) → (3|13) → 4`, proving
   `encLen ≤ pubLen + privLen + 18 ≤ 2 ^ 30` and monotonic pool cost bounds.
2. Splits `encLen = 0` (zero-alloc empty `Vec<u8>`, block `15`) vs `encLen > 0`
   (`__rust_alloc(encLen, 1)` on `DeserHeap0`, blocks `8 → 9 → VecU8CapOwn (ab 0 + 8) bufPtr encLen []`).
3. Encodes fields 1 (`0x08`, block `10`), 2 (`0x12`, blocks `16–19`), and 3 (`0x1a`, blocks `20–23`)
   via pre-reserved `prost_encode_varint_cap_atom_ok` and `memcpy_in_rt` (all `do_reserve_and_handle`
   branches dead), then packs `ResultNeg2Own` at `sretPtr` in block `24` and weakens `DeserHeap0`
   via `deserHeap0_mono`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenPreKeySer

open Arm64 (leBytes64 leBytes128 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails AbiCallOk CodeAtomLoaded emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim sepConj_mono pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open ProofLib.V4 (Val W V4CallSpec AllocaId SymId)
open ProofLib.Arm64.V4 (Arm64EnvCtx arm64V4Arch FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg MidBlockCtx wpProgCall midAllocaRes)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked matchGprList
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add abiCallOk_of_wpProgCall_sret_first
)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memcpyUninitSpec)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rustNoAllocShimSym rustAllocSym)
open CryptoVerification.RecordCodecs (
  PreKeyRecordStructure encodeProto3Uint32Field encodeProto3BytesField
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Generated.Protocol (
  lanon_c518ed943afc4d1f65a73b0e5cb56628_675AtomId
  rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
)
open GeneratedLean.VDec.ProtoV5Keygen04Decomp (
  protoKeygen04_cc protoKeygen04_ccTable protoKeygen04_hints
  protoKeygen04_l2 protoKeygen04_lowerSoundWith
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCarvedCtx)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (
  ProtocolCodecsCoreNoTryFromCtx protocolCodecsCtx_to_coreNoTryFrom
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  resultOkNeg2Word RustVecU8Own ResultNeg2Own PreKeyRecordOwn
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0 deserHeap0_mono)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (VecU8CapOwn prostEncodeVarintCapSpec)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds u32Proto3FieldLen bytesProto3FieldLen hw_varint_raw
  bv_ofNat_add ofNat64_eq_zero_iff ofNat64_ne_zero_iff rustVecU8Own_eq_rest VecBufRest VecBufRest_def
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeUint32Field_eq_spqr encodeBytesField_eq_spqr spqrProto_encodeVarint_length
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1 vecU8CapOwn_close_copy
)
open LibsignalBinary.Proofs.Protocol.SessionEncode1 (
  encodeProto3U32 encodeProto3Bytes encodeProto3U32_length encodeProto3Bytes_length
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs (
  preKeyRecordSerializeSym preKeyRecordSerializeAtom
  ProtocolKeygenPlacement ProtocolKeygenLoadedCtx
  preKeySerPoolPhys preKeySerPoolSlots6400 preKeyRecordSerializeDeserSpec
)

/-! ## 1. Pure Proto3 Encoding, `varintLen`, & Pool Cost Monotonicity Helpers -/

private theorem preKeyRecord_encode_eq (id : BitVec 32) (pubB privB : List (BitVec 8)) :
    PreKeyRecordStructure.encode ⟨id, pubB, privB⟩ =
      encodeProto3U32 0x08#8 id ++ encodeProto3Bytes 0x12#8 pubB ++ encodeProto3Bytes 0x1a#8 privB := by
  have h1 : encodeProto3Uint32Field 1 id = encodeProto3U32 0x08#8 id := by
    unfold encodeProto3Uint32Field encodeProto3U32; by_cases h : id = 0#32
    · simp [h]
    · simp [h, encodeUint32Field_eq_spqr (tag := 1) (tagByte := 0x08#8) (by decide)]
  have h2 : encodeProto3BytesField 2 pubB = encodeProto3Bytes 0x12#8 pubB := by
    unfold encodeProto3BytesField encodeProto3Bytes; cases pubB with
    | nil => rfl
    | cons _ _ => simp [encodeBytesField_eq_spqr (tag := 2) (tagByte := 0x12#8) (by decide)]
  have h3 : encodeProto3BytesField 3 privB = encodeProto3Bytes 0x1a#8 privB := by
    unfold encodeProto3BytesField encodeProto3Bytes; cases privB with
    | nil => rfl
    | cons _ _ => simp [encodeBytesField_eq_spqr (tag := 3) (tagByte := 0x1a#8) (by decide)]
  simp only [PreKeyRecordStructure.encode, h1, h2, h3]

private theorem preKeyRecord_encode_length (id : BitVec 32) (pubB privB : List (BitVec 8)) :
    (PreKeyRecordStructure.encode ⟨id, pubB, privB⟩).length =
      u32Proto3FieldLen id + bytesProto3FieldLen pubB.length + bytesProto3FieldLen privB.length := by
  rw [preKeyRecord_encode_eq]
  simp [encodeProto3U32_length, encodeProto3Bytes_length, Nat.add_assoc]

private theorem encodeVarintAux_len_le : ∀ {k n : Nat} {v : BitVec 64},
    1 ≤ k → k ≤ n → v.toNat < 2 ^ (7 * k) → (encodeVarintAux n v).length ≤ k
  | 0, _, _, hk, _, _ => by omega
  | 1, n + 1, v, _, _, hv => by
    unfold encodeVarintAux
    have hlt : v < 0x80#64 := by rw [BitVec.lt_def]; change v.toNat < 128; omega
    simp [hlt]
  | k + 2, n + 1, v, _, hkn, hv => by
    unfold encodeVarintAux
    by_cases h : v < 0x80#64
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_cons]
      have hdiv : (v >>> 7).toNat < 2 ^ (7 * (k + 1)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have : 2 ^ (7 * (k + 2)) = 2 ^ (7 * (k + 1)) * 2 ^ 7 := by rw [← Nat.pow_add]; congr 1
        omega
      have ih := encodeVarintAux_len_le (k := k + 1) (n := n) (v := v >>> 7) (by omega) (by omega) hdiv
      omega

private theorem varintLen_le_5_of_lt_2_32 {v : BitVec 64} (hv : v.toNat < 2 ^ 32) :
    varintLen v ≤ 5 := by
  rw [← spqrProto_encodeVarint_length]
  exact encodeVarintAux_len_le (k := 5) (n := 10) (by decide) (by decide) (by omega)

private theorem preKey_encLen_facts (id : BitVec 32) (pubB privB : List (BitVec 8))
    (hbnd : pubB.length + privB.length + 32 ≤ 2 ^ 30) :
    let encLen := (PreKeyRecordStructure.encode ⟨id, pubB, privB⟩).length
    encLen ≤ pubB.length + privB.length + 18 ∧
    encLen ≤ 2 ^ 30 ∧
    poolAllocPhys encLen ≤ preKeySerPoolPhys pubB.length privB.length ∧
    poolAllocSlots6400 encLen ≤ preKeySerPoolSlots6400 pubB.length privB.length := by
  dsimp only []; rw [preKeyRecord_encode_length]
  have hid5 : varintLen (id.zeroExtend 64) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := id.isLt; omega)]; exact id.isLt)
  have hpub5 : varintLen (BitVec.ofNat 64 pubB.length) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hpriv5 : varintLen (BitVec.ofNat 64 privB.length) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hu : u32Proto3FieldLen id ≤ 6 := by unfold u32Proto3FieldLen; split <;> omega
  have hpu : bytesProto3FieldLen pubB.length ≤ pubB.length + 6 := by unfold bytesProto3FieldLen; split <;> omega
  have hpr : bytesProto3FieldLen privB.length ≤ privB.length + 6 := by unfold bytesProto3FieldLen; split <;> omega
  have hle32 : u32Proto3FieldLen id + bytesProto3FieldLen pubB.length + bytesProto3FieldLen privB.length ≤
      pubB.length + privB.length + 32 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold preKeySerPoolPhys poolAllocPhys; repeat (first | split | omega)
  · unfold preKeySerPoolSlots6400 poolAllocSlots6400; repeat (first | split | omega)

/-! ## 2. Spatial Pack/Unpack & BitVector Helpers -/

private theorem u64_pair_to_leBytes128 (p lo hi : BitVec 64) :
    (ptsToU64 p .full lo ∗ ptsToU64 (p + 8#64) .full hi) =
      ptsTo p .full (leBytes128 (hi ++ lo)) := by
  unfold ptsToU64 leBytes128
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length,
      BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

private theorem ptsToUninit_split_tail (bufPtr : BitVec 64) (cap a b : Nat)
    (h : a + b ≤ cap) (hcap : cap < 2 ^ 64) :
    ptsToUninit (bufPtr + BitVec.ofNat 64 a) (cap - a) =
      (ptsToUninit (bufPtr + BitVec.ofNat 64 a) b ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (a + b)) (cap - (a + b))) := by
  have h1 : cap - a = b + (cap - (a + b)) := by omega
  rw [h1, ptsToUninit_add (by omega), BitVec.add_assoc, bv_ofNat_add (by omega)]

private theorem vecBufRest_open_pos (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) (hpos : 0 < cap) :
    VecBufRest block bufPtr dq cap bs ⊢
      ptsTo bufPtr dq bs ∗
      (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) := by
  rw [VecBufRest_def]; simp only [show cap ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl

private theorem vecBufRest_close_pos (block : BitVec 64 → Nat → SepProp)
    (bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8)) (hpos : 0 < cap) :
    (ptsTo bufPtr dq bs ∗
     if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp) ⊢
      VecBufRest block bufPtr dq cap bs := by
  rw [VecBufRest_def]; simp only [show cap ≠ 0 by omega, ↓reduceIte]; exact Entails.rfl

private theorem rustVecU8Own_repack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (bs : List (BitVec 8))
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hcap : bs.length ≤ cap) (h63 : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr dq (BitVec.ofNat 64 cap) ∗
     ptsToU64 (hdrPtr + 8#64) dq bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
     VecBufRest block bufPtr dq cap bs) ⊢ RustVecU8Own block hdrPtr dq bs := by
  rw [rustVecU8Own_eq_rest]
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hhdr, hcap, h63, hne, hbnd⟩ Entails.rfl

private theorem preKeyRecordOwn_repack (block : BitVec 64 → Nat → SepProp)
    (selfPtr pubBuf privBuf : BitVec 64) (dq : Dfrac) (pubCap privCap : Nat)
    (pubB privB recPad : List (BitVec 8)) (preKeyId : BitVec 32)
    (hself56 : selfPtr.toNat + 56 ≤ 2 ^ 64) (hpad : recPad.length = 4)
    (hpub24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hpubCap : pubB.length ≤ pubCap)
    (hpub63 : pubCap < 2 ^ 63) (hpubNe : pubBuf ≠ 0#64) (hpubBnd : pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hpriv24 : (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64) (hprivCap : privB.length ≤ privCap)
    (hpriv63 : privCap < 2 ^ 63) (hprivNe : privBuf ≠ 0#64) (hprivBnd : privBuf.toNat + privCap ≤ 2 ^ 64) :
    (ptsToU64 selfPtr dq (BitVec.ofNat 64 pubCap) ∗ ptsToU64 (selfPtr + 8#64) dq pubBuf ∗
     ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 pubB.length) ∗ VecBufRest block pubBuf dq pubCap pubB ∗
     ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 privCap) ∗ ptsToU64 (selfPtr + 32#64) dq privBuf ∗
     ptsToU64 (selfPtr + 40#64) dq (BitVec.ofNat 64 privB.length) ∗ VecBufRest block privBuf dq privCap privB ∗
     ptsToU32 (selfPtr + 48#64) dq preKeyId ∗ ptsTo (selfPtr + 52#64) dq recPad) ⊢
      PreKeyRecordOwn block selfPtr dq pubB privB preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad)
  refine pure_sepConj_intro_left ⟨hself56, hpad⟩ ?_
  have h1 := rustVecU8Own_repack block selfPtr pubBuf dq pubCap pubB hpub24 hpubCap hpub63 hpubNe hpubBnd
  have h2 := rustVecU8Own_repack block (selfPtr + 24#64) privBuf dq privCap privB
    hpriv24 hprivCap hpriv63 hprivNe hprivBnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2
  refine Entails.trans (by sep_perm) (sepConj_mono h1 (sepConj_mono h2 Entails.rfl))

private theorem resultNeg2Own_ok_of_vec (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (bs outPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (houtPad : outPad.length = 16) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
     RustVecU8Own block (sretPtr + 8#64) .full bs ∗
     ptsTo (sretPtr + 32#64) .full outPad) ⊢
      ResultNeg2Own block 24 (RustVecU8Own block) sretPtr .full (.ok bs) := by
  dsimp only [ResultNeg2Own]
  refine Entails.trans ?_ (sepExists_intro _ outPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, houtPad⟩ ?_
  sep_perm

private theorem resultNeg2Own_vec_ok_nil (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (outPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (houtPad : outPad.length = 16) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
     ptsTo (sretPtr + 8#64) .full (leBytes128 (1#64 ++ 0#64)) ∗
     ptsToU64 (sretPtr + 24#64) .full 0#64 ∗
     ptsTo (sretPtr + 32#64) .full outPad) ⊢
      ResultNeg2Own block 24 (RustVecU8Own block) sretPtr .full (.ok []) := by
  rw [← u64_pair_to_leBytes128 (sretPtr + 8#64) 0#64 1#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 0#64 ∗ ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
      ptsToU64 (sretPtr + 24#64) .full 0#64) ⊢ RustVecU8Own block (sretPtr + 8#64) .full [] := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0); refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide⟩ (by sep_perm)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hvec Entails.rfl))
      (resultNeg2Own_ok_of_vec block sretPtr [] outPad hsret48 houtPad))

private theorem resultNeg2Own_vec_ok_pos (block : BitVec 64 → Nat → SepProp)
    (sretPtr bufPtr : BitVec 64) (bs outPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (houtPad : outPad.length = 16)
    (hpos : 0 < bs.length) (hlt : bs.length < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full resultOkNeg2Word ∗
     ptsTo (sretPtr + 8#64) .full (leBytes128 (bufPtr ++ BitVec.ofNat 64 bs.length)) ∗
     ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs ∗ block bufPtr bs.length ∗
     ptsTo (sretPtr + 32#64) .full outPad) ⊢
      ResultNeg2Own block 24 (RustVecU8Own block) sretPtr .full (.ok bs) := by
  rw [← u64_pair_to_leBytes128 (sretPtr + 8#64) (BitVec.ofNat 64 bs.length) bufPtr]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hvec : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sretPtr + 16#64) .full bufPtr ∗ ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢ RustVecU8Own block (sretPtr + 8#64) .full bs := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ bs.length); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show bs.length ≠ 0 by omega,
      ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    exact pure_sepConj_intro_left ⟨by bv_omega, Nat.le_refl _, hlt, hbufNe, hbufBnd⟩ (by sep_perm)
  refine Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono hvec Entails.rfl))
      (resultNeg2Own_ok_of_vec block sretPtr bs outPad hsret48 houtPad))

/-! ## 3. ProofLib V5 Program, External Environment, & Linking -/

private def pkSerSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.symAddr "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"
  | 1  => pl.symAddr rustNoAllocShimSym
  | 2  => pl.symAddr rustAllocSym
  | 3  => pl.atomAddr rINvNtNtCslxaXlBbp2xk_5prost8encoding6varint13encode_varintINtNtCshlmZ2E5RoO1_5alloc3vec3VechEECsaH01afIOROt_18libsignal_protocolAtomId
  | 4  => pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_675AtomId
  | 5  => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow"
  | 6  => pl.symAddr "memcpy"
  | 7  => pl.atomAddr rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsaH01afIOROt_18libsignal_protocolAtomId
  | 10 => pl.atomAddr preKeyRecordSerializeAtom.id
  | _  => 0#64

private def pkSerStackOf : SymId → Nat
  | 2  => 4880
  | 3  => 48
  | 10 => 112 + 4880
  | _  => 0

private def pkSerProg : MidProg :=
  MidProg.add MidProg.empty 10
    { fn := protoKeygen04_l2, cc := 0,
      abPred := FrameChunksAbLayout protoKeygen04_hints.frameSize protoKeygen04_hints.chunks }

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 2 0 0 (fun _ => emp) (fun _ _ => emp)

private def allocPre (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) : List (BitVec 64) → SepProp
  | [reqV, alV] =>
    ⌜reqV.toNat = encLen ∧ 1 ≤ encLen ∧ encLen ≤ 2 ^ 30 ∧ alV.toNat ≤ 16 ∧ alV.toNat ≤ encLen ∧
      poolAllocPhys encLen ≤ remPhys ∧ poolAllocSlots6400 encLen ≤ remSlots6400⌝ ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  | _ => ⌜False⌝

private def allocPost (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [retPtr] =>
    ⌜retPtr ≠ 0#64 ∧ retPtr.toNat % 16 = 0 ∧
      retPtr.toNat + encLen ≤ USER_VA_LIMIT ∧ retPtr.toNat + encLen ≤ 2 ^ 64⌝ ∗
    ptsToUninit retPtr encLen ∗ MallocngBlock γ retPtr encLen ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - poolAllocPhys encLen) (remSlots6400 - poolAllocSlots6400 encLen)
  | _, _ => ⌜False⌝

private def allocV4Spec (γ : GName) (pl : LinkPlacement)
    (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1
    (allocPre γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
    (allocPost γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)

private def varintPre (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) :
    List (BitVec 64) → SepProp
  | [v, vp] =>
    ⌜v = p.1 ∧ vp = p.2.1 ∧ p.2.2.2.2.length + (encodeVarint p.1).length ≤ p.2.2.2.1⌝ ∗
    VecU8CapOwn p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  | _ => ⌜False⌝

private def varintPost (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, _ => VecU8CapOwn p.2.1 p.2.2.1 p.2.2.2.1 (p.2.2.2.2 ++ encodeVarint p.1)

private def varintV4Spec (p : BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8)) :
    V4CallSpec SepProp :=
  mkV4GprSpec 3 2 1 (varintPre p) (varintPost p)

private def memcpyPre (dqSelf : Dfrac) (srcBs : List (BitVec 8)) : List (BitVec 64) → SepProp
  | [dst, src, n] =>
    ⌜srcBs.length = n.toNat ∧ dst.toNat + srcBs.length ≤ 2 ^ 64 ∧ src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit dst srcBs.length ∗ ptsTo src dqSelf srcBs
  | _ => ⌜False⌝

private def memcpyPost (dqSelf : Dfrac) (srcBs : List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | [dst, src, _], [ret] =>
    ptsTo dst .full srcBs ∗ ptsTo src dqSelf srcBs ∗ ⌜ret = dst⌝
  | _, _ => ⌜False⌝

private def memcpyV4Spec (dqSelf : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1 (memcpyPre dqSelf srcBs) (memcpyPost dqSelf srcBs)

private def pkSerExt (γ : GName) (pl : LinkPlacement) (dqSelf : Dfrac)
    (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) : Arm64EnvCtx :=
  ((((Arm64EnvCtx.empty (pkSerSymAddr pl) protoKeygen04_ccTable)
      |>.withCallFam 6 4 (memcpyV4Spec dqSelf))
      |>.withCallFam 3 3 varintV4Spec)
      |>.withCall 2 3 (allocV4Spec γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400))
      |>.withCall 1 2 shimV4Spec

private theorem pkSer_extSound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dqSelf : Dfrac) (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) :
    Arm64ExtSound onExit ctx
      (pkSerExt γ pl dqSelf gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
      pkSerStackOf .sysv := by
  unfold pkSerExt
  have h0 : Arm64ExtSound onExit ctx (Arm64EnvCtx.empty (pkSerSymAddr pl) protoKeygen04_ccTable)
      pkSerStackOf .sysv :=
    arm64ExtSound_empty (pkSerSymAddr pl) protoKeygen04_ccTable pkSerStackOf
  have h1 := arm64ExtSound_withCallFam_abiCallOk_gpr (sym := 6) (ccId := 4) (nArgs := 3) (nRets := 1)
    (abiSpec := fun srcBs => memcpyUninitSpec dqSelf srcBs)
    (preFn := memcpyPre dqSelf) (postFn := memcpyPost dqSelf)
    h0 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ =>
      pure_sepConj_intro_left ⟨h1, h1 ▸ h2, h1 ▸ h3⟩ (by rw [← h1]; exact Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun srcBs => memcpy_in_rt (onExit := onExit) dqSelf srcBs hplP hrt)
  have h2 := arm64ExtSound_withCallFam_abiCallOk_gpr
    (α := BitVec 64 × BitVec 64 × BitVec 64 × Nat × List (BitVec 8))
    (sym := 3) (ccId := 3) (nArgs := 2) (nRets := 1)
    (abiSpec := fun p => prostEncodeVarintCapSpec p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (preFn := varintPre) (postFn := varintPost)
    h1 rfl (fun _ => Nat.le_refl _)
    (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
    (fun p => prost_encode_varint_cap_atom_ok (onExit := onExit) p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hcodecs)
  have h3 := arm64ExtSound_withCall_abiCallOk_gpr (sym := 2) (ccId := 3) (nArgs := 2) (nRets := 1)
    (abiSpec := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
    (preFn := allocPre γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
    (postFn := allocPost γ pl gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
    h2 rfl (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16
      secureByte γ hplR hrt hm gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
  exact arm64ExtSound_withCall_abiCallOk_gpr (sym := 1) (ccId := 2) (nArgs := 0) (nRets := 0)
    (abiSpec := rustNoAllocShimSpec)
    (preFn := fun _ => emp) (postFn := fun _ _ => emp)
    h3 rfl (Nat.le_refl _)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt)

private theorem pkSer_progLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dqSelf : Dfrac) (gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400 : Nat) :
    Arm64ProgLinked onExit ctx pkSerProg
      (pkSerExt γ pl dqSelf gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400)
      pkSerStackOf .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded preKeyRecordSerializeAtom pl :=
    Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noVeneers (hplK.no_veneers preKeyRecordSerializeAtom.id))
  refine arm64ProgLinked_add (cc := protoKeygen04_cc)
    (arm64ProgLinked_empty
      (pkSer_extSound hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hplR hplP
        hcodecs hrt hm dqSelf gid0 ma0 m0 paFloor saFloor encLen remPhys remSlots6400))
    rfl ?_
  intro envCtx hSym _ hConv hEnvCalls
  refine protoKeygen04_lowerSoundWith onExit pl ctx envCtx 4880 (fun d => pkSerStackOf d.sym)
    hcode hven (by decide) ?_ ?_
  · intro desc calleeCc sig spec hMem hLk hSig hCall
    have hTarget : desc.flavor = .sysv ∧ pl.isUndefWeakTarget desc.target = false ∧
        pl.resolveTarget desc.target desc.addend = pkSerSymAddr pl desc.sym := by
      simp only [protoKeygen04_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [pkSerSymAddr, rustNoAllocShimSym, rustAllocSym]⟩
    obtain ⟨hFl, hWeak, hAddr⟩ := hTarget
    rw [hFl] at hSig
    refine ⟨hWeak, ?_⟩
    rw [hAddr]
    exact hEnvCalls desc.sym desc.ccId calleeCc sig spec hLk hSig hCall
  · intro desc hMem
    simp only [protoKeygen04_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl
    rw [hSym]; simp [pkSerExt]; rfl

/-! ## 4. ProofLib V5 Tier-0 Block Proofs -/

private abbrev pkSerBlkCtx (onExit : ProcessOutcome → Prop) (ext : Arm64EnvCtx)
    (ab : AllocaId → BitVec 64) (post : List Val → SepProp) :
    MidBlockCtx arm64V4Arch .erased :=
  { prog := pkSerProg, ext := ext, cfg := { tlsBase := 0#64 },
    onExit := fun o _ => onExit o, fn := protoKeygen04_l2, ab := ab, post := post }

private theorem hw_varint_v5 (v : BitVec 64) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (v ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen v) := by
  rw [VerifiedLibraries.RustStd.U128DivLoop.bvClz_eq_countLeadingZeros]
  exact hw_varint_raw v

private theorem evalOvfPred_addU_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [ProofLib.V4.evalOvfPred, W.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  exact decide_eq_false (by omega)

private theorem wp_enc_len {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubB privB : List (BitVec 8)) (preKeyId : BitVec 32)
    (hbnd : pubB.length + privB.length + 32 ≤ 2 ^ 30) {F : SepProp}
    (hCont : (ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length) ∗ F) ⊢
      (pkSerBlkCtx onExit ext ab post).wpBlk 4 [Val.int .w64 sretPtr, Val.int .w64 selfPtr,
        Val.int .w64 (preKeyId.zeroExtend 64),
        Val.int .w64 (BitVec.ofNat 64 pubB.length),
        Val.int .w64 (BitVec.ofNat 64 privB.length),
        Val.int .w64 (BitVec.ofNat 64 (PreKeyRecordStructure.encode ⟨preKeyId, pubB, privB⟩).length)]) :
    (ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗
      ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
      ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length) ∗ F) ⊢
    (pkSerBlkCtx onExit ext ab post).wpBlk 0 [Val.int .w64 sretPtr, Val.int .w64 selfPtr] := by
  have hfacts := preKey_encLen_facts preKeyId pubB privB hbnd
  have henc_eq := preKeyRecord_encode_length preKeyId pubB privB
  have hb_id := varintLen_bounds (preKeyId.zeroExtend 64)
  have hb_pub := varintLen_bounds (BitVec.ofNat 64 pubB.length)
  have hb_priv := varintLen_bounds (BitVec.ofNat 64 privB.length)
  have hu_bnd : u32Proto3FieldLen preKeyId ≤ 11 := by unfold u32Proto3FieldLen; split <;> omega
  have hpu_bnd : bytesProto3FieldLen pubB.length ≤ pubB.length + 11 := by
    unfold bytesProto3FieldLen; split <;> omega
  have hpr_bnd : bytesProto3FieldLen privB.length ≤ privB.length + 11 := by
    unfold bytesProto3FieldLen; split <;> omega
  -- Stage 3: Block `(if privB.length ≠ 0 then 3 else 13)` → Block 4
  have hStage3 :
      (ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length) ∗ F) ⊢
      (pkSerBlkCtx onExit ext ab post).wpBlk (if privB.length ≠ 0 then 3 else 13)
        [Val.int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length)),
         Val.int .w64 sretPtr, Val.int .w64 selfPtr,
         Val.int .w64 (preKeyId.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 pubB.length),
         Val.int .w64 (BitVec.ofNat 64 privB.length)] := by
    by_cases hpriv : privB.length ≠ 0
    · rw [ite_eq_left hpriv]
      prog_steps_block
      rw [hw_varint_v5, bv_ofNat_add (by omega),
          show BitVec.ofNat 64 (privB.length + varintLen (BitVec.ofNat 64 privB.length)) + 1#64 =
            BitVec.ofNat 64 (privB.length + varintLen (BitVec.ofNat 64 privB.length) + 1) from
            bv_ofNat_add (by omega),
          evalOvfPred_addU_ofNat_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bv_ofNat_add (by omega),
          show privB.length + varintLen (BitVec.ofNat 64 privB.length) + 1 +
              (u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length) =
            (PreKeyRecordStructure.encode ⟨preKeyId, pubB, privB⟩).length by
            rw [henc_eq]; simp [bytesProto3FieldLen, hpriv]; omega]
      exact hCont
    · have hpriv0 : privB.length = 0 := Classical.not_not.mp hpriv
      rw [ite_eq_right hpriv]
      prog_steps_block
      rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          evalOvfPred_addU_ofNat_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length =
            (PreKeyRecordStructure.encode ⟨preKeyId, pubB, privB⟩).length by
            rw [henc_eq]; simp [bytesProto3FieldLen, hpriv0]]
      exact hCont
  -- Stage 2: Block `(if pubB.length ≠ 0 then 2 else 12)` → Stage 3
  have hStage2 :
      (ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length) ∗ F) ⊢
      (pkSerBlkCtx onExit ext ab post).wpBlk (if pubB.length ≠ 0 then 2 else 12)
        [Val.int .w64 (BitVec.ofNat 64 (u32Proto3FieldLen preKeyId)),
         Val.int .w64 sretPtr, Val.int .w64 selfPtr,
         Val.int .w64 (preKeyId.zeroExtend 64),
         Val.int .w64 (BitVec.ofNat 64 pubB.length)] := by
    by_cases hpub : pubB.length ≠ 0
    · rw [ite_eq_left hpub]
      have hsum : BitVec.ofNat 64 pubB.length + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 pubB.length)) +
          1#64 + BitVec.ofNat 64 (u32Proto3FieldLen preKeyId) =
          BitVec.ofNat 64 (u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length) := by
        rw [bv_ofNat_add (by omega), bv_ofNat_add (by omega), bv_ofNat_add (by omega)]
        congr 1; simp [bytesProto3FieldLen, hpub]; omega
      prog_steps_block
      rw [hw_varint_v5]
      prog_branch
      · rename_i hprivEq
        have hpriv0 : privB.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hprivEq)
        rw [hsum]; rw [ite_eq_right (by omega : ¬privB.length ≠ 0)] at hStage3; exact hStage3
      · rename_i hprivEq
        have hpriv : privB.length ≠ 0 := fun hz => hprivEq (by simp [hz])
        rw [hsum]; rw [ite_eq_left hpriv] at hStage3; exact hStage3
    · have hpub0 : pubB.length = 0 := Classical.not_not.mp hpub
      rw [ite_eq_right hpub]
      prog_steps_block
      prog_branch
      · rename_i hprivNe
        have hpriv : privB.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp (by simpa using hprivNe)
        simpa [hpriv, bytesProto3FieldLen, hpub0] using hStage3
      · rename_i hprivNe
        have hpriv0 : privB.length = 0 := by
          by_contra hne; exact hprivNe (by simpa using (ofNat64_ne_zero_iff (by omega)).mpr hne)
        simpa [hpriv0, bytesProto3FieldLen, hpub0] using hStage3
  -- Stage 1: Block 0 → `(1 | 11)` → Stage 2
  prog_steps_block
  prog_branch
  · rename_i hidEq
    have hid0 : preKeyId = 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hidEq
    prog_steps_block
    prog_branch
    · rename_i hpubNe
      have hpub : pubB.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp (by simpa using hpubNe)
      simpa [hpub, u32Proto3FieldLen, hid0] using hStage2
    · rename_i hpubNe
      have hpub0 : pubB.length = 0 := by
        by_contra hne; exact hpubNe (by simpa using (ofNat64_ne_zero_iff (by omega)).mpr hne)
      simpa [hpub0, u32Proto3FieldLen, hid0] using hStage2
  · rename_i hidEq
    have hid : preKeyId ≠ 0#32 := fun hz => hidEq (by simp [hz])
    have hsum : BitVec.ofNat 64 (varintLen (preKeyId.zeroExtend 64)) + 1#64 =
        BitVec.ofNat 64 (u32Proto3FieldLen preKeyId) := by
      rw [bv_ofNat_add (by omega)]; congr 1; simp [u32Proto3FieldLen, hid]; omega
    prog_steps_block
    rw [hw_varint_v5]
    prog_branch
    · rename_i hpubEq
      have hpub0 : pubB.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hpubEq)
      simpa [hpub0, hsum] using hStage2
    · rename_i hpubEq
      have hpub : pubB.length ≠ 0 := fun hz => hpubEq (by simp [hz])
      simpa [hpub, hsum] using hStage2

private theorem bv_add_ofNat_toNat_le (p : BitVec 64) {a b cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hab : a + b ≤ cap) :
    (p + BitVec.ofNat 64 a).toNat + b ≤ 2 ^ 64 := by
  by_cases hb : b = 0
  · subst hb; have := (p + BitVec.ofNat 64 a).isLt; omega
  · have : (p + BitVec.ofNat 64 a).toNat = p.toNat + a := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem wp_encode_pub {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (sretPtr selfPtr bufPtr pubBuf : BitVec 64) (dqSelf : Dfrac)
    (cap pubCap privLen : Nat) (pubB acc1 : List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (hpubCap : pubB.length ≤ pubCap) (hpubBnd : pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hfit : acc1.length + (encodeProto3Bytes 0x12#8 pubB).length ≤ cap)
    (hVarint : ∀ p, ext.calls 3 3 (varintV4Spec p))
    (hMemcpy : ∀ bs, ext.calls 6 4 (memcpyV4Spec dqSelf bs))
    {F : SepProp}
    (hCont : (VecU8CapOwn (ab 0 + 8#64) bufPtr cap (acc1 ++ encodeProto3Bytes 0x12#8 pubB) ∗
        ptsToU64 (selfPtr + 8#64) dqSelf pubBuf ∗ VecBufRest block pubBuf dqSelf pubCap pubB ∗ F) ⊢
      (pkSerBlkCtx onExit ext ab post).wpBlk 20 [Val.int .w64 sretPtr, Val.int .w64 selfPtr,
        Val.int .w64 (BitVec.ofNat 64 privLen)]) :
    (VecU8CapOwn (ab 0 + 8#64) bufPtr cap acc1 ∗
      ptsToU64 (selfPtr + 8#64) dqSelf pubBuf ∗ VecBufRest block pubBuf dqSelf pubCap pubB ∗ F) ⊢
    (pkSerBlkCtx onExit ext ab post).wpBlk 16 [Val.int .w64 sretPtr, Val.int .w64 selfPtr,
      Val.int .w64 (BitVec.ofNat 64 pubB.length), Val.int .w64 (BitVec.ofNat 64 privLen)] := by
  cases pubB with
  | nil => prog_steps_block; simpa [encodeProto3Bytes] using hCont
  | cons b0 tl =>
    set pb := b0 :: tl
    have hpb_ne : pb ≠ [] := List.cons_ne_nil b0 tl
    have hcap_pos : 0 < pubCap := by have := List.length_pos_of_ne_nil hpb_ne; omega
    have henc_eq : encodeProto3Bytes 0x12#8 pb =
        [0x12#8] ++ encodeVarint (BitVec.ofNat 64 pb.length) ++ pb := by simp [encodeProto3Bytes, hpb_ne]
    have hfit' : acc1.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length + pb.length ≤ cap := by
      rw [henc_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    refine Entails.trans (sepConj_mono (vecU8CapOwn_open_push1 (ab 0 + 8#64) bufPtr cap acc1 (by omega)) Entails.rfl) ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hvec24, hcap63, hbufNe, hbufBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_false; prog_steps_block; prog_branch_false; prog_steps_block
    rw [show BitVec.ofNat 64 acc1.length + 1#64 = BitVec.ofNat 64 (acc1.length + 1) from bv_ofNat_add (by omega)]
    have hclose := vecU8CapOwn_close_push1 (ab 0 + 8#64) bufPtr cap acc1 0x12#8 hvec24 (by omega) hcap63 hbufNe hbufBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose
    sep_rw [hclose]
    prog_ext_call! (hVarint (BitVec.ofNat 64 pb.length, ab 0 + 8#64, bufPtr, cap, acc1 ++ [0x12#8])) => _rVar
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    · set acc1a := (acc1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 pb.length)
      have hlen1a : acc1a.length = acc1.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length := by
        simp only [acc1a, List.length_append, List.length_singleton]
      dsimp only []; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsToUninit_split_tail bufPtr cap acc1a.length pb.length (by omega) (by omega)]
      prog_steps_block; prog_branch_false
      sep_rw [vecBufRest_open_pos block pubBuf dqSelf pubCap pb hcap_pos]
      prog_steps_block
      have hpb_toNat : (BitVec.ofNat 64 pb.length).toNat = pb.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdst_bnd := bv_add_ofNat_toNat_le bufPtr hbufBnd (by omega : acc1a.length + pb.length ≤ cap)
      prog_ext_call! (hMemcpy pb) => _rMc
      prog_steps_block
      rw [bv_ofNat_add (by omega)]
      have hcloseC := vecU8CapOwn_close_copy (ab 0 + 8#64) bufPtr cap acc1a pb
        hvec24 (by omega) (by omega) hcap63 hbufNe hbufBnd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcloseC
      sep_rw [hcloseC]; sep_rw [vecBufRest_close_pos block pubBuf dqSelf pubCap pb hcap_pos]
      rw [show acc1a ++ pb = acc1 ++ encodeProto3Bytes 0x12#8 pb by simp [acc1a, henc_eq, List.append_assoc]]
      exact Entails.trans (by sep_perm) hCont

private theorem wp_encode_priv {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {post : List Val → SepProp}
    (sretPtr selfPtr bufPtr privBuf : BitVec 64) (dqSelf : Dfrac)
    (cap privCap : Nat) (privB acc2 : List (BitVec 8))
    (block : BitVec 64 → Nat → SepProp)
    (hprivCap : privB.length ≤ privCap) (hprivBnd : privBuf.toNat + privCap ≤ 2 ^ 64)
    (hfit : acc2.length + (encodeProto3Bytes 0x1a#8 privB).length ≤ cap)
    (hVarint : ∀ p, ext.calls 3 3 (varintV4Spec p))
    (hMemcpy : ∀ bs, ext.calls 6 4 (memcpyV4Spec dqSelf bs))
    {F : SepProp}
    (hCont : (VecU8CapOwn (ab 0 + 8#64) bufPtr cap (acc2 ++ encodeProto3Bytes 0x1a#8 privB) ∗
        ptsToU64 (selfPtr + 32#64) dqSelf privBuf ∗ VecBufRest block privBuf dqSelf privCap privB ∗ F) ⊢
      (pkSerBlkCtx onExit ext ab post).wpBlk 24 [Val.int .w64 sretPtr]) :
    (VecU8CapOwn (ab 0 + 8#64) bufPtr cap acc2 ∗
      ptsToU64 (selfPtr + 32#64) dqSelf privBuf ∗ VecBufRest block privBuf dqSelf privCap privB ∗ F) ⊢
    (pkSerBlkCtx onExit ext ab post).wpBlk 20 [Val.int .w64 sretPtr, Val.int .w64 selfPtr,
      Val.int .w64 (BitVec.ofNat 64 privB.length)] := by
  cases privB with
  | nil => prog_steps_block; simpa [encodeProto3Bytes] using hCont
  | cons b0 tl =>
    set pb := b0 :: tl
    have hpb_ne : pb ≠ [] := List.cons_ne_nil b0 tl
    have hcap_pos : 0 < privCap := by have := List.length_pos_of_ne_nil hpb_ne; omega
    have henc_eq : encodeProto3Bytes 0x1a#8 pb =
        [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 pb.length) ++ pb := by simp [encodeProto3Bytes, hpb_ne]
    have hfit' : acc2.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length + pb.length ≤ cap := by
      rw [henc_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    refine Entails.trans (sepConj_mono (vecU8CapOwn_open_push1 (ab 0 + 8#64) bufPtr cap acc2 (by omega)) Entails.rfl) ?_
    rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hvec24, hcap63, hbufNe, hbufBnd⟩ => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    prog_steps_block; prog_branch_false; prog_steps_block; prog_branch_false; prog_steps_block
    rw [show BitVec.ofNat 64 acc2.length + 1#64 = BitVec.ofNat 64 (acc2.length + 1) from bv_ofNat_add (by omega)]
    have hclose := vecU8CapOwn_close_push1 (ab 0 + 8#64) bufPtr cap acc2 0x1a#8 hvec24 (by omega) hcap63 hbufNe hbufBnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hclose
    sep_rw [hclose]
    prog_ext_call! (hVarint (BitVec.ofNat 64 pb.length, ab 0 + 8#64, bufPtr, cap, acc2 ++ [0x1a#8])) => _rVar
    · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    · set acc2a := (acc2 ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 pb.length)
      have hlen2a : acc2a.length = acc2.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length := by
        simp only [acc2a, List.length_append, List.length_singleton]
      dsimp only []; rw [AtomSep.sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsToUninit_split_tail bufPtr cap acc2a.length pb.length (by omega) (by omega)]
      prog_steps_block; prog_branch_false
      sep_rw [vecBufRest_open_pos block privBuf dqSelf privCap pb hcap_pos]
      prog_steps_block
      have hpb_toNat : (BitVec.ofNat 64 pb.length).toNat = pb.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hdst_bnd := bv_add_ofNat_toNat_le bufPtr hbufBnd (by omega : acc2a.length + pb.length ≤ cap)
      prog_ext_call! (hMemcpy pb) => _rMc
      prog_steps_block
      rw [bv_ofNat_add (by omega)]
      have hcloseC := vecU8CapOwn_close_copy (ab 0 + 8#64) bufPtr cap acc2a pb
        hvec24 (by omega) (by omega) hcap63 hbufNe hbufBnd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcloseC
      sep_rw [hcloseC]; sep_rw [vecBufRest_close_pos block privBuf dqSelf privCap pb hcap_pos]
      rw [show acc2a ++ pb = acc2 ++ encodeProto3Bytes 0x1a#8 pb by simp [acc2a, henc_eq, List.append_assoc]]
      exact Entails.trans (by sep_perm) hCont

private theorem wp_epilogue {onExit : ProcessOutcome → Prop}
    {ext : Arm64EnvCtx} {ab : AllocaId → BitVec 64} {outPost : SepProp}
    (sretPtr capV ptrV lenV : BitVec 64)
    (hab32 : (ab 0).toNat + 32 ≤ 2 ^ 64) {F : SepProp}
    (hOut : (ptsToU64 sretPtr .full resultOkNeg2Word ∗
       ptsTo (sretPtr + 8#64) .full (leBytes128 (ptrV ++ capV)) ∗
       ptsToU64 (sretPtr + 24#64) .full lenV ∗ F) ⊢ outPost) :
    (ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full (leBytes128 (ptrV ++ capV)) ∗
      ptsToU64 (ab 0 + 24#64) .full lenV ∗
      ptsToUninit sretPtr 32 ∗ F) ⊢
    (pkSerBlkCtx onExit ext ab (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoKeygen04_l2.allocas ab ∗
      matchGprList 0 rets fun _ => outPost))).wpBlk 24 [Val.int .w64 sretPtr] := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 24) (by decide),
      ptsToUninit_add (addr := sretPtr + 8#64) (m := 16) (n := 8) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  prog_steps_block
  prog_reclaim
  exact Entails.trans (by sep_perm) hOut

private theorem wp_pkSer_main {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ext : Arm64EnvCtx} (γ : GName)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hCallShim : ext.calls 1 2 shimV4Spec)
    (hCallAlloc : ext.calls 2 3 (allocV4Spec γ pl gid0 ma0 m0 paFloor saFloor
      (PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩).length remPhys remSlots6400))
    (hCallVarint : ∀ p, ext.calls 3 3 (varintV4Spec p))
    (hCallMemcpy : ∀ bs, ext.calls 6 4 (memcpyV4Spec dqSelf bs))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hbnd : pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30)
    (hremP : preKeySerPoolPhys pubBytes.length privBytes.length ≤ remPhys)
    (hremS : preKeySerPoolSlots6400 pubBytes.length privBytes.length ≤ remSlots6400) :
    let encBytes := PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩
    (ptsToUninit sretPtr 48 ∗
      PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ⊢
    wpProgCall arm64V4Arch .erased pkSerProg ext { tlsBase := 0#64 } (fun o _ => onExit o) 10 0
      [Val.int .w64 sretPtr, Val.int .w64 selfPtr]
      (fun rets => matchGprList 0 rets fun _ =>
        ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) sretPtr .full (.ok encBytes) ∗
        PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
          (remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)) := by
  dsimp only []
  set encBytes := PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩
  have hfacts := preKey_encLen_facts preKeyId pubBytes privBytes hbnd
  have henc_eq : encBytes = encodeProto3U32 0x08#8 preKeyId ++
      encodeProto3Bytes 0x12#8 pubBytes ++ encodeProto3Bytes 0x1a#8 privBytes :=
    preKeyRecord_encode_eq preKeyId pubBytes privBytes
  have henc_len : encBytes.length = u32Proto3FieldLen preKeyId +
      bytesProto3FieldLen pubBytes.length + bytesProto3FieldLen privBytes.length :=
    preKeyRecord_encode_length preKeyId pubBytes privBytes
  have henc_le : encBytes.length ≤ 2 ^ 30 := hfacts.2.1
  have hpa_le : poolAllocPhys encBytes.length ≤ preKeySerPoolPhys pubBytes.length privBytes.length :=
    hfacts.2.2.1
  have hsa_le : poolAllocSlots6400 encBytes.length ≤
      preKeySerPoolSlots6400 pubBytes.length privBytes.length :=
    hfacts.2.2.2
  -- Split `sretPtr` into `32 + 16` and materialize the 16-byte `ResultNeg2Own` padding while at `wpProgCall`
  rw [ptsToUninit_add (addr := sretPtr) (m := 32) (n := 16) (by decide)]
  prog_materialize (sretPtr + 32#64)
  intro outPad houtPad
  -- Unpack `PreKeyRecordOwn` (LHS only, preserving `PreKeyRecordOwn` in postcondition)
  conv => lhs; dsimp only [PreKeyRecordOwn]
  conv => lhs; rw [rustVecU8Own_eq_rest (MallocngBlock γ) selfPtr dqSelf pubBytes,
      rustVecU8Own_eq_rest (MallocngBlock γ) (selfPtr + 24#64) dqSelf privBytes]
  conv => lhs; simp only [AtomSep.sepExists_sepConj_left, AtomSep.sepExists_sepConj_right]
  refine sepExists_elim fun recPad => sepExists_elim fun privCap => sepExists_elim fun privBuf =>
    sepExists_elim fun pubCap => sepExists_elim fun pubBuf => ?_
  conv => lhs; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  let selfFields : SepProp :=
    ptsToU64 selfPtr dqSelf (BitVec.ofNat 64 pubCap) ∗ ptsToU64 (selfPtr + 8#64) dqSelf pubBuf ∗
    ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubBytes.length) ∗
    VecBufRest (MallocngBlock γ) pubBuf dqSelf pubCap pubBytes ∗
    ptsToU64 (selfPtr + 24#64) dqSelf (BitVec.ofNat 64 privCap) ∗ ptsToU64 (selfPtr + 32#64) dqSelf privBuf ∗
    ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privBytes.length) ∗
    VecBufRest (MallocngBlock γ) privBuf dqSelf privCap privBytes ∗
    ptsToU32 (selfPtr + 48#64) dqSelf preKeyId ∗ ptsTo (selfPtr + 52#64) dqSelf recPad
  refine Entails.trans (by dsimp only [selfFields]; sep_perm : _ ⊢
    ⌜selfPtr.toNat + 56 ≤ 2 ^ 64 ∧ recPad.length = 4⌝ ∗
    ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ pubBytes.length ≤ pubCap ∧ pubCap < 2 ^ 63 ∧
      pubBuf ≠ 0#64 ∧ pubBuf.toNat + pubCap ≤ 2 ^ 64⌝ ∗
    ⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ privBytes.length ≤ privCap ∧ privCap < 2 ^ 63 ∧
      privBuf ≠ 0#64 ∧ privBuf.toNat + privCap ≤ 2 ^ 64⌝ ∗
    ptsTo (sretPtr + 32#64) .full outPad ∗ ptsToUninit sretPtr 32 ∗ selfFields ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ?_
  refine pure_sepConj_elim_left fun ⟨hself56, hrecPad⟩ =>
    pure_sepConj_elim_left fun ⟨hpub24, hpubCap, hpub63, hpubNe, hpubBnd⟩ =>
    pure_sepConj_elim_left fun ⟨hpriv24, hprivCap, hpriv63, hprivNe, hprivBnd⟩ => ?_
  -- Inline `pkSerProg` and split the 32B stack alloca into `[8, 8, 8, 8]`
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [8, 8, 8, 8]
  conv => lhs; dsimp only [ProofLib.V4.AllocaSlot.size]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜(ab 0).toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗
    ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
    ptsTo (sretPtr + 32#64) .full outPad ∗ ptsToUninit sretPtr 32 ∗ selfFields ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) ?_
  refine pure_sepConj_elim_left fun hab32 => ?_
  have hpack_self : selfFields ⊢ PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId :=
    preKeyRecordOwn_repack (MallocngBlock γ) selfPtr pubBuf privBuf dqSelf
      pubCap privCap pubBytes privBytes recPad preKeyId
      hself56 hrecPad hpub24 hpubCap hpub63 hpubNe hpubBnd
      hpriv24 hprivCap hpriv63 hprivNe hprivBnd
  dsimp only [selfFields] at *
  -- Phase 1: `encoded_len` (Block 0 → Block 4)
  refine Entails.trans (by sep_perm) (wp_enc_len sretPtr selfPtr dqSelf pubBytes privBytes
    preKeyId hbnd ?_)
  -- Block 4: `(encLen &&& 2^63) == 0` is always true
  prog_steps_block
  have htbz : ((BitVec.ofNat 64 encBytes.length &&& 9223372036854775808#64) == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change (encBytes.length &&& 2 ^ 63) = 0
    exact Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : 63 = i
      · subst hi; simp [Nat.testBit_lt_two_pow (by omega : encBytes.length < 2 ^ 63)]
      · simp [hi]
  rw [ite_eq_left htbz]
  -- Block 7: branch on `encLen == 0`
  prog_steps_block
  prog_branch
  · -- Case `encBytes.length = 0`: Block 15 → 16 → 20 → 24
    rename_i hencEq
    have henc0 : encBytes.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hencEq)
    have henc_nil : encBytes = [] := List.eq_nil_of_length_eq_zero henc0
    have hid0 : preKeyId = 0#32 := by
      by_contra hne; have : 1 ≤ u32Proto3FieldLen preKeyId := by unfold u32Proto3FieldLen; simp [hne]
      omega
    have hpub0 : pubBytes.length = 0 := by
      by_contra hne; have : 1 ≤ bytesProto3FieldLen pubBytes.length := by unfold bytesProto3FieldLen; simp [hne]; omega
      omega
    have hpriv0 : privBytes.length = 0 := by
      by_contra hne; have : 1 ≤ bytesProto3FieldLen privBytes.length := by unfold bytesProto3FieldLen; simp [hne]; omega
      omega
    have hjoin16 : (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8) ⊢
        ptsToUninit (ab 0 + 8#64) 16 := by
      rw [ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    sep_rw [hjoin16]
    conv => rhs; rw [show preKeyId.zeroExtend 64 = 0#64 by simp [hid0],
      show BitVec.ofNat 64 pubBytes.length = 0#64 by simp [hpub0],
      show BitVec.ofNat 64 privBytes.length = 0#64 by simp [hpriv0]]
    prog_steps_block; prog_steps_block; prog_steps_block
    have h128 (x : BitVec 128) (hx : x = 1#64 ++ 0#64) :
        ProofLib.V4.Val.encodeLE .w128 (Val.v128 x) = leBytes128 (1#64 ++ 0#64) := by subst hx; decide
    rw [h128]; swap; · decide
    refine Entails.trans (by sep_perm) (wp_epilogue sretPtr 0#64 1#64 0#64 hab32 ?_)
    have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor)
      (remPhys := remPhys) (remPhys' := remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
      (remSlots6400 := remSlots6400)
      (remSlots6400' := remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hres := resultNeg2Own_vec_ok_nil (MallocngBlock γ) sretPtr outPad hsret48 houtPad
    rw [henc_nil]; sep_rw [hpack_self]; sep_rw [hheap]; sep_rw [hres]; sep_cancel
  · -- Case `encBytes.length > 0`: Block 8 → 9 → (10 | 16) → 16 → 20 → 24
    rename_i hencNe
    have henc_pos : 0 < encBytes.length := by
      by_contra h0; have hz : encBytes.length = 0 := by omega
      change ¬(BitVec.ofNat 64 encBytes.length == 0#64) = true at hencNe
      exact hencNe (by simp [hz])
    prog_steps_block
    prog_ext_call! hCallShim => _
    prog_steps_block
    have hreq_toNat : (BitVec.ofNat 64 encBytes.length).toNat = encBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    prog_ext_call! hCallAlloc => bufPtr
    · exact ⟨hreq_toNat, henc_pos, henc_le, by decide, by change 1 ≤ _; omega,
        le_trans hpa_le hremP, le_trans hsa_le hremS⟩
    · rw [AtomSep.sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hbufNe, _, _, hbufBnd⟩ => ?_
      prog_steps_block
      rw [ite_eq_right (by simpa [beq_iff_eq] using hbufNe)]
      -- Block 9: store `(encLen, bufPtr, 0)` into alloca
      prog_steps_block
      have hvec24 : (ab 0 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      -- Common continuation at Block 16 after Field 1 (`id`)
      have hFrom16 : (VecU8CapOwn (ab 0 + 8#64) bufPtr encBytes.length (encodeProto3U32 0x08#8 preKeyId) ∗
          ptsToUninit (ab 0) 8 ∗ ptsToUninit sretPtr 32 ∗ ptsTo (sretPtr + 32#64) .full outPad ∗
          selfFields ∗ MallocngBlock γ bufPtr encBytes.length ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (remPhys - poolAllocPhys encBytes.length)
            (remSlots6400 - poolAllocSlots6400 encBytes.length)) ⊢
        (pkSerBlkCtx onExit ext ab (fun rets => |==> (midAllocaRes arm64V4Arch.logic protoKeygen04_l2.allocas ab ∗
          matchGprList 0 rets fun _ =>
            ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) sretPtr .full (.ok encBytes) ∗
            PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
            DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
              (remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
              (remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)))).wpBlk 16
          [Val.int .w64 sretPtr, Val.int .w64 selfPtr,
           Val.int .w64 (BitVec.ofNat 64 pubBytes.length),
           Val.int .w64 (BitVec.ofNat 64 privBytes.length)] := by
        dsimp only [selfFields]
        -- Field 2: `pubBytes` (Block 16 → 20)
        have hpub_fit : (encodeProto3U32 0x08#8 preKeyId).length +
            (encodeProto3Bytes 0x12#8 pubBytes).length ≤ encBytes.length := by
          rw [henc_len, encodeProto3U32_length, encodeProto3Bytes_length]; omega
        refine Entails.trans (by sep_perm) (wp_encode_pub sretPtr selfPtr bufPtr pubBuf dqSelf
          encBytes.length pubCap privBytes.length pubBytes (encodeProto3U32 0x08#8 preKeyId)
          (MallocngBlock γ) hpubCap hpubBnd hpub_fit hCallVarint hCallMemcpy ?_)
        -- Field 3: `privBytes` (Block 20 → 24)
        have hpriv_fit : (encodeProto3U32 0x08#8 preKeyId ++ encodeProto3Bytes 0x12#8 pubBytes).length +
            (encodeProto3Bytes 0x1a#8 privBytes).length ≤ encBytes.length := by
          rw [List.length_append, henc_len, encodeProto3U32_length, encodeProto3Bytes_length,
              encodeProto3Bytes_length]
        refine Entails.trans (by sep_perm) (wp_encode_priv sretPtr selfPtr bufPtr privBuf dqSelf
          encBytes.length privCap privBytes
          (encodeProto3U32 0x08#8 preKeyId ++ encodeProto3Bytes 0x12#8 pubBytes)
          (MallocngBlock γ) hprivCap hprivBnd hpriv_fit hCallVarint hCallMemcpy ?_)
        -- Epilogue (Block 24 → `Term.ret []`)
        rw [← henc_eq]; unfold VecU8CapOwn; rw [AtomSep.sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        simp only [Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
        have hpair := u64_pair_to_leBytes128 (ab 0 + 8#64) (BitVec.ofNat 64 encBytes.length) bufPtr
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpair
        sep_rw [Entails.of_eq hpair]
        refine Entails.trans (by sep_perm) (wp_epilogue sretPtr
          (BitVec.ofNat 64 encBytes.length) bufPtr (BitVec.ofNat 64 encBytes.length) hab32 ?_)
        have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
          (paFloor := paFloor) (saFloor := saFloor)
          (remPhys := remPhys - poolAllocPhys encBytes.length)
          (remPhys' := remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
          (remSlots6400 := remSlots6400 - poolAllocSlots6400 encBytes.length)
          (remSlots6400' := remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)
          (by omega) (by omega)
        have hres := resultNeg2Own_vec_ok_pos (MallocngBlock γ) sretPtr bufPtr encBytes outPad
          hsret48 houtPad henc_pos (by omega) hbufNe hbufBnd
        sep_rw [hpack_self]; sep_rw [hheap]; sep_rw [hres]; sep_cancel
      -- Branch on `preKeyId == 0` at end of Block 9
      prog_branch
      · rename_i hidEq
        have hid0 : preKeyId = 0#32 := by simpa [BitVec.truncate_eq_setWidth] using hidEq
        have hvec0 : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 encBytes.length) ∗
            ptsToU64 (ab 0 + 16#64) .full bufPtr ∗ ptsToU64 (ab 0 + 24#64) .full 0#64 ∗
            ptsToUninit bufPtr encBytes.length) ⊢ VecU8CapOwn (ab 0 + 8#64) bufPtr encBytes.length [] := by
          unfold VecU8CapOwn
          simp only [List.length_nil, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd,
            AtomSep.ptsTo_nil, BitVec.add_zero]
          exact pure_sepConj_intro_left ⟨hvec24, Nat.zero_le _, henc_pos, by omega, hbufNe, hbufBnd⟩ (by sep_perm)
        sep_rw [hvec0]
        dsimp only [selfFields] at hFrom16
        rw [show encodeProto3U32 0x08#8 preKeyId = [] by simp [encodeProto3U32, hid0]] at hFrom16
        exact Entails.trans (by sep_perm) hFrom16
      · rename_i hidNe
        have hid : preKeyId ≠ 0#32 := fun hz => hidNe (by simp [hz])
        have hacc1_eq : encodeProto3U32 0x08#8 preKeyId =
            [0x08#8] ++ encodeVarint (preKeyId.zeroExtend 64) := by simp [encodeProto3U32, hid]
        have hid_fit : 1 + (encodeVarint (preKeyId.zeroExtend 64)).length ≤ encBytes.length := by
          have h1 : (encodeProto3U32 0x08#8 preKeyId).length ≤ encBytes.length := by
            rw [henc_len, encodeProto3U32_length]; omega
          rw [hacc1_eq, List.length_append, List.length_singleton] at h1; omega
        rw [show encBytes.length = 1 + (encBytes.length - 1) by omega,
            ptsToUninit_add (addr := bufPtr) (m := 1) (n := encBytes.length - 1) (by omega),
            show 1 + (encBytes.length - 1) = encBytes.length by omega]
        prog_steps_block
        have hvec1 : (ptsToU64 (ab 0 + 8#64) .full (BitVec.ofNat 64 encBytes.length) ∗
            ptsToU64 (ab 0 + 16#64) .full bufPtr ∗ ptsToU64 (ab 0 + 24#64) .full 1#64 ∗
            ptsTo bufPtr .full [0x08#8] ∗ ptsToUninit (bufPtr + 1#64) (encBytes.length - 1)) ⊢
            VecU8CapOwn (ab 0 + 8#64) bufPtr encBytes.length [0x08#8] := by
          unfold VecU8CapOwn
          simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd]
          exact pure_sepConj_intro_left ⟨hvec24, by omega, henc_pos, by omega, hbufNe, hbufBnd⟩ (by sep_perm)
        sep_rw [hvec1]
        prog_ext_call! (hCallVarint (preKeyId.zeroExtend 64, ab 0 + 8#64, bufPtr, encBytes.length, [0x08#8])) => _rVar
        prog_term
        rw [← hacc1_eq]
        dsimp only [selfFields] at hFrom16
        unfold VecU8CapOwn at hFrom16
        refine Entails.trans ?_ hFrom16
        sep_perm

/-! ## 5. Main `PreKeyRecord::serialize` (`P041`) Theorems (`C04`) -/

/-- Pooled `PreKeyRecord::serialize` (`P041`) atom contract on `DeserHeap0` (`C04`), taking
`ProtocolCodecsCoreNoTryFromCtx` directly without requiring the 4 `SignalMessage` atoms. -/
theorem pre_key_record_serialize_deser_of_codecsCore_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordSerializeAtom.id) ctx
      (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  set encBytes := PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩
  let ext := pkSerExt γ pl dqSelf gid0 ma0 m0 paFloor saFloor encBytes.length remPhys remSlots6400
  have hLinked := pkSer_progLinked (onExit := onExit) hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK hcodecs hctxK hrt hm dqSelf
    gid0 ma0 m0 paFloor saFloor encBytes.length remPhys remSlots6400
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun sr xs =>
    match xs with
    | [sp] =>
      ⌜sr = sretPtr ∧ sp = selfPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
        pubBytes.length + privBytes.length + 32 ≤ 2 ^ 30 ∧
        preKeySerPoolPhys pubBytes.length privBytes.length ≤ remPhys ∧
        preKeySerPoolSlots6400 pubBytes.length privBytes.length ≤ remSlots6400⌝ ∗
      ptsToUninit sretPtr 48 ∗
      PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ResultNeg2Own (MallocngBlock γ) 24 (RustVecU8Own (MallocngBlock γ)) sretPtr .full
      (.ok encBytes) ∗
    PreKeyRecordOwn (MallocngBlock γ) selfPtr dqSelf pubBytes privBytes preKeyId ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
      (remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
      (remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)
  refine abiCallOk_of_wpProgCall_sret_first (P := pkSerProg) (ext := ext) (tp := 0#64)
    (stackOf := pkSerStackOf) (sym := 10) (ccId := 0) (cc := protoKeygen04_cc) (nArgs := 1)
    (abiSpec := preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubBytes privBytes
      preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
    hLinked rfl (by simp [pkSerStackOf, preKeyRecordSerializeDeserSpec]) preFn postFn
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs _
  match xs with
  | [sp] =>
    dsimp only [preFn, postFn]
    refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
    refine pure_sepConj_elim_left fun ⟨hsr, hsp, hsret48, hbnd, hremP, hremS⟩ => ?_
    subst sr sp
    exact wp_pkSer_main γ sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
      gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
      (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      (fun p => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, p, rfl⟩)))
      (fun bs => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, bs, rfl⟩))))
      hsret48 hbnd hremP hremS

/-- Pooled `PreKeyRecord::serialize` (`P041`) atom contract on `DeserHeap0` (`C04`). -/
theorem pre_key_record_serialize_deser_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.atomAddr preKeyRecordSerializeAtom.id) ctx
      (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) :=
  pre_key_record_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK
    (Entails.trans (Entails.trans hctxP ProtocolCarvedCtx.toCodecs) protocolCodecsCtx_to_coreNoTryFrom)
    hctxK hrt hm sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
    gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `PreKeyRecord::serialize` contract on `DeserHeap0` (`0-sorry` wrapper
taking `ProtocolCodecsCoreNoTryFromCtx` directly). -/
theorem pre_key_record_serialize_deser_of_codecsCore_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr preKeyRecordSerializeSym) ctx
      (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pk_rec_serialize]
  exact pre_key_record_serialize_deser_of_codecsCore_atom_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ hplR hplP hplK hcodecs hctxK hrt hm sretPtr selfPtr dqSelf pubBytes
    privBytes preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

/-- Symbol-addressed `PreKeyRecord::serialize` contract on `DeserHeap0` (`0-sorry` wrapper). -/
theorem pre_key_record_serialize_deser_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hctxP : ctx ⊢ ProtocolCarvedCtx pl) (hctxK : ctx ⊢ ProtocolKeygenLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (sretPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pubBytes privBytes : List (BitVec 8)) (preKeyId : BitVec 32)
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) :
    AbiCallOk onExit (pl.symAddr preKeyRecordSerializeSym) ctx
      (preKeyRecordSerializeDeserSpec γ pl sretPtr selfPtr dqSelf pubBytes privBytes preKeyId
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  rw [hplK.sym_pk_rec_serialize]
  exact pre_key_record_serialize_deser_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ hplR hplP hplK hctxP hctxK hrt hm sretPtr selfPtr dqSelf pubBytes privBytes
    preKeyId gid0 ma0 m0 paFloor saFloor remPhys remSlots6400

end LibsignalBinary.Proofs.Protocol.KeygenPreKeySer
