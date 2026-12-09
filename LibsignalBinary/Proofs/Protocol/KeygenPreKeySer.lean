/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.KeygenCodecsDefs -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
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
over full-range `.gib2` `DeserHeap0`:
1. Computes `encoded_len` across the three proto3 fields (`id`, `public_key`, `private_key`) in
   three linear cuts (`+0x28` → `+0x50`/`+0x108` → `+0x78`/`+0x114` → `+0x9c`), proving
   `encLen ≤ pubLen + privLen + 18 ≤ 2 ^ 30` and monotonic pool cost bounds.
2. Splits `encLen = 0` (zero-alloc empty `Vec<u8>`) vs `encLen > 0` (`__rust_alloc(encLen, 1)` on
   `DeserHeap0` → `VecU8CapOwn (sp + 8) bufPtr encLen []`).
3. Encodes fields 1 (`0x08`), 2 (`0x12`), and 3 (`0x1a`) sequentially via pre-reserved
   `prost_encode_varint_cap_atom_ok` and `memcpy_in_rt` (all `do_reserve_and_handle` branches dead),
   then packs `ResultNeg2Own` at `sretPtr` and weakens `DeserHeap0` via `deserHeap0_mono`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.KeygenPreKeySer

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac GName Entails MachineRegs AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
  sepExists sepExists_intro sepExists_elim sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (
  MuslAllocVmaDepsIfaceAt memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30)
open CryptoVerification.RecordCodecs (
  PreKeyRecordStructure encodeProto3Uint32Field encodeProto3BytesField
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeVarint encodeVarintAux)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCarvedCtx
)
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
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30 rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  VecU8CapOwn prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30
)
open LibsignalBinary.Proofs.Protocol.CodecsProst1 (prost_encode_varint_cap_atom_ok)
open LibsignalBinary.Proofs.Protocol.CodecsEncodedLen1 (
  varintLen varintLen_bounds u32Proto3FieldLen bytesProto3FieldLen
  hw_varint_raw hw_varint_plus_one
  bv_ofNat_add ofNat64_eq_zero_iff ofNat64_ne_zero_iff
  decide_add_ofNat_cs_ne_true decide_add_ofNat_cc_ne_false decide_zero_add_cs_ne_true
  rustVecU8Own_eq_rest VecBufRest VecBufRest_def
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg5a (
  encodeUint32Field_eq_spqr encodeBytesField_eq_spqr spqrProto_encodeVarint_length
  cap_ne_len_of_lt cap_sub_len_not_lt
  vecU8CapOwn_open_push1 vecU8CapOwn_close_push1
  vecU8CapOwn_open_copy vecU8CapOwn_close_copy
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

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocDeserReqSpec_frameX16 rdlAllocDeserReqSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  prostEncodeVarintCapSpec_frameX16 prostEncodeVarintCapSpec_frameX30

/-! ## 1. Pure Proto3 Encoding, `varintLen`, & Pool Cost Monotonicity Helpers -/

private theorem encodeProto3Uint32Field_1_eq (v : BitVec 32) :
    encodeProto3Uint32Field 1 v = encodeProto3U32 0x08#8 v := by
  unfold encodeProto3Uint32Field encodeProto3U32
  by_cases h : v = 0#32
  · simp [h]
  · simp [h, encodeUint32Field_eq_spqr (tag := 1) (tagByte := 0x08#8) (by decide)]

private theorem encodeProto3BytesField_2_eq (bs : List (BitVec 8)) :
    encodeProto3BytesField 2 bs = encodeProto3Bytes 0x12#8 bs := by
  unfold encodeProto3BytesField encodeProto3Bytes
  cases bs with
  | nil => rfl
  | cons b tl =>
    simp [encodeBytesField_eq_spqr (tag := 2) (tagByte := 0x12#8) (by decide)]

private theorem encodeProto3BytesField_3_eq (bs : List (BitVec 8)) :
    encodeProto3BytesField 3 bs = encodeProto3Bytes 0x1a#8 bs := by
  unfold encodeProto3BytesField encodeProto3Bytes
  cases bs with
  | nil => rfl
  | cons b tl =>
    simp [encodeBytesField_eq_spqr (tag := 3) (tagByte := 0x1a#8) (by decide)]

private theorem preKeyRecord_encode_eq (id : BitVec 32) (pubB privB : List (BitVec 8)) :
    PreKeyRecordStructure.encode ⟨id, pubB, privB⟩ =
      encodeProto3U32 0x08#8 id ++ encodeProto3Bytes 0x12#8 pubB ++ encodeProto3Bytes 0x1a#8 privB := by
  simp only [PreKeyRecordStructure.encode,
    encodeProto3Uint32Field_1_eq, encodeProto3BytesField_2_eq, encodeProto3BytesField_3_eq]

private theorem preKeyRecord_encode_length (id : BitVec 32) (pubB privB : List (BitVec 8)) :
    (PreKeyRecordStructure.encode ⟨id, pubB, privB⟩).length =
      u32Proto3FieldLen id + bytesProto3FieldLen pubB.length + bytesProto3FieldLen privB.length := by
  rw [preKeyRecord_encode_eq]
  simp [encodeProto3U32_length, encodeProto3Bytes_length, Nat.add_assoc]

private theorem encodeVarintAux_len_le_5 {v : BitVec 64} (hv : v.toNat < 2 ^ 32) :
    (encodeVarintAux 10 v).length ≤ 5 := by
  have hlt28 : v >>> 28 < 0x80#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change v.toNat / 2 ^ 28 < 128; omega
  have hsh : ∀ (k : Nat), ((v >>> k) >>> 7) = v >>> (k + 7) := fun k => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  unfold encodeVarintAux
  by_cases h0 : v < 0x80#64
  · simp [h0]
  · simp only [h0, ↓reduceIte, List.length_cons]
    unfold encodeVarintAux
    by_cases h1 : v >>> 7 < 0x80#64
    · simp [h1]
    · simp only [h1, ↓reduceIte, List.length_cons, hsh]
      unfold encodeVarintAux
      by_cases h2 : v >>> 14 < 0x80#64
      · simp [h2]
      · simp only [h2, ↓reduceIte, List.length_cons, hsh]
        unfold encodeVarintAux
        by_cases h3 : v >>> 21 < 0x80#64
        · simp [h3]
        · simp only [h3, ↓reduceIte, List.length_cons, hsh]
          unfold encodeVarintAux
          simp [hlt28]

private theorem varintLen_le_5_of_lt_2_32 {v : BitVec 64} (hv : v.toNat < 2 ^ 32) :
    varintLen v ≤ 5 := by
  rw [← spqrProto_encodeVarint_length]
  exact encodeVarintAux_len_le_5 hv

private theorem poolAllocPhys_mono {a b : Nat} (h : a ≤ b) :
    poolAllocPhys a ≤ poolAllocPhys b := by
  unfold poolAllocPhys; repeat (first | split | omega)

private theorem poolAllocSlots6400_mono {a b : Nat} (h : a ≤ b) :
    poolAllocSlots6400 a ≤ poolAllocSlots6400 b := by
  unfold poolAllocSlots6400; repeat (first | split | omega)

private theorem preKey_encLen_facts (id : BitVec 32) (pubB privB : List (BitVec 8))
    (hbnd : pubB.length + privB.length + 32 ≤ 2 ^ 30) :
    let encLen := (PreKeyRecordStructure.encode ⟨id, pubB, privB⟩).length
    encLen ≤ pubB.length + privB.length + 18 ∧
    encLen ≤ 2 ^ 30 ∧
    poolAllocPhys encLen ≤ preKeySerPoolPhys pubB.length privB.length ∧
    poolAllocSlots6400 encLen ≤ preKeySerPoolSlots6400 pubB.length privB.length := by
  dsimp only []
  rw [preKeyRecord_encode_length]
  have hid5 : varintLen (id.zeroExtend 64) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := id.isLt; omega)]; exact id.isLt)
  have hpub5 : varintLen (BitVec.ofNat 64 pubB.length) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hpriv5 : varintLen (BitVec.ofNat 64 privB.length) ≤ 5 :=
    varintLen_le_5_of_lt_2_32 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hu : u32Proto3FieldLen id ≤ 6 := by
    unfold u32Proto3FieldLen; split <;> omega
  have hpu : bytesProto3FieldLen pubB.length ≤ pubB.length + 6 := by
    unfold bytesProto3FieldLen; split <;> omega
  have hpr : bytesProto3FieldLen privB.length ≤ privB.length + 6 := by
    unfold bytesProto3FieldLen; split <;> omega
  have hle18 : u32Proto3FieldLen id + bytesProto3FieldLen pubB.length + bytesProto3FieldLen privB.length ≤
      pubB.length + privB.length + 18 := by omega
  have hle32 : u32Proto3FieldLen id + bytesProto3FieldLen pubB.length + bytesProto3FieldLen privB.length ≤
      pubB.length + privB.length + 32 := by omega
  refine ⟨hle18, by omega, ?_, ?_⟩
  · unfold preKeySerPoolPhys
    have := poolAllocPhys_mono hle32; omega
  · unfold preKeySerPoolSlots6400
    have := poolAllocSlots6400_mono hle32; omega

/-! ## 2. Spatial, BitVector, & Callee-Saved Register Framing Helpers -/

private def SerSavedRegs (r0 r : MachineRegs) : Prop :=
  r.x26 = r0.x26 ∧ r.x27 = r0.x27 ∧ r.x28 = r0.x28 ∧
  r.simd.v8.truncate 64 = r0.simd.v8.truncate 64 ∧
  r.simd.v9.truncate 64 = r0.simd.v9.truncate 64 ∧
  r.simd.v10.truncate 64 = r0.simd.v10.truncate 64 ∧
  r.simd.v11.truncate 64 = r0.simd.v11.truncate 64 ∧
  r.simd.v12.truncate 64 = r0.simd.v12.truncate 64 ∧
  r.simd.v13.truncate 64 = r0.simd.v13.truncate 64 ∧
  r.simd.v14.truncate 64 = r0.simd.v14.truncate 64 ∧
  r.simd.v15.truncate 64 = r0.simd.v15.truncate 64

private theorem serSavedRegs_refl (r : MachineRegs) : SerSavedRegs r r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem serSavedRegs_call {r0 r1 r2 r3 : MachineRegs}
    (h2 : CalleeSavedPreserved r1 r2) (h1 : SerSavedRegs r0 r1)
    (h26 : r3.x26 = r1.x26 := by rfl) (h27 : r3.x27 = r1.x27 := by rfl)
    (h28 : r3.x28 = r1.x28 := by rfl)
    (hv8 : r3.simd.v8 = r2.simd.v8 := by rfl) (hv9 : r3.simd.v9 = r2.simd.v9 := by rfl)
    (hv10 : r3.simd.v10 = r2.simd.v10 := by rfl) (hv11 : r3.simd.v11 = r2.simd.v11 := by rfl)
    (hv12 : r3.simd.v12 = r2.simd.v12 := by rfl) (hv13 : r3.simd.v13 = r2.simd.v13 := by rfl)
    (hv14 : r3.simd.v14 = r2.simd.v14 := by rfl) (hv15 : r3.simd.v15 = r2.simd.v15 := by rfl) :
    SerSavedRegs r0 r3 := by
  obtain ⟨e26, e27, e28, d8, d9, d10, d11, d12, d13, d14, d15⟩ := h1
  rcases h2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, w8, w9, w10, w11, w12, w13, w14, w15⟩
  exact ⟨h26.trans e26, h27.trans e27, h28.trans e28,
    (congrArg (BitVec.truncate 64) hv8).trans (w8.trans d8),
    (congrArg (BitVec.truncate 64) hv9).trans (w9.trans d9),
    (congrArg (BitVec.truncate 64) hv10).trans (w10.trans d10),
    (congrArg (BitVec.truncate 64) hv11).trans (w11.trans d11),
    (congrArg (BitVec.truncate 64) hv12).trans (w12.trans d12),
    (congrArg (BitVec.truncate 64) hv13).trans (w13.trans d13),
    (congrArg (BitVec.truncate 64) hv14).trans (w14.trans d14),
    (congrArg (BitVec.truncate 64) hv15).trans (w15.trans d15)⟩

private theorem reachesAt_cut_ctx {onExit : ProcessOutcome → Prop} {pc midPc : BitVec 64}
    {ctx P Q F rest : SepProp} {post : BitVec 64 → SepProp}
    (hstep : ReachesAt onExit pc midPc (ctx ∗ P) Q)
    (hpre : rest ⊢ P ∗ F := by sep_cancel; exact Entails.rfl)
    (hcont : Reaches onExit midPc (Q ∗ F) post) :
    Reaches onExit pc (ctx ∗ rest) post :=
  Reaches.mono_pre (sepConj_mono Entails.rfl hpre)
    (Reaches.cut_at
      (Reaches.conseq (Entails.of_eq (AtomSep.sepConj_assoc _ _ _).symm)
        (fun _ => Entails.of_eq (AtomSep.sepConj_assoc _ _ _))
        (Reaches.frame F hstep))
      hcont)

private theorem u64_pair_eq (p a b : BitVec 64) (_hp : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length]), AtomSep.Pure.leBytes64_length]

private theorem leBytes128_append_u64 (lo hi : BitVec 64) :
    leBytes128 (hi ++ lo) = leBytes64 lo ++ leBytes64 hi := by
  unfold leBytes128
  rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]

private theorem not_cap_beq {len cap : Nat}
    (h : (BitVec.ofNat 64 cap == BitVec.ofNat 64 len) = true)
    (hle : len + 1 ≤ cap) (hc : cap < 2 ^ 64) : False :=
  Bool.false_ne_true (cap_ne_len_of_lt hle hc ▸ h)

private theorem not_cap_sub_lt {used n cap : Nat}
    (h : decide (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) = true)
    (hle : used + n ≤ cap) (hc : cap < 2 ^ 64) : False :=
  cap_sub_len_not_lt hle hc (decide_eq_true_eq.mp h)

private theorem reaches_mat_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ pad : List (BitVec 8), pad.length = len →
      Reaches onExit pc (ptsTo addr .full pad ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (Reaches.materialize_uninit addr len hk)

private theorem reaches_demote_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) (len : Nat) {bs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = len)
    (hk : Reaches onExit pc (ptsToUninit addr len ∗ R) post) :
    Reaches onExit pc P post := by
  subst hlen
  exact Reaches.mono_pre hperm
    (Reaches.bupd_left (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl)
      (AtomSep.bupd_frame_r _ R)) hk)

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

private theorem preKeyRecordOwn_repack (block : BitVec 64 → Nat → SepProp)
    (selfPtr pubBuf privBuf : BitVec 64) (dq : Dfrac) (pubCap privCap : Nat)
    (pubB privB recPad : List (BitVec 8)) (preKeyId : BitVec 32)
    (hself56 : selfPtr.toNat + 56 ≤ 2 ^ 64) (hpad : recPad.length = 4)
    (hpub24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hpubCap : pubB.length ≤ pubCap)
    (hpub63 : pubCap < 2 ^ 63) (hpubNe : pubBuf ≠ 0#64) (hpubBnd : pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hpriv24 : (selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64) (hprivCap : privB.length ≤ privCap)
    (hpriv63 : privCap < 2 ^ 63) (hprivNe : privBuf ≠ 0#64) (hprivBnd : privBuf.toNat + privCap ≤ 2 ^ 64) :
    (ptsToU64 selfPtr dq (BitVec.ofNat 64 pubCap) ∗
     ptsToU64 (selfPtr + 8#64) dq pubBuf ∗
     ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 pubB.length) ∗
     VecBufRest block pubBuf dq pubCap pubB ∗
     ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 privCap) ∗
     ptsToU64 (selfPtr + 32#64) dq privBuf ∗
     ptsToU64 (selfPtr + 40#64) dq (BitVec.ofNat 64 privB.length) ∗
     VecBufRest block privBuf dq privCap privB ∗
     ptsToU32 (selfPtr + 48#64) dq preKeyId ∗
     ptsTo (selfPtr + 52#64) dq recPad) ⊢
      PreKeyRecordOwn block selfPtr dq pubB privB preKeyId := by
  unfold PreKeyRecordOwn
  refine Entails.trans ?_ (sepExists_intro _ recPad)
  refine pure_sepConj_intro_left ⟨hself56, hpad⟩ ?_
  rw [rustVecU8Own_eq_rest block selfPtr dq pubB, rustVecU8Own_eq_rest block (selfPtr + 24#64) dq privB]
  have h1 : (ptsToU64 selfPtr dq (BitVec.ofNat 64 pubCap) ∗
      ptsToU64 (selfPtr + 8#64) dq pubBuf ∗
      ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 pubB.length) ∗
      VecBufRest block pubBuf dq pubCap pubB) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜selfPtr.toNat + 24 ≤ 2 ^ 64 ∧ pubB.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) dq bufPtr ∗
        ptsToU64 (selfPtr + 16#64) dq (BitVec.ofNat 64 pubB.length) ∗
        VecBufRest block bufPtr dq cap pubB := by
    refine Entails.trans ?_ (sepExists_intro _ pubCap)
    refine Entails.trans ?_ (sepExists_intro _ pubBuf)
    exact pure_sepConj_intro_left ⟨hpub24, hpubCap, hpub63, hpubNe, hpubBnd⟩ Entails.rfl
  have h2 : (ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 privCap) ∗
      ptsToU64 (selfPtr + 32#64) dq privBuf ∗
      ptsToU64 (selfPtr + 40#64) dq (BitVec.ofNat 64 privB.length) ∗
      VecBufRest block privBuf dq privCap privB) ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜(selfPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ privB.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 (selfPtr + 24#64) dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (selfPtr + 24#64 + 8#64) dq bufPtr ∗
        ptsToU64 (selfPtr + 24#64 + 16#64) dq (BitVec.ofNat 64 privB.length) ∗
        VecBufRest block bufPtr dq cap privB := by
    refine Entails.trans ?_ (sepExists_intro _ privCap)
    refine Entails.trans ?_ (sepExists_intro _ privBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hpriv24, hprivCap, hpriv63, hprivNe, hprivBnd⟩ Entails.rfl
  refine Entails.trans (by sep_perm) (sepConj_mono h1 (sepConj_mono h2 Entails.rfl))

private theorem resultNeg2Own_vec_ok_nil (block : BitVec 64 → Nat → SepProp)
    (sretPtr : BitVec 64) (outPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (houtPad : outPad.length = 16) :
    (ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
     ptsTo (sretPtr + 24#64) .full (leBytes64 0#64) ∗
     ptsTo (sretPtr + 32#64) .full outPad) ⊢
      ResultNeg2Own block 24 (RustVecU8Own block) sretPtr .full (.ok []) := by
  have hu16 := u64_pair_eq (sretPtr + 8#64) 0#64 1#64 (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu16
  rw [← hu16]
  dsimp only [ResultNeg2Own]
  refine Entails.trans ?_ (sepExists_intro _ outPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, houtPad⟩ ?_
  have hvec : (ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
      ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 0#64)) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full [] := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    refine Entails.trans ?_ (sepExists_intro _ 1#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, List.length_nil, ↓reduceIte]
    refine pure_sepConj_intro_left ⟨by bv_omega, by decide, by decide, by decide, by decide⟩ ?_
    change (ptsToU64 (sretPtr + 8#64) .full 0#64 ∗
        ptsToU64 (sretPtr + 16#64) .full 1#64 ∗
        ptsToU64 (sretPtr + 24#64) .full 0#64) ⊢ _
    sep_perm
  have htag : ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ⊢
      ptsToU64 sretPtr .full resultOkNeg2Word := Entails.rfl
  refine Entails.trans (by sep_perm) (sepConj_mono htag (sepConj_mono hvec Entails.rfl))

private theorem resultNeg2Own_vec_ok_pos (block : BitVec 64 → Nat → SepProp)
    (sretPtr bufPtr : BitVec 64) (bs outPad : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (houtPad : outPad.length = 16)
    (hpos : 0 < bs.length) (hlt : bs.length < 2 ^ 63)
    (hbufNe : bufPtr ≠ 0#64) (hbufBnd : bufPtr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ∗
     ptsTo (sretPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 bs.length) ++ leBytes64 bufPtr) ∗
     ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
     ptsTo bufPtr .full bs ∗
     block bufPtr bs.length ∗
     ptsTo (sretPtr + 32#64) .full outPad) ⊢
      ResultNeg2Own block 24 (RustVecU8Own block) sretPtr .full (.ok bs) := by
  have hu16 := u64_pair_eq (sretPtr + 8#64) (BitVec.ofNat 64 bs.length) bufPtr (by bv_omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu16
  rw [← hu16]
  dsimp only [ResultNeg2Own]
  refine Entails.trans ?_ (sepExists_intro _ outPad)
  refine pure_sepConj_intro_left ⟨hsret48, by decide, houtPad⟩ ?_
  have hvec : (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (sretPtr + 16#64) .full bufPtr ∗
      ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
      ptsTo bufPtr .full bs ∗
      block bufPtr bs.length) ⊢
      RustVecU8Own block (sretPtr + 8#64) .full bs := by
    dsimp only [RustVecU8Own]
    refine Entails.trans ?_ (sepExists_intro _ bs.length)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, show bs.length ≠ 0 by omega,
      ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
    refine pure_sepConj_intro_left ⟨by bv_omega, Nat.le_refl _, hlt, hbufNe, hbufBnd⟩ ?_
    change (ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (sretPtr + 16#64) .full bufPtr ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ block bufPtr bs.length) ⊢ _
    sep_perm
  have htag : ptsTo sretPtr .full (leBytes64 resultOkNeg2Word) ⊢
      ptsToU64 sretPtr .full resultOkNeg2Word := Entails.rfl
  refine Entails.trans (by sep_perm) (sepConj_mono htag (sepConj_mono hvec Entails.rfl))

/-! ## 3. Phase 1: `encoded_len` Computation (`+0x028` → `+0x09c`) -/

private theorem step_enc_len_phase {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl)
    (selfPtr sretPtr : BitVec 64) (dqSelf : Dfrac)
    (pubB privB : List (BitVec 8)) (preKeyId : BitVec 32)
    (rb0 r0 : MachineRegs)
    (hbnd : pubB.length + privB.length + 32 ≤ 2 ^ 30)
    (hr_sp : r0.sp = rb0.sp - 112#64) (hr_fp : r0.x29 = (rb0.sp - 112#64) + 32#64)
    (hr_19 : r0.x19 = sretPtr) (hr_21 : r0.x21 = selfPtr)
    (hr_23 : r0.x23 = preKeyId.zeroExtend 64) (hser : SerSavedRegs rb0 r0) :
    let encLen := (PreKeyRecordStructure.encode ⟨preKeyId, pubB, privB⟩).length
    ReachesAt onExit
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x28#64)
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x9c#64)
      (ctx ∗ regsOwn r0 ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length))
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = rb0.sp - 112#64 ∧ r1.x29 = (rb0.sp - 112#64) + 32#64 ∧
          r1.x19 = sretPtr ∧ r1.x21 = selfPtr ∧ r1.x23 = preKeyId.zeroExtend 64 ∧
          r1.x22 = BitVec.ofNat 64 pubB.length ∧ r1.x20 = BitVec.ofNat 64 privB.length ∧
          r1.x24 = BitVec.ofNat 64 encLen ∧ SerSavedRegs rb0 r1⌝ ∗
        ctx ∗ regsOwn r1 ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length)) := by
  dsimp only []; unfold ReachesAt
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
  -- Step 1: `+0x28` -> `mid1Pc` (`+0x50` if `pubB.length ≠ 0` else `+0x108`)
  let mid1Pc : BitVec 64 :=
    if pubB.length ≠ 0 then pl.atomAddr preKeyRecordSerializeAtom.id + 0x50#64
    else pl.atomAddr preKeyRecordSerializeAtom.id + 0x108#64
  have hstep1 : ReachesAt onExit
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x28#64) mid1Pc
      (ctx ∗ regsOwn r0 ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length))
      (∃ₛ ra : MachineRegs,
        ⌜ra.sp = rb0.sp - 112#64 ∧ ra.x29 = (rb0.sp - 112#64) + 32#64 ∧
          ra.x19 = sretPtr ∧ ra.x21 = selfPtr ∧ ra.x23 = preKeyId.zeroExtend 64 ∧
          ra.x22 = BitVec.ofNat 64 pubB.length ∧
          ra.x8 = BitVec.ofNat 64 (u32Proto3FieldLen preKeyId) ∧ SerSavedRegs rb0 ra⌝ ∗
        ctx ∗ regsOwn ra ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length)) := by
    unfold ReachesAt
    have hr0_eq : r0 = { r0 with
        sp := rb0.sp - 112#64, x29 := (rb0.sp - 112#64) + 32#64,
        x19 := sretPtr, x21 := selfPtr, x23 := preKeyId.zeroExtend 64 } := by
      cases r0; simp_all
    conv in (regsOwn r0) => rw [hr0_eq]
    sym_branch hid0
    · have hid : preKeyId = 0#32 := by
        simpa [BitVec.truncate_eq_setWidth, beq_iff_eq] using hid0
      sym_steps to 0x104
      sym_branch hpub_nz
      · have hpub : pubB.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hpub_nz
        sym_bind_regs ra
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid1Pc, hpub, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ ra)
        refine pure_sepConj_intro_left ?_ Entails.rfl
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hser⟩
        simp [ra, u32Proto3FieldLen, hid]
      · have hpub : pubB.length = 0 := by
          by_contra hne
          exact Bool.eq_false_iff.mp hpub_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
        sym_bind_regs ra
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid1Pc, hpub, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ ra)
        refine pure_sepConj_intro_left ?_ Entails.rfl
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hser⟩
        simp [ra, u32Proto3FieldLen, hid]
    · have hid_ne : preKeyId ≠ 0#32 := fun hz => by
        rw [hz] at hid0; simp at hid0
      sym_steps to 0x4c
      rw [hw_varint_plus_one]
      sym_branch hpub0
      · have hpub : pubB.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpub0
        sym_bind_regs ra
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid1Pc, hpub, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ ra)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hser⟩
        simp [ra, u32Proto3FieldLen, hid_ne]
      · have hpub : pubB.length ≠ 0 := fun hz =>
          Bool.eq_false_iff.mp hpub0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
        sym_bind_regs ra
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid1Pc, hpub, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ ra)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, hser⟩
        simp [ra, u32Proto3FieldLen, hid_ne]
  -- Step 2: `mid1Pc` -> `mid2Pc` (`+0x78` if `privB.length ≠ 0` else `+0x114`)
  let mid2Pc : BitVec 64 :=
    if privB.length ≠ 0 then pl.atomAddr preKeyRecordSerializeAtom.id + 0x78#64
    else pl.atomAddr preKeyRecordSerializeAtom.id + 0x114#64
  refine Reaches.cut_at hstep1 <| Reaches.exists_left fun ra =>
    Reaches.pure_left fun ⟨ha_sp, ha_fp, ha_19, ha_21, ha_23, ha_22, ha_8, ha_ser⟩ => ?_
  have hstep2 : ReachesAt onExit mid1Pc mid2Pc
      (ctx ∗ regsOwn ra ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length))
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = rb0.sp - 112#64 ∧ rb1.x29 = (rb0.sp - 112#64) + 32#64 ∧
          rb1.x19 = sretPtr ∧ rb1.x21 = selfPtr ∧ rb1.x23 = preKeyId.zeroExtend 64 ∧
          rb1.x22 = BitVec.ofNat 64 pubB.length ∧ rb1.x20 = BitVec.ofNat 64 privB.length ∧
          rb1.x8 = BitVec.ofNat 64 (u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length) ∧
          SerSavedRegs rb0 rb1⌝ ∗
        ctx ∗ regsOwn rb1 ∗
        ptsToU64 (selfPtr + 16#64) dqSelf (BitVec.ofNat 64 pubB.length) ∗
        ptsToU64 (selfPtr + 40#64) dqSelf (BitVec.ofNat 64 privB.length)) := by
    unfold ReachesAt
    have hra_eq : ra = { ra with
        sp := rb0.sp - 112#64, x29 := (rb0.sp - 112#64) + 32#64,
        x19 := sretPtr, x21 := selfPtr, x23 := preKeyId.zeroExtend 64,
        x22 := BitVec.ofNat 64 pubB.length, x8 := BitVec.ofNat 64 (u32Proto3FieldLen preKeyId) } := by
      cases ra; simp_all
    conv in (regsOwn ra) => rw [hra_eq]
    by_cases hpub : pubB.length ≠ 0
    · rw [show mid1Pc = pl.atomAddr preKeyRecordSerializeAtom.id + 0x50#64 by simp [mid1Pc, hpub]]
      sym_steps to 0x74
      rw [hw_varint_raw]
      sym_branch hpriv0
      · have hpriv : privB.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hpriv0
        sym_bind_regs rb1
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid2Pc, hpriv, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ rb1)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ha_ser⟩
        dsimp only [rb1]
        rw [bv_ofNat_add (by omega)]
        congr 1; simp [bytesProto3FieldLen, hpub]; omega
      · have hpriv : privB.length ≠ 0 := fun hz =>
          Bool.eq_false_iff.mp hpriv0 ((ofNat64_eq_zero_iff (by omega)).mpr hz)
        sym_bind_regs rb1
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid2Pc, hpriv, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ rb1)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ha_ser⟩
        dsimp only [rb1]
        rw [bv_ofNat_add (by omega)]
        congr 1; simp [bytesProto3FieldLen, hpub]; omega
    · have hpub0 : pubB.length = 0 := Classical.not_not.mp hpub
      rw [show mid1Pc = pl.atomAddr preKeyRecordSerializeAtom.id + 0x108#64 by simp [mid1Pc, hpub0]]
      sym_steps to 0x110
      sym_branch hpriv_nz
      · have hpriv : privB.length ≠ 0 := (ofNat64_ne_zero_iff (by omega)).mp hpriv_nz
        sym_bind_regs rb1
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid2Pc, hpriv, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ rb1)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ha_ser⟩
        dsimp only [rb1]; simp [bytesProto3FieldLen, hpub0]
      · have hpriv : privB.length = 0 := by
          by_contra hne
          exact Bool.eq_false_iff.mp hpriv_nz ((ofNat64_ne_zero_iff (by omega)).mpr hne)
        sym_bind_regs rb1
        refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
        refine pure_sepConj_elim_left fun hpc => ?_
        refine pure_sepConj_intro_left (by simp [mid2Pc, hpriv, hpc]) ?_
        refine Entails.trans ?_ (sepExists_intro _ rb1)
        refine pure_sepConj_intro_left ?_ (by sep_perm)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ha_ser⟩
        dsimp only [rb1]; simp [bytesProto3FieldLen, hpub0]
  -- Step 3: `mid2Pc` -> `+0x9c`
  refine Reaches.cut_at hstep2 <| Reaches.exists_left fun rb1 =>
    Reaches.pure_left fun ⟨hb_sp, hb_fp, hb_19, hb_21, hb_23, hb_22, hb_20, hb_8, hb_ser⟩ => ?_
  have hrb1_eq : rb1 = { rb1 with
      sp := rb0.sp - 112#64, x29 := (rb0.sp - 112#64) + 32#64,
      x19 := sretPtr, x21 := selfPtr, x23 := preKeyId.zeroExtend 64,
      x22 := BitVec.ofNat 64 pubB.length, x20 := BitVec.ofNat 64 privB.length,
      x8 := BitVec.ofNat 64 (u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubB.length) } := by
    cases rb1; simp_all
  conv in (regsOwn rb1) => rw [hrb1_eq]
  by_cases hpriv : privB.length ≠ 0
  · rw [show mid2Pc = pl.atomAddr preKeyRecordSerializeAtom.id + 0x78#64 by simp [mid2Pc, hpriv]]
    sym_steps to 0x98
    rw [hw_varint_raw, bv_ofNat_add (by omega),
        show BitVec.ofNat 64 (privB.length + varintLen (BitVec.ofNat 64 privB.length)) + 1#64 =
          BitVec.ofNat 64 (privB.length + varintLen (BitVec.ofNat 64 privB.length) + 1) from
          bv_ofNat_add (by omega)]
    sym_branch hhs
    · exact absurd hhs (decide_add_ofNat_cs_ne_true (by omega))
    · sym_bind_regs r1
      refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
      refine pure_sepConj_elim_left fun hpc => ?_
      refine pure_sepConj_intro_left hpc ?_
      refine Entails.trans ?_ (sepExists_intro _ r1)
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hb_ser⟩
      dsimp only [r1]
      rw [bv_ofNat_add (by omega), henc_eq]
      congr 1; simp [bytesProto3FieldLen, hpriv]; omega
  · have hpriv0 : privB.length = 0 := Classical.not_not.mp hpriv
    rw [show mid2Pc = pl.atomAddr preKeyRecordSerializeAtom.id + 0x114#64 by simp [mid2Pc, hpriv0]]
    sym_steps to 0x118
    sym_branch hlo
    · sym_bind_regs r1
      refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
      refine pure_sepConj_elim_left fun hpc => ?_
      refine pure_sepConj_intro_left hpc ?_
      refine Entails.trans ?_ (sepExists_intro _ r1)
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hb_ser⟩
      dsimp only [r1]
      rw [henc_eq]; simp [bytesProto3FieldLen, hpriv0]
    · exact absurd hlo (decide_add_ofNat_cc_ne_false (by omega))

/-! ## 4. Phase 2: Pre-Reserved Field Encoding Cuts (`+0xd8` → `+0x138` → `+0x1a0` → `+0x208`) -/

private theorem step_encode_id_field {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplK : ProtocolKeygenPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (selfPtr sretPtr bufPtr : BitVec 64) (cap stackRem : Nat) (preKeyId : BitVec 32)
    (pubLen privLen : Nat) (rb0 r0 : MachineRegs)
    (hsp_al : (rb0.sp - 112#64).toNat % 16 = 0) (hrem : 48 ≤ stackRem)
    (hfit : (encodeProto3U32 0x08#8 preKeyId).length ≤ cap)
    (hr_sp : r0.sp = rb0.sp - 112#64) (hr_fp : r0.x29 = (rb0.sp - 112#64) + 32#64)
    (hr_0 : r0.x0 = bufPtr) (hr_8 : r0.x8 = 0#64)
    (hr_19 : r0.x19 = sretPtr) (hr_20 : r0.x20 = BitVec.ofNat 64 privLen)
    (hr_21 : r0.x21 = selfPtr) (hr_22 : r0.x22 = BitVec.ofNat 64 pubLen)
    (hr_23 : r0.x23 = preKeyId.zeroExtend 64) (hser : SerSavedRegs rb0 r0) :
    let sp := rb0.sp - 112#64
    let acc1 := encodeProto3U32 0x08#8 preKeyId
    ReachesAt onExit
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0xd8#64)
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x138#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap [])
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = sp ∧ r1.x29 = sp + 32#64 ∧ r1.x19 = sretPtr ∧
          r1.x20 = BitVec.ofNat 64 privLen ∧ r1.x21 = selfPtr ∧
          r1.x22 = BitVec.ofNat 64 pubLen ∧ SerSavedRegs rb0 r1⌝ ∗
        ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap acc1) := by
  dsimp only []; unfold ReachesAt
  have vf4 := hplK.no_veneers preKeyRecordSerializeAtom.id 0xf4
  set sp := rb0.sp - 112#64
  have hr0_eq : r0 = { r0 with
      sp := sp, x29 := sp + 32#64, x0 := bufPtr, x8 := 0#64,
      x19 := sretPtr, x20 := BitVec.ofNat 64 privLen, x21 := selfPtr,
      x22 := BitVec.ofNat 64 pubLen, x23 := preKeyId.zeroExtend 64 } := by
    cases r0; simp_all [sp]
  conv in (regsOwn r0) => rw [hr0_eq]
  sym_branch hid0
  · have hid : preKeyId = 0#32 := by
      simpa [BitVec.truncate_eq_setWidth, beq_iff_eq] using hid0
    sym_bind_regs r1
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
    refine pure_sepConj_elim_left fun hpc => ?_
    refine pure_sepConj_intro_left hpc ?_
    refine Entails.trans ?_ (sepExists_intro _ r1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, hser⟩ ?_
    simp [encodeProto3U32, hid]; exact Entails.rfl
  · have hid_ne : preKeyId ≠ 0#32 := fun hz => by
      rw [hz] at hid0; simp at hid0
    have hacc1_eq : encodeProto3U32 0x08#8 preKeyId =
        [0x08#8] ++ encodeVarint (preKeyId.zeroExtend 64) := by
      simp [encodeProto3U32, hid_ne]
    have hlen1 : 1 + (encodeVarint (preKeyId.zeroExtend 64)).length ≤ cap := by
      rw [hacc1_eq, List.length_append, List.length_singleton] at hfit; omega
    sep_rw [vecU8CapOwn_open_push1 (sp + 8#64) bufPtr cap [] (by simp; omega)]
    sym_open_inv as ⟨hvec24, hcap63, hbufNe, hbufBnd⟩
    sym_steps to 0xf4
    rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 0x08#8 from rfl]
    have hclose := vecU8CapOwn_close_push1 (sp + 8#64) bufPtr cap [] 0x08#8
      hvec24 (by simp; omega) hcap63 hbufNe hbufBnd
    rw [show BitVec.ofNat 64 ([].length + 1) = 1#64 from rfl] at hclose
    sep_rw [hclose]
    have hvar := prost_encode_varint_cap_atom_ok (onExit := onExit)
      (preKeyId.zeroExtend 64) (sp + 8#64) bufPtr cap ([] ++ [0x08#8]) hcodecs
    sym_call hvar
    have hcs1 := hcs
    sym_steps to 0x138
    sym_bind_regs r1
    have hser1 : SerSavedRegs rb0 r1 := serSavedRegs_call hcs1 hser
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
    refine pure_sepConj_elim_left fun hpc => ?_
    refine pure_sepConj_intro_left hpc ?_
    refine Entails.trans ?_ (sepExists_intro _ r1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, hser1⟩ ?_
    rw [hacc1_eq]; sep_perm

private theorem step_encode_pub_field {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (selfPtr sretPtr bufPtr pubBuf : BitVec 64) (dqSelf : Dfrac)
    (cap stackRem pubCap privLen : Nat) (pubB acc1 : List (BitVec 8))
    (rb0 r0 : MachineRegs)
    (hsp_al : (rb0.sp - 112#64).toNat % 16 = 0) (hrem : 64 ≤ stackRem)
    (hpubCap : pubB.length ≤ pubCap) (hpubBnd : pubBuf.toNat + pubCap ≤ 2 ^ 64)
    (hfit : acc1.length + (encodeProto3Bytes 0x12#8 pubB).length ≤ cap)
    (hr_sp : r0.sp = rb0.sp - 112#64) (hr_fp : r0.x29 = (rb0.sp - 112#64) + 32#64)
    (hr_19 : r0.x19 = sretPtr) (hr_20 : r0.x20 = BitVec.ofNat 64 privLen)
    (hr_21 : r0.x21 = selfPtr) (hr_22 : r0.x22 = BitVec.ofNat 64 pubB.length)
    (hser : SerSavedRegs rb0 r0)
    (block : BitVec 64 → Nat → SepProp) :
    let sp := rb0.sp - 112#64
    let acc2 := acc1 ++ encodeProto3Bytes 0x12#8 pubB
    ReachesAt onExit
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x138#64)
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x1a0#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap acc1 ∗
        ptsToU64 (selfPtr + 8#64) dqSelf pubBuf ∗ VecBufRest block pubBuf dqSelf pubCap pubB)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = sp ∧ r1.x29 = sp + 32#64 ∧ r1.x19 = sretPtr ∧
          r1.x20 = BitVec.ofNat 64 privLen ∧ r1.x21 = selfPtr ∧ SerSavedRegs rb0 r1⌝ ∗
        ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap acc2 ∗
        ptsToU64 (selfPtr + 8#64) dqSelf pubBuf ∗ VecBufRest block pubBuf dqSelf pubCap pubB) := by
  dsimp only []; unfold ReachesAt
  have v16c := hplK.no_veneers preKeyRecordSerializeAtom.id 0x16c
  have v194 := hplK.no_veneers preKeyRecordSerializeAtom.id 0x194
  set sp := rb0.sp - 112#64
  have hr0_eq : r0 = { r0 with
      sp := sp, x29 := sp + 32#64, x19 := sretPtr,
      x20 := BitVec.ofNat 64 privLen, x21 := selfPtr, x22 := BitVec.ofNat 64 pubB.length } := by
    cases r0; simp_all [sp]
  conv in (regsOwn r0) => rw [hr0_eq]
  cases pubB with
  | nil =>
    sym_branch hpub0
    sym_bind_regs r1
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
    refine pure_sepConj_elim_left fun hpc => ?_
    refine pure_sepConj_intro_left hpc ?_
    refine Entails.trans ?_ (sepExists_intro _ r1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hser⟩ ?_
    simp [encodeProto3Bytes]; exact Entails.rfl
  | cons b0 tl =>
    set pb := b0 :: tl
    have hpb_ne : pb ≠ [] := List.cons_ne_nil b0 tl
    have hpb_pos : 0 < pb.length := List.length_pos_of_ne_nil hpb_ne
    have hcap_pos : 0 < pubCap := by omega
    have henc_eq : encodeProto3Bytes 0x12#8 pb =
        [0x12#8] ++ encodeVarint (BitVec.ofNat 64 pb.length) ++ pb := by
      simp [encodeProto3Bytes, hpb_ne]
    have hfit' : acc1.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length + pb.length ≤ cap := by
      rw [henc_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    sep_rw [vecU8CapOwn_open_push1 (sp + 8#64) bufPtr cap acc1 (by omega)]
    sym_open_inv as ⟨hvec24, hcap63, hbufNe, hbufBnd⟩
    have hpb_ne64 : BitVec.ofNat 64 pb.length ≠ 0#64 :=
      bne_iff_ne.mp ((ofNat64_ne_zero_iff (by omega)).mpr (Nat.ne_of_gt hpb_pos))
    sym_branch hcbz
    · exfalso; exact hpb_ne64 (beq_iff_eq.mp hcbz)
    · sym_steps to 0x14c
      sym_branch hbeq
      · exfalso; exact not_cap_beq hbeq (by omega) (by omega)
      · sym_steps to 0x16c
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 18#64)) = 0x12#8 from rfl,
            show BitVec.ofNat 64 acc1.length + 1#64 = BitVec.ofNat 64 (acc1.length + 1) from
              bv_ofNat_add (by omega)]
        sep_rw [vecU8CapOwn_close_push1 (sp + 8#64) bufPtr cap acc1 0x12#8
          hvec24 (by omega) hcap63 hbufNe hbufBnd]
        have hvar := prost_encode_varint_cap_atom_ok (onExit := onExit)
          (BitVec.ofNat 64 pb.length) (sp + 8#64) bufPtr cap (acc1 ++ [0x12#8]) hcodecs
        sym_call hvar
        have hcs1 := hcs
        set acc1a := (acc1 ++ [0x12#8]) ++ encodeVarint (BitVec.ofNat 64 pb.length)
        have hlen1a : acc1a.length = acc1.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length := by
          simp [acc1a]; omega
        sep_rw [vecU8CapOwn_open_copy (sp + 8#64) bufPtr cap pb.length acc1a (by omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_steps to 0x180
        sym_branch hhi
        · exfalso; exact not_cap_sub_lt (n := pb.length) hhi (by omega) (by omega)
        · sep_rw [vecBufRest_open_pos block pubBuf dqSelf pubCap pb hcap_pos]
          sym_steps to 0x194
          have hmc := memcpy_in_rt (onExit := onExit) dqSelf pb hplP hrt
          have hpb_toNat : (BitVec.ofNat 64 pb.length).toNat = pb.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hdst_bnd : (bufPtr + BitVec.ofNat 64 acc1a.length).toNat + pb.length ≤ 2 ^ 64 := by
            have hadd : (bufPtr + BitVec.ofNat 64 acc1a.length).toNat = bufPtr.toNat + acc1a.length := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
            omega
          have hsrc_bnd : pubBuf.toNat + pb.length ≤ 2 ^ 64 := by omega
          sym_call hmc
          have hcs2 := hcs
          sym_steps to 0x1a0
          rw [bv_ofNat_add (by omega)]
          sep_rw [vecU8CapOwn_close_copy (sp + 8#64) bufPtr cap acc1a pb
            hvec24 (by omega) (by omega) hcap63 hbufNe hbufBnd]
          sep_rw [vecBufRest_close_pos block pubBuf dqSelf pubCap pb hcap_pos]
          sym_bind_regs r1
          have hser2 : SerSavedRegs rb0 r1 := serSavedRegs_call hcs2 (serSavedRegs_call hcs1 hser)
          refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
          refine pure_sepConj_elim_left fun hpc => ?_
          refine pure_sepConj_intro_left hpc ?_
          refine Entails.trans ?_ (sepExists_intro _ r1)
          refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hser2⟩ ?_
          have happ : acc1a ++ pb = acc1 ++ encodeProto3Bytes 0x12#8 pb := by
            simp [acc1a, henc_eq, List.append_assoc]
          rw [happ]; sep_perm

private theorem step_encode_priv_field {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplP : ProtocolPlacementCore pl) (hplK : ProtocolKeygenPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl)
    (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (selfPtr sretPtr bufPtr privBuf : BitVec 64) (dqSelf : Dfrac)
    (cap stackRem privCap : Nat) (privB acc2 : List (BitVec 8))
    (rb0 r0 : MachineRegs)
    (hsp_al : (rb0.sp - 112#64).toNat % 16 = 0) (hrem : 64 ≤ stackRem)
    (hprivCap : privB.length ≤ privCap) (hprivBnd : privBuf.toNat + privCap ≤ 2 ^ 64)
    (hfit : acc2.length + (encodeProto3Bytes 0x1a#8 privB).length ≤ cap)
    (hr_sp : r0.sp = rb0.sp - 112#64) (hr_fp : r0.x29 = (rb0.sp - 112#64) + 32#64)
    (hr_19 : r0.x19 = sretPtr) (hr_20 : r0.x20 = BitVec.ofNat 64 privB.length)
    (hr_21 : r0.x21 = selfPtr) (hser : SerSavedRegs rb0 r0)
    (block : BitVec 64 → Nat → SepProp) :
    let sp := rb0.sp - 112#64
    let acc3 := acc2 ++ encodeProto3Bytes 0x1a#8 privB
    ReachesAt onExit
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x1a0#64)
      (pl.atomAddr preKeyRecordSerializeAtom.id + 0x208#64)
      (ctx ∗ regsOwn r0 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap acc2 ∗
        ptsToU64 (selfPtr + 32#64) dqSelf privBuf ∗ VecBufRest block privBuf dqSelf privCap privB)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = sp ∧ r1.x29 = sp + 32#64 ∧ r1.x19 = sretPtr ∧ SerSavedRegs rb0 r1⌝ ∗
        ctx ∗ regsOwn r1 ∗ StackBelow sp stackRem ∗ VecU8CapOwn (sp + 8#64) bufPtr cap acc3 ∗
        ptsToU64 (selfPtr + 32#64) dqSelf privBuf ∗ VecBufRest block privBuf dqSelf privCap privB) := by
  dsimp only []; unfold ReachesAt
  have v1d4 := hplK.no_veneers preKeyRecordSerializeAtom.id 0x1d4
  have v1fc := hplK.no_veneers preKeyRecordSerializeAtom.id 0x1fc
  set sp := rb0.sp - 112#64
  have hr0_eq : r0 = { r0 with
      sp := sp, x29 := sp + 32#64, x19 := sretPtr,
      x20 := BitVec.ofNat 64 privB.length, x21 := selfPtr } := by
    cases r0; simp_all [sp]
  conv in (regsOwn r0) => rw [hr0_eq]
  cases privB with
  | nil =>
    sym_branch hpriv0
    sym_bind_regs r1
    refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
    refine pure_sepConj_elim_left fun hpc => ?_
    refine pure_sepConj_intro_left hpc ?_
    refine Entails.trans ?_ (sepExists_intro _ r1)
    refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hser⟩ ?_
    simp [encodeProto3Bytes]; exact Entails.rfl
  | cons b0 tl =>
    set pb := b0 :: tl
    have hpb_ne : pb ≠ [] := List.cons_ne_nil b0 tl
    have hpb_pos : 0 < pb.length := List.length_pos_of_ne_nil hpb_ne
    have hcap_pos : 0 < privCap := by omega
    have henc_eq : encodeProto3Bytes 0x1a#8 pb =
        [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 pb.length) ++ pb := by
      simp [encodeProto3Bytes, hpb_ne]
    have hfit' : acc2.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length + pb.length ≤ cap := by
      rw [henc_eq] at hfit; simp only [List.length_append, List.length_singleton] at hfit; omega
    sep_rw [vecU8CapOwn_open_push1 (sp + 8#64) bufPtr cap acc2 (by omega)]
    sym_open_inv as ⟨hvec24, hcap63, hbufNe, hbufBnd⟩
    have hpb_ne64 : BitVec.ofNat 64 pb.length ≠ 0#64 :=
      bne_iff_ne.mp ((ofNat64_ne_zero_iff (by omega)).mpr (Nat.ne_of_gt hpb_pos))
    sym_branch hcbz
    · exfalso; exact hpb_ne64 (beq_iff_eq.mp hcbz)
    · sym_steps to 0x1b4
      sym_branch hbeq
      · exfalso; exact not_cap_beq hbeq (by omega) (by omega)
      · sym_steps to 0x1d4
        rw [show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64)) = 0x1a#8 from rfl,
            show BitVec.ofNat 64 acc2.length + 1#64 = BitVec.ofNat 64 (acc2.length + 1) from
              bv_ofNat_add (by omega)]
        sep_rw [vecU8CapOwn_close_push1 (sp + 8#64) bufPtr cap acc2 0x1a#8
          hvec24 (by omega) hcap63 hbufNe hbufBnd]
        have hvar := prost_encode_varint_cap_atom_ok (onExit := onExit)
          (BitVec.ofNat 64 pb.length) (sp + 8#64) bufPtr cap (acc2 ++ [0x1a#8]) hcodecs
        sym_call hvar
        have hcs1 := hcs
        set acc2a := (acc2 ++ [0x1a#8]) ++ encodeVarint (BitVec.ofNat 64 pb.length)
        have hlen2a : acc2a.length = acc2.length + 1 + (encodeVarint (BitVec.ofNat 64 pb.length)).length := by
          simp [acc2a]; omega
        sep_rw [vecU8CapOwn_open_copy (sp + 8#64) bufPtr cap pb.length acc2a (by omega)]
        sym_open_inv as ⟨_, _, _, _⟩
        sym_steps to 0x1e8
        sym_branch hhi
        · exfalso; exact not_cap_sub_lt (n := pb.length) hhi (by omega) (by omega)
        · sep_rw [vecBufRest_open_pos block privBuf dqSelf privCap pb hcap_pos]
          sym_steps to 0x1fc
          have hmc := memcpy_in_rt (onExit := onExit) dqSelf pb hplP hrt
          have hpb_toNat : (BitVec.ofNat 64 pb.length).toNat = pb.length := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hdst_bnd : (bufPtr + BitVec.ofNat 64 acc2a.length).toNat + pb.length ≤ 2 ^ 64 := by
            have hadd : (bufPtr + BitVec.ofNat 64 acc2a.length).toNat = bufPtr.toNat + acc2a.length := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                  Nat.mod_eq_of_lt (by omega)]
            omega
          have hsrc_bnd : privBuf.toNat + pb.length ≤ 2 ^ 64 := by omega
          sym_call hmc
          have hcs2 := hcs
          sym_steps to 0x208
          rw [bv_ofNat_add (by omega)]
          sep_rw [vecU8CapOwn_close_copy (sp + 8#64) bufPtr cap acc2a pb
            hvec24 (by omega) (by omega) hcap63 hbufNe hbufBnd]
          sep_rw [vecBufRest_close_pos block privBuf dqSelf privCap pb hcap_pos]
          sym_bind_regs r1
          have hser2 : SerSavedRegs rb0 r1 := serSavedRegs_call hcs2 (serSavedRegs_call hcs1 hser)
          refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl onExit _ _)
          refine pure_sepConj_elim_left fun hpc => ?_
          refine pure_sepConj_intro_left hpc ?_
          refine Entails.trans ?_ (sepExists_intro _ r1)
          refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, hser2⟩ ?_
          have happ : acc2a ++ pb = acc2 ++ encodeProto3Bytes 0x1a#8 pb := by
            simp [acc2a, henc_eq, List.append_assoc]
          rw [happ]; sep_perm

/-! ## 5. Main `PreKeyRecord::serialize` (`P041`) Theorems (`C04`) -/

set_option maxHeartbeats 400000 in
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
  have hcode : ctx ⊢ CodeAtomLoaded preKeyRecordSerializeAtom pl :=
    Entails.trans hctxK (by unfold ProtocolKeygenLoadedCtx; sep_cancel)
  have vb4 := hplK.no_veneers preKeyRecordSerializeAtom.id 0xb4
  have vc4 := hplK.no_veneers preKeyRecordSerializeAtom.id 0xc4
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [preKeyRecordSerializeDeserSpec]
  conv => arg 3; dsimp only [PreKeyRecordOwn]
  sym_open_inv as ⟨recPad, hx8, hx0, hsret48, hbnd, hremP, hremS, hself56, hrecPad⟩
  subst hx8 hx0
  conv => arg 3; rw [rustVecU8Own_eq_rest (MallocngBlock γ) rb.x0 dqSelf pubBytes,
      rustVecU8Own_eq_rest (MallocngBlock γ) (rb.x0 + 24#64) dqSelf privBytes]
  sym_open_inv as ⟨pubCap, pubBuf, privCap, privBuf,
    hpub24, hpubCap, hpub63, hpubNe, hpubBnd,
    hpriv24, hprivCap, hpriv63, hprivNe, hprivBnd⟩
  conv => arg 3; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hfacts := preKey_encLen_facts preKeyId pubBytes privBytes hbnd
  set encBytes := PreKeyRecordStructure.encode ⟨preKeyId, pubBytes, privBytes⟩
  have henc_eq : encBytes = encodeProto3U32 0x08#8 preKeyId ++
      encodeProto3Bytes 0x12#8 pubBytes ++ encodeProto3Bytes 0x1a#8 privBytes :=
    preKeyRecord_encode_eq preKeyId pubBytes privBytes
  have henc_len := preKeyRecord_encode_length preKeyId pubBytes privBytes
  sym_stack_alloc 112
  stack_frame split (rb.sp - 112#64) [8, 16, 8, 16, 8, 8, 16, 16, 16]
  sym_steps to 0x28
  sym_bind_regs r0
  have hsp_al : (rb.sp - 112#64).toNat % 16 = 0 := by bv_omega
  have hlen_step := step_enc_len_phase (onExit := onExit) hcode rb.x0 rb.x8 dqSelf
    pubBytes privBytes preKeyId rb r0 hbnd rfl rfl rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine reachesAt_cut_ctx hlen_step (by sep_cancel; exact Entails.rfl) ?_
  sym_open_inv as ⟨r1, h1_sp, h1_fp, h1_19, h1_21, h1_23, h1_22, h1_20, h1_24, h1_ser⟩
  have hr1_eq : r1 = { r1 with
      sp := rb.sp - 112#64, x29 := (rb.sp - 112#64) + 32#64,
      x19 := rb.x8, x21 := rb.x0, x23 := preKeyId.zeroExtend 64,
      x22 := BitVec.ofNat 64 pubBytes.length, x20 := BitVec.ofNat 64 privBytes.length,
      x24 := BitVec.ofNat 64 encBytes.length } := by
    cases r1
    simp only [MachineRegs.mk.injEq, true_and, and_true]
    exact ⟨h1_19, h1_20, h1_21, h1_22, h1_23, h1_24, h1_fp, h1_sp⟩
  conv in (regsOwn r1) => rw [hr1_eq]
  have htbz_f : (BitVec.ofNat 64 encBytes.length).getLsbD 63 = false := by
    rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.testBit_lt_two_pow (by omega)
  sym_branch htbz
  sym_branch hcbz
  · -- Case `encBytes.length = 0`: zero-allocation empty `Vec<u8>`
    have henc0 : encBytes.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
    have henc_nil : encBytes = [] := List.eq_nil_of_length_eq_zero henc0
    have henc_sum0 : u32Proto3FieldLen preKeyId + bytesProto3FieldLen pubBytes.length +
        bytesProto3FieldLen privBytes.length = 0 := by
      rw [← henc_len]; exact henc0
    have hid0 : preKeyId = 0#32 := by
      by_contra hne
      have h1 : 1 ≤ u32Proto3FieldLen preKeyId := by
        unfold u32Proto3FieldLen; simp [hne]
      omega
    have hpub0 : pubBytes.length = 0 := by
      by_contra hne
      have h1 : 1 ≤ bytesProto3FieldLen pubBytes.length := by
        unfold bytesProto3FieldLen; simp [hne]; omega
      omega
    have hpriv0 : privBytes.length = 0 := by
      by_contra hne
      have h1 : 1 ≤ bytesProto3FieldLen privBytes.length := by
        unfold bytesProto3FieldLen; simp [hne]; omega
      omega
    have hsp16_bnd : (rb.sp - 112#64 + 8#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
    rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 40) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64) (m := 16) (n := 24) (by decide),
        ptsToUninit_add (addr := rb.x8 + 8#64 + 16#64) (m := 8) (n := 16) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_mat_uninit (rb.x8 + 32#64) 16 (by sep_cancel; exact Entails.rfl) fun outPad houtPad => ?_
    sym_steps to 0x134
    conv in (regsOwn _) => rw [hid0, hpub0, hpriv0]
    sym_steps to 0x220
    rw [show leBytes128 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) ++ 0#64) =
          leBytes64 0#64 ++ leBytes64 1#64 by decide]
    refine reaches_demote_at (rb.sp - 112#64 + 8#64) 16 (by sep_cancel; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes64_length]) ?_
    refine reaches_demote_at (rb.sp - 112#64 + 24#64) 8 (by sep_cancel; exact Entails.rfl)
      (by simp [AtomSep.Pure.leBytes64_length]) ?_
    sym_steps to 0x238
    stack_frame join (rb.sp - 112#64); sym_stack_free
    obtain ⟨h1_26, h1_27, h1_28, h1_v8, h1_v9, h1_v10, h1_v11, h1_v12, h1_v13, h1_v14, h1_v15⟩ := h1_ser
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    have hpack_self := preKeyRecordOwn_repack (MallocngBlock γ) rb.x0 pubBuf privBuf dqSelf
      pubCap privCap pubBytes privBytes recPad preKeyId
      hself56 hrecPad hpub24 hpubCap hpub63 hpubNe hpubBnd
      hpriv24 hprivCap hpriv63 hprivNe hprivBnd
    have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
      (paFloor := paFloor) (saFloor := saFloor)
      (remPhys := remPhys) (remPhys' := remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
      (remSlots6400 := remSlots6400)
      (remSlots6400' := remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)
      (Nat.sub_le _ _) (Nat.sub_le _ _)
    have hres := resultNeg2Own_vec_ok_nil (MallocngBlock γ) rb.x8 outPad hsret48 houtPad
    rw [henc_nil]
    sep_rw [hpack_self]; sep_rw [hheap]; sep_rw [hres]; sep_cancel
  · -- Case `encBytes.length > 0`: allocate exact `encBytes.length` bytes on `DeserHeap0`
    have henc_pos : 0 < encBytes.length := by
      by_contra h0
      exact Bool.eq_false_iff.mp hcbz ((ofNat64_eq_zero_iff (by omega)).mpr (by omega))
    have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) hplR hrt
    sym_call hshim
    have hcs_shim := hcs
    sym_steps to 0xc4
    have halloc := rust_alloc_deserHeap0_sym_ok (onExit := onExit) hplM muslDeps
      auxvPtr pairs randPtr rand16 secureByte γ hplR hrt hm
      gid0 ma0 m0 paFloor saFloor encBytes.length remPhys remSlots6400
    have hreq_toNat : (BitVec.ofNat 64 encBytes.length).toNat = encBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hpa_ok : poolAllocPhys encBytes.length ≤ remPhys := le_trans hfacts.2.2.1 hremP
    have hsa_ok : poolAllocSlots6400 encBytes.length ≤ remSlots6400 := le_trans hfacts.2.2.2 hremS
    have henc_le : encBytes.length ≤ 1073741824 := by omega
    sym_call halloc
    have hcs_alloc := hcs
    sym_open_inv as ⟨hbufNe, _, _, hbufBnd⟩
    sym_branch hoom
    · exfalso; exact hbufNe (beq_iff_eq.mp hoom)
    · sym_steps to 0xd8
      have hsp8_24 : (rb.sp - 112#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
      have hsp8_16 : (rb.sp - 112#64 + 8#64).toNat + 16 ≤ 2 ^ 64 := by bv_omega
      have hvec0 : (ptsTo (rb.sp - 112#64 + 8#64) .full
            (leBytes64 (BitVec.ofNat 64 encBytes.length) ++ leBytes64 rb_ret.x0) ∗
          ptsToU64 (rb.sp - 112#64 + 24#64) .full 0#64 ∗
          ptsToUninit rb_ret.x0 encBytes.length) ⊢
          VecU8CapOwn (rb.sp - 112#64 + 8#64) rb_ret.x0 encBytes.length [] := by
        rw [← u64_pair_eq (rb.sp - 112#64 + 8#64) (BitVec.ofNat 64 encBytes.length) rb_ret.x0 hsp8_16]
        unfold VecU8CapOwn
        simp only [List.length_nil, Nat.sub_zero, BitVec.add_assoc, BitVec.reduceAdd,
          AtomSep.ptsTo_nil, show rb_ret.x0 + 0#64 = rb_ret.x0 by bv_omega]
        refine pure_sepConj_intro_left ⟨hsp8_24, Nat.zero_le _, henc_pos, by omega, hbufNe, hbufBnd⟩ ?_
        sep_perm
      sep_rw [hvec0]
      sym_bind_regs r2
      have hser3 : SerSavedRegs rb r2 := serSavedRegs_call hcs_alloc (serSavedRegs_call hcs_shim h1_ser)
      -- Step Field 1 (`+0xd8` -> `+0x138`)
      have hid_fit : (encodeProto3U32 0x08#8 preKeyId).length ≤ encBytes.length := by
        rw [henc_len, encodeProto3U32_length]; omega
      have hstep_id := step_encode_id_field (onExit := onExit) hplK hcode hcodecs
        rb.x0 rb.x8 rb_ret.x0 encBytes.length (128 + 4960 - 112) preKeyId
        pubBytes.length privBytes.length rb r2 hsp_al (by decide) hid_fit
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hser3
      refine Reaches.mono_pre (Entails.of_eq (AtomSep.sepConj_left_comm _ _ _)) ?_
      refine reachesAt_cut_ctx hstep_id (by sep_cancel; exact Entails.rfl) ?_
      sym_open_inv as ⟨r3, h3_sp, h3_fp, h3_19, h3_20, h3_21, h3_22, h3_ser⟩
      -- Step Field 2 (`+0x138` -> `+0x1a0`)
      have hpub_fit : (encodeProto3U32 0x08#8 preKeyId).length +
          (encodeProto3Bytes 0x12#8 pubBytes).length ≤ encBytes.length := by
        rw [henc_len, encodeProto3U32_length, encodeProto3Bytes_length]; omega
      have hstep_pub := step_encode_pub_field (onExit := onExit) hplP hplK hcode hcodecs hrt
        rb.x0 rb.x8 rb_ret.x0 pubBuf dqSelf encBytes.length (128 + 4960 - 112)
        pubCap privBytes.length pubBytes (encodeProto3U32 0x08#8 preKeyId)
        rb r3 hsp_al (by decide) hpubCap hpubBnd hpub_fit
        h3_sp h3_fp h3_19 h3_20 h3_21 h3_22 h3_ser (MallocngBlock γ)
      refine reachesAt_cut_ctx hstep_pub (by sep_cancel; exact Entails.rfl) ?_
      sym_open_inv as ⟨r4, h4_sp, h4_fp, h4_19, h4_20, h4_21, h4_ser⟩
      -- Step Field 3 (`+0x1a0` -> `+0x208`)
      have hpriv_fit : (encodeProto3U32 0x08#8 preKeyId ++ encodeProto3Bytes 0x12#8 pubBytes).length +
          (encodeProto3Bytes 0x1a#8 privBytes).length ≤ encBytes.length := by
        rw [List.length_append, henc_len, encodeProto3U32_length, encodeProto3Bytes_length,
            encodeProto3Bytes_length]
      have hstep_priv := step_encode_priv_field (onExit := onExit) hplP hplK hcode hcodecs hrt
        rb.x0 rb.x8 rb_ret.x0 privBuf dqSelf encBytes.length (128 + 4960 - 112)
        privCap privBytes (encodeProto3U32 0x08#8 preKeyId ++ encodeProto3Bytes 0x12#8 pubBytes)
        rb r4 hsp_al (by decide) hprivCap hprivBnd hpriv_fit
        h4_sp h4_fp h4_19 h4_20 h4_21 h4_ser (MallocngBlock γ)
      refine reachesAt_cut_ctx hstep_priv (by sep_cancel; exact Entails.rfl) ?_
      sym_open_inv as ⟨r5, h5_sp, h5_fp, h5_19, h5_ser⟩
      have hr5_eq : r5 = { r5 with
          sp := rb.sp - 112#64, x29 := (rb.sp - 112#64) + 32#64,
          x19 := rb.x8 } := by
        cases r5
        simp only [MachineRegs.mk.injEq, true_and, and_true]
        exact ⟨h5_19, h5_fp, h5_sp⟩
      conv in (regsOwn r5) => rw [hr5_eq]
      rw [← henc_eq]
      unfold VecU8CapOwn
      sym_open_inv as ⟨_, _, _, _, _, _⟩
      simp only [Nat.sub_self, ptsToUninit_zero, BitVec.add_assoc, BitVec.reduceAdd]
      have hu16_sp := u64_pair_eq (rb.sp - 112#64 + 8#64) (BitVec.ofNat 64 encBytes.length) rb_ret.x0 hsp8_16
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu16_sp
      sep_rw [Entails.of_eq hu16_sp]
      rw [ptsToUninit_add (addr := rb.x8) (m := 8) (n := 40) (by decide),
          ptsToUninit_add (addr := rb.x8 + 8#64) (m := 16) (n := 24) (by decide),
          ptsToUninit_add (addr := rb.x8 + 8#64 + 16#64) (m := 8) (n := 16) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_mat_uninit (rb.x8 + 32#64) 16 (by sep_cancel; exact Entails.rfl) fun outPad houtPad => ?_
      sym_steps to 0x220
      rw [leBytes128_append_u64 (BitVec.ofNat 64 encBytes.length) rb_ret.x0]
      refine reaches_demote_at (rb.sp - 112#64 + 8#64) 16 (by sep_cancel; exact Entails.rfl)
        (by simp [AtomSep.Pure.leBytes64_length]) ?_
      refine reaches_demote_at (rb.sp - 112#64 + 24#64) 8 (by sep_cancel; exact Entails.rfl)
        (by simp [AtomSep.Pure.leBytes64_length]) ?_
      sym_steps to 0x238
      stack_frame join (rb.sp - 112#64); sym_stack_free
      obtain ⟨h5_26, h5_27, h5_28, h5_v8, h5_v9, h5_v10, h5_v11, h5_v12, h5_v13, h5_v14, h5_v15⟩ := h5_ser
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      have hpack_self := preKeyRecordOwn_repack (MallocngBlock γ) rb.x0 pubBuf privBuf dqSelf
        pubCap privCap pubBytes privBytes recPad preKeyId
        hself56 hrecPad hpub24 hpubCap hpub63 hpubNe hpubBnd
        hpriv24 hprivCap hpriv63 hprivNe hprivBnd
      have hheap := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor)
        (remPhys := remPhys - poolAllocPhys encBytes.length)
        (remPhys' := remPhys - preKeySerPoolPhys pubBytes.length privBytes.length)
        (remSlots6400 := remSlots6400 - poolAllocSlots6400 encBytes.length)
        (remSlots6400' := remSlots6400 - preKeySerPoolSlots6400 pubBytes.length privBytes.length)
        (by have := hfacts.2.2.1; omega) (by have := hfacts.2.2.2; omega)
      have hres := resultNeg2Own_vec_ok_pos (MallocngBlock γ) rb.x8 rb_ret.x0 encBytes outPad
        hsret48 houtPad henc_pos (by omega) hbufNe hbufBnd
      sep_rw [hpack_self]; sep_rw [hheap]; sep_rw [hres]; sep_cancel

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
