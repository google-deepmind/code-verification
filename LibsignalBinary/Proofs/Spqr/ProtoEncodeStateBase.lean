/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Base (`LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase`)

Shared callee dependency bundle (`ProtoEncodeCompositeLenDeps`), 144-byte stack frame and
`+0x710` epilogue contract, `Dfrac`-polymorphic peek/unpeek helpers, and pure wire/hardware
`CLZ` identities for `PqRatchetState::encode_to_vec` in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit Reaches StackBelow regsOwn
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_elim_left sepConj_mono_left sepConj_mono_right pers_dup
)
open Carbon.Pure (word128OfBytesLE_leBytes128)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ MMAP_THRESHOLD mallocPhysCost mallocSlotsCost
)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeUint64Field encodeInt32Field
  encodeBytesField encodeMessage encodeOptMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen u64VarintFieldEncodedLen i32VarintFieldEncodedLen
  varintLen_bounds hwVarintLen_eq_ofNat_varintLen protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  ProtoAuthenticatorOwn ProtoPolyEncoderOwn ProtoPolyDecoderOwn
  ChainEpochPBOwn ChainPBOwn
  reaches_pull_pure_4 reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word
  OptProtoAuthenticatorOwn PolynomialEncoderPBOwn PolynomialDecoderPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (prostEncodedLenSpec)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  encodeVarintAtom encLenEpochAtom encLenChainAtom
  encLenChHeaderSentAtom encLenChCt1SampledAtom encLenV1StateAtom
  pqRatchetEncodeToVecAtom pqRatchetEncodeToVecJtAtom
  ProtoEncodePlacement ProtoEncodedLenCodeCtx ProtoEncodeCodeCtx
  reserveStepPhys mallocPhysCost_le_reserveStepPhys mallocSlotsCost_le_32
  SpqrByteVecCapOwn spqrByteVecCapOwn_zero_to_own spqrByteVecCapOwn_pos_to_own
  uninit_split_at encodeMessage_length encodeOptMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (
  encodeVarint_len_pos bv64_ofNat_add_one prost_encode_varint_cap_atom_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (
  countLeadingZeros64_bitvec_eq_clz bv64_ofNat_add VecCapFacts
  spqrByteVecCapOwn_drop_pure
)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsg (
  ctx_encoded_len_of_encode memcpy_uninit_in_ctx
)

/-! ## 1. Composite `encoded_len` Bundle, Environment, & Allocator Budgets -/

/-- Bundle of the 5 composite `Message::encoded_len` contracts from `ProtoEncodedLenTop` and
`ProtoEncodedLen`, instantiated in `ProtoEncodeState`. -/
structure ProtoEncodeCompositeLenDeps (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) : Prop where
  enc_len_epoch : ∀ (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
      (dq : Dfrac) (ep : ChainEpochPB),
    AbiCallOk onExit (pl.atomAddr encLenEpochAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainEpochPBOwn block selfPtr dq ep)
        (ChainEpochPB.encodedLen ep) 16)
  enc_len_chain : ∀ (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
      (dq : Dfrac) (ch : ChainPB),
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch)
        (ChainPB.encodedLen ch) 96)
  enc_len_ch_header_sent : ∀ (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
      (dq : Dfrac) (v : V1State.Chunked.HeaderSent),
    AbiCallOk onExit (pl.atomAddr encLenChHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn block selfPtr dq v)
        (V1State.Chunked.HeaderSent.encodedLen v) 48)
  enc_len_ch_ct1_sampled : ∀ (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
      (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled),
    AbiCallOk onExit (pl.atomAddr encLenChCt1SampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn block selfPtr dq v)
        (V1State.Chunked.Ct1Sampled.encodedLen v) 48)
  enc_len_v1_state : ∀ (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
      (dq : Dfrac) (pb : V1State),
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80)

/-- Shared code/placement/callee environment for `PqRatchetState::encode_to_vec` stages. -/
structure StateEncEnv (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) : Prop where
  hpl : ProtoEncodePlacement pl
  hctx : ctx ⊢ ProtoEncodeCodeCtx pl
  hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  comp : ProtoEncodeCompositeLenDeps onExit pl ctx

namespace StateEncEnv

theorem code_self {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (env : StateEncEnv onExit pl ctx) : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl := by
  refine Entails.trans env.hctx ?_; unfold ProtoEncodeCodeCtx; sep_cancel
theorem ro_jt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (env : StateEncEnv onExit pl ctx) : ctx ⊢ RODataAtomLoaded pqRatchetEncodeToVecJtAtom pl := by
  refine Entails.trans env.hctx ?_; unfold ProtoEncodeCodeCtx; sep_cancel
theorem code_varint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (env : StateEncEnv onExit pl ctx) : ctx ⊢ CodeAtomLoaded encodeVarintAtom pl := by
  refine Entails.trans env.hctx ?_; unfold ProtoEncodeCodeCtx ProtoVarintBase.ProtoVarintCodeCtx; sep_cancel
theorem ctx_len {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (env : StateEncEnv onExit pl ctx) : ctx ⊢ ProtoEncodedLenCodeCtx pl :=
  ctx_encoded_len_of_encode env.hctx
theorem memcpy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (env : StateEncEnv onExit pl ctx) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs) :=
  memcpy_uninit_in_ctx dq srcBs env.hsym_memcpy env.hmemcpy
theorem enc_varint_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    [SepPersistent ctx] (env : StateEncEnv onExit pl ctx)
    (val vecPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr encodeVarintAtom.id) ctx
      (ProtoVarintBase.prostEncodeVarintCapSpec val vecPtr bufPtr cap bs) :=
  prost_encode_varint_cap_atom_ok val vecPtr bufPtr cap bs env.code_varint

end StateEncEnv

/-- Exact physical heap cost of `PqRatchetState::encode_to_vec(st)` (`0` when empty). -/
@[expose] def pqRatchetEncodePhysNeed (st : PqRatchetState) : Nat :=
  if (encodeState st).length = 0 then 0 else mallocPhysCost (encodeState st).length
/-- Exact VMA-slot cost of `PqRatchetState::encode_to_vec(st)` (`0` when empty). -/
@[expose] def pqRatchetEncodeSlotsNeed (st : PqRatchetState) : Nat :=
  if (encodeState st).length = 0 then 0 else mallocSlotsCost (encodeState st).length
/-- Stack budget of `PqRatchetState::encode_to_vec` (`144` B own frame + max(`176`, `allocStackNeed`)). -/
@[expose] def pqRatchetEncodeStackNeed (allocStackNeed : Nat) : Nat :=
  144 + Nat.max 176 allocStackNeed

theorem pqRatchetEncodePhysNeed_le_reserveStepPhys (st : PqRatchetState) :
    pqRatchetEncodePhysNeed st ≤ reserveStepPhys (encodeState st).length := by
  unfold pqRatchetEncodePhysNeed; split <;> [omega; exact mallocPhysCost_le_reserveStepPhys (Nat.le_refl _)]

theorem pqRatchetEncodeSlotsNeed_le_32 (st : PqRatchetState) :
    pqRatchetEncodeSlotsNeed st ≤ 32 := by
  unfold pqRatchetEncodeSlotsNeed; split <;> [omega; exact mallocSlotsCost_le_32 _]

theorem req_le_max_of_phys_avail {req physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail)
    (hbound : req ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    req ≤ MAX_MALLOC_REQ := by
  rcases hbound with h | hpa
  · exact h
  · unfold mallocPhysCost at hcost
    by_cases hlt : req < MMAP_THRESHOLD
    · unfold MMAP_THRESHOLD at hlt; unfold MAX_MALLOC_REQ; omega
    · simp only [hlt, ↓reduceIte] at hcost
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at hcost; omega

/-! ## 2. Pure Wire-Encoding, Hardware `CLZ`, & Niche Branch Lemmas -/

theorem encodeKey_3_varint : encodeKey 3#32 .varint = [0x18#8] := by decide
theorem encodeKey_5_varint : encodeKey 5#32 .varint = [0x28#8] := by decide
theorem encodeKey_4_lenDelim : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide
theorem encodeKey_5_lenDelim : encodeKey 5#32 .lengthDelimited = [0x2a#8] := by decide
theorem encodeKey_6_lenDelim : encodeKey 6#32 .lengthDelimited = [0x32#8] := by decide
theorem encodeKey_7_lenDelim : encodeKey 7#32 .lengthDelimited = [0x3a#8] := by decide
theorem encodeKey_8_lenDelim : encodeKey 8#32 .lengthDelimited = [0x42#8] := by decide
theorem encodeKey_9_lenDelim : encodeKey 9#32 .lengthDelimited = [0x4a#8] := by decide
theorem encodeKey_10_lenDelim : encodeKey 10#32 .lengthDelimited = [0x52#8] := by decide
theorem encodeKey_11_lenDelim : encodeKey 11#32 .lengthDelimited = [0x5a#8] := by decide

theorem encodeUint64Field_zero (tag : BitVec 32) : encodeUint64Field tag 0#64 = [] := rfl
theorem encodeUint64Field_ne_zero (tag : BitVec 32) (v : BitVec 64) (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  unfold encodeUint64Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem u64Field_split {tag : BitVec 32} {v : BitVec 64} {curBs : List (BitVec 8)}
    {k : BitVec 8} {rem cap : Nat} (hkey : encodeKey tag .varint = [k]) (hne : v ≠ 0#64)
    (hfit : curBs.length + (encodeUint64Field tag v).length + rem ≤ cap) :
    encodeUint64Field tag v = [k] ++ encodeVarint v ∧
    curBs.length + 1 + (encodeVarint v).length + rem ≤ cap := by
  have henc : encodeUint64Field tag v = [k] ++ encodeVarint v := by
    rw [encodeUint64Field_ne_zero tag v hne, hkey]
  refine ⟨henc, ?_⟩; rw [henc, List.length_append, List.length_singleton] at hfit; omega

theorem encodeInt32Field_zero (tag : BitVec 32) : encodeInt32Field tag 0#32 = [] := rfl
theorem encodeInt32Field_ne_zero (tag v : BitVec 32) (hv : v ≠ 0#32) :
    encodeInt32Field tag v = encodeKey tag .varint ++ encodeVarint (v.signExtend 64) := by
  unfold encodeInt32Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem sext32_trunc32 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  ext i hi; rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, decide_eq_true (by omega : i < 64)]
  simp only [hi, ↓reduceIte, Bool.true_and, BitVec.getLsbD_eq_getElem hi]

theorem i32Field_split {tag v : BitVec 32} {curBs : List (BitVec 8)}
    {k : BitVec 8} {rem cap : Nat} (hkey : encodeKey tag .varint = [k]) (hne : v ≠ 0#32)
    (hfit : curBs.length + (encodeInt32Field tag v).length + rem ≤ cap) :
    encodeInt32Field tag v = [k] ++ encodeVarint (v.signExtend 64) ∧
    curBs.length + 1 + (encodeVarint (v.signExtend 64)).length + rem ≤ cap := by
  have henc : encodeInt32Field tag v = [k] ++ encodeVarint (v.signExtend 64) := by
    rw [encodeInt32Field_ne_zero tag v hne, hkey]
  refine ⟨henc, ?_⟩; rw [henc, List.length_append, List.length_singleton] at hfit; omega

theorem hw_i32_field_len_64 {v : BitVec 32} (hv : v ≠ 0#32) :
    ((((((v.signExtend 64 ||| 1#64).clz ^^^ 0x3f#64) +
        (((v.signExtend 64 ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) + 1#64) =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  rw [hwVarintLen_eq_ofNat_varintLen]
  have hb := varintLen_bounds (v.signExtend 64)
  rw [bv64_ofNat_add_one (by omega)]; unfold i32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

theorem hw_u32_maxjump_len_64 {v : BitVec 32} (hv : v ≠ 0#32) :
    ((((((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64) +
        (((v.zeroExtend 64 ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) + 3#64) =
      BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  rw [hwVarintLen_eq_ofNat_varintLen]
  have hb := varintLen_bounds (v.zeroExtend 64)
  change BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + BitVec.ofNat 64 3 = _
  rw [bv64_ofNat_add (by omega)]; unfold u32VarintFieldEncodedLen; simp [hv]; congr 1; omega

theorem hw_msg_wrap_len {M : Type} (encodeRaw : M → List (BitVec 8)) (tag : BitVec 32) (m : M)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32)
    (hfit : (encodeMessage encodeRaw tag m).length < 2 ^ 64) :
    (BitVec.ofNat 64 (encodeRaw m).length +
      (((((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) +
         (((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6)) +
      1#64 =
      BitVec.ofNat 64 (encodeMessage encodeRaw tag m).length := by
  have hm := encodeMessage_length encodeRaw tag m htag
  rw [hm] at hfit ⊢
  rw [hwVarintLen_eq_ofNat_varintLen, bv64_ofNat_add (by omega), bv64_ofNat_add_one (by omega)]
  congr 1; omega

theorem hw_msg_wrap_hi {M : Type} (encodeRaw : M → List (BitVec 8)) (tag : BitVec 32) (m : M)
    (htag : tag ≥ 1#32 ∧ tag ≤ 15#32)
    (hfit : (encodeMessage encodeRaw tag m).length < 2 ^ 64) :
    (((((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) +
        (((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6) <
      (BitVec.ofNat 64 (encodeRaw m).length +
        (((((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) +
           (((BitVec.ofNat 64 (encodeRaw m).length ||| 1#64).clz ^^^ 0x3f#64) <<< 3)) + 0x49#64) >>> 6)) +
        1#64 := by
  rw [hw_msg_wrap_len encodeRaw tag m htag hfit, hwVarintLen_eq_ofNat_varintLen]
  have hm := encodeMessage_length encodeRaw tag m htag
  rw [hm] at hfit ⊢
  have hb := varintLen_bounds (BitVec.ofNat 64 (encodeRaw m).length)
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hfit]
  omega

theorem encodeMessage_len_ge_two {M : Type} (encodeRaw : M → List (BitVec 8))
    (tag : BitVec 32) (m : M) (htag : tag ≥ 1#32 ∧ tag ≤ 15#32) :
    2 ≤ (encodeMessage encodeRaw tag m).length := by
  rw [encodeMessage_length encodeRaw tag m htag]
  have hb := varintLen_bounds (BitVec.ofNat 64 (encodeRaw m).length)
  omega

theorem encodeState_eq (st : PqRatchetState) :
    encodeState st =
      encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
      encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
      match st.inner with
      | none => []
      | some (.v1 v) => encodeMessage V1State.encodeRaw 3#32 v := by
  unfold encodeState PqRatchetState.encode PqRatchetState.encodeRaw
  cases st.inner with
  | none => rfl
  | some i => cases i; rfl

theorem encodeState_len_zero (st : PqRatchetState) (h0 : (encodeState st).length = 0) :
    st.versionNegotiation = none ∧ st.chain = none ∧ st.inner = none ∧ encodeState st = [] := by
  have heq := encodeState_eq st
  have hnil : encodeState st = [] := List.eq_nil_of_length_eq_zero h0
  rw [heq, List.length_append, List.length_append] at h0
  have hvn : st.versionNegotiation = none := by
    cases h : st.versionNegotiation with
    | none => rfl
    | some vn =>
      rw [h] at h0; dsimp only [encodeOptMessage] at h0
      have := encodeMessage_len_ge_two VersionNegotiationPB.encodeRaw 1#32 vn ⟨by decide, by decide⟩
      omega
  have hch : st.chain = none := by
    cases h : st.chain with
    | none => rfl
    | some ch =>
      rw [h] at h0; dsimp only [encodeOptMessage] at h0
      have := encodeMessage_len_ge_two ChainPB.encodeRaw 2#32 ch ⟨by decide, by decide⟩
      omega
  have hin : st.inner = none := by
    cases h : st.inner with
    | none => rfl
    | some i =>
      cases i with | v1 v =>
      rw [h] at h0; dsimp only at h0
      have := encodeMessage_len_ge_two V1State.encodeRaw 3#32 v ⟨by decide, by decide⟩
      omega
  exact ⟨hvn, hch, hin, hnil⟩

theorem cmn_one_cap_eq_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro h; have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
theorem cmn_two_cap_eq_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 2#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro h; have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega
theorem cmn_three_cap_eq_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 3#64 == 0#64) = false := by
  rw [Bool.eq_false_iff]; intro h; have hnat := congrArg BitVec.toNat (beq_iff_eq.mp h)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat; omega

theorem ult_xor_sign_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ult (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) 11#64 = false := by
  rw [BitVec.ult, Bool.eq_false_iff]; intro hlt
  have h63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have htb : Nat.testBit cap 63 = false := Nat.testBit_lt_two_pow hcap
    simp [htb]
  have hge : 2 ^ 63 ≤ (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat := by
    by_contra hlt63
    have hf := Nat.testBit_lt_two_pow
      (x := (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat) (i := 63) (by omega)
    exact Bool.false_ne_true (hf.symm.trans h63)
  simp only [decide_eq_true_eq] at hlt; change _ < 11 at hlt; omega

theorem ofNat64_msb_false {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow h]

/-! ## 3. `SpqrByteVecCapOwn` Open Helpers & `Dfrac`-Polymorphic Peek/Unpeek -/

theorem spqrByteVecCapOwn_open_byte {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (hvf : VecCapFacts vecPtr bufPtr cap) (hle : curBs.length + 1 ≤ cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) 1 ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + 1)) (cap - (curBs.length + 1)) := by
  refine Entails.trans (spqrByteVecCapOwn_drop_pure cap curBs (by omega)) ?_
  rw [uninit_split_at bufPtr curBs.length 1 cap hle hvf.2.2.2]; sep_perm

theorem spqrByteVecCapOwn_open_slice {vecPtr bufPtr : BitVec 64} {cap : Nat}
    (curBs : List (BitVec 8)) (n : Nat) (hvf : VecCapFacts vecPtr bufPtr cap)
    (hle : curBs.length + n ≤ cap) (hpos : 0 < cap) :
    SpqrByteVecCapOwn vecPtr bufPtr cap curBs ⊢
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 curBs.length) ∗ ptsTo bufPtr .full curBs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 curBs.length) n ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (curBs.length + n)) (cap - (curBs.length + n)) := by
  refine Entails.trans (spqrByteVecCapOwn_drop_pure cap curBs hpos) ?_
  rw [uninit_split_at bufPtr curBs.length n cap hle hvf.2.2.2]; sep_perm

theorem reaches_unpeek {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Whole Word Rest Frame : SepProp} {post : BitVec 64 → SepProp}
    (hrepack : (Word ∗ Rest) ⊢ Whole) (hperm : P ⊢ (Word ∗ Rest) ∗ Frame)
    (hk : Reaches onExit pc (Whole ∗ Frame) post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hperm (sepConj_mono_left Frame hrepack)) hk

theorem reaches_peek_byteVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrByteVecOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  let tailOwn : SepProp :=
    ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo bufPtr dq bs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)
  have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ tailOwn) ⊢ SpqrByteVecOwn block p dq bs := by
    dsimp only [SpqrByteVecOwn, tailOwn]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hpure (by sep_perm)
  exact Reaches.mono_pre (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) hrep)

private theorem reaches_peek_nestedVec {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (vecs : List (List (BitVec 8))) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ SpqrNestedByteVecOwn block p dq vecs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrNestedByteVecOwn block p dq vecs) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [SpqrNestedByteVecOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun cap => ?_
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun bufPtr => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hpure => ?_
  let tailOwn : SepProp :=
    ptsToU64 (p + 8#64) dq bufPtr ∗ ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 vecs.length) ∗
    (if cap = 0 then emp else SpqrByteVecSliceOwn block bufPtr dq vecs ∗
      if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗ block bufPtr (cap * 24) else emp)
  have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ tailOwn) ⊢ SpqrNestedByteVecOwn block p dq vecs := by
    dsimp only [SpqrNestedByteVecOwn, tailOwn]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hpure (by sep_perm)
  exact Reaches.mono_pre (by dsimp only [tailOwn]; sep_perm) (hk cap tailOwn (by omega) hrep)

theorem reaches_peek_polyEncoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  refine reaches_peek_nestedVec p dq (pbToProtoPolyEncoder pb).pts (by sep_frame; exact Entails.rfl)
    fun cap vrest hcap hvrep => ?_
  let rest : SepProp := vrest ∗ SpqrNestedByteVecOwn block (p + 0x18#64) dq (pbToProtoPolyEncoder pb).polys ∗
    ptsToU32 (p + 0x30#64) dq (pbToProtoPolyEncoder pb).idx ∗ ptsTo (p + 0x34#64) dq pad
  have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb := by
    dsimp only [PolynomialEncoderPBOwn, ProtoPolyEncoderOwn, rest]
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
  exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk cap rest hcap hrep)

theorem reaches_peek_polyDecoder {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn]
  rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
  rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
  refine reaches_peek_nestedVec p dq (pbToProtoPolyDecoder pb).pts (by sep_frame; exact Entails.rfl)
    fun cap vrest hcap hvrep => ?_
  let rest : SepProp := vrest ∗ ptsToU32 (p + 0x18#64) dq (pbToProtoPolyDecoder pb).ptsNeeded ∗
    ptsToU32 (p + 0x1c#64) dq (pbToProtoPolyDecoder pb).polys ∗
    ptsToU8 (p + 0x20#64) dq (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) ∗
    ptsTo (p + 0x21#64) dq pad
  have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb := by
    dsimp only [PolynomialDecoderPBOwn, ProtoPolyDecoderOwn, rest]
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
    refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
  exact Reaches.mono_pre (by dsimp only [rest]; sep_perm) (hk cap rest hcap hrep)

theorem reaches_peek_optAuth {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), (w + 2#64 == 0#64) = false →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [OptProtoAuthenticatorOwn]
  cases opt with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail) ⊢
        OptProtoAuthenticatorOwn block p dq none := by
      dsimp only [OptProtoAuthenticatorOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide) hrep)
  | some a =>
    dsimp only [ProtoAuthenticatorOwn]; rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    refine reaches_peek_byteVec p dq a.rootKey (by sep_frame; exact Entails.rfl)
      fun cap vrest hcap hvrep => ?_
    let rest : SepProp := vrest ∗ SpqrByteVecOwn block (p + 24#64) dq a.macKey
    have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq (some a) := by
      dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn, rest]
      refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
      refine Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ _) (sepConj_mono_left _ hvrep)
    exact Reaches.mono_pre (by dsimp only [rest]; sep_perm)
      (hk (BitVec.ofNat 64 cap) rest (cmn_two_cap_eq_false hcap) hrep)

/-- Pure invariant relating `V1State` to its leading 64-bit word `x28 = [selfPtr + 0x80]`. -/
@[expose] def V1Word0Spec (v : V1State) (w : BitVec 64) : Prop :=
  (w + 3#64 == 0#64) = false ∧
  match v.innerState with
  | none                           => w = nicheMinus2Word
  | some (.keysUnsampled _)        => w = 0x8000000000000000#64
  | some (.keysSampled _)          => w = 0x8000000000000001#64
  | some (.headerSent _)           => w = 0x8000000000000002#64
  | some (.ct1Received _)          => w = 0x8000000000000003#64
  | some (.ekSentCt1Received _)    => w = 0x8000000000000004#64
  | some (.noHeaderReceived _)     => w = 0x8000000000000005#64
  | some (.headerReceived _)       => w = 0x8000000000000006#64
  | some (.ct1Sampled c)           =>
      (w + 2#64 == 0#64) = false ∧
      BitVec.ult (w ^^^ 0x8000000000000000#64) 11#64 = false ∧
      (w + 1#64 == 0#64) = c.uc.isNone
  | some (.ekReceivedCt1Sampled _) => w = 0x8000000000000008#64
  | some (.ct1Acknowledged _)      => w = 0x8000000000000009#64
  | some (.ct2Sampled _)           => w = 0x800000000000000a#64

theorem reaches_peek_v1State {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (v : V1State) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ V1StatePBOwn block p dq v ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), V1Word0Spec v w →
      ((ptsToU64 p dq w ∗ rest) ⊢ V1StatePBOwn block p dq v) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; let ⟨is⟩ := v; dsimp only [V1StatePBOwn]
  cases is with
  | none =>
    rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
    have hrep : (ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail) ⊢
        V1StatePBOwn block p dq ⟨none⟩ := by
      dsimp only [V1StatePBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left hp Entails.rfl
    exact Reaches.mono_pre (by sep_perm) (hk nicheMinus2Word _ ⟨by decide, rfl⟩ hrep)
  | some s =>
    cases s with
    | ct1Sampled c =>
      dsimp only [ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn]
      rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hcp => ?_
      let tailPolys := ProtoPBDefs.OptPolyEncoderPBOwn block (p + 0x80#64) dq c.sendingCt1 ∗
        ProtoPBDefs.OptPolyDecoderPBOwn block (p + 0xb8#64) dq c.receivingEk
      cases huc : c.uc with
      | none =>
        dsimp only; rw [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_left]
        refine Reaches.exists_left fun tail => ?_
        rw [Carbon.sepConj_assoc, Carbon.sepConj_assoc]; refine Reaches.pure_left fun hup => ?_
        let rest := ptsTo (p + 8#64) dq tail ∗ tailPolys
        have hrep : (ptsToU64 p dq vecNoneNicheWord ∗ rest) ⊢
            V1StatePBOwn block p dq ⟨some (.ct1Sampled c)⟩ := by
          dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, rest]; rw [huc]
          change (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ tailPolys) ⊢
            ⌜_⌝ ∗ (∃ₛ x, _) ∗ tailPolys
          rw [← Carbon.sepConj_assoc]
          refine Entails.trans ?_ (pure_sepConj_intro_left hcp Entails.rfl)
          exact sepConj_mono_left _ (by refine Entails.trans ?_ (sepExists_intro _ tail); exact pure_sepConj_intro_left hup Entails.rfl)
        exact Reaches.mono_pre (by dsimp only [rest, tailPolys]; sep_perm)
          (hk vecNoneNicheWord rest ⟨by decide, by decide, by decide, by simp [huc]; decide⟩ hrep)
      | some u =>
        dsimp only [UnchunkedCt1SentPBOwn]; rw [Carbon.sepConj_assoc, Carbon.sepConj_assoc]
        refine Reaches.pure_left fun hup => ?_
        refine reaches_peek_byteVec p dq u.hdr (by sep_frame; exact Entails.rfl)
          fun cap vrest hcap hvrep => ?_
        let ucTail := SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗
          SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
          OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗
          ptsToU64 (p + 0x78#64) dq u.epoch
        let rest := vrest ∗ ucTail ∗ tailPolys
        have hrep : (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢
            V1StatePBOwn block p dq ⟨some (.ct1Sampled c)⟩ := by
          dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn, OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, rest]
          rw [huc]
          change (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest ∗ ucTail ∗ tailPolys) ⊢
            ⌜_⌝ ∗ (⌜_⌝ ∗ SpqrByteVecOwn block p dq u.hdr ∗ ucTail) ∗ tailPolys
          rw [← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc]
          refine Entails.trans ?_ (pure_sepConj_intro_left hcp Entails.rfl)
          exact sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ hvrep)
            (pure_sepConj_intro_left hup Entails.rfl))
        have hw : V1Word0Spec ⟨some (.ct1Sampled c)⟩ (BitVec.ofNat 64 cap) :=
          ⟨cmn_three_cap_eq_false hcap, cmn_two_cap_eq_false hcap, ult_xor_sign_11_false hcap,
           by rw [huc, Option.isNone_some]; exact cmn_one_cap_eq_false hcap⟩
        exact Reaches.mono_pre (by dsimp only [rest, ucTail, tailPolys]; sep_perm) (hk (BitVec.ofNat 64 cap) rest hw hrep)
    | _ =>
      rw [Carbon.sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
      rw [Carbon.sepConj_assoc]; refine Reaches.pure_left fun hp => ?_
      rw [Carbon.sepConj_assoc]
      exact hk _ _ ⟨by decide, rfl⟩ (by
        dsimp only [V1StatePBOwn]; refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hp Entails.rfl)

/-! ## 4. 144-Byte Stack Frame, `SavedRegs144`, & `+0x710` Epilogue Contract -/

/-- Preservation of AAPCS64 callee-saved SIMD low halves `D8..D15` relative to `rb`. -/
structure SimdD8To15Eq (rb r : MachineRegs) : Prop where
  d8_eq  : r.simd.v8.truncate 64  = rb.simd.v8.truncate 64  := by rfl
  d9_eq  : r.simd.v9.truncate 64  = rb.simd.v9.truncate 64  := by rfl
  d10_eq : r.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl
  d11_eq : r.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl
  d12_eq : r.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl
  d13_eq : r.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl
  d14_eq : r.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl
  d15_eq : r.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl

/-- Stack-pointer and SIMD callee-saved invariant across `PqRatchetState::encode_to_vec` (`sp = rb.sp - 144`). -/
abbrev SavedRegs144 (rb r : MachineRegs) : Prop :=
  r.sp = rb.sp - 144#64 ∧ SimdD8To15Eq rb r

theorem savedRegs144_step {rb r r' : MachineRegs} (hs : SavedRegs144 rb r)
    (hsp : r'.sp = r.sp := by rfl) (hsimd : r'.simd = r.simd := by rfl) :
    SavedRegs144 rb r' := by
  refine ⟨hsp.trans hs.1, ?_⟩
  rcases hs.2 with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨by rw [hsimd, h8], by rw [hsimd, h9], by rw [hsimd, h10], by rw [hsimd, h11],
         by rw [hsimd, h12], by rw [hsimd, h13], by rw [hsimd, h14], by rw [hsimd, h15]⟩

theorem savedRegs144_call {rb r rb_ret r' : MachineRegs} (hs : SavedRegs144 rb r)
    (hcs : CalleeSavedPreserved r rb_ret)
    (hsp : r'.sp = r.sp := by rfl) (hsimd : r'.simd = rb_ret.simd := by rfl) :
    SavedRegs144 rb r' := by
  refine ⟨hsp.trans hs.1, ?_⟩
  rcases hs.2 with ⟨h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨by rw [hsimd, hcs.d8_eq, h8], by rw [hsimd, hcs.d9_eq, h9],
         by rw [hsimd, hcs.d10_eq, h10], by rw [hsimd, hcs.d11_eq, h11],
         by rw [hsimd, hcs.d12_eq, h12], by rw [hsimd, hcs.d13_eq, h13],
         by rw [hsimd, hcs.d14_eq, h14], by rw [hsimd, hcs.d15_eq, h15]⟩

/-- Scratch (`+0x00..+0x18`) and saved GP register pairs (`+0x30..+0x90`) of the 144-byte frame. -/
@[expose] def StateScratchSaved (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsToUninit sp0 24 ∗
  ptsTo (sp0 + 0x30#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 0x40#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp0 + 0x50#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 0x60#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp0 + 0x70#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 0x80#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-- Continuation obligation at epilogue `+0x710`, decoupling jump-table arms from stack/heap cleanup. -/
@[expose] def EpilogueJoin {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (ctx : SepProp) (rb : MachineRegs) (outVecPtr bufPtr : BitVec 64)
    (cap : Nat) (fullBs : List (BitVec 8)) (payloadOwn rest : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ r : MachineRegs, SavedRegs144 rb r → r.x27 = outVecPtr →
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) 176 ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap fullBs ∗ payloadOwn ∗ rest) post

private theorem ptsToU64_pair_eq_128 (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) = ptsTo addr .full (leBytes128 (b ++ a)) := by
  change (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) = _
  rw [Carbon.array_leBytes128_append64 b a,
      ptsTo_append (by have h1 : (leBytes64 a).length = 8 := rfl; have h2 : (leBytes64 b).length = 8 := rfl; omega)]
  rfl

private theorem reaches_pull_pure_5_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D X rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ X ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜P⌝ ∗ X) ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ D ∗ (⌜P⌝ ∗ X) ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ X ∗ rest))
    (Reaches.pure_left hk)

theorem state_epilogue_710_epilogue {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (rb r : MachineRegs) (outVecPtr bufPtr : BitVec 64)
    (cap extraStack : Nat) (fullBs : List (BitVec 8)) (tailPost : SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded pqRatchetEncodeToVecAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 144 + extraStack ≤ rb.sp.toNat)
    (hout_bnd : outVecPtr.toNat + 24 ≤ 2 ^ 64) (hout_al : outVecPtr.toNat % 8 = 0)
    (hfull : fullBs.length = cap) (hs : SavedRegs144 rb r) (hx27 : r.x27 = outVecPtr) :
    Reaches onExit (pl.atomAddr pqRatchetEncodeToVecAtom.id + 0x710#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 144#64) extraStack ∗
        StateScratchSaved (rb.sp - 144#64) rb ∗
        SpqrByteVecCapOwn (rb.sp - 144#64 + 0x18#64) bufPtr cap fullBs ∗
        ptsToUninit outVecPtr 24 ∗
        tailPost)
      (fun pc => ⌜pc = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp (144 + extraStack) ∗
        (SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs ∗ tailPost)) := by
  have hsp0_val : (rb.sp - 144#64).toNat = rb.sp.toNat - 144 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ rb.sp.toNat; omega)
  have _hsp0_al : (rb.sp - 144#64).toNat % 16 = 0 := by rw [hsp0_val]; omega
  have _hsp0_bnd : (rb.sp - 144#64).toNat + 144 ≤ 2 ^ 64 := by have := rb.sp.isLt; omega
  conv => arg 3; arg 2; arg 2; arg 2; arg 2; arg 1; unfold SpqrByteVecCapOwn
  refine reaches_pull_pure_5_left fun ⟨_, _hle, hc63, hbne, hbbd⟩ => ?_
  have ha20 : (rb.sp - 144#64 + 0x18#64) + 8#64 = rb.sp - 144#64 + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha28 : (rb.sp - 144#64 + 0x18#64) + 16#64 = rb.sp - 144#64 + 0x28#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha20, ha28, hfull]
  have hr_sp : r.sp = rb.sp - 144#64 := hs.1
  conv => arg 3; arg 2; arg 1; rw [show r = { r with sp := rb.sp - 144#64, x27 := outVecPtr } by
    cases r; dsimp at hr_sp hx27; subst hr_sp hx27; rfl]
  have hpair_sp := ptsToU64_pair_eq_128 (rb.sp - 144#64 + 0x18#64) (BitVec.ofNat 64 cap) bufPtr
  rw [ha20] at hpair_sp
  sep_rw [Entails.of_eq hpair_sp]
  have huninit24 : ptsToUninit outVecPtr 24 =
      (ptsToUninit outVecPtr 16 ∗ ptsToUninit (outVecPtr + 16#64) 8) :=
    ptsToUninit_add (addr := outVecPtr) (m := 16) (n := 8) (by decide)
  rw [huninit24]
  dsimp only [StateScratchSaved]
  sym_steps
  rw [← ptsToU64_pair_eq_128 outVecPtr (BitVec.ofNat 64 cap) bufPtr]
  sym_stack_free
  have hpack_out :
      (ptsToU64 outVecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (outVecPtr + 8#64) .full bufPtr ∗
        ptsTo (outVecPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        (if cap = 0 then emp else ptsTo bufPtr .full fullBs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 cap) (cap - cap))) ⊢
      SpqrByteVecCapOwn outVecPtr bufPtr cap fullBs := by
    unfold SpqrByteVecCapOwn; rw [hfull]
    exact pure_sepConj_intro_left ⟨hout_bnd, Nat.le_refl _, hc63, hbne, hbbd⟩ Entails.rfl
  rcases hs.2 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have _hcs : CalleeSavedPreserved
      { rb with sp := r.sp, x19 := r.x19, x20 := r.x20, x21 := r.x21, x22 := r.x22,
                x23 := r.x23, x24 := r.x24, x25 := r.x25, x26 := r.x26, x27 := r.x27,
                x28 := r.x28, x29 := r.x29, x30 := r.x30 } r :=
    { d8_eq := hd8, d9_eq := hd9, d10_eq := hd10, d11_eq := hd11,
      d12_eq := hd12, d13_eq := hd13, d14_eq := hd14, d15_eq := hd15 }
  sep_rw [hpack_out]
  rw [Nat.add_comm 144 extraStack]
  sym_ret

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateBase
