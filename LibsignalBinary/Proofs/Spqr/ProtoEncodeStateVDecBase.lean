/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoVarintBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Spqr.ProtoVarint
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf
import LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop

/-!
# SPQR v1.6.0 `PqRatchetState::encode_to_vec` Pure & Separation-Logic Base (`ProtoEncodeStateVDecBase`)

Pure protobuf / bitvector / `CLZ` lemmas, `PqEncDeps` callee bundle, `abiCallOk_with_roData`,
packing helpers, `V1Word0Spec`, and `Dfrac`-polymorphic option-niche peek/unpeek combinators
shared by the ProofLib V5 machine proof of `PqRatchetState::encode_to_vec`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_intro_left pure_sepConj_elim_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  pers_dup Reaches
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyAtom)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSym rustNoAllocShimSpec rdlAllocSpec)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB EpochDirectionPB ChainEpochPB ChainPB VersionNegotiationPB
  ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeKey encodeUint32Field encodeUint64Field encodeInt32Field
  encodeBytesField encodeBytesUncond encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  varintLen_bounds protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn
  OptEpochDirectionPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word OptProtoAuthenticatorOwn
  PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  OptUnchunkedEkSentCt1ReceivedPBOwn
  OptUnchunkedNoHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  OptUnchunkedCt1SentPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  OptUnchunkedCt2SentPBOwn ChunkedCt1SampledPBOwn V1StatePBOwn
  OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  ProtoEncodePlacement ProtoEncodeCodeCtx roData_ptsTo_full
  SpqrByteVecCapOwn encodeMessage_length
)
open LibsignalBinary.Proofs.Spqr.ProtoVarint (bv64_ofNat_add_one)
open LibsignalBinary.Proofs.Spqr.ProtoEncodeMsgABase (VecCapFacts bv64_ofNat_add)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenLeaf (hw_clz_lsr6_eq_varintLen msg_wrap_eq)
open LibsignalBinary.Proofs.Spqr.ProtoEncodedLenTop (
  SepElim peek_byteVec peek_polyEncoder peek_polyDecoder
)

/-! ## 1. Callee Dependency Bundle & `.rodata` Lifting -/

/-- Callee dependency bundle for `spqrPqEncodeToVec` (`PqRatchetState::encode_to_vec`). -/
structure PqEncDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ctx : SepProp) (dq : Dfrac)
    (physAvail slotsAvail allocStackNeed : Nat) : Prop where
  hpl : ProtoEncodePlacement pl
  hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  hctx : ctx ⊢ ProtoEncodeCodeCtx pl
  hmemcpy : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
    (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)

theorem abiCallOk_with_roData {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : ObjDataAtom} {spec : AbiSpec}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hok : AbiCallOk onExit addr ctx { spec with
      pre := fun rb => spec.pre rb ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes })
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    AbiCallOk onExit addr ctx spec := fun rb cap hsp hcap => by
  refine Reaches.mono_pre ?_ (hok rb cap hsp hcap)
  have hdup := Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  dsimp only; exact Entails.trans (sepConj_mono_left _ hdup) (by sep_perm)

/-! ## 2. Separation-Logic Packing & Frame Helpers -/

theorem pq_conseq {P P' Q : SepProp} (h : P ⊢ P') (hk : P' ⊢ Q) : P ⊢ Q := Entails.trans h hk

theorem pq_pull_ex_frame {α : Type} {Φ : α → SepProp} {P R Q : SepProp}
    (hperm : P ⊢ (∃ₛ x, Φ x) ∗ R) (hk : ∀ x, (Φ x ∗ R) ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ R)) (sepExists_elim hk))

theorem pq_pull_pure_frame {φ : Prop} {P R Q : SepProp}
    (hperm : P ⊢ ⌜φ⌝ ∗ R) (hk : φ → R ⊢ Q) : P ⊢ Q :=
  Entails.trans hperm (pure_sepConj_elim_left hk)

theorem pack_ex_pure {α : Type} {P : α → Prop} {Q : α → SepProp} {A : SepProp}
    (x : α) (hp : P x) (h : A ⊢ Q x) : A ⊢ ∃ₛ y, ⌜P y⌝ ∗ Q y :=
  Entails.trans (pure_sepConj_intro_left hp h) (sepExists_intro (fun y => ⌜P y⌝ ∗ Q y) x)

theorem pack_byteVec {block : BitVec 64 → Nat → SepProp} {p bufPtr : BitVec 64}
    {dq : Dfrac} {cap : Nat} {bs : List (BitVec 8)}
    (hp : p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq bufPtr ∗
      ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
      (if cap = 0 then emp else ptsTo bufPtr dq bs ∗
        if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap else emp)) ⊢
      SpqrByteVecOwn block p dq bs := by
  unfold SpqrByteVecOwn
  refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) ?_
  refine Entails.trans (sepExists_intro (fun b =>
    ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if cap = 0 then emp else ptsTo b dq bs ∗
      if dq = .full then ptsToUninit (b + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block b cap else emp)) bufPtr) ?_
  exact sepExists_intro (fun c => ∃ₛ b,
    ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ c ∧ c < 2 ^ 63 ∧ b ≠ 0#64 ∧ b.toNat + c ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
    (if c = 0 then emp else ptsTo b dq bs ∗
      if dq = .full then ptsToUninit (b + BitVec.ofNat 64 bs.length) (c - bs.length) ∗ block b c else emp)) cap

theorem pack_chainPBOwn {block : BitVec 64 → Nat → SepProp} {p lBuf : BitVec 64}
    {dq : Dfrac} {ch : ChainPB} {lCap : Nat}
    (hp : p.toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ lCap ∧ lCap * 112 < 2 ^ 63 ∧
      lBuf ≠ 0#64 ∧ lBuf.toNat % 8 = 0 ∧ lBuf.toNat + lCap * 112 ≤ 2 ^ 64) :
    (ptsToU64 p dq (BitVec.ofNat 64 lCap) ∗ ptsToU64 (p + 8#64) dq lBuf ∗
      ptsToU64 (p + 0x10#64) dq (BitVec.ofNat 64 ch.links.length) ∗
      (if lCap = 0 then emp else ChainEpochPBSliceOwn block lBuf dq ch.links ∗
        if dq = .full then
          ptsToUninit (lBuf + BitVec.ofNat 64 (ch.links.length * 112)) ((lCap - ch.links.length) * 112) ∗
          block lBuf (lCap * 112) else emp) ∗
      SpqrByteVecOwn block (p + 0x18#64) dq ch.nextRoot ∗
      ptsToU64 (p + 0x30#64) dq ch.currentEpoch ∗ ptsToU64 (p + 0x38#64) dq ch.sendEpoch ∗
      OptChainParamsPBOwn (p + 0x40#64) dq ch.params ∗ ptsToU32 (p + 0x4c#64) dq ch.direction) ⊢
      ChainPBOwn block p dq ch := by
  let body (c : Nat) (b : BitVec 64) : SepProp :=
    ⌜p.toNat + 0x50 ≤ 2 ^ 64 ∧ ch.links.length ≤ c ∧ c * 112 < 2 ^ 63 ∧
      b ≠ 0#64 ∧ b.toNat % 8 = 0 ∧ b.toNat + c * 112 ≤ 2 ^ 64⌝ ∗
    ptsToU64 p dq (BitVec.ofNat 64 c) ∗ ptsToU64 (p + 8#64) dq b ∗
    ptsToU64 (p + 0x10#64) dq (BitVec.ofNat 64 ch.links.length) ∗
    (if c = 0 then emp else ChainEpochPBSliceOwn block b dq ch.links ∗
      if dq = .full then
        ptsToUninit (b + BitVec.ofNat 64 (ch.links.length * 112)) ((c - ch.links.length) * 112) ∗
        block b (c * 112) else emp) ∗
    SpqrByteVecOwn block (p + 0x18#64) dq ch.nextRoot ∗
    ptsToU64 (p + 0x30#64) dq ch.currentEpoch ∗ ptsToU64 (p + 0x38#64) dq ch.sendEpoch ∗
    OptChainParamsPBOwn (p + 0x40#64) dq ch.params ∗ ptsToU32 (p + 0x4c#64) dq ch.direction
  change _ ⊢ ∃ₛ c, ∃ₛ b, body c b
  exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
    (Entails.trans (sepExists_intro (body lCap) lBuf) (sepExists_intro (fun c => ∃ₛ b, body c b) lCap))

theorem pack_vecCap_empty {hdrPtr bufPtr : BitVec 64} {cap : Nat}
    (hvf : VecCapFacts hdrPtr bufPtr cap) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full 0#64 ∗
      (if cap = 0 then emp else ptsToUninit bufPtr cap)) ⊢
      SpqrByteVecCapOwn hdrPtr bufPtr cap [] := by
  unfold SpqrByteVecCapOwn
  refine pure_sepConj_intro_left ⟨hvf.1, Nat.zero_le _, hvf.2.1, hvf.2.2.1, hvf.2.2.2⟩ ?_
  have hbuf : (if cap = 0 then emp else ptsToUninit bufPtr cap) ⊢
      (if cap = 0 then emp else ptsTo bufPtr .full [] ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 ([] : List (BitVec 8)).length)
          (cap - ([] : List (BitVec 8)).length)) := by
    split
    · exact Entails.rfl
    · simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
      exact Entails.trans (by sep_perm : ptsToUninit bufPtr cap ⊢ emp ∗ ptsToUninit bufPtr cap)
        (sepConj_mono_left _ (Entails.of_eq (AtomSep.ptsTo_nil bufPtr .full).symm))
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hbuf))

theorem ptsToU64_pair_eq_128 (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes128 (b ++ a)) := by
  change (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) = _
  rw [AtomSep.array_leBytes128_append64 b a,
      ptsTo_append (by have h1 : (leBytes64 a).length = 8 := rfl
                       have h2 : (leBytes64 b).length = 8 := rfl; omega)]
  rfl

/-! ## 3. Pure Wire-Encoding, Hardware `CLZ`, & Direct BitVec Branch Helpers -/

theorem encodeKey_1_varint : encodeKey 1#32 .varint = [0x08#8] := by decide
theorem encodeKey_2_varint : encodeKey 2#32 .varint = [0x10#8] := by decide
theorem encodeKey_3_varint : encodeKey 3#32 .varint = [0x18#8] := by decide
theorem encodeKey_5_varint : encodeKey 5#32 .varint = [0x28#8] := by decide
theorem encodeKey_1_lenDelim : encodeKey 1#32 .lengthDelimited = [0x0a#8] := by decide
theorem encodeKey_2_lenDelim : encodeKey 2#32 .lengthDelimited = [0x12#8] := by decide
theorem encodeKey_3_lenDelim : encodeKey 3#32 .lengthDelimited = [0x1a#8] := by decide
theorem encodeKey_4_lenDelim : encodeKey 4#32 .lengthDelimited = [0x22#8] := by decide

theorem encodeVarint_length_eq (v : BitVec 64) : (encodeVarint v).length = varintLen v :=
  protoEncodedLenVarint_eq_varintLen v

theorem encodeUint64Field_zero (tag : BitVec 32) : encodeUint64Field tag 0#64 = [] := rfl
theorem encodeUint64Field_ne_zero (tag : BitVec 32) (v : BitVec 64) (hv : v ≠ 0#64) :
    encodeUint64Field tag v = encodeKey tag .varint ++ encodeVarint v := by
  unfold encodeUint64Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem encodeInt32Field_zero (tag : BitVec 32) : encodeInt32Field tag 0#32 = [] := rfl
theorem encodeInt32Field_ne_zero (tag v : BitVec 32) (hv : v ≠ 0#32) :
    encodeInt32Field tag v = encodeKey tag .varint ++ encodeVarint (v.signExtend 64) := by
  unfold encodeInt32Field; simp [beq_eq_false_iff_ne.mpr hv]

theorem encodeBytesField_zero (tag : BitVec 32) : encodeBytesField tag [] = [] := rfl
theorem encodeBytesField_ne_zero (tag : BitVec 32) (bs : List (BitVec 8)) (hne : bs.length ≠ 0) :
    encodeBytesField tag bs =
      encodeKey tag .lengthDelimited ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  unfold encodeBytesField encodeBytesUncond
  cases bs with | nil => exact absurd rfl hne | cons _ _ => simp [List.isEmpty, List.append_assoc]

theorem sext32_trunc32 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  ext i hi; rw [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, decide_eq_true (by omega : i < 64)]
  simp only [hi, ↓reduceIte, Bool.true_and, BitVec.getLsbD_eq_getElem hi]

theorem hw_varint_vdec (n : Nat) :
    (((BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) := hw_clz_lsr6_eq_varintLen (BitVec.ofNat 64 n)

theorem hw_varint_vdec_bv (v : BitVec 64) :
    (((BitVec.ofNat 64 (countLeadingZeros (v ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (countLeadingZeros (v ||| 1#64)) ^^^ 63#64) <<< 3) + 73#64) >>> (6 % 64) =
      BitVec.ofNat 64 (varintLen v) := hw_clz_lsr6_eq_varintLen v

theorem hw_i32_field_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.signExtend 64)) + 1#64 = BitVec.ofNat 64 (i32VarintFieldEncodedLen v) := by
  have hb := varintLen_bounds (v.signExtend 64)
  rw [bv64_ofNat_add_one (by omega)]; unfold i32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

theorem hw_u32_field_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + 1#64 =
      BitVec.ofNat 64 (u32VarintFieldEncodedLen v) := by
  rw [← BitVec.ofNat_add]; unfold u32VarintFieldEncodedLen; simp [hv, Nat.add_comm]

theorem hw_u32_maxjump_len_vdec {v : BitVec 32} (hv : v ≠ 0#32) :
    BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + 3#64 = BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen v) := by
  have hb := varintLen_bounds (v.zeroExtend 64)
  change BitVec.ofNat 64 (varintLen (v.zeroExtend 64)) + BitVec.ofNat 64 3 = _
  rw [bv64_ofNat_add (by omega)]; unfold u32VarintFieldEncodedLen; simp [hv]; congr 1; omega

theorem encodeUint32Field_len (tag v : BitVec 32) (htag : tag = 1#32 ∨ tag = 2#32) :
    (encodeUint32Field tag v).length = u32VarintFieldEncodedLen v := by
  unfold encodeUint32Field u32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte, hv, List.length_append,
      encodeVarint_length_eq]
    rcases htag with rfl | rfl <;> simp [encodeKey_1_varint, encodeKey_2_varint]

theorem encodeInt32Field_len (tag v : BitVec 32) (htag : tag = 2#32 ∨ tag = 3#32) :
    (encodeInt32Field tag v).length = i32VarintFieldEncodedLen v := by
  unfold encodeInt32Field i32VarintFieldEncodedLen
  by_cases hv : v = 0#32
  · simp [hv]
  · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte, hv, List.length_append,
      encodeVarint_length_eq]
    rcases htag with rfl | rfl <;> simp [encodeKey_2_varint, encodeKey_3_varint]

theorem varintLen_lt_23 {n : Nat} (hn : n < 23) : varintLen (BitVec.ofNat 64 n) = 1 :=
  (by decide : ∀ k : Fin 23, varintLen (BitVec.ofNat 64 k.val) = 1) ⟨n, hn⟩

theorem chainParams_msg_len (p : ChainParamsPB) :
    (encodeMessage ChainParamsPB.encodeRaw 4#32 p).length =
      (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
  rw [encodeMessage_length ChainParamsPB.encodeRaw 4#32 p ⟨by decide, by decide⟩]
  have hraw : (ChainParamsPB.encodeRaw p).length =
      u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys := by
    unfold ChainParamsPB.encodeRaw
    rw [List.length_append, encodeUint32Field_len 1#32 p.maxJump (Or.inl rfl),
      encodeUint32Field_len 2#32 p.maxOooKeys (Or.inr rfl)]
  have hb1 : u32VarintFieldEncodedLen p.maxJump ≤ 11 := by
    unfold u32VarintFieldEncodedLen; split <;> [omega; (have := (varintLen_bounds (p.maxJump.zeroExtend 64)).2; omega)]
  have hb2 : u32VarintFieldEncodedLen p.maxOooKeys ≤ 11 := by
    unfold u32VarintFieldEncodedLen; split <;> [omega; (have := (varintLen_bounds (p.maxOooKeys.zeroExtend 64)).2; omega)]
  rw [hraw, varintLen_lt_23 (by omega)]; omega

theorem vn_encodeRaw_len (vn : VersionNegotiationPB) :
    (VersionNegotiationPB.encodeRaw vn).length =
      (encodeBytesField 1#32 vn.authKey).length + i32VarintFieldEncodedLen vn.direction +
      i32VarintFieldEncodedLen vn.minVersion +
      (encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams).length := by
  unfold VersionNegotiationPB.encodeRaw
  simp only [List.length_append, encodeInt32Field_len 2#32 vn.direction (Or.inl rfl),
    encodeInt32Field_len 3#32 vn.minVersion (Or.inr rfl)]

theorem authKey_field_len_ne {bs : List (BitVec 8)} (hne : bs.length ≠ 0) :
    (encodeBytesField 1#32 bs).length = 1 + varintLen (BitVec.ofNat 64 bs.length) + bs.length := by
  rw [encodeBytesField_ne_zero 1#32 bs hne, encodeKey_1_lenDelim]
  simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]

theorem authKey_len_bv_eq {bs : List (BitVec 8)} (hne : bs.length ≠ 0) :
    BitVec.ofNat 64 bs.length + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 bs.length)) + 1#64 =
      BitVec.ofNat 64 (encodeBytesField 1#32 bs).length := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1
  have := authKey_field_len_ne hne; omega

theorem bv64_mul_112_shl {n : Nat} (h : n * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 n <<< (7 : Nat)) - (BitVec.ofNat 64 n <<< (4 : Nat)) =
      BitVec.ofNat 64 (n * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h7 : (BitVec.ofNat 64 n <<< (7 : Nat)).toNat = n * 128 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq,
      show 2 ^ 7 = 128 by decide, Nat.mod_eq_of_lt (by omega)]
  have h4 : (BitVec.ofNat 64 n <<< (4 : Nat)).toNat = n * 16 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.shiftLeft_eq,
      show 2 ^ 4 = 16 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h7, h4]; omega), h7, h4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_sub_112 {k : Nat} (h : (k + 1) * 112 < 2 ^ 63) :
    BitVec.ofNat 64 ((k + 1) * 112) - 0x70#64 = BitVec.ofNat 64 (k * 112) := by
  apply BitVec.eq_of_toNat_eq
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h112, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    h112, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem bv64_sub_112_eq_false {k : Nat} (hk : 0 < k) (h : (k + 1) * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 ((k + 1) * 112) == 0x70#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  have h112 : (0x70#64 : BitVec 64).toNat = 112 := by decide
  have hlt1 : (k + 1) * 112 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, h112] at ht; omega

theorem bit63_ofNat_lt62 {n : Nat} (hn : n < 2 ^ 62) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  simp only [BitVec.getLsbD_ofNat, show (63 < 64) = true by decide]
  exact Nat.testBit_lt_two_pow (by omega)

theorem ofNat_add_ne_zero {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    BitVec.ofNat 64 cap + BitVec.ofNat 64 k ≠ 0#64 := fun h => by
  have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega

theorem bv64_cap_addk_eq_false {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 k == 0#64) = false :=
  beq_eq_false_iff_ne.mpr (ofNat_add_ne_zero hcap hk)

theorem bv64_cap_addk_ne_true {cap k : Nat} (hcap : cap < 2 ^ 63) (hk : 0 < k ∧ k ≤ 3) :
    (BitVec.ofNat 64 cap + BitVec.ofNat 64 k != 0#64) = true :=
  bne_iff_ne.mpr (ofNat_add_ne_zero hcap hk)

theorem bv64_cap_add1_eq_false {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
  bv64_cap_addk_eq_false h ⟨by decide, by decide⟩
theorem bv64_cap_add2_eq_false {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 2#64 == 0#64) = false :=
  bv64_cap_addk_eq_false h ⟨by decide, by decide⟩
theorem bv64_cap_add3_eq_false {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 3#64 == 0#64) = false :=
  bv64_cap_addk_eq_false h ⟨by decide, by decide⟩
theorem bv64_cap_add1_ne_true {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 1#64 != 0#64) = true :=
  bv64_cap_addk_ne_true h ⟨by decide, by decide⟩
theorem bv64_cap_add2_ne_true {cap : Nat} (h : cap < 2 ^ 63) : (BitVec.ofNat 64 cap + 2#64 != 0#64) = true :=
  bv64_cap_addk_ne_true h ⟨by decide, by decide⟩

theorem bv64_xor_sign_ult_11_false {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ult (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64) 0xb#64 = false := by
  rw [BitVec.ult, decide_eq_false_iff_not]; intro hlt
  have h63 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hcap]
  have h11 : (BitVec.ofNat 64 cap ^^^ 0x8000000000000000#64).toNat < 11 := hlt
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (i := 63) (by omega)).symm.trans h63)

theorem bv64_msg_wrap_ult_true {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)))
      (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64) = true := by
  rw [msg_wrap_eq, BitVec.ult]; simp only [BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_true (by omega)

theorem bv64_msg_wrap_ule_false {n : Nat} (hfit : 1 + varintLen (BitVec.ofNat 64 n) + n < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 n + BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) + 1#64)
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n))) = false := by
  rw [msg_wrap_eq, BitVec.ule]; simp only [BitVec.toNat_ofNat]
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2; exact decide_eq_false (by omega)

theorem bv64_sub_ult_false {cap cur n : Nat} (hle : cur + n ≤ cap) (hcap : cap < 2 ^ 63) :
    BitVec.ult (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur) (BitVec.ofNat 64 n) = false := by
  rw [BitVec.ult, decide_eq_false_iff_not]
  have hsub : (BitVec.ofNat 64 cap - BitVec.ofNat 64 cur).toNat = cap - cur := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  rw [hsub, BitVec.toNat_ofNat]; omega

theorem bv64_eq_false_of_lt {cap cur : Nat} (hlt : cur < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap == BitVec.ofNat 64 cur) = false := by
  rw [beq_eq_false_iff_ne]
  intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega

theorem bv64_eq_false_of_lt' {cap cur : Nat} (hlt : cur < cap) (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cur == BitVec.ofNat 64 cap) = false := by
  rw [beq_eq_false_iff_ne]
  intro h; have ht := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at ht; omega

/-! ## 4. `V1Word0Spec` & `Dfrac`-Polymorphic Peek/Unpeek Combinators -/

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
      (w + 2#64 != 0#64) = true ∧
      BitVec.ult (w ^^^ 0x8000000000000000#64) 0xb#64 = false ∧
      (w + 1#64 == 0#64) = c.uc.isNone
  | some (.ekReceivedCt1Sampled _) => w = 0x8000000000000008#64
  | some (.ct1Acknowledged _)      => w = 0x8000000000000009#64
  | some (.ct2Sampled _)           => w = 0x800000000000000a#64

section WpHelpers
variable {Q : SepProp}

private theorem wp_sepElim : SepElim (fun P : SepProp => P ⊢ Q) :=
  ⟨fun h hk => Entails.trans h hk, fun hk => sepExists_elim hk, fun hk => pure_sepConj_elim_left hk⟩

theorem wp_pull_ex {α : Type} {Φ : α → SepProp} {R : SepProp}
    (hk : ∀ x, (Φ x ∗ R) ⊢ Q) : ((∃ₛ x, Φ x) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepExists_sepConj_left Φ R)) (sepExists_elim hk)

theorem wp_pull_pure {φ : Prop} {P R : SepProp}
    (hk : φ → (P ∗ R) ⊢ Q) : ((⌜φ⌝ ∗ P) ∗ R) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left hk)

theorem wp_peek_byteVec {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hperm : P ⊢ SpqrByteVecOwn block p dq bs ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ SpqrByteVecOwn block p dq bs) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_byteVec wp_sepElim p dq bs hperm hk

theorem wp_peek_polyEncoder {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialEncoder)
    (hperm : P ⊢ PolynomialEncoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialEncoderPBOwn block p dq pb) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_polyEncoder wp_sepElim p dq pb hperm hk

theorem wp_peek_polyDecoder {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : PolynomialDecoder)
    (hperm : P ⊢ PolynomialDecoderPBOwn block p dq pb ∗ Frame)
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ PolynomialDecoderPBOwn block p dq pb) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  peek_polyDecoder wp_sepElim p dq pb hperm hk

/-- Generic `vecNoneNicheWord` (niche `-1`) option peek combinator for `Option α` whose `some`
    starts with a `SpqrByteVecOwn` (or `Polynomial{Encoder,Decoder}PBOwn`) capacity word. -/
theorem wp_peek_opt_niche1 {α : Type} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option α) (Own : Option α → SepProp)
    (sz : Nat)
    (hnone : Own none = (∃ₛ tail, ⌜p.toNat + sz ≤ 2 ^ 64 ∧ tail.length = sz - 8⌝ ∗
      ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail))
    (hsome : ∀ a,
      (∀ (_ : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
        ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ Own (some a)) →
        (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q),
        (Own (some a) ∗ Frame) ⊢ Q))
    (hperm : P ⊢ Own opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      (w + 1#64 != 0#64) = opt.isSome →
      (w + 2#64 == 0#64) = false →
      (w + 2#64 != 0#64) = true →
      (w + 3#64 == 0#64) = false →
      BitVec.ult (w ^^^ 0x8000000000000000#64) 0xb#64 = false →
      ((ptsToU64 p dq w ∗ rest) ⊢ Own opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_
  cases opt with
  | none =>
    rw [hnone]
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail) (by decide : _ = true) (by decide : _ = false)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hnone]; exact pack_ex_pure tail hp Entails.rfl))
  | some a =>
    exact hsome a fun cap rest hcap hrep =>
      hk (BitVec.ofNat 64 cap) rest (bv64_cap_add1_eq_false hcap) (bv64_cap_add1_ne_true hcap)
        (bv64_cap_add2_eq_false hcap) (bv64_cap_add2_ne_true hcap)
        (bv64_cap_add3_eq_false hcap) (bv64_xor_sign_ult_11_false hcap) hrep

/-- Generic helper for `some a` branch of `wp_peek_opt_niche1` when `Own (some a) = ⌜φ⌝ ∗ SpqrByteVecOwn b p dq v ∗ Tail`. -/
theorem wp_peek_vec_head {block : BitVec 64 → Nat → SepProp} {φ : Prop} {Tail Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hk : ∀ (cap : Nat) (rest : SepProp), cap < 2 ^ 63 →
      ((ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest) ⊢ ⌜φ⌝ ∗ SpqrByteVecOwn block p dq bs ∗ Tail) →
      (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ rest ∗ Frame) ⊢ Q) :
    ((⌜φ⌝ ∗ SpqrByteVecOwn block p dq bs ∗ Tail) ∗ Frame) ⊢ Q := by
  refine wp_pull_pure fun hp => ?_
  refine wp_peek_byteVec p dq bs (by sep_frame; exact Entails.rfl) fun cap vrest hcap hvrep => ?_
  refine Entails.trans (by sep_perm) (hk cap (vrest ∗ Tail) hcap ?_)
  exact pure_sepConj_intro_left hp
    (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ vrest) ∗ Tail)
      (sepConj_mono_left Tail hvrep))

theorem wp_peek_optAuth {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ProtoAuthenticator)
    (hperm : P ⊢ OptProtoAuthenticatorOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      (w + 2#64 == 0#64) = false →
      (w + 2#64 != 0#64) = true →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptProtoAuthenticatorOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptProtoAuthenticatorOwn block p dq) 48 rfl
    (fun a hk' => wp_peek_vec_head p dq a.rootKey hk') hperm
    (fun w r h1 _ h2 h3 _ _ hr => hk w r h1 h2 h3 hr)

/-- Generic `nicheMinus2Word` (niche `-2`) option peek combinator for `Option α` whose `some`
    starts with `OptProtoAuthenticatorOwn` followed by a tail (`Unchunked.{NoHeaderReceived,Ct2Sent}`). -/
theorem wp_peek_opt_niche2_auth {α : Type} {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option α) (Own : Option α → SepProp)
    (getAuth : α → Option ProtoAuthenticator) (tailOf : α → SepProp) (bndOf : α → Prop)
    (hnone : Own none = (∃ₛ tail, ⌜p.toNat + 56 ≤ 2 ^ 64 ∧ tail.length = 48⌝ ∗
      ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail))
    (hsome : ∀ a, Own (some a) = (⌜bndOf a⌝ ∗ OptProtoAuthenticatorOwn block p dq (getAuth a) ∗ tailOf a))
    (hperm : P ⊢ Own opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 2#64 != 0#64) = opt.isSome →
      (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = (getAuth u).isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ Own opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_
  cases opt with
  | none =>
    rw [hnone]
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by decide : _ = false) (by decide : _ = true)
        (fun _ h => nomatch h)
        (by rw [hnone]; exact pack_ex_pure tail hp Entails.rfl))
  | some a =>
    rw [hsome a]; refine wp_pull_pure fun hp => ?_
    refine wp_peek_optAuth p dq (getAuth a) (by sep_frame; exact Entails.rfl) fun w arest heq1 heq2 hne2 harep => ?_
    refine Entails.trans (by sep_perm) (hk w (arest ∗ tailOf a) hne2 heq2 (fun _ hu => by cases hu; exact heq1) ?_)
    rw [hsome a]
    exact pure_sepConj_intro_left hp
      (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ arest) ∗ tailOf a) (sepConj_mono_left _ harep))

theorem wp_peek_optUcEkSentCt1Recv {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.EkSentCt1Received)
    (hperm : P ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedEkSentCt1ReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedEkSentCt1ReceivedPBOwn block p dq) 104 rfl
    (fun u hk' => wp_peek_vec_head p dq u.dk hk') hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optUcCt1Sent {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1Sent)
    (hperm : P ⊢ OptUnchunkedCt1SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedCt1SentPBOwn block p dq) 128 rfl
    (fun u hk' => wp_peek_vec_head p dq u.hdr hk') hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optPolyDec {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialDecoder)
    (hperm : P ⊢ OptPolyDecoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      (w + 1#64 != 0#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyDecoderPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptPolyDecoderPBOwn block p dq) 40 rfl
    (fun d hk' => wp_peek_polyDecoder p dq d (by sep_frame; exact Entails.rfl) hk') hperm
    (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

theorem wp_peek_optPolyEnc {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PolynomialEncoder)
    (hperm : P ⊢ OptPolyEncoderPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      (w + 1#64 != 0#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPolyEncoderPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptPolyEncoderPBOwn block p dq) 56 rfl
    (fun e hk' => wp_peek_polyEncoder p dq e (by sep_frame; exact Entails.rfl) hk') hperm
    (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

theorem wp_peek_optUcHdrSent {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderSent)
    (hperm : P ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderSentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedHeaderSentPBOwn block p dq) 104 rfl
    (fun u hk' => wp_peek_vec_head p dq u.ek hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optUcHdrRecv {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.HeaderReceived)
    (hperm : P ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedHeaderReceivedPBOwn block p dq) 80 rfl
    (fun u hk' => wp_peek_vec_head p dq u.hdr hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optUcCt1SentEkRecv {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct1SentEkReceived)
    (hperm : P ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt1SentEkReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptUnchunkedCt1SentEkReceivedPBOwn block p dq) 128 rfl
    (fun u hk' => wp_peek_vec_head p dq u.es hk') hperm
    (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optUcNoHdrRecv {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.NoHeaderReceived)
    (hperm : P ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 2#64 != 0#64) = opt.isSome →
      (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedNoHeaderReceivedPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche2_auth (block := block) p dq opt
    (OptUnchunkedNoHeaderReceivedPBOwn block p dq)
    (fun u => u.auth) (fun u => ptsToU64 (p + 0x30#64) dq u.epoch)
    (fun _ => p.toNat + 0x38 ≤ 2 ^ 64) rfl (fun _ => rfl) hperm hk

theorem wp_peek_optUcCt2Sent {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option V1State.Unchunked.Ct2Sent)
    (hperm : P ⊢ OptUnchunkedCt2SentPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 2#64 != 0#64) = opt.isSome →
      (w + 2#64 == 0#64) = opt.isNone →
      (∀ u, opt = some u → (w + 1#64 == 0#64) = u.auth.isNone) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptUnchunkedCt2SentPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche2_auth (block := block) p dq opt
    (OptUnchunkedCt2SentPBOwn block p dq)
    (fun u => u.auth) (fun u => ptsToU64 (p + 0x30#64) dq u.epoch)
    (fun _ => p.toNat + 0x38 ≤ 2 ^ 64) rfl (fun _ => rfl) hperm hk

theorem wp_peek_optEpochDir {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option EpochDirectionPB)
    (hperm : P ⊢ OptEpochDirectionPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptEpochDirectionPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptEpochDirectionPBOwn block p dq) 56 rfl
    (fun ed hk' => wp_pull_ex fun pad =>
      wp_peek_vec_head p dq ed.next fun cap r hcap hr =>
        hk' cap r hcap (Entails.trans hr (sepExists_intro (fun x =>
          ⌜p.toNat + 0x38 ≤ 2 ^ 64 ∧ x.length = 4⌝ ∗ SpqrByteVecOwn block p dq ed.next ∗
          SpqrByteVecOwn block (p + 0x18#64) dq ed.prev ∗
          ptsToU32 (p + 0x30#64) dq ed.ctr ∗ ptsTo (p + 0x34#64) dq x) pad)))
    hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optVn {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB)
    (hperm : P ⊢ OptVersionNegotiationPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptVersionNegotiationPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptVersionNegotiationPBOwn block p dq) 48 rfl
    (fun vn hk' => wp_pull_ex fun pad =>
      wp_peek_vec_head p dq vn.authKey fun cap r hcap hr =>
        hk' cap r hcap (Entails.trans hr (sepExists_intro (fun x =>
          ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ x.length = 4⌝ ∗ SpqrByteVecOwn block p dq vn.authKey ∗
          OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
          ptsToU32 (p + 0x24#64) dq vn.direction ∗ ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
          ptsTo (p + 0x2c#64) dq x) pad)))
    hperm (fun w r h1 _ _ _ _ _ hr => hk w r h1 hr)

theorem wp_peek_optChain {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option ChainPB)
    (hperm : P ⊢ OptChainPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 1#64 == 0#64) = opt.isNone →
      (w + 1#64 != 0#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptChainPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q :=
  wp_peek_opt_niche1 p dq opt (OptChainPBOwn block p dq) 80 rfl
    (fun ch hk' => wp_pull_ex fun lCap => wp_pull_ex fun lBuf => wp_pull_pure fun hp =>
      Entails.trans (by sep_perm) (hk' lCap _ (by omega) (pack_chainPBOwn hp)))
    hperm (fun w r h1 h2 _ _ _ _ hr => hk w r h1 h2 hr)

theorem wp_peek_v1State {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (v : V1State)
    (hperm : P ⊢ V1StatePBOwn block p dq v ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp), V1Word0Spec v w →
      ((ptsToU64 p dq w ∗ rest) ⊢ V1StatePBOwn block p dq v) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine Entails.trans hperm ?_; let ⟨is⟩ := v; dsimp only [V1StatePBOwn]
  cases is with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => Entails.trans (by sep_perm)
      (hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) ⟨by decide, rfl⟩
        (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some s =>
    cases s with
    | ct1Sampled c =>
      dsimp only [ChunkedCt1SampledPBOwn]; refine wp_pull_pure fun hcp => ?_
      let tailPolys := OptPolyEncoderPBOwn block (p + 0x80#64) dq c.sendingCt1 ∗
        OptPolyDecoderPBOwn block (p + 0xb8#64) dq c.receivingEk
      refine wp_peek_opt_niche1 p dq c.uc (OptUnchunkedCt1SentPBOwn block p dq) 128 rfl
        (fun u hk' => wp_peek_vec_head p dq u.hdr hk') (by sep_perm)
        fun w ucRest heq1 _ _ hne2 heq3 hult hucRep => ?_
      refine Entails.trans (by dsimp only [tailPolys]; sep_perm)
        (hk w (ucRest ∗ tailPolys) ⟨heq3, hne2, hult, heq1⟩ ?_)
      dsimp only [V1StatePBOwn, ChunkedCt1SampledPBOwn]
      exact pure_sepConj_intro_left hcp
        (Entails.trans (by sep_perm : _ ⊢ (ptsToU64 p dq w ∗ ucRest) ∗ tailPolys)
          (sepConj_mono_left _ hucRep))
    | _ =>
      refine wp_pull_ex fun tail => wp_pull_pure fun hp => ?_
      rw [sepConj_assoc]
      exact hk _ _ ⟨by decide, rfl⟩ (by dsimp only [V1StatePBOwn]; exact pack_ex_pure tail hp Entails.rfl)

theorem wp_peek_optInner {block : BitVec 64 → Nat → SepProp} {P Frame : SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option PqRatchetState.Inner)
    (hperm : P ⊢ OptPqRatchetInnerPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (match opt with | none => w = nicheMinus3Word | some (.v1 v) => V1Word0Spec v w) →
      (w + 3#64 != 0#64) = opt.isSome →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block p dq opt) →
      (ptsToU64 p dq w ∗ rest ∗ Frame) ⊢ Q) : P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptPqRatchetInnerPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk nicheMinus3Word (ptsTo (p + 8#64) dq tail) rfl (by decide)
        (by dsimp only [OptPqRatchetInnerPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some inner =>
    cases inner with | v1 v =>
    refine wp_peek_v1State p dq v (by sep_frame; exact Entails.rfl) fun w vrest hw hvrep => ?_
    have hne3 : (w + 3#64 != 0#64) = true := bne_iff_ne.mpr (beq_eq_false_iff_ne.mp hw.1)
    exact hk w vrest hw hne3 hvrep

theorem wp_peek_optCp {P Frame : SepProp} (p : BitVec 64) (dq : Dfrac)
    (opt : Option ChainParamsPB)
    (hperm : P ⊢ OptChainParamsPBOwn p dq opt ∗ Frame)
    (hk : ∀ (rest : SepProp),
      ((ptsToU32 p dq (match opt with | none => 0#32 | some _ => 1#32) ∗ rest) ⊢
        OptChainParamsPBOwn p dq opt) →
      (ptsToU32 p dq (match opt with | none => 0#32 | some _ => 1#32) ∗ rest ∗ Frame) ⊢ Q) :
    P ⊢ Q := by
  refine pq_conseq hperm ?_; dsimp only [OptChainParamsPBOwn]
  cases opt with
  | none =>
    refine wp_pull_ex fun tail => wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk (ptsTo (p + 4#64) dq tail)
        (by dsimp only [OptChainParamsPBOwn]; exact pack_ex_pure tail hp Entails.rfl))
  | some cp =>
    refine wp_pull_pure fun hp => pq_conseq (by sep_perm)
      (hk (ptsToU32 (p + 4#64) dq cp.maxJump ∗ ptsToU32 (p + 8#64) dq cp.maxOooKeys)
        (by dsimp only [OptChainParamsPBOwn]; exact pure_sepConj_intro_left hp Entails.rfl))

end WpHelpers

end LibsignalBinary.Proofs.Spqr.ProtoEncodeStateVDecBase
