/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendReloc

/-!
# SPQR State Encoding Base: `encoded_len` Deps, Register Invariant, & `vn` Length (`Cli.SpqrSendStateEncodeBase`)

Shared definitions and Stage 1a helpers for `spqr::send::<Coins>` state serialization
(`0x1004..0x2df0`) in [LibsignalBinary](../../../README.md):
1. `SpqrSendEncodeMidLenDeps` (the 5 composite `prostEncodedLenSpec` callees from
   `SpqrSendEncodedLenMid` / `SpqrSendEncodedLenTop`) and `EncodeSavedRegs`;
2. 16-byte SIMD chunk splitting/folding helpers (`toQChunks`, `qChunksPtsTo`, `uninit16n`) and
   discriminant peek lemmas (`reaches_peek_optVn_word0`, `reaches_peek_v1State_word0`);
3. `step_vn_encoded_len_10c4` (`0x10c4..0x12a4` inside `encSub1004Atom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiCallOk MachineRegs CalleeSavedPreserved SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_uninit_of_full
  regsOwn Reaches bupd_intro bupd_mono bupd_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_intro sepExists_sepConj_left
  pure_sepConj_intro_left
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.LibsignalSpqrV1 (
  PqRatchetState V1State ChainPB ChainEpochPB VersionNegotiationPB
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState encodeOptMessage encodeMessage)
open CryptoVerification.SpqrV1.ProtoRepr (
  u32VarintFieldEncodedLen i32VarintFieldEncodedLen bytesFieldEncodedLen
  chainParamsPBEncodedLen optChainParamsPBFieldEncodedLen versionNegotiationPBEncodedLen
  optChainParamsPBFieldEncodedLen_some
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (
  CliSpqrSendLoadedCtx spqrSendCoinsAtom
  encLenChainEpochAtom encLenChainAtom encLenChunkedHeaderSentAtom
  encLenChunkedCt1SampledAtom encLenV1StateAtom
)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChainPBOwn ChainEpochPBOwn OptChainParamsPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn reaches_perm_from_2nd
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word ChunkedHeaderSentPBOwn ChunkedCt1SampledPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentPBOwn V1StatePBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (
  SimdCalleeSaved simdCalleeSaved_of_call
)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (
  ptsTo_split_16 ptsToUninit_split2
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  prostEncodedLenSpec optMsgFieldLen optVersionNegotiationPBFieldEncodedLen
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (
  ubfm_lsr6 u32_field_nonzero u32_maxjump_nonzero
  i32_field_zero i32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq ofNat_add_eq epoch_body_step cmn_one_ofNat_false reaches_peek_byteVec
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (encSub1004Atom)

/-! ## 1. Mid-Tier `encoded_len` Bundle, Register Invariant, & Chunk/Peek Helpers -/

/-- Bundle of the 5 composite `prost::Message::encoded_len` contracts from
`SpqrSendEncodedLenMid` / `SpqrSendEncodedLenTop` used during `PqRatchetState` encoding. -/
structure SpqrSendEncodeMidLenDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (block : BitVec 64 → Nat → SepProp) : Prop where
  enc_epoch : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (ep : ChainEpochPB),
    AbiCallOk onExit (pl.atomAddr encLenChainEpochAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainEpochPBOwn block selfPtr dq ep)
        (ChainEpochPB.encodedLen ep) 16)
  enc_chain : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (ch : ChainPB),
    AbiCallOk onExit (pl.atomAddr encLenChainAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChainPBOwn block selfPtr dq ch)
        (ChainPB.encodedLen ch) 96)
  enc_ch_hs : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.HeaderSent),
    AbiCallOk onExit (pl.atomAddr encLenChunkedHeaderSentAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedHeaderSentPBOwn block selfPtr dq v)
        (V1State.Chunked.HeaderSent.encodedLen v) 48)
  enc_ch_ct1 : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (v : V1State.Chunked.Ct1Sampled),
    AbiCallOk onExit (pl.atomAddr encLenChunkedCt1SampledAtom.id) ctx
      (prostEncodedLenSpec selfPtr (ChunkedCt1SampledPBOwn block selfPtr dq v)
        (V1State.Chunked.Ct1Sampled.encodedLen v) 48)
  enc_v1 : ∀ (selfPtr : BitVec 64) (dq : Dfrac) (pb : V1State),
    AbiCallOk onExit (pl.atomAddr encLenV1StateAtom.id) ctx
      (prostEncodedLenSpec selfPtr (V1StatePBOwn block selfPtr dq pb)
        (V1State.encodedLen pb) 80)

/-- Preserved callee-saved registers across `0x1004..0x184c` + `JT2`. -/
@[expose] def EncodeSavedRegs (rb0 rbEntry rCur : MachineRegs) (sretPtr : BitVec 64) : Prop :=
  let sp := rb0.sp - 0x1f80#64
  rCur.sp = sp ∧
  rCur.x19 = sretPtr ∧
  rCur.x21 = rbEntry.x21 ∧
  rCur.x23 = rbEntry.x23 ∧
  rCur.x28 = sp + 0x1060#64 ∧
  rCur.x29 = rb0.sp - 0x60#64 ∧
  SimdCalleeSaved rb0 rCur

theorem encodeSavedRegs_step {rb0 rbEntry r1 r2 : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry r1 sretPtr)
    (hsp : r2.sp = r1.sp := by rfl)
    (hx19 : r2.x19 = r1.x19 := by rfl)
    (hx21 : r2.x21 = r1.x21 := by rfl)
    (hx23 : r2.x23 = r1.x23 := by rfl)
    (hx28 : r2.x28 = r1.x28 := by rfl)
    (hx29 : r2.x29 = r1.x29 := by rfl)
    (hsimd : r2.simd.v8 = r1.simd.v8 ∧ r2.simd.v9 = r1.simd.v9 ∧
      r2.simd.v10 = r1.simd.v10 ∧ r2.simd.v11 = r1.simd.v11 ∧
      r2.simd.v12 = r1.simd.v12 ∧ r2.simd.v13 = r1.simd.v13 ∧
      r2.simd.v14 = r1.simd.v14 ∧ r2.simd.v15 = r1.simd.v15 := by
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    EncodeSavedRegs rb0 rbEntry r2 sretPtr := by
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  rcases hsimd with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  refine ⟨hsp.trans h1, hx19.trans h2, hx21.trans h3, hx23.trans h4,
    hx28.trans h5, hx29.trans h6, ?_⟩
  exact ⟨by rw [s8]; exact hd8, by rw [s9]; exact hd9,
    by rw [s10]; exact hd10, by rw [s11]; exact hd11,
    by rw [s12]; exact hd12, by rw [s13]; exact hd13,
    by rw [s14]; exact hd14, by rw [s15]; exact hd15⟩

theorem encodeSavedRegs_call {rb0 rbEntry rMid rRet : MachineRegs} {sretPtr : BitVec 64}
    (hs : EncodeSavedRegs rb0 rbEntry rMid sretPtr)
    (hcall : CalleeSavedPreserved rMid rRet) :
    EncodeSavedRegs rb0 rbEntry rRet sretPtr := by
  rcases hs with ⟨h1, h2, h3, h4, h5, h6, hsimd⟩
  refine ⟨hcall.sp_eq.trans h1, hcall.x19_eq.trans h2, hcall.x21_eq.trans h3,
    hcall.x23_eq.trans h4, hcall.x28_eq.trans h5, hcall.x29_eq.trans h6,
    simdCalleeSaved_of_call hsimd hcall⟩

theorem ctx_spqr_send_code {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl) :
    ctx ⊢ CodeAtomLoaded spqrSendCoinsAtom pl :=
  Entails.trans hctx (by unfold CliSpqrSendLoadedCtx; sep_cancel)

theorem encodeState_pos_of_v1 {st : PqRatchetState} {v1Pb : V1State}
    (hinner : st.inner = some (.v1 v1Pb)) :
    1 ≤ (encodeState st).length := by
  have h1 : encodeState st =
      encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
        encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
        encodeMessage V1State.encodeRaw 3#32 v1Pb := by
    simp [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, hinner,
      PqRatchetState.Inner.encode]
  rw [h1, List.length_append, List.length_append]
  have h2 := SpqrSendEncodedLenBridge.encodeMessage_length V1State.encodeRaw 3#32 v1Pb
    ⟨by decide, by decide⟩
  omega

attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

@[expose] def toQChunks : Nat → List (BitVec 8) → List (BitVec 128)
  | 0, _ => []
  | k + 1, bs => word128OfBytesLE bs 0 :: toQChunks k (bs.drop 16)

@[expose] def qChunksPtsTo (base : BitVec 64) : List (BitVec 128) → SepProp
  | [] => emp
  | q :: qs => ptsTo base .full (leBytes128 q) ∗ qChunksPtsTo (base + 16#64) qs

@[expose] def uninit16n (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 => ptsToUninit base 16 ∗ uninit16n (base + 16#64) k

theorem ptsTo_eq_qChunks : ∀ (k : Nat) (base : BitVec 64) (bs : List (BitVec 8)),
    bs.length = 16 * k → base.toNat + 16 * k ≤ 2 ^ 64 →
    ptsTo base .full bs = qChunksPtsTo base (toQChunks k bs)
  | 0, base, bs, hlen, _ => by
    have h0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; simp [toQChunks, qChunksPtsTo]
  | k + 1, base, bs, hlen, hbnd => by
    rw [ptsTo_split_16 base .full bs (by omega) (by omega), toQChunks, qChunksPtsTo]
    have hd_len : (bs.drop 16).length = 16 * k := by simp [hlen]; omega
    have hd_bnd : (base + 16#64).toNat + 16 * k ≤ 2 ^ 64 := by bv_omega
    rw [ptsTo_eq_qChunks k (base + 16#64) (bs.drop 16) hd_len hd_bnd]

theorem ptsToUninit_eq_16n : ∀ (k : Nat) (base : BitVec 64),
    base.toNat + 16 * k ≤ 2 ^ 64 → ptsToUninit base (16 * k) = uninit16n base k
  | 0, base, _ => by simp [uninit16n, Carbon.ptsToUninit_zero]
  | k + 1, base, hbnd => by
    rw [show 16 * (k + 1) = 16 + 16 * k by omega,
      ptsToUninit_split2 base 16 (16 * k) (by omega), uninit16n]
    have hd_bnd : (base + 16#64).toNat + 16 * k ≤ 2 ^ 64 := by bv_omega
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, ptsToUninit_eq_16n k (base + 16#64) hd_bnd]

theorem qChunksPtsTo_to_uninit : ∀ (k : Nat) (base : BitVec 64) (qs : List (BitVec 128)),
    qs.length = k → base.toNat + 16 * k ≤ 2 ^ 64 →
    qChunksPtsTo base qs ⊢ |==> ptsToUninit base (16 * k)
  | 0, base, qs, hlen, _ => by
    cases qs with
    | nil => simp [qChunksPtsTo, Carbon.ptsToUninit_zero]; exact bupd_intro emp
    | cons _ _ => simp at hlen
  | k + 1, base, qs, hlen, hbnd => by
    cases qs with
    | nil => simp at hlen
    | cons q rest =>
      dsimp only [qChunksPtsTo]
      have hd_bnd : (base + 16#64).toNat + 16 * k ≤ 2 ^ 64 := by bv_omega
      have h1 : ptsTo base .full (leBytes128 q) ⊢ |==> ptsToUninit base 16 :=
        ptsTo_uninit_of_full base (leBytes128 q)
      have h2 := qChunksPtsTo_to_uninit k (base + 16#64) rest (by simp at hlen; omega) hd_bnd
      refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
      rw [show 16 * (k + 1) = 16 + 16 * k by omega,
        ptsToUninit_split2 base 16 (16 * k) (by omega)]
      exact Entails.rfl

/-- Peeks the leading 64-bit word `w` of `OptVersionNegotiationPBOwn`: `w + 1 == 0` iff `opt = none`. -/
theorem reaches_peek_optVn_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (opt : Option VersionNegotiationPB) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptVersionNegotiationPBOwn block p dq opt ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      ((w + 1#64 == 0#64) = true ↔ opt = none) →
      ((ptsToU64 p dq w ∗ rest) ⊢ OptVersionNegotiationPBOwn block p dq opt) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ tail.length = 40⌝ ∗
        (ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    exact hk vecNoneNicheWord (ptsTo (p + 8#64) dq tail)
      (by simp [vecNoneNicheWord])
      (by
        dsimp only [OptVersionNegotiationPBOwn]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hbd (by sep_perm))
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun pad => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 0x30 ≤ 2 ^ 64 ∧ pad.length = 4⌝ ∗
        (SpqrByteVecOwn block p dq vn.authKey ∗
          (OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
            ptsToU32 (p + 0x24#64) dq vn.direction ∗
            ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
            ptsTo (p + 0x2c#64) dq pad) ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    refine reaches_peek_byteVec p dq vn.authKey
      (by sep_frame; exact Entails.rfl)
      fun cap restVec hcap63 hrepackVec => ?_
    have hw1 : (BitVec.ofNat 64 cap + 1#64 == 0#64) = false :=
      Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcap63)
    refine Reaches.mono_pre (by sep_perm)
      (hk (BitVec.ofNat 64 cap)
        (restVec ∗ OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
          ptsToU32 (p + 0x24#64) dq vn.direction ∗
          ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
          ptsTo (p + 0x2c#64) dq pad)
        (by simp [hw1]) ?_)
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine Entails.trans
      (show _ ⊢ (ptsToU64 p dq (BitVec.ofNat 64 cap) ∗ restVec) ∗
        (OptChainParamsPBOwn (p + 0x18#64) dq vn.chainParams ∗
          ptsToU32 (p + 0x24#64) dq vn.direction ∗
          ptsToU32 (p + 0x28#64) dq vn.minVersion ∗
          ptsTo (p + 0x2c#64) dq pad) by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hrepackVec) ?_
    exact pure_sepConj_intro_left hbd (by sep_perm)

set_option hygiene false in
local macro "peek_v1_tagged" tagLit:term "," bodyOwn:term "," tailOff:term "," tailLen:num : tactic =>
  `(tactic| (
    unfold V1StatePBOwn; rw [his]; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = $tailLen⌝ ∗
        (ptsToU64 p dq $tagLit ∗ ($bodyOwn ∗ ptsTo (p + $tailOff) dq tail) ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    exact hk $tagLit _ (by decide) (by simp [his])
      (by
        unfold V1StatePBOwn; rw [his]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hbd (by sep_perm))))

/-- Peeks the leading 64-bit word `w` of `V1StatePBOwn`: `w + 3 ≠ 0` always, and
`w + 2 == 0` iff `pb.innerState = none`. -/
theorem reaches_peek_v1State_word0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Frame : SepProp} {block : BitVec 64 → Nat → SepProp}
    (p : BitVec 64) (dq : Dfrac) (pb : V1State) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ V1StatePBOwn block p dq pb ∗ Frame)
    (hk : ∀ (w : BitVec 64) (rest : SepProp),
      (w + 3#64 == 0#64) = false →
      ((w + 2#64 == 0#64) = true ↔ pb.innerState = none) →
      ((ptsToU64 p dq w ∗ rest) ⊢ V1StatePBOwn block p dq pb) →
      Reaches onExit pc (ptsToU64 p dq w ∗ rest ∗ Frame) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases his : pb.innerState with
  | none =>
    unfold V1StatePBOwn; rw [his]; dsimp only
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64 ∧ tail.length = 216⌝ ∗
        (ptsToU64 p dq nicheMinus2Word ∗ ptsTo (p + 8#64) dq tail ∗ Frame) by sep_perm)
      (Reaches.pure_left fun hbd => ?_)
    exact hk nicheMinus2Word (ptsTo (p + 8#64) dq tail) (by decide) (by simp [nicheMinus2Word, his])
      (by
        unfold V1StatePBOwn; rw [his]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ tail)
        exact pure_sepConj_intro_left hbd (by sep_perm))
  | some is =>
    cases is with
    | keysUnsampled v =>
      peek_v1_tagged 0x8000000000000000#64,
        (SpqrSendOwn.ChunkedKeysUnsampledPBOwn block (p + 8#64) dq v), 64#64, 160
    | keysSampled v =>
      peek_v1_tagged 0x8000000000000001#64,
        (SpqrSendOwn.ChunkedKeysSampledPBOwn block (p + 8#64) dq v), 168#64, 56
    | headerSent v =>
      peek_v1_tagged 0x8000000000000002#64,
        (ChunkedHeaderSentPBOwn block (p + 8#64) dq v), 184#64, 40
    | ct1Received v =>
      peek_v1_tagged 0x8000000000000003#64,
        (SpqrSendOwn.ChunkedCt1ReceivedPBOwn block (p + 8#64) dq v), 168#64, 56
    | ekSentCt1Received v =>
      peek_v1_tagged 0x8000000000000004#64,
        (SpqrSendOwn.ChunkedEkSentCt1ReceivedPBOwn block (p + 8#64) dq v), 152#64, 72
    | noHeaderReceived v =>
      peek_v1_tagged 0x8000000000000005#64,
        (SpqrSendOwn.ChunkedNoHeaderReceivedPBOwn block (p + 8#64) dq v), 104#64, 120
    | headerReceived v =>
      peek_v1_tagged 0x8000000000000006#64,
        (SpqrSendOwn.ChunkedHeaderReceivedPBOwn block (p + 8#64) dq v), 128#64, 96
    | ct1Sampled v =>
      unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]
      refine Reaches.mono_pre
        (show _ ⊢ ⌜p.toNat + 224 ≤ 2 ^ 64⌝ ∗
          (OptUnchunkedCt1SentPBOwn block p dq v.uc ∗
            (SpqrSendOwn.OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
              SpqrSendOwn.OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗
            Frame) by sep_perm)
        (Reaches.pure_left fun hp224 => ?_)
      cases huc : v.uc with
      | none =>
        unfold OptUnchunkedCt1SentPBOwn
        dsimp only
        rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail => ?_
        refine Reaches.mono_pre
          (show _ ⊢ ⌜p.toNat + 128 ≤ 2 ^ 64 ∧ tail.length = 120⌝ ∗
            (ptsToU64 p dq vecNoneNicheWord ∗
              (ptsTo (p + 8#64) dq tail ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗
              Frame) by sep_perm)
          (Reaches.pure_left fun hbd => ?_)
        exact hk vecNoneNicheWord _ (by decide) (by simp [vecNoneNicheWord, his])
          (by
            unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]; rw [huc]
            have htail_in : ptsToU64 p dq vecNoneNicheWord ∗ ptsTo (p + 8#64) dq tail ⊢
                OptUnchunkedCt1SentPBOwn block p dq none := by
              dsimp only [OptUnchunkedCt1SentPBOwn]
              refine Entails.trans ?_ (sepExists_intro _ tail)
              exact pure_sepConj_intro_left hbd (by sep_perm)
            refine pure_sepConj_intro_left hp224 ?_
            sep_rw [htail_in]; sep_perm)
      | some u =>
        unfold OptUnchunkedCt1SentPBOwn
        dsimp only [UnchunkedCt1SentPBOwn]
        refine Reaches.mono_pre
          (show _ ⊢ ⌜p.toNat + 128 ≤ 2 ^ 64⌝ ∗
            (SpqrByteVecOwn block p dq u.hdr ∗
              (SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗
                SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
                SpqrSendOwn.OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗
                ptsToU64 (p + 0x78#64) dq u.epoch ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk) ∗
              Frame) by sep_perm)
          (Reaches.pure_left fun hp128 => ?_)
        refine reaches_peek_byteVec p dq u.hdr
          (by sep_frame; exact Entails.rfl)
          fun cap restVec hcap63 hrepackVec => ?_
        have hw3 : (BitVec.ofNat 64 cap + 3#64 == 0#64) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          have heq := congrArg BitVec.toNat (eq_of_beq h)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq; omega
        have hw2 : (BitVec.ofNat 64 cap + 2#64 == 0#64) = false := by
          apply Bool.eq_false_iff.mpr; intro h
          have heq := congrArg BitVec.toNat (eq_of_beq h)
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at heq; omega
        refine Reaches.mono_pre (by sep_perm)
          (hk (BitVec.ofNat 64 cap)
            (restVec ∗ SpqrByteVecOwn block (p + 0x18#64) dq u.es ∗
              SpqrByteVecOwn block (p + 0x30#64) dq u.ct1 ∗
              SpqrSendOwn.OptProtoAuthenticatorOwn block (p + 0x48#64) dq u.auth ∗
              ptsToU64 (p + 0x78#64) dq u.epoch ∗
              SpqrSendOwn.OptPolyEncoderPBOwn block (p + 0x80#64) dq v.sendingCt1 ∗
              SpqrSendOwn.OptPolyDecoderPBOwn block (p + 0xb8#64) dq v.receivingEk)
            hw3 (by simp [hw2, his]) ?_)
        unfold V1StatePBOwn; rw [his]; dsimp only [ChunkedCt1SampledPBOwn]
        unfold OptUnchunkedCt1SentPBOwn; rw [huc]; dsimp only [UnchunkedCt1SentPBOwn]
        refine pure_sepConj_intro_left hp224 ?_
        rw [Carbon.sepConj_assoc]
        refine pure_sepConj_intro_left hp128 ?_
        sep_rw [hrepackVec]; sep_perm
    | ekReceivedCt1Sampled v =>
      peek_v1_tagged 0x8000000000000008#64,
        (SpqrSendOwn.ChunkedEkReceivedCt1SampledPBOwn block (p + 8#64) dq v), 192#64, 32
    | ct1Acknowledged v =>
      peek_v1_tagged 0x8000000000000009#64,
        (SpqrSendOwn.ChunkedCt1AcknowledgedPBOwn block (p + 8#64) dq v), 176#64, 48
    | ct2Sampled v =>
      peek_v1_tagged 0x800000000000000a#64,
        (SpqrSendOwn.ChunkedCt2SampledPBOwn block (p + 8#64) dq v), 120#64, 104

/-! ## 2. `VersionNegotiation::encoded_len` (`0x10c4..0x12a4` = Local `0x0c0..0x2a0`) -/

set_option maxHeartbeats 400000 in
theorem step_vn_encoded_len_10c4 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {ctxSub : SepProp} [SepPersistent ctxSub]
    {block : BitVec 64 → Nat → SepProp}
    {rb0 rbEntry rCur : MachineRegs} {sretPtr sp : BitVec 64}
    (vn : VersionNegotiationPB) (frame : SepProp) {post : BitVec 64 → SepProp}
    (hsub : ctxSub ⊢ CodeAtomLoaded encSub1004Atom plSub)
    (hsp_eq : sp = rb0.sp - 0x1f80#64)
    (hsp_al : sp.toNat % 16 = 0)
    (hs : EncodeSavedRegs rb0 rbEntry rCur sretPtr)
    (hk : ∀ rNext : MachineRegs,
      EncodeSavedRegs rb0 rbEntry rNext sretPtr →
      rNext.x20 = BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen (some vn)) →
      rNext.x22 = rCur.x22 → rNext.x24 = rCur.x24 →
      rNext.x25 = rCur.x25 → rNext.x26 = rCur.x26 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x2a0#64)
        (ctxSub ∗ regsOwn rNext ∗ OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full (some vn) ∗
          frame) post) :
    Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x0c0#64)
      (ctxSub ∗ regsOwn rCur ∗ OptVersionNegotiationPBOwn block (sp + 0x1260#64) .full (some vn) ∗
        frame) post := by
  have hr_sp : rCur.sp = sp := hs.1.trans hsp_eq.symm
  conv => arg 3; arg 2; arg 1; rw [show rCur = { rCur with sp := sp } by
    cases rCur; dsimp at hr_sp; subst hr_sp; rfl]
  dsimp only [OptVersionNegotiationPBOwn]
  sym_open_inv VersionNegotiationPBOwn as ⟨padVn, hvn48, hpad4⟩
  sym_open_inv [SpqrByteVecOwn, RustVecU8Own] as ⟨capAk, ptrAk, _, hak_le, hcapAk63, _, _⟩
  have hak63 : vn.authKey.length < 2 ^ 63 := Nat.lt_of_le_of_lt hak_le hcapAk63
  -- 1. `0x10c4..0x10e8` (local `0x0c0..0x0e4`): `vn.authKey`
  sym_steps to 0x0c4; sym_frame_keep as f1
  suffices h10e8 : ∀ (r1 : MachineRegs),
      EncodeSavedRegs rb0 rbEntry r1 sretPtr → r1.sp = sp →
      r1.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r1.x22 = rCur.x22 → r1.x24 = rCur.x24 → r1.x25 = rCur.x25 → r1.x26 = rCur.x26 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x0e4#64)
        (ctxSub ∗ regsOwn r1 ∗ f1) post by
    sym_branch hbr_ak
    · exact h10e8 _ (encodeSavedRegs_step hs (hsp := hr_sp.symm)) rfl
        (bytes_field_zero hak63 hbr_ak) rfl rfl rfl rfl
    · sym_steps to 0x0e4
      exact h10e8 _ (encodeSavedRegs_step hs (hsp := hr_sp.symm)) rfl
        (bytes_field_nonzero hbr_ak) rfl rfl rfl rfl
  intro r1 hs1 hsp1 hx8_1 hx22_1 hx24_1 hx25_1 hx26_1; dsimp only [f1]
  conv => arg 3; arg 2; arg 1; rw [show r1 = { r1 with
      sp := sp, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) } by
    cases r1; dsimp at hsp1 hx8_1; subst hsp1 hx8_1; rfl]
  -- 2. `0x10e8..0x111c` (local `0x0e4..0x118`): `vn.direction`
  sym_steps to 0x0e8; sym_frame_keep as f2
  suffices h111c : ∀ (r2 : MachineRegs),
      EncodeSavedRegs rb0 rbEntry r2 sretPtr → r2.sp = sp →
      r2.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r2.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      r2.x22 = rCur.x22 → r2.x24 = rCur.x24 → r2.x25 = rCur.x25 → r2.x26 = rCur.x26 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x118#64)
        (ctxSub ∗ regsOwn r2 ∗ f2) post by
    sym_branch hbr_dir
    · sym_steps to 0x118
      exact h111c _ (encodeSavedRegs_step hs1 (hsp := hsp1.symm)) rfl rfl
        (i32_field_zero hbr_dir).symm hx22_1 hx24_1 hx25_1 hx26_1
    · sym_steps to 0x118
      exact h111c _ (encodeSavedRegs_step hs1 (hsp := hsp1.symm)) rfl rfl
        (i32_field_nonzero hbr_dir) hx22_1 hx24_1 hx25_1 hx26_1
  intro r2 hs2 hsp2 hx8_2 hx9_2 hx22_2 hx24_2 hx25_2 hx26_2; dsimp only [f2]
  conv => arg 3; arg 2; arg 1; rw [show r2 = { r2 with
      sp := sp, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
      x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) } by
    cases r2; dsimp at hsp2 hx8_2 hx9_2; subst hsp2 hx8_2 hx9_2; rfl]
  -- 3. `0x111c..0x1148` (local `0x118..0x144`): `vn.minVersion`
  sym_steps to 0x11c; sym_frame_keep as f3
  suffices h1148 : ∀ (r3 : MachineRegs),
      EncodeSavedRegs rb0 rbEntry r3 sretPtr → r3.sp = sp →
      r3.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
      r3.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
      r3.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
      r3.x22 = rCur.x22 → r3.x24 = rCur.x24 → r3.x25 = rCur.x25 → r3.x26 = rCur.x26 →
      Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x144#64)
        (ctxSub ∗ regsOwn r3 ∗ f3) post by
    sym_branch hbr_mv
    · sym_steps to 0x144
      exact h1148 _ (encodeSavedRegs_step hs2 (hsp := hsp2.symm)) rfl rfl rfl
        (i32_field_zero hbr_mv).symm hx22_2 hx24_2 hx25_2 hx26_2
    · sym_steps to 0x144
      exact h1148 _ (encodeSavedRegs_step hs2 (hsp := hsp2.symm)) rfl rfl rfl
        (i32_field_nonzero hbr_mv) hx22_2 hx24_2 hx25_2 hx26_2
  intro r3 hs3 hsp3 hx8_3 hx9_3 hx10_3 hx22_3 hx24_3 hx25_3 hx26_3; dsimp only [f3]
  conv => arg 3; arg 2; arg 1; rw [show r3 = { r3 with
      sp := sp, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
      x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
      x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) } by
    cases r3; dsimp at hsp3 hx8_3 hx9_3 hx10_3; subst hsp3 hx8_3 hx9_3 hx10_3; rfl]
  -- 4. `0x1148..0x12a4` (local `0x144..0x2a0`): `vn.chainParams`
  cases hcp : vn.chainParams with
  | none =>
    unfold OptChainParamsPBOwn
    dsimp only
    sym_open_inv as ⟨tailCp, _, _⟩
    sym_steps to 0x2a0
    refine reaches_perm_from_2nd
      (hk _ (encodeSavedRegs_step hs3 (hsp := hsp3.symm)) ?_ hx22_3 hx24_3 hx25_3 hx26_3) ?_
    · dsimp only
      simp only [ofNat_add_eq]
      have hvsum :
          i32VarintFieldEncodedLen vn.direction +
            (bytesFieldEncodedLen vn.authKey + i32VarintFieldEncodedLen vn.minVersion) =
          versionNegotiationPBEncodedLen vn := by
        unfold versionNegotiationPBEncodedLen
        simp only [hcp, optChainParamsPBFieldEncodedLen]; omega
      rw [hvsum, epoch_body_step (versionNegotiationPBEncodedLen vn)]
      dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen]
      rw [← BitVec.ofNat_add, Nat.add_comm _ 1, Nat.add_assoc]
    · dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn, RustVecU8Own]
      unfold OptChainParamsPBOwn; rw [hcp]; dsimp only
      sym_pack_post [padVn, capAk, ptrAk, tailCp]
  | some cp =>
    unfold OptChainParamsPBOwn
    dsimp only
    sym_open_inv as ⟨_⟩
    sym_steps to 0x158; sym_frame_keep as f4
    suffices h1250 : ∀ (r3b : MachineRegs),
        EncodeSavedRegs rb0 rbEntry r3b sretPtr → r3b.sp = sp →
        r3b.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
        r3b.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
        r3b.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
        r3b.x11 = BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen cp.maxJump) →
        r3b.x12 = cp.maxOooKeys.zeroExtend 64 →
        r3b.x22 = rCur.x22 → r3b.x24 = rCur.x24 → r3b.x25 = rCur.x25 → r3b.x26 = rCur.x26 →
        Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x24c#64)
          (ctxSub ∗ regsOwn r3b ∗ f4) post by
      sym_branch hbr_mj
      · sym_steps to 0x24c
        have hmj0 : u32VarintFieldEncodedLen cp.maxJump = 0 := by
          have hj : cp.maxJump = 0#32 := eq_of_beq (by simpa using hbr_mj)
          simp [hj, u32VarintFieldEncodedLen]
        exact h1250 _ (encodeSavedRegs_step hs3 (hsp := hsp3.symm)) rfl rfl rfl rfl
          (by rw [hmj0]; rfl) rfl hx22_3 hx24_3 hx25_3 hx26_3
      · sym_steps to 0x24c
        exact h1250 _ (encodeSavedRegs_step hs3 (hsp := hsp3.symm)) rfl rfl rfl rfl
          (u32_maxjump_nonzero (by simpa using hbr_mj))
          rfl hx22_3 hx24_3 hx25_3 hx26_3
    intro r3b hs3b hsp3b hx8_3b hx9_3b hx10_3b hx11_3b hx12_3b hx22_3b hx24_3b hx25_3b hx26_3b
    dsimp only [f4]
    conv => arg 3; arg 2; arg 1; rw [show r3b = { r3b with
        sp := sp, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
        x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
        x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion),
        x11 := BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen cp.maxJump),
        x12 := cp.maxOooKeys.zeroExtend 64 } by
      cases r3b; dsimp at hsp3b hx8_3b hx9_3b hx10_3b hx11_3b hx12_3b
      subst hsp3b hx8_3b hx9_3b hx10_3b hx11_3b hx12_3b; rfl]
    sym_steps to 0x24c; sym_frame_keep as f5
    suffices h127c : ∀ (r4 : MachineRegs),
        EncodeSavedRegs rb0 rbEntry r4 sretPtr → r4.sp = sp →
        r4.x8 = BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey) →
        r4.x9 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction) →
        r4.x10 = BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion) →
        r4.x11 = BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) →
        r4.x22 = rCur.x22 → r4.x24 = rCur.x24 → r4.x25 = rCur.x25 → r4.x26 = rCur.x26 →
        Reaches onExit (plSub.atomAddr encSub1004Atom.id + 0x278#64)
          (ctxSub ∗ regsOwn r4 ∗ f5) post by
      sym_branch hbr_mo
      · sym_steps to 0x278
        have hmo0 : u32VarintFieldEncodedLen cp.maxOooKeys = 0 := by
          have ho : cp.maxOooKeys = 0#32 := eq_of_beq (by simpa using hbr_mo)
          simp [ho, u32VarintFieldEncodedLen]
        exact h127c _ (encodeSavedRegs_step hs3b (hsp := hsp3b.symm)) rfl rfl rfl rfl
          (by dsimp only; simp [hcp, optChainParamsPBFieldEncodedLen_some, chainParamsPBEncodedLen, hmo0])
          hx22_3b hx24_3b hx25_3b hx26_3b
      · sym_steps to 0x278
        exact h127c _ (encodeSavedRegs_step hs3b (hsp := hsp3b.symm)) rfl rfl rfl rfl
          (by
            dsimp only
            have hu := u32_field_nonzero (by simpa using hbr_mo)
            have h1 : (((BitVec.ofNat 64 (Arm64.countLeadingZeros (cp.maxOooKeys.zeroExtend 64 ||| 1#64)) ^^^ 63#64) +
              (BitVec.ofNat 64 (Arm64.countLeadingZeros (cp.maxOooKeys.zeroExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 +
              73#64) >>> 6) = BitVec.ofNat 64 (u32VarintFieldEncodedLen cp.maxOooKeys - 1) := by
              have hpos : 1 ≤ u32VarintFieldEncodedLen cp.maxOooKeys := by
                have hc : cp.maxOooKeys ≠ 0#32 := fun h0 => by simp [h0] at hbr_mo
                simp [u32VarintFieldEncodedLen, hc]
              have h2 : BitVec.ofNat 64 (u32VarintFieldEncodedLen cp.maxOooKeys) =
                  BitVec.ofNat 64 (u32VarintFieldEncodedLen cp.maxOooKeys - 1) + 1#64 := by
                rw [← BitVec.ofNat_add]; congr 1; omega
              rw [h2] at hu
              have hs := congrArg (· - 1#64) hu
              simpa [BitVec.add_sub_cancel] using hs
            rw [h1, ← BitVec.ofNat_add, hcp, optChainParamsPBFieldEncodedLen_some, chainParamsPBEncodedLen]
            congr 1
            have hc : cp.maxOooKeys ≠ 0#32 := fun h0 => by simp [h0] at hbr_mo
            have hpos : 1 ≤ u32VarintFieldEncodedLen cp.maxOooKeys := by
              simp [u32VarintFieldEncodedLen, hc]
            omega)
          hx22_3b hx24_3b hx25_3b hx26_3b
    intro r4 hs4 hsp4 hx8_4 hx9_4 hx10_4 hx11_4 hx22_4 hx24_4 hx25_4 hx26_4; dsimp only [f5]
    conv => arg 3; arg 2; arg 1; rw [show r4 = { r4 with
        sp := sp, x8 := BitVec.ofNat 64 (bytesFieldEncodedLen vn.authKey),
        x9 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.direction),
        x10 := BitVec.ofNat 64 (i32VarintFieldEncodedLen vn.minVersion),
        x11 := BitVec.ofNat 64 (optChainParamsPBFieldEncodedLen vn.chainParams) } by
      cases r4; dsimp at hsp4 hx8_4 hx9_4 hx10_4 hx11_4; subst hsp4 hx8_4 hx9_4 hx10_4 hx11_4; rfl]
    sym_steps to 0x2a0
    refine reaches_perm_from_2nd
      (hk _ (encodeSavedRegs_step hs4 (hsp := hsp4.symm)) ?_ hx22_4 hx24_4 hx25_4 hx26_4) ?_
    · dsimp only
      simp only [ofNat_add_eq]
      have hvsum :
          (i32VarintFieldEncodedLen vn.direction + bytesFieldEncodedLen vn.authKey) +
            (i32VarintFieldEncodedLen vn.minVersion + optChainParamsPBFieldEncodedLen vn.chainParams) =
          versionNegotiationPBEncodedLen vn := by unfold versionNegotiationPBEncodedLen; omega
      rw [hvsum, epoch_body_step (versionNegotiationPBEncodedLen vn)]
      dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen]
      rw [← BitVec.ofNat_add, Nat.add_comm _ 1, Nat.add_assoc]
    · dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn, SpqrByteVecOwn, RustVecU8Own]
      unfold OptChainParamsPBOwn; rw [hcp]; dsimp only
      sym_pack_post [padVn, capAk, ptrAk]

end LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeBase
