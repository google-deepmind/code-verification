/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.VDec.IR.Syntax
public import ProofLib.VDec.IR.WP
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs

/-!
# VDec `spqr::send::<Coins>` `V1State` Inner Encoding (`B210..B502`) (`Cli.SpqrSendVDecStateEncode2`)

Proves the `JT2` `.switch` at `B210` and all 11 `V1State.InnerState` protobuf encoding arms
(`B211..B214`, `B311..B502`), appending `V1State.InnerState.encode v` into the pre-reserved
`Vec<u8>` at `ab 0 + 0x590` and joining `B186`, in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem ProtoAuthenticator PolynomialEncoder PolynomialDecoder V1State
  pbToProtoPolyEncoder pbToProtoPolyDecoder
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeVarintAux encodeKey encodeUint64Field
  encodeBytesField encodeBytesUncond encodeMessage encodeOptMessage
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen varintLen_bounds hwVarintLen_eq_ofNat_varintLen protoEncodedLenVarint_eq_varintLen
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn ProtoAuthenticatorOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word OptProtoAuthenticatorOwn PolynomialEncoderPBOwn OptPolyEncoderPBOwn
  PolynomialDecoderPBOwn OptPolyDecoderPBOwn
  UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  UnchunkedHeaderSentPBOwn OptUnchunkedHeaderSentPBOwn
  UnchunkedEkSentPBOwn OptUnchunkedEkSentPBOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn
  UnchunkedNoHeaderReceivedPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn
  UnchunkedCt1SentPBOwn OptUnchunkedCt1SentPBOwn
  UnchunkedCt1SentEkReceivedPBOwn OptUnchunkedCt1SentEkReceivedPBOwn
  UnchunkedCt2SentPBOwn OptUnchunkedCt2SentPBOwn
  ChunkedKeysUnsampledPBOwn ChunkedKeysSampledPBOwn ChunkedHeaderSentPBOwn
  ChunkedCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn ChunkedNoHeaderReceivedPBOwn
  ChunkedHeaderReceivedPBOwn ChunkedCt1SampledPBOwn ChunkedEkReceivedCt1SampledPBOwn
  ChunkedCt1AcknowledgedPBOwn ChunkedCt2SampledPBOwn
  V1StatePBOwn SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  VecCapFacts prostEncodedLenSpec prostMsgEncodeFixedTagCapSpec prostMsgEncodeDynTagCapSpec
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (
  hw_clz_lsr6_eq_varintLen ofNat_add_eq ofNat_add_comm_eq msg_wrap_eq
  cmn_one_ofNat_false adds_ofNat_hs_false msg_wrap_ls_false msg_wrap_hi_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR cliSpqrSendMachCFG)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Tag Word Predicate & Pure Proto / VDec Helpers -/

/-- Exact word0 tag value loaded from `ab 0 + 0x12e0` for each `V1State.InnerState` variant. -/
@[expose] def V1InnerWord0 (v : V1State.InnerState) (w : BitVec 64) : Prop :=
  match v with
  | .keysUnsampled _        => w = 0x8000000000000000#64
  | .keysSampled _          => w = 0x8000000000000001#64
  | .headerSent _           => w = 0x8000000000000002#64
  | .ct1Received _          => w = 0x8000000000000003#64
  | .ekSentCt1Received _    => w = 0x8000000000000004#64
  | .noHeaderReceived _     => w = 0x8000000000000005#64
  | .headerReceived _       => w = 0x8000000000000006#64
  | .ct1Sampled c           => match c.uc with
      | none => w = vecNoneNicheWord
      | some _ => ∃ cap : Nat, cap < 2 ^ 63 ∧ w = BitVec.ofNat 64 cap
  | .ekReceivedCt1Sampled _ => w = 0x8000000000000008#64
  | .ct1Acknowledged _      => w = 0x8000000000000009#64
  | .ct2Sampled _           => w = 0x800000000000000a#64

theorem cliSpqrSendCallees_symAddr_62 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (B : CliSpqrSendBudgets) (abortPre : SepProp) (callocStack : Nat) :
    (cliSpqrSendCallees pl m F K B abortPre callocStack).symAddr 62 = pl.atomAddr spqrSendCoinsJtAtom.id := by
  simp [cliSpqrSendCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs,
    cliSpqrSendMachCFG, spqrSendCoinsJtAtom]; rfl

theorem encodeVarint_length_eq (v : BitVec 64) :
    (encodeVarint v).length = varintLen v :=
  protoEncodedLenVarint_eq_varintLen v

private theorem tag_ld_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 2#32).zeroExtend 64 < 0x80#64 := by
  have h1 : (tag <<< 3).toNat < 128 := by
    rw [BitVec.toNat_shiftLeft]; simp; omega
  have h2 : ((tag <<< 3) ||| 2#32).toNat < 128 := by
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow (n := 7) h1 (by decide)
  rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
  exact h2

theorem encodeMessage_length {M : Type} (enc : M → List (BitVec 8))
    (tag : BitVec 32) (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (m : M) :
    (encodeMessage enc tag m).length =
      1 + varintLen (BitVec.ofNat 64 (enc m).length) + (enc m).length := by
  unfold encodeMessage
  have hlt := tag_ld_lt_128 ht
  have hk : (encodeKey tag .lengthDelimited).length = 1 := by
    unfold encodeKey encodeVarint encodeVarintAux WireType.toU32
    simp only [hlt, ↓reduceIte]; rfl
  simp only [List.length_append, hk, encodeVarint_length_eq]

theorem encodeOptMessage_length {M : Type} (enc : M → List (BitVec 8))
    (tag : BitVec 32) (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (opt : Option M) :
    (encodeOptMessage enc tag opt).length =
      match opt with
      | none => 0
      | some m => 1 + varintLen (BitVec.ofNat 64 (enc m).length) + (enc m).length := by
  cases opt with
  | none => rfl
  | some m => exact encodeMessage_length enc tag ht m

theorem encodeBytesField_eq_of_ne_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    encodeBytesField tag bs =
      [((tag <<< 3) ||| 2#32).truncate 8] ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  have hne' : bs.isEmpty = false := by
    cases h : bs with
    | nil => rw [h] at hne; simp at hne
    | cons _ _ => rfl
  have hlt := tag_ld_lt_128 ht
  unfold encodeBytesField encodeBytesUncond encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne', Bool.false_eq_true, ↓reduceIte, hlt]
  have hb : (((tag <<< 3) ||| 2#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 2#32).truncate 8 := by bv_omega
  rw [hb]

theorem encodeBytesField_eq_nil_of_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (hbl : bs.length < 2 ^ 63) (hz : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    encodeBytesField tag bs = [] := by
  have h0 : bs.length = 0 := by
    have : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [of_decide_eq_true hz]; rfl
    rw [BitVec.toNat_ofNat] at this; omega
  cases bs with | nil => rfl | cons _ _ => simp at h0

theorem encodeUint64Field_eq_nil_of_zero {ep : BitVec 64} (hz : (ep == 0#64) = true) :
    encodeUint64Field 1#32 ep = [] := by
  simp [encodeUint64Field, hz]

theorem encodeUint64Field_eq_of_ne_zero {ep : BitVec 64} (hne : (ep == 0#64) = false) :
    encodeUint64Field 1#32 ep = [0x08#8] ++ encodeVarint ep := by
  simp only [encodeUint64Field, hne, Bool.false_eq_true, ↓reduceIte]; rfl

theorem sub_hi_false {cap used n : Nat} (hle : used + n ≤ cap) (hcap : cap < 2 ^ 63) :
    decide (BitVec.ofNat 64 cap - BitVec.ofNat 64 used < BitVec.ofNat 64 n) = false := by
  apply decide_eq_false; bv_omega

theorem hw_clz_wrap_eq (n : Nat) :
    BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq]

theorem xor_msb_ge_of_lt (n : Nat) (hn : n < 2 ^ 63) :
    ¬ (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64 < 0xb#64) := by
  intro hlt
  have h1 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
    have hbit : n.testBit 63 = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hn]; rfl
    simp [hbit]
  have h2 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < 11 := by
    simpa [BitVec.lt_def] using hlt
  have h3 : (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).getLsbD 63 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  rw [h1] at h3; contradiction

theorem cc_xor_msb_false (n : Nat) (hn : n < 2 ^ 63) :
    ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n ^^^ 0x8000000000000000#64) 0xb#64) = false := by
  rw [AtomSep.conditionHolds_CC_subPState]
  have hnot := xor_msb_ge_of_lt n hn
  have hle : ¬ ((BitVec.ofNat 64 n ^^^ 0x8000000000000000#64).toNat < (0xb#64 : BitVec 64).toNat) := by
    intro h; exact hnot (BitVec.lt_def.mpr h)
  exact decide_eq_false hle

theorem spqrByteVecOwn_unfold (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr .full bs ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
           block bufPtr cap)) := by
  simp only [SpqrByteVecOwn, Protocol.DefsLayout.RustVecU8Own, ite_true]

theorem varintLen_ge_one (x : BitVec 64) : 1 ≤ varintLen x := (varintLen_bounds x).1

theorem varintLen_le_ten (x : BitVec 64) : varintLen x ≤ 10 := (varintLen_bounds x).2

theorem byteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrByteVecOwn block ptr .full bs)⌝ := by
  conv_lhs => rw [spqrByteVecOwn_unfold]
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hc
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _
    (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)))
  refine pure_sepConj_intro_left hc.2.2.1 ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
       (if cap = 0 then emp else ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap))) ⊢
      SpqrByteVecOwn block ptr .full bs := by
    rw [spqrByteVecOwn_unfold]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

theorem nestedByteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) :
    SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs)⌝ := by
  conv_lhs => unfold SpqrSendDefs.SpqrNestedByteVecOwn
  apply sepExists_elim; intro cap
  apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hc
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _
    (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
     (if cap = 0 then emp else SpqrSendDefs.SpqrByteVecSliceOwn block bufPtr .full vecs ∗
       (if Dfrac.full = .full then
         ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
         block bufPtr (cap * 24) else emp))))
  refine pure_sepConj_intro_left (by omega) ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗
      (ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 vecs.length) ∗
       (if cap = 0 then emp else SpqrSendDefs.SpqrByteVecSliceOwn block bufPtr .full vecs ∗
         (if Dfrac.full = .full then
           ptsToUninit (bufPtr + BitVec.ofNat 64 (vecs.length * 24)) ((cap - vecs.length) * 24) ∗
           block bufPtr (cap * 24) else emp)))) ⊢
      SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs := by
    unfold SpqrSendDefs.SpqrNestedByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

theorem optAuth_word0_ne_minus1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a)⌝ := by
  conv_lhs => unfold ProtoAuthenticatorOwn
  apply pure_sepConj_elim_left; intro hbd
  refine Entails.trans (sepConj_mono_left _ (byteVec_peek_cap block ptr a.rootKey)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap
  have hmove : ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full a.rootKey⌝) ∗
      SpqrByteVecOwn block (ptr + 24#64) .full a.macKey) ⊢
      (⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full a.rootKey⌝ ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ SpqrByteVecOwn block (ptr + 24#64) .full a.macKey)) := by sep_perm
  refine Entails.trans hmove ?_
  apply pure_sepConj_elim_left; intro hback0
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ (r0 ∗ SpqrByteVecOwn block (ptr + 24#64) .full a.macKey))
  refine pure_sepConj_intro_left hcap ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ SpqrByteVecOwn block (ptr + 24#64) .full a.macKey)) ⊢
      ProtoAuthenticatorOwn block ptr .full a := by
    unfold ProtoAuthenticatorOwn
    refine pure_sepConj_intro_left hbd ?_
    sep_rw [hback0]; sep_perm
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

theorem polyEnc_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : PolynomialEncoder) :
    PolynomialEncoderPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ PolynomialEncoderPBOwn block ptr .full pb)⌝ := by
  conv_lhs => unfold PolynomialEncoderPBOwn SpqrSendDefs.ProtoPolyEncoderOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; intro hbd
  refine Entails.trans (sepConj_mono_left _ (nestedByteVec_peek_cap block ptr (pbToProtoPolyEncoder pb).pts)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap
  set tail := SpqrSendDefs.SpqrNestedByteVecOwn block (ptr + 0x18#64) .full (pbToProtoPolyEncoder pb).polys ∗
      ptsToU32 (ptr + 0x30#64) .full (pbToProtoPolyEncoder pb).idx ∗
      ptsTo (ptr + 0x34#64) .full pad
  have hmove : ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyEncoder pb).pts⌝) ∗
      tail) ⊢
      (⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyEncoder pb).pts⌝ ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) := by sep_perm
  refine Entails.trans hmove ?_
  apply pure_sepConj_elim_left; intro hback0
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ (r0 ∗ tail))
  refine pure_sepConj_intro_left hcap ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) ⊢
      PolynomialEncoderPBOwn block ptr .full pb := by
    unfold PolynomialEncoderPBOwn SpqrSendDefs.ProtoPolyEncoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left hbd ?_
    dsimp only [tail]; sep_rw [hback0]; sep_perm
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

theorem polyDec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : PolynomialDecoder) :
    PolynomialDecoderPBOwn block ptr .full pb ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ PolynomialDecoderPBOwn block ptr .full pb)⌝ := by
  conv_lhs => unfold PolynomialDecoderPBOwn SpqrSendDefs.ProtoPolyDecoderOwn
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; intro hbd
  refine Entails.trans (sepConj_mono_left _ (nestedByteVec_peek_cap block ptr (pbToProtoPolyDecoder pb).pts)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap
  set tail := ptsToU32 (ptr + 0x18#64) .full (pbToProtoPolyDecoder pb).ptsNeeded ∗
      ptsToU32 (ptr + 0x1c#64) .full (pbToProtoPolyDecoder pb).polys ∗
      ptsToU8 (ptr + 0x20#64) .full (if (pbToProtoPolyDecoder pb).isComplete then 1#8 else 0#8) ∗
      ptsTo (ptr + 0x21#64) .full pad
  have hmove : ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyDecoder pb).pts⌝) ∗
      tail) ⊢
      (⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full (pbToProtoPolyDecoder pb).pts⌝ ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) := by sep_perm
  refine Entails.trans hmove ?_
  apply pure_sepConj_elim_left; intro hback0
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ (r0 ∗ tail))
  refine pure_sepConj_intro_left hcap ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) ⊢
      PolynomialDecoderPBOwn block ptr .full pb := by
    unfold PolynomialDecoderPBOwn SpqrSendDefs.ProtoPolyDecoderOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left hbd ?_
    dsimp only [tail]; sep_rw [hback0]; sep_perm
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

theorem optAuth_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜w + 2#64 ≠ 0#64 ∧ (opt = none → w = vecNoneNicheWord) ∧ (opt.isSome → ∃ c : Nat, c < 2 ^ 63 ∧ w = BitVec.ofNat 64 c)⌝ ∗
        ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptProtoAuthenticatorOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; intro ht
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full tail))
    refine pure_sepConj_intro_left ⟨by decide, fun _ => rfl, by simp⟩ ?_
    have hback : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tail) ⊢
        OptProtoAuthenticatorOwn block ptr .full none := by
      dsimp only [OptProtoAuthenticatorOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ht Entails.rfl
    exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine Entails.trans (optAuth_word0_ne_minus1 block ptr a) ?_
    apply sepExists_elim; intro cap
    apply sepExists_elim; intro rest
    apply pure_sepConj_elim_left; intro hcap
    have hmove : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a⌝) ⊢
        (⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a⌝ ∗
         ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest) := by sep_perm
    refine Entails.trans hmove ?_
    apply pure_sepConj_elim_left; intro hback
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 cap))
    refine Entails.trans ?_ (sepExists_intro _ rest)
    refine pure_sepConj_intro_left ⟨by bv_omega, by simp, fun _ => ⟨cap, hcap, rfl⟩⟩ ?_
    exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

/-! ## 2. Shared Tail Blocks (`B431`, `B478`, `B502`) & Reusable Encoding Macros -/

theorem b431_enc_polydec_tag3 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (msgPtr bufPtr : BitVec 64) (capS : Nat) (pb : PolynomialDecoder) (bs : List (BitVec 8))
    (hle : bs.length + (encodeMessage PolynomialDecoder.encodeRaw 3#32 pb).length ≤ capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs ++ encodeMessage PolynomialDecoder.encodeRaw 3#32 pb) ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 431
      [.i64 msgPtr, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs ∗ R) := by
  ir_enter
  ir_call (prostMsgEncodeDynTagCapSpec 3#32 msgPtr (ab 0 + 0x590#64) bufPtr
    (PolynomialDecoderPBOwn m.Block msgPtr .full pb)
    (encodeMessage PolynomialDecoder.encodeRaw 3#32 pb) capS bs 176)
  · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  · exact Or.inl ⟨3#32, msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩
  · exact ⟨by decide, rfl, rfl, by decide, by decide, hle⟩

theorem b478_enc_polydec_tag2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (msgPtr bufPtr : BitVec 64) (capS : Nat) (pb : PolynomialDecoder) (bs : List (BitVec 8))
    (hle : bs.length + (encodeMessage PolynomialDecoder.encodeRaw 2#32 pb).length ≤ capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs ++ encodeMessage PolynomialDecoder.encodeRaw 2#32 pb) ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 478
      [.i64 msgPtr, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs ∗ R) := by
  ir_enter
  ir_call (prostMsgEncodeDynTagCapSpec 2#32 msgPtr (ab 0 + 0x590#64) bufPtr
    (PolynomialDecoderPBOwn m.Block msgPtr .full pb)
    (encodeMessage PolynomialDecoder.encodeRaw 2#32 pb) capS bs 176)
  · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  · exact Or.inl ⟨2#32, msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩
  · exact ⟨by decide, rfl, rfl, by decide, by decide, hle⟩

theorem b502_enc_polyenc_tag2 {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (msgPtr bufPtr : BitVec 64) (capS : Nat) (pb : PolynomialEncoder) (bs : List (BitVec 8))
    (hle : bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 502
      [.i64 msgPtr, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗
       SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs ∗ R) := by
  ir_enter
  ir_call (prostMsgEncodeFixedTagCapSpec msgPtr (ab 0 + 0x590#64) bufPtr
    (PolynomialEncoderPBOwn m.Block msgPtr .full pb)
    (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) capS bs 176)
  · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
  · exact Or.inl ⟨msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩

/-- Step a `cap == len` guard block into its non-reserve successor and open `SpqrByteVecCapOwn`
    with 1 uninit byte split at `bufPtr + curBs.length`. -/
local macro "enc_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs (by (try simp only [List.length_append, List.length_singleton]); omega)]
    ir_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    ir_enter; ir_steps; ir_branch_bv hcap_eq
    · exfalso; exact bv64_cap_ne_len (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq
  ))

/-- Step an optional `u64` epoch field (`B_check -> B_push -> B_varint -> B_next`), joining at `hkNext`. -/
local macro "enc_step_epoch" bufPtr:ident capS:ident hvf:ident ab:ident curBs:term "," ep:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_branch_bv hep0
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_nil_of_zero hep0, List.append_nil] at hk'
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_of_ne_zero hep0] at hk'
      have hlenEp : (encodeUint64Field 1#32 $ep).length = 1 + (encodeVarint $ep).length := by
        rw [encodeUint64Field_eq_of_ne_zero hep0]; simp [List.length_append]; omega
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs 0x08#8 $hvf (by omega)]
        ir_call (prostEncodeVarintCapSpec $ep ($ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [0x08#8]))
        · ir_steps
          exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
        · exact ⟨$ep, $ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [0x08#8], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  ))

/-- Step an optional `Option ProtoAuthenticator` field (tag 2, `#38`), joining at `hkNext`. -/
local macro "enc_step_opt_auth" m:ident bufPtr:ident capS:ident ab:ident curBs:term "," opt:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    cases hopt : $opt:term with
    | none =>
      have hk' := $hkNext
      rw [hopt] at hk'
      dsimp only [encodeOptMessage] at hk'
      rw [List.append_nil] at hk'
      dsimp only [OptProtoAuthenticatorOwn]
      ir_exists tailA; ir_pure_left htailA
      ir_enter; ir_steps; ir_branch_bv hbrA
      · have hreA : (ptsToU64 $slot .full vecNoneNicheWord ∗ ptsTo ($slot + 8#64) .full tailA) ⊢
            OptProtoAuthenticatorOwn ($m).Block $slot .full none := by
          dsimp only [OptProtoAuthenticatorOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailA)
          exact pure_sepConj_intro_left htailA Entails.rfl
        ir_sep_rw [hreA]
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
      · exfalso; simp [vecNoneNicheWord] at hbrA
    | some auth =>
      have hk' := $hkNext
      rw [hopt] at hk'
      dsimp only [OptProtoAuthenticatorOwn, encodeOptMessage] at hk' ⊢
      ir_sep_rw [optAuth_word0_ne_minus1 ($m).Block $slot auth]
      ir_exists capA; ir_exists restA; ir_pure_left hcapA; ir_pure_left hbackA
      ir_enter; ir_steps; ir_branch_bv hbrA
      · exfalso; exact cmn_one_ofNat_false hcapA hbrA
      · ir_sep_rw [hbackA]
        ir_enter; ir_steps
        ir_call (prostMsgEncodeFixedTagCapSpec $slot ($ab 0 + 0x590#64) $bufPtr
          (ProtoAuthenticatorOwn ($m).Block $slot .full auth)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) $capS $curBs 112)
        · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
        · exact ⟨$slot, $ab 0 + 0x590#64, $bufPtr, .full, auth, $capS, $curBs, rfl⟩
        · exact ⟨rfl, rfl, by
            have hleA : List.length $curBs + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth).length =
                List.length $curBs + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($opt)).length := by
              rw [hopt]; rfl
            omega⟩
  ))

/-- Step an inline `encodeBytesField tag xs` (`B_check -> B_push -> B_varint -> B_memcpy -> B_next`),
    joining at `hkNext`. Works for any single-byte tag `tagLit` (`1 ≤ tag < 16`). -/
local macro "enc_step_bytes_field" m:ident bufPtr:ident capS:ident hvf:ident ab:ident curBs:term "," tagLit:term "," tagByte:term "," xs:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecOwn_unfold ($m).Block $slot $xs]
    ir_exists capF; ir_exists ptrF; ir_pure_left hcF
    ir_enter; ir_steps; ir_branch_bv hfz
    · have hk' := $hkNext
      rw [encodeBytesField_eq_nil_of_zero (by omega) hfz, List.append_nil] at hk'
      have hreF : (ptsToU64 $slot .full (BitVec.ofNat 64 capF) ∗
          ptsToU64 ($slot + 8#64) .full ptrF ∗
          ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (List.length $xs)) ∗
          (if capF = 0 then emp else ptsTo ptrF .full $xs ∗
            ptsToUninit (ptrF + BitVec.ofNat 64 (List.length $xs)) (capF - List.length $xs) ∗ ($m).Block ptrF capF)) ⊢
          SpqrByteVecOwn ($m).Block $slot .full $xs := by
        rw [spqrByteVecOwn_unfold]
        refine Entails.trans ?_ (sepExists_intro _ capF)
        refine Entails.trans ?_ (sepExists_intro _ ptrF)
        exact pure_sepConj_intro_left hcF Entails.rfl
      ir_sep_rw [hreF]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk'
    · have hfnz : List.length $xs ≠ 0 := by
        intro h; rw [h] at hfz; simp at hfz
      have hcapF_nz : capF ≠ 0 := by omega
      simp only [hcapF_nz, ite_false]
      have hk' := $hkNext
      rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hk'
      have hlenF : (encodeBytesField $tagLit $xs).length =
          1 + (encodeVarint (BitVec.ofNat 64 (List.length $xs))).length + List.length $xs := by
        rw [encodeBytesField_eq_of_ne_zero (by decide) hfz]; simp [List.length_append]; omega
      enc_open_push $bufPtr $capS $hvf $curBs
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte $curBs $tagByte $hvf (by (try simp only [List.length_append, List.length_singleton]); omega)]
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (List.length $xs)) ($ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [$tagByte]))
        · ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) (by (try simp only [List.length_append, List.length_singleton]); omega)]
          ir_steps; ir_branch_bv hhi
          · exfalso
            simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi
            have := ($hvf).2.1
            omega
          · ir_sep_rw [uninit_split_at $bufPtr
              (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))))
              (List.length $xs) $capS
              (by simp only [List.length_append, List.length_singleton]; omega) ($hvf).2.2.2]
            have hlen_bv : (BitVec.ofNat 64 (List.length $xs)).toNat = List.length $xs := by
              rw [BitVec.toNat_ofNat]; omega
            ir_sep_rw [show ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (List.length $xs) ⊢
              ptsToUninit
                ($bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))))
                (BitVec.ofNat 64 (List.length $xs)).toNat from by rw [hlen_bv]; exact Entails.rfl]
            ir_enter; ir_steps
            ir_call (memcpyUninitSpec .full $xs)
            · ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_slice
                ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) $xs
                (by omega) $hvf (by simp only [List.length_append, List.length_singleton]; omega)]
              have hreF : (ptsToU64 $slot .full (BitVec.ofNat 64 capF) ∗
                  ptsToU64 ($slot + 8#64) .full ptrF ∗
                  ptsToU64 ($slot + 16#64) .full (BitVec.ofNat 64 (List.length $xs)) ∗
                  (ptsTo ptrF .full $xs ∗
                    ptsToUninit (ptrF + BitVec.ofNat 64 (List.length $xs)) (capF - List.length $xs) ∗ ($m).Block ptrF capF)) ⊢
                  SpqrByteVecOwn ($m).Block $slot .full $xs := by
                rw [spqrByteVecOwn_unfold]
                refine Entails.trans ?_ (sepExists_intro _ capF)
                refine Entails.trans ?_ (sepExists_intro _ ptrF)
                simp only [hcapF_nz, ite_false]
                exact pure_sepConj_intro_left hcF Entails.rfl
              ir_sep_rw [hreF]
              exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk'
            · exact ⟨.full, $xs, rfl⟩
            · exact ⟨hlen_bv.symm, by
                rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_append, List.length_singleton]
                have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
                by rw [hlen_bv]; omega⟩
        · exact ⟨BitVec.ofNat 64 (List.length $xs), $ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [$tagByte], rfl⟩
        · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
  ))

/-! ## 3. The 11 `V1State.InnerState` Arm Lemmas -/

/-- Arm 0 (`B211..B214`, `B364..B370`): `V1State.InnerState.keysUnsampled`. -/
theorem enc_arm_keysUnsampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.KeysUnsampled) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.keysUnsampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.keysUnsampled v)) ∗
       ChunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 211
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hcap' : bs0.length + (1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) +
      (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ≤ capS := by omega
  enc_open_push bufPtr capS hvf bs0
  · dsimp only [ChunkedKeysUnsampledPBOwn] at hk ⊢
    cases huc : v.uc with
    | none =>
      rw [huc] at hk
      dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hne
      · exfalso; simp [nicheMinus2Word] at hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)]
        have hvl1 : 1 ≤ varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) :=
          varintLen_ge_one _
        have hlen1 : BitVec.ofNat 64 bs0.length + 1#64 = BitVec.ofNat 64 (bs0 ++ [0x0a#8]).length := by
          simp [BitVec.ofNat_add]
        rw [hlen1]
        enc_open_push bufPtr capS hvf (bs0 ++ [0x0a#8])
        · ir_enter; ir_steps
          ir_sep_rw [spqrByteVecCapOwn_close_byte (bs0 ++ [0x0a#8]) 0x00#8 hvf (by simp; omega)]
          have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full nicheMinus2Word ∗
              ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
              OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
            dsimp only [OptUnchunkedKeysUnsampledPBOwn]
            refine Entails.trans ?_ (sepExists_intro _ tailU)
            exact pure_sepConj_intro_left htailU Entails.rfl
          ir_sep_rw [hreU]
          have heq : bs0 ++ [0x0a#8] ++ [0x00#8] =
              bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
            have hv : v = ⟨none⟩ := by cases v; simp_all
            rw [hv]; simp [encodeMessage, V1State.Chunked.KeysUnsampled.encodeRaw, encodeOptMessage]; rfl
          rw [heq]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    | some u =>
      rw [huc] at hk
      dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hk
      dsimp only [OptUnchunkedKeysUnsampledPBOwn, UnchunkedKeysUnsampledPBOwn]
      ir_pure_left hbu
      ir_sep_rw [optAuth_peek_word0 m.Block (ab 0 + 0x12e8#64) u.auth]
      ir_exists w0; ir_exists rest0; ir_pure_left hw0; ir_pure_left hback0
      ir_enter; ir_steps; ir_branch_bv hne
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)]
        ir_sep_rw [hback0]
        have hreU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch) ⊢
            UnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]
        have hinner_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
            1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
              V1State.Unchunked.KeysUnsampled.encodedLen u := by
          dsimp only [V1State.Chunked.KeysUnsampled.encodeRaw, V1State.Unchunked.KeysUnsampled.encodedLen]
          rw [huc]; dsimp only [encodeOptMessage]
          exact encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (by decide) u
        have huc_fit : V1State.Unchunked.KeysUnsampled.encodedLen u < 2 ^ 63 := by
          have := hvf.2.1; omega
        ir_enter
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.KeysUnsampled.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps
          rw [hw_clz_wrap_eq]
          ir_branch_bv hls
          · exfalso
            rw [hw_clz_lsr6_eq_varintLen] at hls
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
            simp [BitVec.toNat_ofNat] at hls
            omega
          · ir_enter
            ir_call (prostEncodeVarintCapSpec
              (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                V1State.Unchunked.KeysUnsampled.encodedLen u))
              (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x0a#8]))
            · set bs1 := bs0 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) + V1State.Unchunked.KeysUnsampled.encodedLen u))
              have hbs1_len : bs1.length = bs0.length + 1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
                simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len]
              ir_sep_rw [spqrByteVecCapOwn_drop_pure capS bs1 (by omega)]
              ir_sep_rw [uninit_split_at bufPtr bs1.length 1 capS (by omega) hvf.2.2.2]
              ir_steps; ir_branch_bv hcap2
              · exfalso; exact bv64_cap_ne_len (by omega) hvf.2.1 hcap2
              · ir_enter; ir_steps
                ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
                ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
                  (V1State.Unchunked.KeysUnsampled.encodedLen u) 16)
                · ir_pure_left hr1; subst hr1
                  ir_steps
                  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
                    (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                  · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u))
                    have hbs2_len : bs2.length + (V1State.Unchunked.KeysUnsampled.encodeRaw u).length ≤ capS := by
                      simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
                        hbs1_len, hinner_len, V1State.Unchunked.KeysUnsampled.encodedLen] at hcap' ⊢; omega
                    dsimp only [UnchunkedKeysUnsampledPBOwn]
                    ir_pure_left _
                    ir_steps
                    have hk369 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 369
                        [.i64 w0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch ∗ R) := by
                      cases hauth : u.auth with
                      | none =>
                        have hw0_eq : w0 = vecNoneNicheWord := hw0.2.1 (by simp [hauth])
                        rw [hw0_eq]; ir_enter; ir_branch_bv hbrA
                        · have heq : bs2 ++ encodeUint64Field 1#32 u.epoch =
                              bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
                            have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                            have h1 : 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                                V1State.Unchunked.KeysUnsampled.encodedLen u =
                                (V1State.Chunked.KeysUnsampled.encodeRaw v).length := hinner_len.symm
                            dsimp only [bs2, bs1]
                            rw [h1]
                            simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc,
                              encodeOptMessage, V1State.Unchunked.KeysUnsampled.encodeRaw, hauth,
                              V1State.Unchunked.KeysUnsampled.encodedLen, List.append_nil, List.append_assoc]
                          rw [heq]; rw [hauth] at hreU; ir_sep_rw [hreU]
                          exact VDec.IR.IRReaches.conseq (by sep_perm) hk
                        · exfalso; simp [vecNoneNicheWord] at hbrA
                      | some auth =>
                        obtain ⟨ca, hca, hw0_eq⟩ := hw0.2.2 (by simp [hauth])
                        rw [hw0_eq]; ir_enter; ir_branch_bv hbrA
                        · exfalso; exact cmn_one_ofNat_false hca hbrA
                        · ir_enter
                          dsimp only [OptProtoAuthenticatorOwn]
                          ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
                            (ProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full auth)
                            (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) capS (bs2 ++ encodeUint64Field 1#32 u.epoch) 112)
                          · ir_steps
                            have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth =
                                bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
                              have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                              have h1 : 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                                  V1State.Unchunked.KeysUnsampled.encodedLen u =
                                  (V1State.Chunked.KeysUnsampled.encodeRaw v).length := hinner_len.symm
                              dsimp only [bs2, bs1]
                              rw [h1]
                              simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc,
                                encodeOptMessage, V1State.Unchunked.KeysUnsampled.encodeRaw, hauth,
                                V1State.Unchunked.KeysUnsampled.encodedLen, List.append_assoc]
                            rw [heq]; rw [hauth] at hreU; dsimp only [OptProtoAuthenticatorOwn] at hreU
                            ir_sep_rw [hreU]
                            exact VDec.IR.IRReaches.conseq (by sep_perm) hk
                          · exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, auth, capS, bs2 ++ encodeUint64Field 1#32 u.epoch, rfl⟩
                          · exact ⟨rfl, rfl, by
                              dsimp only [V1State.Unchunked.KeysUnsampled.encodeRaw] at hbs2_len
                              rw [hauth] at hbs2_len; simp only [encodeOptMessage, List.length_append] at hbs2_len ⊢; omega⟩
                    have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                      dsimp only [V1State.Unchunked.KeysUnsampled.encodeRaw] at hbs2_len
                      simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk369
                  · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                  · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, hbs1_len, hinner_len] at hcap' ⊢; omega⟩
                · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
                · exact ⟨rfl, huc_fit⟩
            · exact ⟨_, ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x0a#8], rfl⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len] at hcap' ⊢; omega⟩
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
      · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne))

/-- Arm 7 (`B339..B345 -> B431`): `V1State.InnerState.ct1Sampled`. -/
theorem enc_arm_ct1Sampled {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.Ct1Sampled) (v1Word0 : BitVec 64)
    (hw : V1InnerWord0 (.ct1Sampled v) v1Word0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct1Sampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ct1Sampled v)) ∗
       ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 339
      [.i64 v1Word0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.Ct1Sampled.encodeRaw 8#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hfit : V1State.Chunked.Ct1Sampled.encodedLen v < 2 ^ 63 := by
    dsimp only [V1State.Chunked.Ct1Sampled.encodedLen]; have := hvf.2.1; omega
  enc_open_push bufPtr capS hvf bs0
  · ir_enter; ir_steps
    ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x42#8 hvf (by omega)]
    ir_call (prostEncodedLenSpec (ab 0 + 0x12e0#64) (ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v)
      (V1State.Chunked.Ct1Sampled.encodedLen v) 48)
    · ir_pure_left hr0; subst hr0
      ir_steps
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))
        (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x42#8]))
      · set bs1 := bs0 ++ [0x42#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v))
        have hbs1_len : bs1.length + (V1State.Chunked.Ct1Sampled.encodeRaw v).length ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
            V1State.Chunked.Ct1Sampled.encodedLen] at hcap ⊢; omega
        dsimp only [ChunkedCt1SampledPBOwn] at hk ⊢
        ir_pure_left hbd
        have hadd1 : ab 0 + 0x12e0#64 + 0x80#64 = ab 0 + 0x1360#64 := by bv_omega
        have hadd2 : ab 0 + 0x12e0#64 + 0xb8#64 = ab 0 + 0x1398#64 := by bv_omega
        rw [hadd1, hadd2] at hk ⊢
        have hpack : (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full v.uc ∗
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full v.sendingCt1 ∗
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full v.receivingEk) ⊢
            (⌜(ab 0 + 0x12e0#64).toNat + 0xe0 ≤ 2 ^ 64⌝ ∗
             OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full v.sendingCt1 ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full v.receivingEk) :=
          pure_sepConj_intro_left hbd Entails.rfl
        have hk344 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 344
            [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1) ∗
             OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full v.sendingCt1 ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full v.receivingEk ∗ R) := by
          cases hrec : v.receivingEk with
          | none =>
            dsimp only [OptPolyDecoderPBOwn]
            ir_exists tailD; ir_pure_left htailD
            ir_enter; ir_steps; ir_branch_bv hbrD
            · have hreD : (ptsToU64 (ab 0 + 0x1398#64) .full vecNoneNicheWord ∗
                  ptsTo (ab 0 + 0x1398#64 + 8#64) .full tailD) ⊢
                  OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full none := by
                dsimp only [OptPolyDecoderPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tailD)
                exact pure_sepConj_intro_left htailD Entails.rfl
              ir_sep_rw [hreD]
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                  encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 =
                  bs0 ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v := by
                simp only [bs1, encodeMessage, V1State.Chunked.Ct1Sampled.encodeRaw, hrec, encodeOptMessage,
                  V1State.Chunked.Ct1Sampled.encodedLen, List.append_nil, List.append_assoc]; rfl
              rw [heq]; rw [hrec] at hpack hk
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
            · exfalso; simp [vecNoneNicheWord] at hbrD
          | some pd =>
            dsimp only [OptPolyDecoderPBOwn]
            ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x1398#64) pd]
            ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
            ir_enter; ir_steps; ir_branch_bv hbrD
            · exfalso; exact cmn_one_ofNat_false hcapD hbrD
            · ir_sep_rw [hbackD]; ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b431_enc_polydec_tag3 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1398#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                   encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1)
                  (by dsimp only [V1State.Chunked.Ct1Sampled.encodeRaw] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                  encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingCt1 ++
                  encodeMessage PolynomialDecoder.encodeRaw 3#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.Ct1Sampled.encodeRaw 8#32 v := by
                simp only [bs1, encodeMessage, V1State.Chunked.Ct1Sampled.encodeRaw, hrec, encodeOptMessage,
                  V1State.Chunked.Ct1Sampled.encodedLen, List.append_assoc]; rfl
              rw [heq]; rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        have hk342 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 342
            [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full v.sendingCt1 ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1398#64) .full v.receivingEk ∗ R) := by
          cases hpe : v.sendingCt1 with
          | none =>
            dsimp only [OptPolyEncoderPBOwn]
            ir_exists tailE; ir_pure_left htailE
            ir_enter; ir_steps; ir_branch_bv hbrE
            · have hreE : (ptsToU64 (ab 0 + 0x1360#64) .full vecNoneNicheWord ∗
                  ptsTo (ab 0 + 0x1360#64 + 8#64) .full tailE) ⊢
                  OptPolyEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full none := by
                dsimp only [OptPolyEncoderPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tailE)
                exact pure_sepConj_intro_left htailE Entails.rfl
              ir_sep_rw [hreE]; rw [hpe] at hk344; simp only [encodeOptMessage, List.append_nil] at hk344
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk344
            · exfalso; simp [vecNoneNicheWord] at hbrE
          | some pe =>
            dsimp only [OptPolyEncoderPBOwn]
            ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x1360#64) pe]
            ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
            ir_enter; ir_steps; ir_branch_bv hbrE
            · exfalso; exact cmn_one_ofNat_false hcapE hbrE
            · ir_sep_rw [hbackE]; ir_enter
              ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x1360#64) (ab 0 + 0x590#64) bufPtr
                (PolynomialEncoderPBOwn m.Block (ab 0 + 0x1360#64) .full pe)
                (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) capS
                (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) 176)
              · ir_steps; rw [hpe] at hk344; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hk344
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk344
              · exact Or.inl ⟨ab 0 + 0x1360#64, ab 0 + 0x590#64, bufPtr, .full, pe, capS,
                  bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc, rfl⟩
              · exact ⟨rfl, rfl, by
                  dsimp only [V1State.Chunked.Ct1Sampled.encodeRaw] at hbs1_len; rw [hpe] at hbs1_len
                  simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
        ir_steps
        cases huc : v.uc with
        | none =>
          dsimp only [V1InnerWord0] at hw; rw [huc] at hw; rw [hw]
          ir_branch_bv hbrU
          · rw [huc] at hk342; simp only [encodeOptMessage, List.append_nil] at hk342
            exact VDec.IR.IRReaches.conseq (by sep_perm) hk342
          · exfalso; simp [vecNoneNicheWord] at hbrU
        | some u =>
          dsimp only [V1InnerWord0] at hw; rw [huc] at hw
          obtain ⟨cu, hcu, hw_eq⟩ := hw; rw [hw_eq]
          ir_branch_bv hbrU
          · exfalso; exact cmn_one_ofNat_false hcu hbrU
          · ir_enter
            dsimp only [OptUnchunkedCt1SentPBOwn]
            ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e0#64) (ab 0 + 0x590#64) bufPtr
              (UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full u)
              (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) capS bs1 176)
            · ir_steps; rw [huc] at hk342; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hk342
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk342
            · exact ⟨ab 0 + 0x12e0#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
            · exact ⟨rfl, rfl, by
                dsimp only [V1State.Chunked.Ct1Sampled.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
                simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
      · exact ⟨BitVec.ofNat 64 (V1State.Chunked.Ct1Sampled.encodedLen v), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x42#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Chunked.Ct1Sampled.encodedLen] at hcap ⊢; omega⟩
    · exact ⟨ab 0 + 0x12e0#64, .full, v, rfl⟩
    · exact ⟨rfl, hfit⟩

set_option maxHeartbeats 800000 in
/-- Arm 2 (`B319..B334 -> B431`): `V1State.InnerState.headerSent`. -/
theorem enc_arm_headerSent {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.HeaderSent) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.headerSent v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.headerSent v)) ∗
       ChunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 319
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.HeaderSent.encodeRaw 3#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hfit : V1State.Chunked.HeaderSent.encodedLen v < 2 ^ 63 := by
    dsimp only [V1State.Chunked.HeaderSent.encodedLen]; have := hvf.2.1; omega
  enc_open_push bufPtr capS hvf bs0
  · ir_enter; ir_steps
    ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x1a#8 hvf (by omega)]
    ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (ChunkedHeaderSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v)
      (V1State.Chunked.HeaderSent.encodedLen v) 48)
    · ir_pure_left hr0; subst hr0
      ir_steps
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))
        (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x1a#8]))
      · set bs1 := bs0 ++ [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v))
        have hbs1_len : bs1.length + (V1State.Chunked.HeaderSent.encodeRaw v).length ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
            V1State.Chunked.HeaderSent.encodedLen] at hcap ⊢; omega
        dsimp only [ChunkedHeaderSentPBOwn] at hk ⊢
        ir_pure_left hbd
        have hadd1 : ab 0 + 0x12e8#64 + 0x50#64 = ab 0 + 0x1338#64 := by bv_omega
        have hadd2 : ab 0 + 0x12e8#64 + 0x88#64 = ab 0 + 0x1370#64 := by bv_omega
        rw [hadd1, hadd2] at hk ⊢
        have hpack : (OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1) ⊢
            (⌜(ab 0 + 0x12e8#64).toNat + 0xb0 ≤ 2 ^ 64⌝ ∗
             OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1) :=
          pure_sepConj_intro_left hbd Entails.rfl
        have hk333 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 333
            [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk) ∗
             OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          cases hrec : v.receivingCt1 with
          | none =>
            dsimp only [OptPolyDecoderPBOwn]
            ir_exists tailD; ir_pure_left htailD
            ir_enter; ir_steps; ir_branch_bv hbrD
            · have hreD : (ptsToU64 (ab 0 + 0x1370#64) .full vecNoneNicheWord ∗
                  ptsTo (ab 0 + 0x1370#64 + 8#64) .full tailD) ⊢
                  OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full none := by
                dsimp only [OptPolyDecoderPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tailD)
                exact pure_sepConj_intro_left htailD Entails.rfl
              ir_sep_rw [hreD]
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                  encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk =
                  bs0 ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v := by
                simp only [bs1, encodeMessage, V1State.Chunked.HeaderSent.encodeRaw, hrec, encodeOptMessage,
                  V1State.Chunked.HeaderSent.encodedLen, List.append_nil, List.append_assoc]; rfl
              rw [heq]; rw [hrec] at hpack hk
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
            · exfalso; simp [vecNoneNicheWord] at hbrD
          | some pd =>
            dsimp only [OptPolyDecoderPBOwn]
            ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x1370#64) pd]
            ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
            ir_enter; ir_steps; ir_branch_bv hbrD
            · exfalso; exact cmn_one_ofNat_false hcapD hbrD
            · ir_sep_rw [hbackD]; ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b431_enc_polydec_tag3 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1370#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                   encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk)
                  (by dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc ++
                  encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk ++
                  encodeMessage PolynomialDecoder.encodeRaw 3#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.HeaderSent.encodeRaw 3#32 v := by
                simp only [bs1, encodeMessage, V1State.Chunked.HeaderSent.encodeRaw, hrec, encodeOptMessage,
                  V1State.Chunked.HeaderSent.encodedLen, List.append_assoc]; rfl
              rw [heq]; rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        have hk331 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 331
            [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          cases hpe : v.sendingEk with
          | none =>
            dsimp only [OptPolyEncoderPBOwn]
            ir_exists tailE; ir_pure_left htailE
            ir_enter; ir_steps; ir_branch_bv hbrE
            · have hreE : (ptsToU64 (ab 0 + 0x1338#64) .full vecNoneNicheWord ∗
                  ptsTo (ab 0 + 0x1338#64 + 8#64) .full tailE) ⊢
                  OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full none := by
                dsimp only [OptPolyEncoderPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tailE)
                exact pure_sepConj_intro_left htailE Entails.rfl
              ir_sep_rw [hreE]; rw [hpe] at hk333; simp only [encodeOptMessage, List.append_nil] at hk333
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk333
            · exfalso; simp [vecNoneNicheWord] at hbrE
          | some pe =>
            dsimp only [OptPolyEncoderPBOwn]
            ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x1338#64) pe]
            ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
            ir_enter; ir_steps; ir_branch_bv hbrE
            · exfalso; exact cmn_one_ofNat_false hcapE hbrE
            · ir_sep_rw [hbackE]; ir_enter
              ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x1338#64) (ab 0 + 0x590#64) bufPtr
                (PolynomialEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full pe)
                (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) capS
                (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc) 176)
              · ir_steps; rw [hpe] at hk333; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hk333
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk333
              · exact Or.inl ⟨ab 0 + 0x1338#64, ab 0 + 0x590#64, bufPtr, .full, pe, capS,
                  bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 v.uc, rfl⟩
              · exact ⟨rfl, rfl, by
                  dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [hpe] at hbs1_len
                  simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
        cases huc : v.uc with
        | none =>
          dsimp only [OptUnchunkedEkSentPBOwn]
          ir_exists tailU; ir_pure_left htailU
          ir_steps; ir_branch_bv hbrU
          · have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
                ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
                OptUnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
              dsimp only [OptUnchunkedEkSentPBOwn]
              refine Entails.trans ?_ (sepExists_intro _ tailU)
              exact pure_sepConj_intro_left htailU Entails.rfl
            ir_sep_rw [hreU]; rw [huc] at hk331; simp only [encodeOptMessage, List.append_nil] at hk331
            exact VDec.IR.IRReaches.conseq (by sep_perm) hk331
          · exfalso; simp [vecNoneNicheWord] at hbrU
        | some u =>
          dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn]
          ir_pure_left hbu
          ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.dk]
          ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
          ir_steps; ir_branch_bv hbrU
          · exfalso; exact cmn_one_ofNat_false hcapU hbrU
          · ir_sep_rw [hbackU]
            have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
                OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.auth ∗
                ptsToU64 (ab 0 + 0x12e8#64 + 0x48#64) .full u.epoch) ⊢
                UnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
              pure_sepConj_intro_left hbu Entails.rfl
            ir_sep_rw [hreU]
            have huc_msg_len := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 (by decide) u
            have huc_fit : V1State.Unchunked.EkSent.encodedLen u < 2 ^ 63 := by
              dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
              simp only [encodeOptMessage, List.length_append, huc_msg_len] at hbs1_len
              dsimp only [V1State.Unchunked.EkSent.encodedLen]; have := hvf.2.1; omega
            have hbs1_push : bs1.length + 1 ≤ capS := by
              dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
              simp only [encodeOptMessage, List.length_append, huc_msg_len] at hbs1_len; omega
            enc_open_push bufPtr capS hvf bs1
            · ir_enter; ir_steps
              ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf hbs1_push]
              ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedEkSentPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
                (V1State.Unchunked.EkSent.encodedLen u) 16)
              · ir_pure_left hr1; subst hr1
                ir_steps
                ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u))
                  (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
                · set bs2 := bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u))
                  have hbs2_len : bs2.length + (V1State.Unchunked.EkSent.encodeRaw u).length ≤ capS := by
                    dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
                    simp only [bs2, encodeOptMessage, List.length_append, List.length_singleton,
                      encodeVarint_length_eq, huc_msg_len, V1State.Unchunked.EkSent.encodedLen] at hbs1_len ⊢; omega
                  dsimp only [UnchunkedEkSentPBOwn]
                  ir_pure_left _
                  have haddA : ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 := by bv_omega
                  have haddE : ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 := by bv_omega
                  rw [haddA, haddE] at hreU ⊢
                  ir_steps
                  have hk327 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 327
                      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                         (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
                       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hk331' : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 331
                        [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                           (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
                            encodeBytesField 3#32 u.dk) ∗
                         SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
                         OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                         ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
                         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗
                         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                      have heq : bs2 ++ encodeUint64Field 1#32 u.epoch ++
                          encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++ encodeBytesField 3#32 u.dk =
                          bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u) := by
                        simp only [bs2, encodeOptMessage, encodeMessage, V1State.Unchunked.EkSent.encodeRaw,
                          V1State.Unchunked.EkSent.encodedLen, List.append_assoc]; rfl
                      rw [heq]; rw [huc] at hk331
                      dsimp only [OptUnchunkedEkSentPBOwn] at hk331
                      ir_sep_rw [hreU]
                      exact VDec.IR.IRReaches.conseq (by sep_perm) hk331
                    set bs3 := bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth
                    have hcapB : bs3.length + (encodeBytesField 3#32 u.dk).length ≤ capS := by
                      dsimp only [bs3, V1State.Unchunked.EkSent.encodeRaw] at hbs2_len ⊢
                      simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_bytes_field m bufPtr capS hvf ab bs3, 3#32, 0x1a#8, u.dk, (ab 0 + 0x12e8#64), hk331'
                  have hk325 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 325
                      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
                      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
                       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗
                       ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
                       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
                       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗
                       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
                    have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
                        (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
                      dsimp only [V1State.Unchunked.EkSent.encodeRaw] at hbs2_len
                      simp only [List.length_append] at hbs2_len ⊢; omega
                    enc_step_opt_auth m bufPtr capS ab (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk327
                  have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
                    dsimp only [V1State.Unchunked.EkSent.encodeRaw] at hbs2_len
                    simp only [List.length_append] at hbs2_len ⊢; omega
                  enc_step_epoch bufPtr capS hvf ab bs2, u.epoch, hk325
                · exact ⟨BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u), ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
                · exact ⟨rfl, rfl, by
                    dsimp only [V1State.Chunked.HeaderSent.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
                    simp only [encodeOptMessage, List.length_append, List.length_singleton, encodeVarint_length_eq,
                      huc_msg_len, V1State.Unchunked.EkSent.encodedLen] at hbs1_len ⊢; omega⟩
              · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
              · exact ⟨rfl, huc_fit⟩
      · exact ⟨BitVec.ofNat 64 (V1State.Chunked.HeaderSent.encodedLen v), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x1a#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, V1State.Chunked.HeaderSent.encodedLen] at hcap ⊢; omega⟩
    · exact ⟨ab 0 + 0x12e8#64, .full, v, rfl⟩
    · exact ⟨rfl, hfit⟩

/-- Arm 4 (`B311..B313 -> B379..381 -> B425..431`): `V1State.InnerState.ekSentCt1Received`. -/
theorem enc_arm_ekSentCt1Received {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.EkSentCt1Received) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ekSentCt1Received v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ekSentCt1Received v)) ∗
       ChunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 311
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.EkSentCt1Received.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2).length := by
    simp [V1State.Chunked.EkSentCt1Received.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt2).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x68#64 = ab 0 + 0x1350#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.receivingCt2) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0x90 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.receivingCt2) :=
    pure_sepConj_intro_left hbd Entails.rfl
  -- CPS join at B426 (after computing l1 and l2)
  have hk426 : ∀ (wU wD : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wD + 1#64 == 0#64) = v.receivingCt2.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 426
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wD,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x2a#8]) ∗
         OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.receivingCt2 ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wD hwU hwD
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter
      rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x2a#8]))
      · set bs1 := bs0 ++ [0x2a#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk429 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 429
            [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.receivingCt2 ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_steps; ir_branch_bv hbrD
          · have hdNone : v.receivingCt2 = none := by
              rw [hbrD] at hwD; cases h : v.receivingCt2 with | none => rfl | some _ => simp [h] at hwD
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v := by
              have hk5 : encodeKey 5#32 .lengthDelimited = [0x2a#8] := rfl
              simp only [bs1, encodeMessage, hk5, ← hraw_eq, V1State.Chunked.EkSentCt1Received.encodeRaw, hdNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hrec : v.receivingCt2 with
            | none => rw [hrec] at hwD; simp [hbrD] at hwD
            | some pd =>
              rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b431_enc_polydec_tag3 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1350#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialDecoder.encodeRaw 3#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.EkSentCt1Received.encodeRaw 5#32 v := by
                have hk5 : encodeKey 5#32 .lengthDelimited = [0x2a#8] := rfl
                simp only [bs1, encodeMessage, hk5, ← hraw_eq, V1State.Chunked.EkSentCt1Received.encodeRaw, hrec,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk429 ⊢; simp only [encodeOptMessage, List.append_nil] at hk429
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk429
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk429
            dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, encodeOptMessage] at hk429 ⊢
            ir_enter
            ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
              (UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
              (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) capS bs1 176)
            · ir_steps
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk429
            · exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
            · exact ⟨rfl, rfl, by dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage] at hbs1_len; omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x2a#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  -- CPS join at B380 (after computing l1)
  have hk380 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 380
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x2a#8]) ∗
         OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.receivingCt2 ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hrec : v.receivingCt2 with
    | none =>
      rw [hrec] at hk426
      dsimp only [OptPolyDecoderPBOwn]
      ir_exists tailD; ir_pure_left htailD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · have hreD : (ptsToU64 (ab 0 + 0x1350#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1350#64 + 8#64) .full tailD) ⊢
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full none := by
          dsimp only [OptPolyDecoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailD)
          exact pure_sepConj_intro_left htailD Entails.rfl
        ir_sep_rw [hreD]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hrec, encodeOptMessage]
        rw [hl2] at hk426
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk426 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrD
    | some pd =>
      rw [hrec] at hk426
      dsimp only [OptPolyDecoderPBOwn] at hk426 ⊢
      ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x1350#64) pd]
      ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · exfalso; exact cmn_one_ofNat_false hcapD hbrD
      · ir_sep_rw [hbackD]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) + PolynomialDecoder.encodedLen pd := by
          simp only [l2, hrec, encodeOptMessage, PolynomialDecoder.encodedLen]
          exact encodeMessage_length PolynomialDecoder.encodeRaw 3#32 (by decide) pd
        ir_call (prostEncodedLenSpec (ab 0 + 0x1350#64) (PolynomialDecoderPBOwn m.Block (ab 0 + 0x1350#64) .full pd)
          (PolynomialDecoder.encodedLen pd) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk426 wU (BitVec.ofNat 64 capD) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapD)))
          · exfalso
            rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1350#64, .full, pd, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk380
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x2a#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk380
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk380 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk380
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn] at hk380
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.dk]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x2a#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch) ⊢
            UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
            V1State.Unchunked.EkSentCt1Received.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.EkSentCt1Received.encodedLen]
          exact encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk380 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso
            rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

/-- Arm 9 (`B315..B317 -> B383..385 -> B432..437 -> B478`): `V1State.InnerState.ct1Acknowledged`. -/
theorem enc_arm_ct1Acknowledged {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.Ct1Acknowledged) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct1Acknowledged v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ct1Acknowledged v)) ∗
       ChunkedCt1AcknowledgedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 315
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedCt1AcknowledgedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.Ct1Acknowledged.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length := by
    simp [V1State.Chunked.Ct1Acknowledged.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 v.receivingEk).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedCt1AcknowledgedPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x80#64 = ab 0 + 0x1368#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.receivingEk) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0xa8 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.receivingEk) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk433 : ∀ (wU wD : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wD + 1#64 == 0#64) = v.receivingEk.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 433
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wD,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x52#8]) ∗
         OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.receivingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wD hwU hwD
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x52#8]))
      · set bs1 := bs0 ++ [0x52#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk436 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 436
            [.i64 wD, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.receivingEk ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_steps; ir_branch_bv hbrD
          · have hdNone : v.receivingEk = none := by
              rw [hbrD] at hwD; cases h : v.receivingEk with | none => rfl | some _ => simp [h] at hwD
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v := by
              have hk10 : encodeKey 10#32 .lengthDelimited = [0x52#8] := rfl
              simp only [bs1, encodeMessage, hk10, ← hraw_eq, V1State.Chunked.Ct1Acknowledged.encodeRaw, hdNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hrec : v.receivingEk with
            | none => rw [hrec] at hwD; simp [hbrD] at hwD
            | some pd =>
              rw [hrec] at hpack hk
              dsimp only [OptPolyDecoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b478_enc_polydec_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1368#64) bufPtr capS pd
                  (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hrec] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialDecoder.encodeRaw 2#32 pd =
                  bs0 ++ encodeMessage V1State.Chunked.Ct1Acknowledged.encodeRaw 10#32 v := by
                have hk10 : encodeKey 10#32 .lengthDelimited = [0x52#8] := rfl
                simp only [bs1, encodeMessage, hk10, ← hraw_eq, V1State.Chunked.Ct1Acknowledged.encodeRaw, hrec,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk436 ⊢; simp only [encodeOptMessage, List.append_nil] at hk436
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk436
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk436
            dsimp only [OptUnchunkedCt1SentPBOwn, encodeOptMessage] at hk436 ⊢
            ir_enter
            ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
              (UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
              (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) capS bs1 176)
            · ir_steps
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk436
            · exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
            · exact ⟨rfl, rfl, by dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage] at hbs1_len; omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x52#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk384 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 384
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x52#8]) ∗
         OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.receivingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hrec : v.receivingEk with
    | none =>
      rw [hrec] at hk433
      dsimp only [OptPolyDecoderPBOwn]
      ir_exists tailD; ir_pure_left htailD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · have hreD : (ptsToU64 (ab 0 + 0x1368#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1368#64 + 8#64) .full tailD) ⊢
            OptPolyDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full none := by
          dsimp only [OptPolyDecoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailD)
          exact pure_sepConj_intro_left htailD Entails.rfl
        ir_sep_rw [hreD]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hrec, encodeOptMessage]
        rw [hl2] at hk433
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk433 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrD
    | some pd =>
      rw [hrec] at hk433
      dsimp only [OptPolyDecoderPBOwn] at hk433 ⊢
      ir_sep_rw [polyDec_peek_cap m.Block (ab 0 + 0x1368#64) pd]
      ir_exists capD; ir_exists restD; ir_pure_left hcapD; ir_pure_left hbackD
      ir_enter; ir_steps; ir_branch_bv hbrD
      · exfalso; exact cmn_one_ofNat_false hcapD hbrD
      · ir_sep_rw [hbackD]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)) + PolynomialDecoder.encodedLen pd := by
          simp only [l2, hrec, encodeOptMessage, PolynomialDecoder.encodedLen]
          exact encodeMessage_length PolynomialDecoder.encodeRaw 2#32 (by decide) pd
        ir_call (prostEncodedLenSpec (ab 0 + 0x1368#64) (PolynomialDecoderPBOwn m.Block (ab 0 + 0x1368#64) .full pd)
          (PolynomialDecoder.encodedLen pd) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk433 wU (BitVec.ofNat 64 capD) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapD)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialDecoder.encodedLen pd)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1368#64, .full, pd, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk384
      dsimp only [OptUnchunkedCt1SentPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x52#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedCt1SentPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk384
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk384 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk384
      dsimp only [OptUnchunkedCt1SentPBOwn] at hk384
      dsimp only [OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.hdr]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x52#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.es ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x48#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x78#64) .full u.epoch) ⊢
            UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)) +
            V1State.Unchunked.Ct1Sent.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.Ct1Sent.encodedLen]
          exact encodeMessage_length V1State.Unchunked.Ct1Sent.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.Ct1Sent.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk384 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.Ct1Sent.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

/-- Arm 3 (`B335..B337 -> B387..389 -> B438..443 -> B502`): `V1State.InnerState.ct1Received`. -/
theorem enc_arm_ct1Received {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (v : V1State.Chunked.Ct1Received) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct1Received v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ V1State.InnerState.encode (.ct1Received v)) ∗
       ChunkedCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 335
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       ChunkedCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  have hlen_outer := encodeMessage_length V1State.Chunked.Ct1Received.encodeRaw 4#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hraw_eq : (V1State.Chunked.Ct1Received.encodeRaw v).length =
      (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length +
      (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length := by
    simp [V1State.Chunked.Ct1Received.encodeRaw]
  set l1 := (encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc).length
  set l2 := (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length
  have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
  dsimp only [ChunkedCt1ReceivedPBOwn] at hk ⊢
  ir_pure_left hbd
  have hadd1 : ab 0 + 0x12e8#64 + 0x68#64 = ab 0 + 0x1350#64 := by bv_omega
  rw [hadd1] at hk ⊢
  have hpack : (OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
      OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingEk) ⊢
      (⌜(ab 0 + 0x12e8#64).toNat + 0xa0 ≤ 2 ^ 64⌝ ∗
       OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
       OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingEk) :=
    pure_sepConj_intro_left hbd Entails.rfl
  have hk439 : ∀ (wU wE : BitVec 64),
      ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wE + 1#64 == 0#64) = v.sendingEk.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 439
        [.i64 (BitVec.ofNat 64 l2), .i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 wE,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x22#8]) ∗
         OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU wE hwU hwE
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · ir_enter; rw [ofNat_add_comm_eq]
      ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x22#8]))
      · set bs1 := bs0 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
        have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
          rw [hlen_outer, hraw_eq] at hcap; omega
        have hk442 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 442
            [.i64 wE, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
            (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
               (bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc) ∗
             OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
             OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingEk ∗
             ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
          ir_enter; ir_steps; ir_branch_bv hbrE
          · have heNone : v.sendingEk = none := by
              rw [hbrE] at hwE; cases h : v.sendingEk with | none => rfl | some _ => simp [h] at hwE
            have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc =
                bs0 ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v := by
              have hk4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := rfl
              simp only [bs1, encodeMessage, hk4, ← hraw_eq, V1State.Chunked.Ct1Received.encodeRaw, heNone,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]
            exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
          · cases hpe : v.sendingEk with
            | none => rw [hpe] at hwE; simp [hbrE] at hwE
            | some pe =>
              rw [hpe] at hpack hk
              dsimp only [OptPolyEncoderPBOwn] at hpack hk ⊢
              ir_enter
              refine VDec.IR.IRReaches.conseq (by sep_perm)
                (b502_enc_polyenc_tag2 pl m F K B abortPre callocStack ab retQ
                  (ab 0 + 0x1350#64) bufPtr capS pe
                  (bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc)
                  (by dsimp only [l1, l2] at hbs1_len; rw [hpe] at hbs1_len; simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
                  sretPtr dropCap dropPtr chainCap x23 _ ?_)
              have heq : bs1 ++ encodeOptMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 v.uc ++
                  encodeMessage PolynomialEncoder.encodeRaw 2#32 pe =
                  bs0 ++ encodeMessage V1State.Chunked.Ct1Received.encodeRaw 4#32 v := by
                have hk4 : encodeKey 4#32 .lengthDelimited = [0x22#8] := rfl
                simp only [bs1, encodeMessage, hk4, ← hraw_eq, V1State.Chunked.Ct1Received.encodeRaw, hpe,
                  encodeOptMessage, List.append_assoc]
              rw [heq]
              exact VDec.IR.IRReaches.conseq (by sep_rw [hpack]; sep_perm) hk
        ir_steps; ir_branch_bv hbrU
        · have huNone : v.uc = none := by
            rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
          rw [huNone] at hk442 ⊢; simp only [encodeOptMessage, List.append_nil] at hk442
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk442
        · cases huc : v.uc with
          | none => rw [huc] at hwU; simp [hbrU] at hwU
          | some u =>
            rw [huc] at hk442
            dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, encodeOptMessage] at hk442 ⊢
            ir_enter
            ir_call (prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
              (UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
              (encodeMessage V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 u) capS bs1 176)
            · ir_steps
              exact VDec.IR.IRReaches.conseq (by sep_perm) hk442
            · exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
            · exact ⟨rfl, rfl, by dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len; simp only [encodeOptMessage] at hbs1_len; omega⟩
      · exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x22#8], rfl⟩
      · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; rw [hlen_outer, hraw_eq] at hcap; omega⟩
  have hk388 : ∀ (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 388
        [.i64 (BitVec.ofNat 64 l1), .i64 wU, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x22#8]) ∗
         OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗
         OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingEk ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
    intro wU hwU
    cases hpe : v.sendingEk with
    | none =>
      rw [hpe] at hk439
      dsimp only [OptPolyEncoderPBOwn]
      ir_exists tailE; ir_pure_left htailE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · have hreE : (ptsToU64 (ab 0 + 0x1350#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x1350#64 + 8#64) .full tailE) ⊢
            OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full none := by
          dsimp only [OptPolyEncoderPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailE)
          exact pure_sepConj_intro_left htailE Entails.rfl
        ir_sep_rw [hreE]; ir_enter
        have hl2 : l2 = 0 := by simp [l2, hpe, encodeOptMessage]
        rw [hl2] at hk439
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk439 wU vecNoneNicheWord hwU (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrE
    | some pe =>
      rw [hpe] at hk439
      dsimp only [OptPolyEncoderPBOwn] at hk439 ⊢
      ir_sep_rw [polyEnc_peek_cap m.Block (ab 0 + 0x1350#64) pe]
      ir_exists capE; ir_exists restE; ir_pure_left hcapE; ir_pure_left hbackE
      ir_enter; ir_steps; ir_branch_bv hbrE
      · exfalso; exact cmn_one_ofNat_false hcapE hbrE
      · ir_sep_rw [hbackE]; ir_enter
        have hl2_eq : l2 = 1 + varintLen (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)) + PolynomialEncoder.encodedLen pe := by
          simp only [l2, hpe, encodeOptMessage, PolynomialEncoder.encodedLen]
          exact encodeMessage_length PolynomialEncoder.encodeRaw 2#32 (by decide) pe
        ir_call (prostEncodedLenSpec (ab 0 + 0x1350#64) (PolynomialEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full pe)
          (PolynomialEncoder.encodedLen pe) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl2_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk439 wU (BitVec.ofNat 64 capE) hwU (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapE)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (PolynomialEncoder.encodedLen pe)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact Or.inl ⟨ab 0 + 0x1350#64, .full, pe, rfl⟩
        · exact ⟨rfl, by omega⟩
  enc_open_push bufPtr capS hvf bs0
  · cases huc : v.uc with
    | none =>
      rw [huc] at hk388
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
      ir_exists tailU; ir_pure_left htailU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x22#8 hvf (by omega)]
        have hreU : (ptsToU64 (ab 0 + 0x12e8#64) .full vecNoneNicheWord ∗
            ptsTo (ab 0 + 0x12e8#64 + 8#64) .full tailU) ⊢
            OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full none := by
          dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
          refine Entails.trans ?_ (sepExists_intro _ tailU)
          exact pure_sepConj_intro_left htailU Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1 : l1 = 0 := by simp [l1, huc, encodeOptMessage]
        rw [hl1] at hk388
        exact VDec.IR.IRReaches.conseq (by sep_perm) (hk388 vecNoneNicheWord (by simp [vecNoneNicheWord]))
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      rw [huc] at hk388
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn] at hk388
      dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
      ir_pure_left hbu
      ir_sep_rw [byteVec_peek_cap m.Block (ab 0 + 0x12e8#64) u.dk]
      ir_exists capU; ir_exists restU; ir_pure_left hcapU; ir_pure_left hbackU
      ir_enter; ir_steps; ir_branch_bv hbrU
      · exfalso; exact cmn_one_ofNat_false hcapU hbrU
      · ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x22#8 hvf (by omega)]
        ir_sep_rw [hbackU]
        have hreU : (SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64 + 0x18#64) .full u.ct1 ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64 + 0x30#64) .full u.auth ∗
            ptsToU64 (ab 0 + 0x12e8#64 + 0x60#64) .full u.epoch) ⊢
            UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u :=
          pure_sepConj_intro_left hbu Entails.rfl
        ir_sep_rw [hreU]; ir_enter
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)) +
            V1State.Unchunked.EkSentCt1Received.encodedLen u := by
          simp only [l1, huc, encodeOptMessage, V1State.Unchunked.EkSentCt1Received.encodedLen]
          exact encodeMessage_length V1State.Unchunked.EkSentCt1Received.encodeRaw 1#32 (by decide) u
        ir_call (prostEncodedLenSpec (ab 0 + 0x12e8#64) (UnchunkedEkSentCt1ReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full u)
          (V1State.Unchunked.EkSentCt1Received.encodedLen u) 16)
        · ir_pure_left hr0; subst hr0
          ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
          · rw [← hl1_eq]
            exact VDec.IR.IRReaches.conseq (by sep_perm) (hk388 (BitVec.ofNat 64 capU) (by simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcapU)))
          · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
            have := varintLen_le_ten (BitVec.ofNat 64 (V1State.Unchunked.EkSentCt1Received.encodedLen u)); simp [BitVec.toNat_ofNat] at hhi; omega
        · exact ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩
        · exact ⟨rfl, by omega⟩

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2
