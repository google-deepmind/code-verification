/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendDefs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Common.FastSep

/-!
# VDec `spqr::send::<Coins>` `V1State` Inner Encoding & `B211` Dispatch (`Cli.SpqrSendVDecStateEncode2`)

Proves the `JT2` `.switch` at `B211` (`b211_encode_v1_inner_ok`) and all 11 `V1State.InnerState`
protobuf encoding arms (`B212..B215`, `B312..B503`), appending `V1State.InnerState.encode v`
into the pre-reserved `Vec<u8>` at `ab 0 + 0x590` and joining `B187`, in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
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
  varintLen varintLen_bounds protoEncodedLenVarint_eq_varintLen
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
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  hw_clz_lsr6_eq_varintLen ofNat_add_comm_eq msg_wrap_eq
  cmn_one_ofNat_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendEnvCtx
  listAt regsOfGpr call_gpr1 frame_pure_pre pack_spqrByteVecOwn xor_msb_ge_of_lt
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Tag Word Predicate & Pure Proto / Peek / V5 Helpers -/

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

theorem encodeVarint_length_eq (v : BitVec 64) :
    (encodeVarint v).length = varintLen v :=
  protoEncodedLenVarint_eq_varintLen v

private theorem tag_ld_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 2#32).zeroExtend 64 < 0x80#64 := by
  have h1 : (tag <<< 3).toNat < 128 := by rw [BitVec.toNat_shiftLeft]; simp; omega
  have h2 : ((tag <<< 3) ||| 2#32).toNat < 128 := by
    rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow (n := 7) h1 (by decide)
  rw [BitVec.lt_def, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]; exact h2

theorem encodeMessage_length {M : Type} (enc : M → List (BitVec 8))
    (tag : BitVec 32) (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (m : M) :
    (encodeMessage enc tag m).length =
      1 + varintLen (BitVec.ofNat 64 (enc m).length) + (enc m).length := by
  unfold encodeMessage
  have hk : (encodeKey tag .lengthDelimited).length = 1 := by
    unfold encodeKey encodeVarint encodeVarintAux WireType.toU32
    simp only [tag_ld_lt_128 ht, ↓reduceIte]; rfl
  simp only [List.length_append, hk, encodeVarint_length_eq]

theorem encodeBytesField_eq_of_ne_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (BitVec.ofNat 64 bs.length == 0#64) = false) :
    encodeBytesField tag bs =
      [((tag <<< 3) ||| 2#32).truncate 8] ++ encodeVarint (BitVec.ofNat 64 bs.length) ++ bs := by
  have hne' : bs.isEmpty = false := by cases h : bs with | nil => simp [h] at hne | cons _ _ => rfl
  unfold encodeBytesField encodeBytesUncond encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne', Bool.false_eq_true, ↓reduceIte, tag_ld_lt_128 ht]
  rw [show (((tag <<< 3) ||| 2#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 2#32).truncate 8 by bv_omega]

theorem encodeBytesField_eq_nil_of_zero {tag : BitVec 32} {bs : List (BitVec 8)}
    (hbl : bs.length < 2 ^ 63) (hz : (BitVec.ofNat 64 bs.length == 0#64) = true) :
    encodeBytesField tag bs = [] := by
  have h0 : bs.length = 0 := by
    have : (BitVec.ofNat 64 bs.length).toNat = 0 := by rw [of_decide_eq_true hz]; rfl
    rw [BitVec.toNat_ofNat] at this; omega
  cases bs with | nil => rfl | cons _ _ => simp at h0

private theorem encodeUint64Field_eq_nil_of_zero {ep : BitVec 64} (hz : (ep == 0#64) = true) :
    encodeUint64Field 1#32 ep = [] := by simp [encodeUint64Field, hz]

private theorem encodeUint64Field_eq_of_ne_zero {ep : BitVec 64} (hne : (ep == 0#64) = false) :
    encodeUint64Field 1#32 ep = [0x08#8] ++ encodeVarint ep := by
  simp only [encodeUint64Field, hne, Bool.false_eq_true, ↓reduceIte]; rfl

theorem v5_bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    ProofLib.V4.bvClz v = Arm64.countLeadingZeros v := by
  suffices ∀ k, ProofLib.V4.bvClz.go v k = AsmCore.countLeadingZeros.loop v k from this n
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [ProofLib.V4.bvClz.go, AsmCore.countLeadingZeros.loop, ih]

theorem hw_clz_wrap_eq (n : Nat) :
    BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (Arm64.countLeadingZeros (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [hw_clz_lsr6_eq_varintLen, msg_wrap_eq]

theorem v5_hw_clz_lsr6_eq_varintLen (n : Nat) :
    ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 =
      BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n)) := by
  rw [v5_bvClz_eq_countLeadingZeros]; exact hw_clz_lsr6_eq_varintLen n

theorem v5_hw_clz_wrap_eq (n : Nat) :
    BitVec.ofNat 64 n +
      ((BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) +
        (BitVec.ofNat 64 (ProofLib.V4.bvClz (BitVec.ofNat 64 n ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n) := by
  rw [v5_bvClz_eq_countLeadingZeros]; exact hw_clz_wrap_eq n

theorem uaddOverflow_ofNat_false {a b : Nat} (h : a + b < 2 ^ 64) :
    ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = false := by
  simp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits, decide_eq_false_iff_not,
    BitVec.toNat_ofNat]
  omega

theorem wrap_ule_varintLen_false {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n)).ule
      (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n))) = false := by
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2
  rw [BitVec.ule_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem wrap_ugt_varintLen_true {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 (varintLen (BitVec.ofNat 64 n))).ult
      (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 n) + n)) = true := by
  have := (varintLen_bounds (BitVec.ofNat 64 n)).2
  rw [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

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
           (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap))) :=
  SpqrSendVDecBase.spqrByteVecOwn_unfold block ptr bs

theorem varintLen_ge_one (x : BitVec 64) : 1 ≤ varintLen x := (varintLen_bounds x).1
theorem varintLen_le_ten (x : BitVec 64) : varintLen x ≤ 10 := (varintLen_bounds x).2

private theorem isNone_ofNat_false {α : Type} {x : α} {cap : Nat} (hcap : cap < 2 ^ 63) :
    (BitVec.ofNat 64 cap + 1#64 == 0#64) = (some x).isNone := by
  simp only [Option.isNone_some]; exact Bool.eq_false_iff.mpr (cmn_one_ofNat_false hcap)

theorem sepExists_pure_intro {α : Type} (x : α) {P : α → Prop} {Q : α → SepProp}
    (hp : P x) : Q x ⊢ ∃ₛ y, ⌜P y⌝ ∗ Q y :=
  Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (sepExists_intro (fun y => ⌜P y⌝ ∗ Q y) x)

theorem optNiche_pack {ptr w : BitVec 64} {tail : List (BitVec 8)} {sz len : Nat}
    (ht : ptr.toNat + sz ≤ 2 ^ 64 ∧ tail.length = len) :
    (ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full tail) ⊢
      ∃ₛ t : List (BitVec 8), ⌜ptr.toNat + sz ≤ 2 ^ 64 ∧ t.length = len⌝ ∗
        ptsToU64 ptr .full w ∗ ptsTo (ptr + 8#64) .full t := by
  apply sepExists_pure_intro tail; exact ht

private theorem wp_if_split {P Q1 Q2 : SepProp} {c : Bool}
    (ht : c = true → P ⊢ Q1) (hf : c = false → P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  cases hc : c with
  | true => simpa using ht hc
  | false => simpa using hf hc

private theorem apply_lhs {P A B Frame Q : SepProp}
    (hSplit : P ⊢ A ∗ Frame) (hStep : A ⊢ B) (hCont : (B ∗ Frame) ⊢ Q) : P ⊢ Q :=
  Entails.trans hSplit (Entails.trans (sepConj_mono hStep Entails.rfl) hCont)

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); (try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

private theorem peek_elim {α : Type} {f : α → BitVec 64} {Pr : α → Prop}
    {ptr : BitVec 64} {P Q A Frame G : SepProp}
    (hStep : A ⊢ ∃ₛ y : α, ∃ₛ r : SepProp,
      ⌜Pr y⌝ ∗ ptsToU64 ptr .full (f y) ∗ r ∗ ⌜(ptsToU64 ptr .full (f y) ∗ r ⊢ Q)⌝)
    (hSplit : P ⊢ A ∗ Frame)
    (hCont : ∀ y r, Pr y → (ptsToU64 ptr .full (f y) ∗ r ⊢ Q) →
      (ptsToU64 ptr .full (f y) ∗ r ∗ Frame) ⊢ G) : P ⊢ G := by
  refine Entails.trans hSplit (Entails.trans (sepConj_mono_left _ hStep) ?_)
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro y
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hy
  refine Entails.trans
    (by sep_perm : _ ⊢ ⌜ptsToU64 ptr .full (f y) ∗ r ⊢ Q⌝ ∗ (ptsToU64 ptr .full (f y) ∗ r ∗ Frame)) ?_
  exact pure_sepConj_elim_left fun hback => hCont y r hy hback

private theorem peek_intro {α : Type} {f : α → BitVec 64} {Pr : α → Prop}
    {ptr : BitVec 64} {Q : SepProp} (x : α) (rest : SepProp)
    (hx : Pr x) (hback : (ptsToU64 ptr .full (f x) ∗ rest) ⊢ Q) :
    (ptsToU64 ptr .full (f x) ∗ rest) ⊢
      ∃ₛ y : α, ∃ₛ r : SepProp, ⌜Pr y⌝ ∗ ptsToU64 ptr .full (f y) ∗ r ∗
        ⌜(ptsToU64 ptr .full (f y) ∗ r ⊢ Q)⌝ := by
  refine Entails.trans ?_ (sepExists_intro _ x)
  refine Entails.trans ?_ (sepExists_intro _ rest)
  exact pure_sepConj_intro_left hx (Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm))

private theorem peek_word_frame {α : Type} {f : α → BitVec 64} {Pr : α → Prop}
    {ptr : BitVec 64} {P Q tail : SepProp}
    (hpeek : P ⊢ ∃ₛ x : α, ∃ₛ r0 : SepProp,
      ⌜Pr x⌝ ∗ ptsToU64 ptr .full (f x) ∗ r0 ∗ ⌜(ptsToU64 ptr .full (f x) ∗ r0 ⊢ P)⌝)
    (hre : P ∗ tail ⊢ Q) :
    P ∗ tail ⊢ ∃ₛ x : α, ∃ₛ rest : SepProp,
      ⌜Pr x⌝ ∗ ptsToU64 ptr .full (f x) ∗ rest ∗ ⌜(ptsToU64 ptr .full (f x) ∗ rest ⊢ Q)⌝ := by
  refine Entails.trans (sepConj_mono_left _ hpeek) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro x
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hx
  refine Entails.trans (by sep_perm : _ ⊢ ⌜ptsToU64 ptr .full (f x) ∗ r0 ⊢ P⌝ ∗ (ptsToU64 ptr .full (f x) ∗ (r0 ∗ tail))) ?_
  apply pure_sepConj_elim_left; intro hback0
  exact peek_intro x (r0 ∗ tail) hx
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hback0) hre))

/-- Frame a leading-word capacity peek across an outer struct predicate `Q`. -/
theorem peek_cap_frame {ptr : BitVec 64} {P Q tail : SepProp}
    (hpeek : P ⊢ ∃ₛ cap : Nat, ∃ₛ r0 : SepProp,
      ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ P)⌝)
    (hre : P ∗ tail ⊢ Q) :
    P ∗ tail ⊢ ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
      ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
      ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ Q)⌝ :=
  peek_word_frame (f := BitVec.ofNat 64) (Pr := (· < 2 ^ 63)) hpeek hre

theorem byteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) :
    SpqrByteVecOwn block ptr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrByteVecOwn block ptr .full bs)⌝ := by
  conv_lhs => rw [spqrByteVecOwn_unfold]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hc => ?_
  exact peek_intro cap _ hc.2.2.1 (by
    rw [spqrByteVecOwn_unfold]
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl)

private theorem nestedByteVec_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (vecs : List (List (BitVec 8))) :
    SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ SpqrSendDefs.SpqrNestedByteVecOwn block ptr .full vecs)⌝ := by
  conv_lhs => unfold SpqrSendDefs.SpqrNestedByteVecOwn
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hc => ?_
  exact peek_intro cap _ (by omega) (by
    unfold SpqrSendDefs.SpqrNestedByteVecOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left hc Entails.rfl)

private theorem optAuth_word0_ne_minus1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (a : ProtoAuthenticator) :
    ProtoAuthenticatorOwn block ptr .full a ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a)⌝ := by
  conv_lhs => unfold ProtoAuthenticatorOwn
  exact pure_sepConj_elim_left fun hbd =>
    peek_cap_frame (byteVec_peek_cap block ptr a.rootKey)
      (by unfold ProtoAuthenticatorOwn; exact pure_sepConj_intro_left hbd Entails.rfl)

local macro "def_poly_peek_cap" nm:ident "," ty:term "," own:ident "," protoOwn:ident "," conv:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (pb : $ty) :
      $own block ptr .full pb ⊢
        ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
          ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
          ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ $own block ptr .full pb)⌝ := by
    conv_lhs => unfold $own $protoOwn
    exact sepExists_elim fun pad => pure_sepConj_elim_left fun hbd =>
      peek_cap_frame (nestedByteVec_peek_cap block ptr ($conv pb).pts)
        (by unfold $own $protoOwn; apply sepExists_pure_intro pad; exact hbd))

def_poly_peek_cap polyEnc_peek_cap, PolynomialEncoder, PolynomialEncoderPBOwn, SpqrSendDefs.ProtoPolyEncoderOwn, pbToProtoPolyEncoder
def_poly_peek_cap polyDec_peek_cap, PolynomialDecoder, PolynomialDecoderPBOwn, SpqrSendDefs.ProtoPolyDecoderOwn, pbToProtoPolyDecoder

private theorem optAuth_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option ProtoAuthenticator) :
    OptProtoAuthenticatorOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜w + 2#64 ≠ 0#64 ∧ (opt = none → w = vecNoneNicheWord) ∧
          (opt.isSome → ∃ c : Nat, c < 2 ^ 63 ∧ w = BitVec.ofNat 64 c)⌝ ∗
        ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptProtoAuthenticatorOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    dsimp only [OptProtoAuthenticatorOwn]
    exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
      peek_intro (f := id) vecNoneNicheWord _ ⟨by decide, fun _ => rfl, by simp⟩ (optNiche_pack ht)
  | some a =>
    dsimp only [OptProtoAuthenticatorOwn]
    refine Entails.trans (optAuth_word0_ne_minus1 block ptr a) ?_
    refine sepExists_elim fun cap => sepExists_elim fun rest => pure_sepConj_elim_left fun hcap => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ ProtoAuthenticatorOwn block ptr .full a⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest)) ?_
    refine pure_sepConj_elim_left fun hback => ?_
    refine peek_intro (f := id) (BitVec.ofNat 64 cap) rest ?_ hback
    exact ⟨by bv_omega, by simp, fun _ => ⟨cap, hcap, rfl⟩⟩

local macro "def_uc_peek_cap" nm:ident "," ty:term "," own:ident "," fld:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (u : $ty) :
      $own block ptr .full u ⊢
        ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
          ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
          ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ $own block ptr .full u)⌝ := by
    conv_lhs => unfold $own
    exact pure_sepConj_elim_left fun hbd =>
      peek_cap_frame (byteVec_peek_cap block ptr u.$fld) (pure_sepConj_intro_left hbd Entails.rfl))

local macro "def_uc_peek_w0" nm:ident "," ty:term "," own:ident : command =>
  `(private theorem $nm (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (u : $ty) :
      $own block ptr .full u ⊢
        ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
          ⌜w + 2#64 ≠ 0#64 ∧ (u.auth = none → w = vecNoneNicheWord) ∧
            (u.auth.isSome → ∃ c : Nat, c < 2 ^ 63 ∧ w = BitVec.ofNat 64 c)⌝ ∗
          ptsToU64 ptr .full w ∗ rest ∗
          ⌜(ptsToU64 ptr .full w ∗ rest ⊢ $own block ptr .full u)⌝ := by
    conv_lhs => unfold $own
    exact pure_sepConj_elim_left fun hbd =>
      peek_word_frame (f := id) (optAuth_peek_word0 block ptr u.auth) (pure_sepConj_intro_left hbd Entails.rfl))

def_uc_peek_cap uc_ekSent_peek_cap, V1State.Unchunked.EkSent, UnchunkedEkSentPBOwn, dk
def_uc_peek_cap uc_ekSentCt1Recv_peek_cap, V1State.Unchunked.EkSentCt1Received, UnchunkedEkSentCt1ReceivedPBOwn, dk
def_uc_peek_cap uc_ct1Sent_peek_cap, V1State.Unchunked.Ct1Sent, UnchunkedCt1SentPBOwn, hdr
def_uc_peek_cap uc_hdrRecv_peek_cap, V1State.Unchunked.HeaderReceived, UnchunkedHeaderReceivedPBOwn, hdr
def_uc_peek_cap uc_hdrSent_peek_cap, V1State.Unchunked.HeaderSent, UnchunkedHeaderSentPBOwn, ek
def_uc_peek_cap uc_ct1SentEkRecv_peek_cap, V1State.Unchunked.Ct1SentEkReceived, UnchunkedCt1SentEkReceivedPBOwn, es
def_uc_peek_w0 uc_keysUnsampled_peek_w0, V1State.Unchunked.KeysUnsampled, UnchunkedKeysUnsampledPBOwn
def_uc_peek_w0 uc_noHdrRecv_peek_w0, V1State.Unchunked.NoHeaderReceived, UnchunkedNoHeaderReceivedPBOwn
def_uc_peek_w0 uc_ct2Sent_peek_w0, V1State.Unchunked.Ct2Sent, UnchunkedCt2SentPBOwn

/-! ## 2. Shared Tail Blocks (`B432`, `B479`, `B503`) & Reusable V5 Encoding Macros -/

section StateEncode2

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool) (cfg : Arm64CallCfg)
  (ab : AllocaId → BitVec 64) (retQ tailQ : List Val → SepProp)

local macro "spqrWP" b:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
      cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) $b $args)

set_option hygiene false in
local macro "VecCap" bs:term:max : term =>
  `(SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS $bs)

set_option hygiene false in
local macro "Enc187" : term =>
  `(spqrWP 187, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr])

set_option hygiene false in
local macro "def_poly_tail_dyn" nm:ident "," bid:term "," tag:term : command =>
  `(private theorem $nm (msgPtr bufPtr : BitVec 64) (capS : Nat)
      (pb : PolynomialDecoder) (bs : List (BitVec 8))
      (hle : bs.length + (encodeMessage PolynomialDecoder.encodeRaw $tag pb).length ≤ capS)
      (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
      (hk : (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗
        VecCap (bs ++ encodeMessage PolynomialDecoder.encodeRaw $tag pb) ∗ R) ⊢ Enc187) :
      (PolynomialDecoderPBOwn m.Block msgPtr .full pb ∗ VecCap bs ∗ R) ⊢
        spqrWP $bid, [.int .w64 msgPtr, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
          .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
    prog_steps 4
    apply call_gpr1 (xs := [BitVec.zeroExtend 64 $tag, msgPtr, ab 0 + 0x590#64])
      (abi := prostMsgEncodeDynTagCapSpec $tag msgPtr (ab 0 + 0x590#64) bufPtr
        (PolynomialDecoderPBOwn m.Block msgPtr .full pb)
        (encodeMessage PolynomialDecoder.encodeRaw $tag pb) capS bs 176)
    · dsimp only [prostMsgEncodeDynTagCapSpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨by decide, rfl, rfl, by decide, by decide, hle⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact Or.inl ⟨$tag, msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩
    · rfl
    · intro _; dsimp only [prostMsgEncodeDynTagCapSpec]; prog_steps 2
      exact Entails.trans (by sep_perm) hk)

def_poly_tail_dyn b432_enc_polydec_tag3, 432, 3#32
def_poly_tail_dyn b479_enc_polydec_tag2, 479, 2#32

private theorem b503_enc_polyenc_tag2 (msgPtr bufPtr : BitVec 64) (capS : Nat)
    (pb : PolynomialEncoder) (bs : List (BitVec 8))
    (hle : bs.length + (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb).length ≤ capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗
      VecCap (bs ++ encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) ∗ R) ⊢ Enc187) :
    (PolynomialEncoderPBOwn m.Block msgPtr .full pb ∗ VecCap bs ∗ R) ⊢
      spqrWP 503, [.int .w64 msgPtr, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
  prog_steps 3
  apply call_gpr1 (xs := [msgPtr, ab 0 + 0x590#64])
    (abi := prostMsgEncodeFixedTagCapSpec msgPtr (ab 0 + 0x590#64) bufPtr
      (PolynomialEncoderPBOwn m.Block msgPtr .full pb)
      (encodeMessage PolynomialEncoder.encodeRaw 2#32 pb) capS bs 176)
  · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, rfl, hle⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact Or.inl ⟨msgPtr, ab 0 + 0x590#64, bufPtr, .full, pb, capS, bs, rfl⟩
  · rfl
  · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
    exact Entails.trans (by sep_perm) hk

/-- Step a `cap == len` guard block into its non-reserve successor and open `VecCap` with 1 uninit byte. -/
local macro "enc_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs
      (by (try simp only [List.length_append, List.length_singleton]); omega)]
    sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS
      (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    prog_steps 10
    refine wp_if_split (fun hcap_eq => ?_) (fun _ => ?_)
    · exfalso; exact bv64_cap_ne_len
        (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq))

-- Shared `none`/`some` cap-peek + branch for `Option` fields with `vecNoneNicheWord` niche.
set_option hygiene false in
local macro "enc_opt_cap_peek" opt:term "," optOwn:term "," peekLem:term "," slot:term ","
    hopt:ident "," noneTac:tactic "," someVar:ident "," someCap:ident "," someTac:tactic : tactic =>
  `(tactic| (
    cases $hopt:ident : $opt:term with
    | none =>
      refine Entails.trans (by sep_perm : _ ⊢ $optOwn m.Block $slot .full none ∗ _) ?_
      dsimp only [$optOwn:term]
      elim_ex tailP; elim_pure htailP
      prog_steps 12
      refine wp_if_split (fun _ => ?_) (fun hbrP => ?_)
      · have hreP : (ptsToU64 $slot .full vecNoneNicheWord ∗ ptsTo ($slot + 8#64) .full tailP) ⊢
            $optOwn m.Block $slot .full none := optNiche_pack htailP
        refine apply_lhs (by sep_perm) hreP ?_
        ($noneTac:tactic)
      · exfalso; simp [vecNoneNicheWord] at hbrP
    | some $someVar:ident =>
      dsimp only [$optOwn:term]
      refine peek_elim ($peekLem m.Block $slot $someVar) (by sep_perm) fun $someCap:ident restP hcapP hbackP => ?_
      prog_steps 12
      refine wp_if_split (fun hbrP => ?_) (fun _ => ?_)
      · exfalso; exact cmn_one_ofNat_false hcapP hbrP
      · refine apply_lhs (by sep_perm) hbackP ?_
        ($someTac:tactic)))

-- Shared `prostEncodedLenSpec` + `v5_hw_clz_wrap_eq` + overflow-elimination step.
set_option hygiene false in
local macro "enc_opt_len_call" slot:term "," innerOwn:term "," val:term "," encLen:term ","
    wit:term "," _ugtFirst:ident "," okTac:tactic : tactic =>
  `(tactic| (
    prog_steps 8
    apply call_gpr1 (xs := [$slot])
      (abi := prostEncodedLenSpec $slot ($innerOwn m.Block $slot .full $val) ($encLen $val) 16)
    · dsimp only [prostEncodedLenSpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨rfl, by omega⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]; exact $wit
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      first | rfl | (congr 1; congr 1; bv_omega)
    · intro r0; dsimp only [prostEncodedLenSpec]
      elim_pure hr0; subst hr0
      prog_steps 16
      rw [v5_hw_clz_wrap_eq, v5_hw_clz_lsr6_eq_varintLen]
      first
        | (rw [wrap_ugt_varintLen_true (by omega)]; simp only [ite_true])
        | (rw [wrap_ule_varintLen_false (by omega)]; simp only [Bool.false_eq_true, ite_false])
      ($okTac:tactic)))

/-- Step an optional `u64` epoch field (`B_check -> B_push -> B_varint -> B_next`). -/
local macro "enc_step_epoch" bufPtr:ident capS:ident hvf:ident curBs:term "," ep:term "," hkNext:ident : tactic =>
  `(tactic| (
    refine wp_if_split (fun hep0 => ?_) (fun hep0 => ?_)
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_nil_of_zero hep0, List.append_nil] at hk'
      exact Entails.trans (by sep_perm) hk'
    · have hk' := $hkNext
      rw [encodeUint64Field_eq_of_ne_zero hep0] at hk'
      have hlenEp : (encodeUint64Field 1#32 $ep).length = 1 + (encodeVarint $ep).length := by
        rw [encodeUint64Field_eq_of_ne_zero hep0]; simp [List.length_append]; omega
      enc_open_push $bufPtr $capS $hvf $curBs
      · prog_steps 12
        refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $curBs 0x08#8 $hvf (by omega)) ?_
        apply call_gpr1 (xs := [$ep, ab 0 + 0x590#64])
          (abi := prostEncodeVarintCapSpec $ep (ab 0 + 0x590#64) $bufPtr $capS ($curBs ++ [0x08#8]))
        · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨$ep, ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [0x08#8], rfl⟩
        · rfl
        · intro _; dsimp only [prostEncodeVarintCapSpec]; prog_steps 2
          exact Entails.trans (by simp only [List.append_assoc]; sep_perm) hk'))

-- Step an optional `Option ProtoAuthenticator` field (tag 2, sym 66).
set_option hygiene false in
local macro "enc_step_opt_auth" bufPtr:ident capS:ident curBs:term "," opt:term "," slot:term "," hkNext:ident : tactic =>
  `(tactic| (
    enc_opt_cap_peek $opt, OptProtoAuthenticatorOwn, optAuth_word0_ne_minus1, $slot, hopt, (
      have hk' := $hkNext
      rw [hopt] at hk'; dsimp only [encodeOptMessage] at hk'; rw [List.append_nil] at hk'
      exact Entails.trans (by sep_perm) hk'), auth, capA, (
      have hk' := $hkNext
      rw [hopt] at hk'; dsimp only [OptProtoAuthenticatorOwn, encodeOptMessage] at hk'
      prog_steps 8
      apply call_gpr1 (xs := [$slot, ab 0 + 0x590#64])
        (abi := prostMsgEncodeFixedTagCapSpec $slot (ab 0 + 0x590#64) $bufPtr
          (ProtoAuthenticatorOwn m.Block $slot .full auth)
          (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth) $capS $curBs 112)
      · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl, by
          have hleA : List.length $curBs + (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth).length =
              List.length $curBs + (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 ($opt)).length := by
            rw [hopt]; rfl
          omega⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨$slot, ab 0 + 0x590#64, $bufPtr, .full, auth, $capS, $curBs, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.add_assoc]; try rfl
      · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
        exact Entails.trans (by sep_perm) hk')))

/-- Step an inline `encodeBytesField tag xs` (`B_check -> B_push -> B_varint -> B_memcpy -> B_next`). -/
local macro "enc_step_bytes_field" bufPtr:ident capS:ident hvf:ident curBs:term "," tagByte:term ","
    xs:term "," slot:term "," hcapFld:term "," hkNext:ident : tactic =>
  `(tactic| (
    sep_rw [spqrByteVecOwn_unfold m.Block $slot $xs]
    elim_ex capF; elim_ex ptrF; elim_pure hcF
    prog_steps 10
    refine wp_if_split (fun hfz => ?_) (fun hfz => ?_)
    · have hk' := $hkNext
      rw [encodeBytesField_eq_nil_of_zero (by omega) hfz, List.append_nil] at hk'
      refine apply_lhs (by sep_perm) (pack_spqrByteVecOwn m.Block $slot ptrF capF $xs hcF) ?_
      exact Entails.trans (by sep_perm) hk'
    · have hfnz : List.length $xs ≠ 0 := by intro h; rw [h] at hfz; simp at hfz
      have hcapF_nz : capF ≠ 0 := by omega
      simp only [hcapF_nz, ite_false]
      have hk' := $hkNext; rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hk'
      have hcapF := $hcapFld; rw [encodeBytesField_eq_of_ne_zero (by decide) hfz] at hcapF
      simp only [List.length_append, List.length_singleton] at hcapF
      enc_open_push $bufPtr $capS $hvf $curBs
      · prog_steps 12
        refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $curBs $tagByte $hvf
          (by (try simp only [List.length_append, List.length_singleton]); omega)) ?_
        apply call_gpr1 (xs := [BitVec.ofNat 64 (List.length $xs), ab 0 + 0x590#64])
          (abi := prostEncodeVarintCapSpec (BitVec.ofNat 64 (List.length $xs)) (ab 0 + 0x590#64)
            $bufPtr $capS ($curBs ++ [$tagByte]))
        · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨BitVec.ofNat 64 (List.length $xs), ab 0 + 0x590#64, $bufPtr, $capS, $curBs ++ [$tagByte], rfl⟩
        · rfl
        · intro _; dsimp only [prostEncodeVarintCapSpec]
          sep_rw [spqrByteVecCapOwn_drop_pure $capS
            ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))
            (by (try simp only [List.length_append, List.length_singleton]); omega)]
          prog_steps 12
          refine wp_if_split (fun hhi => ?_) (fun _ => ?_)
          · exfalso
            simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.lt_def,
              BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi
            have := ($hvf).2.1; simp only [List.length_append, List.length_singleton] at hhi; omega
          · sep_rw [uninit_split_at $bufPtr
              (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))))
              (List.length $xs) $capS
              (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
            have hlen_bv : (BitVec.ofNat 64 (List.length $xs)).toNat = List.length $xs := by
              rw [BitVec.toNat_ofNat]; omega
            prog_steps 12
            apply call_gpr1 (xs := [$bufPtr + BitVec.ofNat 64 (List.length ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs)))),
                ptrF, BitVec.ofNat 64 (List.length $xs)])
              (abi := memcpyUninitSpec .full $xs)
            · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
              rw [hlen_bv]
              exact frame_pure_pre ⟨rfl, by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat]
                simp only [List.length_append, List.length_singleton]
                have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
                by omega⟩ (by sep_perm)
            · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, $xs, rfl⟩
            · rfl
            · intro _; dsimp only [memcpyUninitSpec]; prog_steps 4
              refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_slice
                ($curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 (List.length $xs))) $xs
                (by omega) $hvf (by (try simp only [List.length_append, List.length_singleton]); omega)) ?_
              have hreF := pack_spqrByteVecOwn m.Block $slot ptrF capF $xs hcF
              simp only [hcapF_nz, ite_false] at hreF
              refine apply_lhs (by sep_perm) hreF ?_
              first
                | exact Entails.trans (by simp only [List.append_assoc]; sep_perm) hk'
                | (prog_steps 2; exact Entails.trans (by simp only [List.append_assoc]; sep_perm) hk')))

-- Step an optional cap-peeked message length check (`OptPoly*` or cap-headed `v.uc`).
set_option hygiene false in
local macro "enc_opt_cap_len" closeTac:tactic "," opt:term "," optOwn:term "," innerOwn:term ","
    peekLem:term "," encRaw:term "," encLen:term "," tagLit:term "," slot:term "," lVar:term ","
    wit:term "," ugtFirst:ident "," hkNext:term : tactic =>
  `(tactic| (
    enc_opt_cap_peek $opt, $optOwn, $peekLem, $slot, hrec, (
      ($closeTac:tactic); prog_steps 3
      have hl0 : $lVar = 0 := by simp [$lVar:term, hrec, encodeOptMessage]
      have hk' := $hkNext; rw [hrec, hl0] at hk'
      try rw [show ab 0 + 0x1000#64 + 0x260#64 = ab 0 + 0x1260#64 by bv_omega]
      exact Entails.trans (by sep_perm) (hk' _ vecNoneNicheWord (by simp [vecNoneNicheWord]))),
      pd, capP, (
      ($closeTac:tactic)
      have hl_eq : $lVar = 1 + varintLen (BitVec.ofNat 64 ($encLen pd)) + $encLen pd := by
        simp only [$lVar:term, hrec, encodeOptMessage, $encLen:term]
        exact encodeMessage_length $encRaw $tagLit (by decide) pd
      enc_opt_len_call $slot, $innerOwn, pd, $encLen, $wit, $ugtFirst, (
        rw [← hl_eq]; have hk' := $hkNext; rw [hrec] at hk'; dsimp only [$optOwn:term] at hk'
        try rw [show ab 0 + 0x1000#64 + 0x260#64 = ab 0 + 0x1260#64 by bv_omega]
        exact Entails.trans (by sep_perm) (hk' _ (BitVec.ofNat 64 capP) (isNone_ofNat_false hcapP))))))

-- Step outer `enc_open_push` + `v.uc` length check for an `OptProtoAuthenticator`-headed `OptUnchunked*`.
set_option hygiene false in
local macro "enc_uc_len_auth" bufPtr:ident capS:ident hvf:ident bs0:ident ","
    tagByte:term "," slot:term "," opt:term "," optOwn:term "," innerOwn:term "," peekLem:term ","
    encRaw:term "," encLen:term "," lVar:term "," hkNext:term : tactic =>
  `(tactic| (
    enc_open_push $bufPtr $capS $hvf $bs0
    · cases huc : $opt:term with
      | none =>
        have hk' := $hkNext; rw [huc] at hk'
        refine Entails.trans (by sep_perm : _ ⊢ $optOwn m.Block $slot .full none ∗ _) ?_
        dsimp only [$optOwn:term]
        elim_ex tailU; elim_pure htailU
        prog_steps 16
        refine wp_if_split (fun hne => ?_) (fun _ => ?_)
        · exfalso; simp [nicheMinus2Word] at hne
        · refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $bs0 $tagByte $hvf (by omega)) ?_
          have hreU : (ptsToU64 $slot .full nicheMinus2Word ∗ ptsTo ($slot + 8#64) .full tailU) ⊢
              $optOwn m.Block $slot .full none := optNiche_pack htailU
          refine apply_lhs (by sep_perm) hreU ?_
          prog_steps 3
          rw [show $lVar = 0 by simp [$lVar:term, huc, encodeOptMessage]] at hk'
          try rw [show ab 0 + 0x1000#64 + 0x260#64 = ab 0 + 0x1260#64 by bv_omega]
          exact Entails.trans (by sep_perm)
            (hk' _ nicheMinus2Word (by simp [nicheMinus2Word]) (fun _ h => by cases h))
      | some u =>
        have hk' := $hkNext; rw [huc] at hk'; dsimp only [$optOwn:term] at hk' ⊢
        refine peek_elim ($peekLem m.Block $slot u) (by sep_perm) fun w0 rest0 hw0 hback0 => ?_
        prog_steps 16
        refine wp_if_split (fun _ => ?_) (fun hne => ?_)
        · refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $bs0 $tagByte $hvf (by omega)) ?_
          refine apply_lhs (by sep_perm) hback0 ?_
          have hl1_eq : $lVar = 1 + varintLen (BitVec.ofNat 64 ($encLen u)) + $encLen u := by
            simp only [$lVar:term, huc, encodeOptMessage, $encLen:term]
            exact encodeMessage_length $encRaw 1#32 (by decide) u
          enc_opt_len_call $slot, $innerOwn, u, $encLen, ⟨$slot, .full, u, rfl⟩, false, (
            rw [← hl1_eq]
            try rw [show ab 0 + 0x1000#64 + 0x260#64 = ab 0 + 0x1260#64 by bv_omega]
            refine Entails.trans (by sep_perm) (hk' _ w0 ?_ ?_)
            · simp only [Option.isNone_some]
              exact Bool.eq_false_iff.mpr (by intro h; exact hw0.1 (of_decide_eq_true (by simpa using h)))
            · intro u' hu'; cases hu'
              cases hauth : u.auth with
              | none => simp [hw0.2.1 hauth, vecNoneNicheWord]
              | some _ => obtain ⟨ca, hca, hw_eq⟩ := hw0.2.2 (by simp [hauth]); rw [hw_eq]; exact isNone_ofNat_false hca)
        · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne))))

-- Step a Group-B tail `Option Polynomial{Encoder,Decoder}` dispatch via `b432`/`b479`/`b503`.
set_option hygiene false in
local macro "enc_poly_tail_step" opt:term "," hwP:term "," optOwn:term "," polyEncRaw:term ","
    polyTag:term "," tailThm:term "," slot:term "," ucEncRaw:term "," outerEncRaw:term "," outerTag:term ","
    outerByte:term : tactic =>
  `(tactic| (
    have hwP' := $hwP; have hpack' := hpack; have hk' := hk; have hbs1' := hbs1_len
    prog_steps 8
    refine wp_if_split (fun hbrP => ?_) (fun hbrP => ?_)
    · have hpNone : $opt = none := by
        rw [hbrP] at hwP'; cases h : $opt with | none => rfl | some _ => simp [h] at hwP'
      have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc = bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
        have hkT : encodeKey $outerTag .lengthDelimited = [$outerByte] := rfl
        simp only [bs1, encodeMessage, hkT, ← hraw_eq, $outerEncRaw:term, hpNone,
          encodeOptMessage, List.append_nil, List.append_assoc]
      rw [heq]; refine apply_lhs (by sep_perm) hpack' ?_
      exact Entails.trans (by sep_perm) hk'
    · cases hrec : $opt:term with
      | none => rw [hrec] at hwP'; simp [hbrP] at hwP'
      | some pd =>
        rw [hrec] at hpack' hk'; dsimp only [$optOwn:term] at hpack' hk' ⊢
        prog_steps 2
        refine Entails.trans (by (try simp only [BitVec.add_assoc]); sep_perm)
          ($tailThm pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ $slot bufPtr capS pd
            (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc)
            (by dsimp only [l1, l2] at hbs1'; rw [hrec] at hbs1'
                simp only [encodeOptMessage, List.length_append] at hbs1' ⊢; omega)
            sretPtr dropCap dropPtr chainCap x23 _ ?_)
        have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeMessage $polyEncRaw $polyTag pd =
            bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
          have hkT : encodeKey $outerTag .lengthDelimited = [$outerByte] := rfl
          simp only [bs1, encodeMessage, hkT, ← hraw_eq, $outerEncRaw:term, hrec,
            encodeOptMessage, List.append_assoc]
        rw [heq]; refine apply_lhs (by sep_perm) hpack' ?_
        exact Entails.trans (by sep_perm) hk'))

-- Step a Group-B fixed-tag `v.uc` branch (`ekSentCt1Received`, `ct1Acknowledged`, `ct1Received`).
set_option hygiene false in
local macro "enc_uc_branch_fixed" optOwn:term "," innerOwn:term "," ucEncRaw:term : tactic =>
  `(tactic| (
    prog_steps 4
    refine wp_if_split (fun hbrU => ?_) (fun hbrU => ?_)
    · have huNone : v.uc = none := by
        rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
      rw [huNone] at hk_poly ⊢; simp only [encodeOptMessage, List.append_nil] at hk_poly
      exact Entails.trans (by sep_perm) hk_poly
    · cases huc : v.uc with
      | none => rw [huc] at hwU; simp [hbrU] at hwU
      | some u =>
        rw [huc] at hk_poly; dsimp only [$optOwn:term, encodeOptMessage] at hk_poly ⊢
        prog_steps 6
        apply call_gpr1 (xs := [ab 0 + 0x12e8#64, ab 0 + 0x590#64])
          (abi := prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e8#64) (ab 0 + 0x590#64) bufPtr
            ($innerOwn m.Block (ab 0 + 0x12e8#64) .full u) (encodeMessage $ucEncRaw 1#32 u) capS bs1 176)
        · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by
            dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len
            simp only [encodeOptMessage] at hbs1_len; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨ab 0 + 0x12e8#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.add_assoc]; try rfl
        · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
          exact Entails.trans (by sep_perm) hk_poly))

-- Step an inline `Unchunked` auth-only tail (`keysUnsampled`, `noHeaderReceived`, `ct2Sampled`).
set_option hygiene false in
local macro "enc_auth_tail_from_wU" slot:term "," u:term "," hwUA:term ","
    ucEncRaw:term "," targetBs:term "," heqNone:tactic "," heqSome:tactic "," hpackU:term "," hkNext:term : tactic =>
  `(tactic| (
    have hwUA' := $hwUA; have hpackU' := $hpackU; have hk' := $hkNext; have hbs2' := hbs2_len
    prog_steps 6
    refine wp_if_split (fun hbrA => ?_) (fun hbrA => ?_)
    · have haNone : ($u).auth = none := by
        rw [hbrA] at hwUA'; cases h : ($u).auth with | none => rfl | some _ => simp [h] at hwUA'
      rw [show bs2 ++ encodeUint64Field 1#32 ($u).epoch = $targetBs by ($heqNone:tactic)]
      rw [haNone] at hpackU' ⊢; (try rw [haNone] at hk')
      refine apply_lhs (by sep_perm) hpackU' ?_
      exact Entails.trans (by sep_perm) hk'
    · cases hauth : ($u).auth with
      | none => rw [hauth] at hwUA'; simp [hbrA] at hwUA'
      | some auth =>
        rw [hauth] at hpackU'; (try rw [hauth] at hk')
        dsimp only [OptProtoAuthenticatorOwn] at hpackU' hk' ⊢
        prog_steps 6
        apply call_gpr1 (xs := [$slot, ab 0 + 0x590#64])
          (abi := prostMsgEncodeFixedTagCapSpec $slot (ab 0 + 0x590#64) bufPtr
            (ProtoAuthenticatorOwn m.Block $slot .full auth)
            (encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth)
            capS (bs2 ++ encodeUint64Field 1#32 ($u).epoch) 112)
        · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by
            dsimp only [$ucEncRaw:term] at hbs2'; rw [hauth] at hbs2'
            simp only [encodeOptMessage, List.length_append] at hbs2' ⊢; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨$slot, ab 0 + 0x590#64, bufPtr, .full, auth, capS, bs2 ++ encodeUint64Field 1#32 ($u).epoch, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.add_assoc]; try rfl
        · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
          rw [show bs2 ++ encodeUint64Field 1#32 ($u).epoch ++
              encodeMessage ProtoAuthenticator.encodeRaw 2#32 auth = $targetBs by ($heqSome:tactic)]
          refine apply_lhs (by sep_perm) hpackU' ?_
          exact Entails.trans (by sep_perm) hk'))

-- Shared `enc_open_push` -> `close_byte` -> `prostEncodedLenSpec` -> `prostEncodeVarintCapSpec` step.
set_option hygiene false in
local macro "enc_len_varint_step" curBs:term "," tagByte:term "," slot:term "," ownPred:term ","
    val:term "," encLen:term "," stk:term "," outBs:ident "," hpush:term "," hfit:term ","
    hcapV:term "," body:tactic : tactic =>
  `(tactic| (
    enc_open_push bufPtr capS hvf $curBs
    · prog_steps 12
      refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $curBs $tagByte hvf $hpush) ?_
      apply call_gpr1 (xs := [$slot])
        (abi := prostEncodedLenSpec $slot ($ownPred m.Block $slot .full $val) ($encLen $val) $stk)
      · dsimp only [prostEncodedLenSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, $hfit⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨$slot, .full, $val, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.add_assoc]; try rfl
      · intro r0; dsimp only [prostEncodedLenSpec]
        elim_pure hr_lv; subst hr_lv
        prog_steps 6
        apply call_gpr1 (xs := [BitVec.ofNat 64 ($encLen $val), ab 0 + 0x590#64])
          (abi := prostEncodeVarintCapSpec (BitVec.ofNat 64 ($encLen $val))
            (ab 0 + 0x590#64) bufPtr capS ($curBs ++ [$tagByte]))
        · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, $hcapV⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨BitVec.ofNat 64 ($encLen $val), ab 0 + 0x590#64, bufPtr, capS, $curBs ++ [$tagByte], rfl⟩
        · rfl
        · intro _; dsimp only [prostEncodeVarintCapSpec]
          set $outBs:ident := $curBs ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($encLen $val))
          ($body:tactic)))

-- Shared inline `v.uc` branch (`none` passthrough, `some u` open push + encoded_len + varint + body).
set_option hygiene false in
local macro "enc_uc_branch_inline" ucSlot:term "," optOwn:term "," innerOwn:term ","
    ucEncRaw:term "," ucEncLen:term "," innerTac:tactic : tactic =>
  `(tactic| (
    prog_steps 4
    refine wp_if_split (fun hbrU => ?_) (fun hbrU => ?_)
    · have huNone : v.uc = none := by
        rw [hbrU] at hwU; cases h : v.uc with | none => rfl | some _ => simp [h] at hwU
      rw [huNone] at hk_poly ⊢; simp only [encodeOptMessage, List.append_nil] at hk_poly
      exact Entails.trans (by sep_perm) hk_poly
    · cases huc : v.uc with
      | none => rw [huc] at hwU; simp [hbrU] at hwU
      | some u =>
        rw [huc] at hk_poly; dsimp only [$optOwn:term] at hk_poly ⊢
        have huc_msg_len := encodeMessage_length $ucEncRaw 1#32 (by decide) u
        have hl1_eq : l1 = 1 + varintLen (BitVec.ofNat 64 ($ucEncLen u)) + $ucEncLen u := by
          simp only [l1, huc, encodeOptMessage, $ucEncLen:term]; exact huc_msg_len
        enc_len_varint_step bs1, 0x0a#8, $ucSlot, $innerOwn, u, $ucEncLen, 16, bs2,
          (by omega), (by omega),
          (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
          have hbs2_len : bs2.length + ($ucEncRaw u).length ≤ capS := by
            dsimp only [l1] at hbs1_len; rw [huc] at hbs1_len
            simp only [encodeOptMessage, huc_msg_len] at hbs1_len
            simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
              $ucEncLen:term] at hbs1_len ⊢; omega
          ($innerTac:tactic))))

set_option hygiene false in
local macro "enc_chain_bytes" curBs:term "," tagByte:term "," fld:term "," fldNum:term ","
    slot:term "," ucEncRaw:term "," fUc:ident "," hkNext:ident : tactic =>
  `(tactic| (
    have hcapB : List.length $curBs + (encodeBytesField $fldNum $fld).length ≤ capS := by
      dsimp only [$ucEncRaw:term] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
    dsimp only [$fUc:ident, U_uc] at $hkNext:ident ⊢
    enc_step_bytes_field bufPtr capS hvf $curBs, $tagByte, $fld, $slot, hcapB, $hkNext))

set_option hygiene false in
local macro "enc_uc_final_bytes" bidEnd:term "," argsEnd:term "," curBs:term ","
    tagByte:term "," fld:term "," fldNum:term "," slot:term ","
    ucEncRaw:term "," ucEncLen:term "," hpackU:ident "," hkCont:ident : tactic =>
  `(tactic| (
    have hkEnd : (VecCap ($curBs ++ encodeBytesField $fldNum $fld) ∗ F_uc) ⊢ spqrWP $bidEnd, $argsEnd := by
      dsimp only [F_uc]
      have heq : $curBs ++ encodeBytesField $fldNum $fld = bs1 ++ encodeOptMessage $ucEncRaw 1#32 (some u) := by
        (try rw [hbs2_eq]); (try dsimp only [bs2])
        simp only [encodeOptMessage, encodeMessage, $ucEncRaw:term, $ucEncLen:term, List.append_assoc]; rfl
      rw [heq]; refine apply_lhs (by sep_perm) $hpackU ?_
      exact Entails.trans (by dsimp only [U_uc]; sep_perm) $hkCont
    enc_chain_bytes $curBs, $tagByte, $fld, $fldNum, $slot, $ucEncRaw, F_uc, hkEnd))

set_option hygiene false in
local macro "enc_step_epoch_of_uc" ucEncRaw:term "," hkAuth:ident : tactic =>
  `(tactic| (
    have hcapEp : bs2.length + (encodeUint64Field 1#32 u.epoch).length ≤ capS := by
      dsimp only [$ucEncRaw:term] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
    enc_step_epoch bufPtr capS hvf bs2, u.epoch, $hkAuth))

-- Shared `hk_add` varint + `hk_poly` tail + `ucTac` body for cap-poly and auth-poly arms.
set_option hygiene false in
local macro "enc_arm_add_body" outerEncRaw:term "," outerTag:term "," outerByte:term ","
    ucEncRaw:term "," polyFld:term "," optPolyOwn:term "," polyEncRaw:term "," polyTag:term ","
    polyTailThm:term "," polySlot:term "," bidTail:term "," argsTail:term ","
    polyPre:term "," ucTac:tactic : tactic =>
  `(tactic| (
    prog_steps 6
    rw [uaddOverflow_ofNat_false (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    prog_steps 4
    try rw [ofNat_add_comm_eq]
    try rw [show BitVec.ofNat 64 l1 + BitVec.ofNat 64 l2 = BitVec.ofNat 64 (l1 + l2) by rw [BitVec.ofNat_add]]
    apply call_gpr1 (xs := [BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64])
      (abi := prostEncodeVarintCapSpec (BitVec.ofNat 64 (l1 + l2)) (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [$outerByte]))
    · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨rfl, rfl, by
        simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]
        rw [hlen_outer, hraw_eq] at hcap; omega⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact ⟨BitVec.ofNat 64 (l1 + l2), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [$outerByte], rfl⟩
    · rfl
    · intro _; dsimp only [prostEncodeVarintCapSpec]
      set bs1 := bs0 ++ [$outerByte] ++ encodeVarint (BitVec.ofNat 64 (l1 + l2))
      have hbs1_len : bs1.length + l1 + l2 ≤ capS := by
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
        rw [hlen_outer, hraw_eq] at hcap; omega
      have hk_poly : (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) ∗ $polyPre) ⊢ spqrWP $bidTail, $argsTail := by
        enc_poly_tail_step $polyFld, hwP, $optPolyOwn, $polyEncRaw, $polyTag, $polyTailThm,
          $polySlot, $ucEncRaw, $outerEncRaw, $outerTag, $outerByte
      ($ucTac:tactic)))

-- Shared direct 3-field chunked arm shell (`ct1Sampled`, `headerSent`).
set_option hygiene false in
local macro "enc_arm_direct_3field"
    baseOff:term "," outerOwn:term "," outerEncRaw:term "," outerEncLen:term ","
    outerTag:term "," outerByte:term "," outerSz:term ","
    encOff:term "," encSlot:term "," decOff:term "," decSlot:term ","
    optUcOwn:term "," ucEncRaw:term "," encFld:term "," decFld:term ","
    bidDec:term "," bidEnc:term "," extra:term "," ucBody:tactic : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hfit : $outerEncLen v < 2 ^ 63 := by dsimp only [$outerEncLen:term]; have := hvf.2.1; omega
    enc_len_varint_step bs0, $outerByte, (ab 0 + $baseOff), $outerOwn, v, $outerEncLen, 48, bs1,
      (by omega), hfit,
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, $outerEncLen:term] at hcap ⊢; omega), (
      have hbs1_len : bs1.length + ($outerEncRaw v).length ≤ capS := by
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq, $outerEncLen:term] at hcap ⊢; omega
      dsimp only [$outerOwn:term] at hk ⊢
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + $baseOff).toNat + $outerSz ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun hbd => ?_)
      rw [show ab 0 + $baseOff + $encOff = $encSlot by bv_omega,
          show ab 0 + $baseOff + $decOff = $decSlot by bv_omega] at hk ⊢
      let Fields3 := $optUcOwn m.Block (ab 0 + $baseOff) .full v.uc ∗
          OptPolyEncoderPBOwn m.Block $encSlot .full $encFld ∗
          OptPolyDecoderPBOwn m.Block $decSlot .full $decFld
      have hpack : Fields3 ⊢ (⌜(ab 0 + $baseOff).toNat + $outerSz ≤ 2 ^ 64⌝ ∗ Fields3) :=
        pure_sepConj_intro_left hbd Entails.rfl
      have hkDec : (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld) ∗
           Fields3 ∗ $extra) ⊢
          spqrWP $bidDec, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
        dsimp only [Fields3] at hpack ⊢
        enc_opt_cap_peek $decFld, OptPolyDecoderPBOwn, polyDec_peek_cap, $decSlot, hrec, (
          have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld =
              bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
            simp only [bs1, encodeMessage, $outerEncRaw:term, hrec, encodeOptMessage, $outerEncLen:term,
              List.append_nil, List.append_assoc]; rfl
          rw [heq]; rw [hrec] at hpack hk
          refine apply_lhs (by sep_perm) hpack ?_
          exact Entails.trans (by sep_perm) hk), pd, capD, (
          prog_steps 2
          refine Entails.trans (by (try simp only [BitVec.add_assoc]); sep_perm)
            (b432_enc_polydec_tag3 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ $decSlot bufPtr capS pd
              (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld)
              (by dsimp only [$outerEncRaw:term] at hbs1_len; rw [hrec] at hbs1_len
                  simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega)
              sretPtr dropCap dropPtr chainCap x23 _ ?_)
          have heq : bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc ++ encodeOptMessage PolynomialEncoder.encodeRaw 2#32 $encFld ++
              encodeMessage PolynomialDecoder.encodeRaw 3#32 pd = bs0 ++ encodeMessage $outerEncRaw $outerTag v := by
            simp only [bs1, encodeMessage, $outerEncRaw:term, hrec, encodeOptMessage, $outerEncLen:term, List.append_assoc]; rfl
          rw [heq]; rw [hrec] at hpack hk; dsimp only [OptPolyDecoderPBOwn] at hpack hk
          refine apply_lhs (by sep_perm) hpack ?_
          exact Entails.trans (by sep_perm) hk)
      have hkEnc : (VecCap (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) ∗ Fields3 ∗ $extra) ⊢
          spqrWP $bidEnc, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
        dsimp only [Fields3] at hkDec ⊢
        enc_opt_cap_peek $encFld, OptPolyEncoderPBOwn, polyEnc_peek_cap, $encSlot, hpe, (
          rw [hpe] at hkDec; simp only [encodeOptMessage, List.append_nil] at hkDec
          exact Entails.trans (by (try simp only [BitVec.add_assoc]); sep_perm) hkDec), pe, capE, (
          prog_steps 6
          apply call_gpr1 (xs := [$encSlot, ab 0 + 0x590#64])
            (abi := prostMsgEncodeFixedTagCapSpec $encSlot (ab 0 + 0x590#64) bufPtr
              (PolynomialEncoderPBOwn m.Block $encSlot .full pe)
              (encodeMessage PolynomialEncoder.encodeRaw 2#32 pe) capS
              (bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc) 176)
          · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨rfl, rfl, by
              dsimp only [$outerEncRaw:term] at hbs1_len; rw [hpe] at hbs1_len
              simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact Or.inl ⟨$encSlot, ab 0 + 0x590#64, bufPtr, .full, pe, capS, bs1 ++ encodeOptMessage $ucEncRaw 1#32 v.uc, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.add_assoc]; try rfl
          · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
            rw [hpe] at hkDec; dsimp only [encodeOptMessage, OptPolyEncoderPBOwn] at hkDec
            exact Entails.trans (by (try simp only [BitVec.add_assoc]); sep_perm) hkDec)
      ($ucBody:tactic))))

-- Shared outer shell for the 4 standard cap-peeked `v.uc` + `Option Poly` arms
-- (`ekSentCt1Received`, `ct1Acknowledged`, `ct1Received`, `headerReceived`).
set_option hygiene false in
local macro "enc_arm_cap_poly_std"
    outerOwn:term "," outerEncRaw:term "," outerTag:term "," outerByte:term ","
    polyOff:term "," polySlot:term "," outerSize:term ","
    optUcOwn:term "," ucOwn:term "," ucPeek:term "," ucEncRaw:term "," ucEncLen:term ","
    polyFld:term "," optPolyOwn:term "," polyOwn:term "," polyPeek:term ","
    polyEncRaw:term "," polyEncLen:term "," polyTag:term "," polyTailThm:term ","
    bidLen:term "," bidAdd:term "," addArgs:term "," bidTail:term "," argsTail:term ","
    ucTac:tactic : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hraw_eq : ($outerEncRaw v).length =
        (encodeOptMessage $ucEncRaw 1#32 v.uc).length +
        (encodeOptMessage $polyEncRaw $polyTag $polyFld).length := by simp [$outerEncRaw:term]
    set l1 := (encodeOptMessage $ucEncRaw 1#32 v.uc).length
    set l2 := (encodeOptMessage $polyEncRaw $polyTag $polyFld).length
    have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
    dsimp only [$outerOwn:term] at hk ⊢
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hbd => ?_)
    rw [show ab 0 + 0x12e8#64 + $polyOff = $polySlot by bv_omega] at hk ⊢
    let Body := $optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld
    have hpack : Body ⊢ (⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ Body) :=
      pure_sepConj_intro_left hbd Entails.rfl
    have hk_add : ∀ (lenArg : Val) (wU wP : BitVec 64),
        ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wP + 1#64 == 0#64) = ($polyFld).isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidAdd, $addArgs := by
      intro lenArg wU wP hwU hwP; dsimp only [Body] at hpack ⊢
      enc_arm_add_body $outerEncRaw, $outerTag, $outerByte, $ucEncRaw, $polyFld, $optPolyOwn,
        $polyEncRaw, $polyTag, $polyTailThm, $polySlot, $bidTail, $argsTail,
        ($optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld ∗
          ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), ($ucTac:tactic)
    have hk_len : ∀ (lenArg : Val) (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidLen, [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64),
            .int .w64 wU, .int .w64 dropPtr] := by
      intro lenArg wU hwU; dsimp only [Body] at hk_add ⊢
      enc_opt_cap_len (refine Entails.trans Entails.rfl ?_), $polyFld, $optPolyOwn, $polyOwn, $polyPeek,
        $polyEncRaw, $polyEncLen, $polyTag, $polySlot, l2, (Or.inl ⟨$polySlot, .full, pd, rfl⟩), false,
        (fun la wP hwP => hk_add la wU wP hwU hwP)
    dsimp only [Body] at hk_len ⊢
    enc_open_push bufPtr capS hvf bs0
    · enc_opt_cap_len (refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bs0 $outerByte hvf (by omega)) ?_),
        v.uc, $optUcOwn, $ucOwn, $ucPeek, $ucEncRaw, $ucEncLen, 1#32, (ab 0 + 0x12e8#64), l1,
        ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩, true, (fun la wU hwU => hk_len la wU hwU)))

-- Shared outer shell for the 2 `dropPtr`-reordered cap-poly arms (`keysSampled`, `ekReceivedCt1Sampled`).
set_option hygiene false in
local macro "enc_arm_cap_poly_dp"
    outerOwn:term "," outerEncRaw:term "," outerTag:term "," outerByte:term ","
    polyOff:term "," polySlot:term "," outerSize:term ","
    optUcOwn:term "," ucOwn:term "," ucPeek:term "," ucEncRaw:term "," ucEncLen:term ","
    polyFld:term "," optPolyOwn:term "," polyOwn:term "," polyPeek:term ","
    polyEncRaw:term "," polyEncLen:term "," polyTag:term "," polyTailThm:term ","
    bidLen:term "," bidAdd:term "," addArgs:term "," bidTail:term "," argsTail:term ","
    ucTac:tactic : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hraw_eq : ($outerEncRaw v).length =
        (encodeOptMessage $ucEncRaw 1#32 v.uc).length +
        (encodeOptMessage $polyEncRaw $polyTag $polyFld).length := by simp [$outerEncRaw:term]
    set l1 := (encodeOptMessage $ucEncRaw 1#32 v.uc).length
    set l2 := (encodeOptMessage $polyEncRaw $polyTag $polyFld).length
    have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
    dsimp only [$outerOwn:term] at hk ⊢
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hbd => ?_)
    rw [show ab 0 + 0x12e8#64 + $polyOff = $polySlot by bv_omega] at hk ⊢
    let Body := $optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld
    have hpack : Body ⊢ (⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ Body) :=
      pure_sepConj_intro_left hbd Entails.rfl
    have hk_add : ∀ (lenArg : Val) (wU wP : BitVec 64),
        ((wU + 1#64 == 0#64) = v.uc.isNone) → ((wP + 1#64 == 0#64) = ($polyFld).isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidAdd, $addArgs := by
      intro lenArg wU wP hwU hwP; dsimp only [Body] at hpack ⊢
      enc_arm_add_body $outerEncRaw, $outerTag, $outerByte, $ucEncRaw, $polyFld, $optPolyOwn,
        $polyEncRaw, $polyTag, $polyTailThm, $polySlot, $bidTail, $argsTail,
        ($optUcOwn m.Block (ab 0 + 0x12e8#64) .full v.uc ∗ $optPolyOwn m.Block $polySlot .full $polyFld ∗
          ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), ($ucTac:tactic)
    have hk_len : ∀ (lenArg : Val) (wU : BitVec 64), ((wU + 1#64 == 0#64) = v.uc.isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidLen, [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 dropPtr, .int .w64 wU, .int .w64 (ab 0 + 0x1060#64),
            .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64)] := by
      intro lenArg wU hwU; dsimp only [Body] at hk_add ⊢
      enc_opt_cap_len (refine Entails.trans Entails.rfl ?_), $polyFld, $optPolyOwn, $polyOwn, $polyPeek,
        $polyEncRaw, $polyEncLen, $polyTag, $polySlot, l2, (Or.inl ⟨$polySlot, .full, pd, rfl⟩), false,
        (fun la wP hwP => hk_add la wU wP hwU hwP)
    dsimp only [Body] at hk_len ⊢
    enc_open_push bufPtr capS hvf bs0
    · enc_opt_cap_len (refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bs0 $outerByte hvf (by omega)) ?_),
        v.uc, $optUcOwn, $ucOwn, $ucPeek, $ucEncRaw, $ucEncLen, 1#32, (ab 0 + 0x12e8#64), l1,
        ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩, true,
        (fun la wU hwU => by
          try rw [show (0#64 : BitVec 64) ||| dropPtr = dropPtr by bv_omega]
          exact hk_len la wU hwU)))

-- Shared body for the 2 auth-headed `v.uc` + `Option Poly` arms (`noHeaderReceived`, `ct2Sampled`).
set_option hygiene false in
local macro "enc_arm_auth_poly"
    outerOwn:term "," outerEncRaw:term "," outerTag:term "," outerByte:term ","
    ucOff:term "," ucSlot:term "," epSlot:term "," outerSize:term ","
    optUcOwn:term "," ucOwn:term "," ucPeek:term "," ucEncRaw:term "," ucEncLen:term ","
    polyFld:term "," optPolyOwn:term "," polyOwn:term "," polyPeek:term ","
    polyEncRaw:term "," polyEncLen:term "," polyTailThm:term ","
    bidLen:term "," bidAdd:term "," bidTail:term "," bidAuth:term : tactic =>
  `(tactic| (
    have hlen_outer := encodeMessage_length $outerEncRaw $outerTag (by decide) v
    dsimp only [V1State.InnerState.encode] at hcap hk
    have hraw_eq : ($outerEncRaw v).length =
        (encodeOptMessage $ucEncRaw 1#32 v.uc).length +
        (encodeOptMessage $polyEncRaw 2#32 $polyFld).length := by simp [$outerEncRaw:term]
    set l1 := (encodeOptMessage $ucEncRaw 1#32 v.uc).length
    set l2 := (encodeOptMessage $polyEncRaw 2#32 $polyFld).length
    have hsum_fit : l1 + l2 < 2 ^ 63 := by have := hvf.2.1; omega
    dsimp only [$outerOwn:term] at hk ⊢
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ _)
      (pure_sepConj_elim_left fun hbd => ?_)
    rw [show ab 0 + 0x12e8#64 + $ucOff = $ucSlot by bv_omega] at hk ⊢
    let Body := $optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗ $optUcOwn m.Block $ucSlot .full v.uc
    have hpack : Body ⊢ (⌜(ab 0 + 0x12e8#64).toNat + $outerSize ≤ 2 ^ 64⌝ ∗ Body) :=
      pure_sepConj_intro_left hbd Entails.rfl
    have hk_add : ∀ (lenArg : Val) (wU wP : BitVec 64),
        ((wU + 2#64 == 0#64) = v.uc.isNone) →
        (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
        ((wP + 1#64 == 0#64) = ($polyFld).isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidAdd, [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 (ab 0 + 0x1260#64), .int .w64 wP, .int .w64 (ab 0 + 0x1060#64),
            .int .w64 (BitVec.ofNat 64 l1), .int .w64 wU, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 l2)] := by
      intro lenArg wU wP hwU hwUA hwP; dsimp only [Body] at hpack ⊢
      enc_arm_add_body $outerEncRaw, $outerTag, $outerByte, $ucEncRaw, $polyFld, $optPolyOwn,
        $polyEncRaw, 2#32, $polyTailThm, (ab 0 + 0x12e8#64), $bidTail,
        [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
          .int .w64 wP, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
        ($optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗ $optUcOwn m.Block $ucSlot .full v.uc ∗
          ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
        enc_uc_branch_inline $ucSlot, $optUcOwn, $ucOwn, $ucEncRaw, $ucEncLen, (
          dsimp only [$ucOwn:term] at hk_poly ⊢
          refine Entails.trans (by sep_perm : _ ⊢ ⌜($ucSlot).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)
            (pure_sepConj_elim_left fun hbu => ?_)
          rw [show $ucSlot + 0x30#64 = $epSlot by bv_omega] at hk_poly ⊢
          prog_steps 8
          have hk_auth : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
               $optPolyOwn m.Block (ab 0 + 0x12e8#64) .full $polyFld ∗
               OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗
               ptsToU64 $epSlot .full u.epoch ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
              spqrWP $bidAuth, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
                .int .w64 (ab 0 + 0x1260#64), .int .w64 wP, .int .w64 (ab 0 + 0x1060#64),
                .int .w64 chainCap, .int .w64 wU, .int .w64 dropPtr] := by
            have hpackU : (OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗ ptsToU64 $epSlot .full u.epoch) ⊢
                (⌜($ucSlot).toNat + 0x38 ≤ 2 ^ 64⌝ ∗
                 OptProtoAuthenticatorOwn m.Block $ucSlot .full u.auth ∗ ptsToU64 $epSlot .full u.epoch) :=
              pure_sepConj_intro_left hbu Entails.rfl
            enc_auth_tail_from_wU $ucSlot, u, (hwUA u huc), $ucEncRaw,
              (bs1 ++ encodeOptMessage $ucEncRaw 1#32 (some u)),
              (simp only [bs2, encodeOptMessage, encodeMessage, $ucEncRaw:term, haNone, $ucEncLen:term,
                List.append_nil, List.append_assoc]; rfl),
              (simp only [bs2, encodeOptMessage, encodeMessage, $ucEncRaw:term, hauth, $ucEncLen:term,
                List.append_assoc]; rfl), hpackU, hk_poly
          enc_step_epoch_of_uc $ucEncRaw, hk_auth))
    have hk_len : ∀ (lenArg : Val) (wU : BitVec 64),
        ((wU + 2#64 == 0#64) = v.uc.isNone) →
        (∀ u, v.uc = some u → (wU + 1#64 == 0#64) = u.auth.isNone) →
        (VecCap (bs0 ++ [$outerByte]) ∗ Body ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
          spqrWP $bidLen, [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
            .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64),
            .int .w64 (BitVec.ofNat 64 l1), .int .w64 wU, .int .w64 dropPtr] := by
      intro lenArg wU hwU hwUA; dsimp only [Body] at hk_add ⊢
      enc_opt_cap_len (refine Entails.trans Entails.rfl ?_), $polyFld, $optPolyOwn, $polyOwn, $polyPeek,
        $polyEncRaw, $polyEncLen, 2#32, (ab 0 + 0x12e8#64), l2, (Or.inl ⟨ab 0 + 0x12e8#64, .full, pd, rfl⟩), false,
        (fun la wP hwP => hk_add la wU wP hwU hwUA hwP)
    dsimp only [Body] at hk_len ⊢
    enc_uc_len_auth bufPtr capS hvf bs0, $outerByte, $ucSlot, v.uc, $optUcOwn, $ucOwn, $ucPeek, $ucEncRaw, $ucEncLen, l1,
      (fun la wU hwU hwUA => hk_len la wU hwU hwUA)))

/-! ## 3. Factored Inline-`Unchunked` Tail Lemmas & The 11 `V1State.InnerState` Arms -/

private theorem enc_uc_ekSent_tail (u : V1State.Unchunked.EkSent) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.EkSent.encodeRaw u).length ≤ capS)
    (hkEnc : (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.EkSent.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 332, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]) :
    (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 326, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.dk ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk328 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) ⊢
      spqrWP 328, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
    enc_uc_final_bytes 332, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.dk, 3#32, (ab 0 + 0x12e8#64),
      V1State.Unchunked.EkSent.encodeRaw, V1State.Unchunked.EkSent.encodedLen, hpackU, hkEnc
  dsimp only [F_uc, U_uc] at hk328
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.EkSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk328

set_option maxHeartbeats 800000 in
private theorem enc_uc_hdrSent_tail (u : V1State.Unchunked.HeaderSent) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.HeaderSent.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64)
    (wP dropPtr sretPtr dropCap chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.HeaderSent.encodeRaw u).length ≤ capS)
    (hk_poly : (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.HeaderSent.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
        SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 462, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP]) :
    (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 452, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP] := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.ek ∗
      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.dk ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1318#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1348#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk458 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.ek) ∗ F_uc) ⊢
      spqrWP 458, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP] := by
    enc_uc_final_bytes 462, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.ek),
      0x22#8, u.dk, 4#32, (ab 0 + 0x1300#64),
      V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, hpackU, hk_poly
  have hk454 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) ⊢
      spqrWP 454, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
        .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP] := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.ek, 3#32, (ab 0 + 0x12e8#64), V1State.Unchunked.HeaderSent.encodeRaw, F_uc, hk458
  dsimp only [F_uc, U_uc] at hk454
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.HeaderSent.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1318#64), hk454

set_option maxHeartbeats 800000 in
private theorem enc_uc_ct1SentEkRecv_tail (u : V1State.Unchunked.Ct1SentEkReceived) (bufPtr : BitVec 64) (capS : Nat)
    (bs1 bs2 : List (BitVec 8))
    (hbs2_eq : bs2 = bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.Unchunked.Ct1SentEkReceived.encodedLen u)))
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS) (hbu : (ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64)
    (wP dropPtr sretPtr dropCap chainCap x23 : BitVec 64) (R : SepProp)
    (hbs2_len : bs2.length + (V1State.Unchunked.Ct1SentEkReceived.encodeRaw u).length ≤ capS)
    (hk_poly : (VecCap (bs1 ++ encodeOptMessage V1State.Unchunked.Ct1SentEkReceived.encodeRaw 1#32 (some u)) ∗
       (⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
        SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
        OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch) ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 501, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP]) :
    (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
       SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
       OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 487, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 wP] := by
  let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.es ∗
      SpqrByteVecOwn m.Block (ab 0 + 0x1300#64) .full u.ek ∗ SpqrByteVecOwn m.Block (ab 0 + 0x1318#64) .full u.ct1 ∗
      OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1330#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1360#64) .full u.epoch
  have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
  let F_uc := U_uc ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
  have hk497 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek) ∗ F_uc) ⊢
      spqrWP 497, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 wP] := by
    enc_uc_final_bytes 501, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP],
      (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es ++ encodeBytesField 4#32 u.ek),
      0x2a#8, u.ct1, 5#32, (ab 0 + 0x1318#64),
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, hpackU, hk_poly
  have hk493 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
        encodeBytesField 3#32 u.es) ∗ F_uc) ⊢
      spqrWP 493, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 wP] := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth ++
      encodeBytesField 3#32 u.es), 0x22#8, u.ek, 4#32, (ab 0 + 0x1300#64),
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, F_uc, hk497
  have hk489 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) ⊢
      spqrWP 489, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 wP] := by
    enc_chain_bytes (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
      0x1a#8, u.es, 3#32, (ab 0 + 0x12e8#64), V1State.Unchunked.Ct1SentEkReceived.encodeRaw, F_uc, hk493
  dsimp only [F_uc, U_uc] at hk489
  have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
      (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
    dsimp only [V1State.Unchunked.Ct1SentEkReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
  enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1330#64), hk489

set_option hygiene false in
local macro "def_v1_arm" nm:ident "," ty:term "," ctor:ident "," own:ident "," bid:term ","
    entryArgs:term "," extra:term "," body:tactic : command =>
  `(set_option maxHeartbeats 800000 in
    private theorem $nm (v : $ty) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
      (hcap : bs0.length + (V1State.InnerState.encode (.$ctor v)).length ≤ capS)
      (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
      (sretPtr dropCap dropPtr chainCap x23 a4 a7 : BitVec 64) (R : SepProp)
      (hk : (VecCap (bs0 ++ V1State.InnerState.encode (.$ctor v)) ∗
        $own m.Block (ab 0 + 0x12e8#64) .full v ∗ $extra) ⊢ Enc187) :
      (VecCap bs0 ∗ $own m.Block (ab 0 + 0x12e8#64) .full v ∗ $extra) ⊢
        spqrWP $bid, $entryArgs := by
    have _ := a4; have _ := a7
    ($body:tactic))

def_v1_arm enc_arm_keysUnsampled, V1State.Chunked.KeysUnsampled, keysUnsampled, ChunkedKeysUnsampledPBOwn,
  212, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr], R, (
  have hlen_outer := encodeMessage_length V1State.Chunked.KeysUnsampled.encodeRaw 1#32 (by decide) v
  dsimp only [V1State.InnerState.encode] at hcap hk
  have hcap' : bs0.length + (1 + varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) +
      (V1State.Chunked.KeysUnsampled.encodeRaw v).length) ≤ capS := by omega
  enc_open_push bufPtr capS hvf bs0
  · dsimp only [ChunkedKeysUnsampledPBOwn] at hk ⊢
    cases huc : v.uc with
    | none =>
      rw [huc] at hk
      refine Entails.trans (by sep_perm : _ ⊢ OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full none ∗ _) ?_
      dsimp only [OptUnchunkedKeysUnsampledPBOwn]
      elim_ex tailU; elim_pure htailU
      prog_steps 14
      refine wp_if_split (fun hne => ?_) (fun _ => ?_)
      · exfalso; simp [nicheMinus2Word] at hne
      · refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)) ?_
        have hvl1 := varintLen_ge_one (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length)
        rw [show BitVec.ofNat 64 bs0.length + 1#64 = BitVec.ofNat 64 (bs0 ++ [0x0a#8]).length by simp [BitVec.ofNat_add]]
        enc_open_push bufPtr capS hvf (bs0 ++ [0x0a#8])
        · prog_steps 7
          refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte (bs0 ++ [0x0a#8]) 0x00#8 hvf (by simp; omega)) ?_
          refine apply_lhs (by sep_perm) (optNiche_pack htailU : _ ⊢ OptUnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full none) ?_
          have heq : bs0 ++ [0x0a#8] ++ [0x00#8] =
              bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v := by
            have hv : v = ⟨none⟩ := by cases v; simp_all
            rw [hv]; simp [encodeMessage, V1State.Chunked.KeysUnsampled.encodeRaw, encodeOptMessage]; rfl
          rw [heq]; dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hk
          exact Entails.trans (by sep_perm) hk
    | some u =>
      rw [huc] at hk; dsimp only [OptUnchunkedKeysUnsampledPBOwn] at hk ⊢
      refine peek_elim (uc_keysUnsampled_peek_w0 m.Block (ab 0 + 0x12e8#64) u) (by sep_perm) fun w0 rest0 hw0 hback0 => ?_
      prog_steps 14
      refine wp_if_split (fun _ => ?_) (fun hne => ?_)
      · refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bs0 0x0a#8 hvf (by omega)) ?_
        refine apply_lhs (by sep_perm) hback0 ?_
        have hinner_len : (V1State.Chunked.KeysUnsampled.encodeRaw v).length =
            1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
              V1State.Unchunked.KeysUnsampled.encodedLen u := by
          dsimp only [V1State.Chunked.KeysUnsampled.encodeRaw, V1State.Unchunked.KeysUnsampled.encodedLen]
          rw [huc]; exact encodeMessage_length V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (by decide) u
        enc_opt_len_call (ab 0 + 0x12e8#64), UnchunkedKeysUnsampledPBOwn, u,
          V1State.Unchunked.KeysUnsampled.encodedLen, ⟨ab 0 + 0x12e8#64, .full, u, rfl⟩, false, (
          prog_steps 4
          apply call_gpr1 (xs := [BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                V1State.Unchunked.KeysUnsampled.encodedLen u), ab 0 + 0x590#64])
            (abi := prostEncodeVarintCapSpec
              (BitVec.ofNat 64 (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                V1State.Unchunked.KeysUnsampled.encodedLen u))
              (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x0a#8]))
          · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨rfl, rfl, by
              simp only [List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len] at hcap' ⊢; omega⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨_, ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x0a#8], rfl⟩
          · rfl
          · intro _; dsimp only [prostEncodeVarintCapSpec]
            set bs1 := bs0 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64
              (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.KeysUnsampled.encodedLen u)) +
                V1State.Unchunked.KeysUnsampled.encodedLen u))
            have hbs1_len : bs1.length = bs0.length + 1 +
                varintLen (BitVec.ofNat 64 (V1State.Chunked.KeysUnsampled.encodeRaw v).length) := by
              simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq, hinner_len]
            have huc_fit : V1State.Unchunked.KeysUnsampled.encodedLen u < 2 ^ 63 := by have := hvf.2.1; omega
            enc_len_varint_step bs1, 0x0a#8, (ab 0 + 0x12e8#64), UnchunkedKeysUnsampledPBOwn, u,
              V1State.Unchunked.KeysUnsampled.encodedLen, 16, bs2, (by omega), huc_fit,
              (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq,
                  hbs1_len, hinner_len] at hcap' ⊢; omega), (
              have hbs2_len : bs2.length + (V1State.Unchunked.KeysUnsampled.encodeRaw u).length ≤ capS := by
                simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
                  hbs1_len, hinner_len, V1State.Unchunked.KeysUnsampled.encodedLen] at hcap' ⊢; omega
              dsimp only [UnchunkedKeysUnsampledPBOwn]
              refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + 0x38 ≤ 2 ^ 64⌝ ∗ _)
                (pure_sepConj_elim_left fun hbu => ?_)
              prog_steps 8
              have hreU : (OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
                  ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch) ⊢
                  UnchunkedKeysUnsampledPBOwn m.Block (ab 0 + 0x12e8#64) .full u := pure_sepConj_intro_left hbu Entails.rfl
              have hw0A : (w0 + 1#64 == 0#64) = u.auth.isNone := by
                cases ha : u.auth with
                | none => simp [hw0.2.1 ha, vecNoneNicheWord]
                | some _ => obtain ⟨ca, hca, he⟩ := hw0.2.2 (by simp [ha]); rw [he]; exact isNone_ofNat_false hca
              have hk370 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗
                   OptProtoAuthenticatorOwn m.Block (ab 0 + 0x12e8#64) .full u.auth ∗
                   ptsToU64 (ab 0 + 0x12e8#64 + 0x30#64) .full u.epoch ∗ R) ⊢
                  spqrWP 370, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 w0,
                    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 (ab 0 + 0x1260#64), .int .w64 dropPtr] := by
                enc_auth_tail_from_wU (ab 0 + 0x12e8#64), u, hw0A, V1State.Unchunked.KeysUnsampled.encodeRaw,
                  (bs0 ++ encodeMessage V1State.Chunked.KeysUnsampled.encodeRaw 1#32 v),
                  (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                   dsimp only [bs2, bs1]; rw [hinner_len.symm]
                   simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc, encodeOptMessage,
                     V1State.Unchunked.KeysUnsampled.encodeRaw, haNone, V1State.Unchunked.KeysUnsampled.encodedLen,
                     List.append_nil, List.append_assoc]),
                  (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                   dsimp only [bs2, bs1]; rw [hinner_len.symm]
                   simp only [encodeMessage, hk1, V1State.Chunked.KeysUnsampled.encodeRaw, huc, encodeOptMessage,
                     V1State.Unchunked.KeysUnsampled.encodeRaw, hauth, V1State.Unchunked.KeysUnsampled.encodedLen,
                     List.append_assoc]), hreU, hk
              enc_step_epoch_of_uc V1State.Unchunked.KeysUnsampled.encodeRaw, hk370))
      · exfalso; exact hw0.1 (of_decide_eq_true (by simpa using hne)))

private theorem enc_arm_ct1Sampled (v : V1State.Chunked.Ct1Sampled) (v1Word0 : BitVec 64)
    (hw : V1InnerWord0 (.ct1Sampled v) v1Word0) (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode (.ct1Sampled v)).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : (VecCap (bs0 ++ V1State.InnerState.encode (.ct1Sampled v)) ∗
      ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R) ⊢ Enc187) :
    (VecCap bs0 ∗ ChunkedCt1SampledPBOwn m.Block (ab 0 + 0x12e0#64) .full v ∗ R) ⊢
      spqrWP 340, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1Word0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
  enc_arm_direct_3field 0x12e0#64, ChunkedCt1SampledPBOwn, V1State.Chunked.Ct1Sampled.encodeRaw,
    V1State.Chunked.Ct1Sampled.encodedLen, 8#32, 0x42#8, 0xe0,
    0x80#64, (ab 0 + 0x1360#64), 0xb8#64, (ab 0 + 0x1398#64),
    OptUnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodeRaw, v.sendingCt1, v.receivingEk,
    345, 343, R, (
    dsimp only [Fields3] at hkEnc ⊢; prog_steps 6
    cases huc : v.uc with
    | none =>
      dsimp only [V1InnerWord0] at hw; rw [huc] at hw; rw [hw]
      refine wp_if_split (fun _ => ?_) (fun hbrU => ?_)
      · rw [huc] at hkEnc; simp only [encodeOptMessage, List.append_nil] at hkEnc
        exact Entails.trans (by sep_perm) hkEnc
      · exfalso; simp [vecNoneNicheWord] at hbrU
    | some u =>
      dsimp only [V1InnerWord0] at hw; rw [huc] at hw
      obtain ⟨cu, hcu, hw_eq⟩ := hw; rw [hw_eq]
      refine wp_if_split (fun hbrU => ?_) (fun _ => ?_)
      · exfalso; exact cmn_one_ofNat_false hcu hbrU
      · prog_steps 6; dsimp only [OptUnchunkedCt1SentPBOwn]
        apply call_gpr1 (xs := [ab 0 + 0x12e0#64, ab 0 + 0x590#64])
          (abi := prostMsgEncodeFixedTagCapSpec (ab 0 + 0x12e0#64) (ab 0 + 0x590#64) bufPtr
            (UnchunkedCt1SentPBOwn m.Block (ab 0 + 0x12e0#64) .full u)
            (encodeMessage V1State.Unchunked.Ct1Sent.encodeRaw 1#32 u) capS bs1 176)
        · dsimp only [prostMsgEncodeFixedTagCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by
            dsimp only [V1State.Chunked.Ct1Sampled.encodeRaw] at hbs1_len; rw [huc] at hbs1_len
            simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨ab 0 + 0x12e0#64, ab 0 + 0x590#64, bufPtr, .full, u, capS, bs1, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
        · intro _; dsimp only [prostMsgEncodeFixedTagCapSpec]; prog_steps 2
          rw [huc] at hkEnc; dsimp only [encodeOptMessage, OptUnchunkedCt1SentPBOwn] at hkEnc
          exact Entails.trans (by sep_perm) hkEnc)

def_v1_arm enc_arm_headerSent, V1State.Chunked.HeaderSent, headerSent, ChunkedHeaderSentPBOwn,
  320, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_direct_3field 0x12e8#64, ChunkedHeaderSentPBOwn, V1State.Chunked.HeaderSent.encodeRaw,
    V1State.Chunked.HeaderSent.encodedLen, 3#32, 0x1a#8, 0xb0,
    0x50#64, (ab 0 + 0x1338#64), 0x88#64, (ab 0 + 0x1370#64),
    OptUnchunkedEkSentPBOwn, V1State.Unchunked.EkSent.encodeRaw, v.sendingEk, v.receivingCt1,
    334, 332, (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
    dsimp only [Fields3] at hkEnc ⊢
    enc_opt_cap_peek v.uc, OptUnchunkedEkSentPBOwn, uc_ekSent_peek_cap, (ab 0 + 0x12e8#64), huc, (
      rw [huc] at hkEnc; simp only [encodeOptMessage, List.append_nil] at hkEnc
      exact Entails.trans (by sep_perm) hkEnc), u, capU, (
      have huc_msg_len := encodeMessage_length V1State.Unchunked.EkSent.encodeRaw 1#32 (by decide) u
      have huc_raw_le : (V1State.Chunked.HeaderSent.encodeRaw v).length =
          (1 + varintLen (BitVec.ofNat 64 (V1State.Unchunked.EkSent.encodedLen u)) + V1State.Unchunked.EkSent.encodedLen u) +
          (encodeOptMessage PolynomialEncoder.encodeRaw 2#32 v.sendingEk).length +
          (encodeOptMessage PolynomialDecoder.encodeRaw 3#32 v.receivingCt1).length := by
        dsimp only [V1State.Chunked.HeaderSent.encodeRaw]; rw [huc]
        simp only [encodeOptMessage, List.length_append, huc_msg_len, V1State.Unchunked.EkSent.encodedLen]
      enc_len_varint_step bs1, 0x0a#8, (ab 0 + 0x12e8#64), UnchunkedEkSentPBOwn, u,
        V1State.Unchunked.EkSent.encodedLen, 16, bs2, (by omega), (by have := hvf.2.1; omega),
        (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
        have hbs2_len : bs2.length + (V1State.Unchunked.EkSent.encodeRaw u).length ≤ capS := by
          simp only [bs2, List.length_append, List.length_singleton, encodeVarint_length_eq,
            V1State.Unchunked.EkSent.encodedLen] at hbs1_len huc_raw_le ⊢; omega
        rw [huc] at hkEnc; dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn] at hkEnc ⊢
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun hbu => ?_)
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega] at hkEnc ⊢
        prog_steps 8
        have hk326 := enc_uc_ekSent_tail pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ u bufPtr capS bs1 bs2 rfl hvf hbu
          sretPtr dropCap dropPtr chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.sendingEk ∗
           OptPolyDecoderPBOwn m.Block (ab 0 + 0x1370#64) .full v.receivingCt1 ∗ R) hbs2_len
          (Entails.trans (by sep_perm) hkEnc)
        enc_step_epoch_of_uc V1State.Unchunked.EkSent.encodeRaw, hk326))))

def_v1_arm enc_arm_ekSentCt1Received, V1State.Chunked.EkSentCt1Received, ekSentCt1Received,
  ChunkedEkSentCt1ReceivedPBOwn, 312, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_std ChunkedEkSentCt1ReceivedPBOwn, V1State.Chunked.EkSentCt1Received.encodeRaw, 5#32, 0x2a#8,
    0x68#64, (ab 0 + 0x1350#64), 0x90,
    OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, uc_ekSentCt1Recv_peek_cap,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    v.receivingCt2, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 3#32, b432_enc_polydec_tag3, 381, 427,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 wU, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 l2)],
    430, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 dropPtr],
    (enc_uc_branch_fixed OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn,
      V1State.Unchunked.EkSentCt1Received.encodeRaw))

def_v1_arm enc_arm_ct1Acknowledged, V1State.Chunked.Ct1Acknowledged, ct1Acknowledged,
  ChunkedCt1AcknowledgedPBOwn, 316, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_std ChunkedCt1AcknowledgedPBOwn, V1State.Chunked.Ct1Acknowledged.encodeRaw, 10#32, 0x52#8,
    0x80#64, (ab 0 + 0x1368#64), 0xa8,
    OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, uc_ct1Sent_peek_cap,
    V1State.Unchunked.Ct1Sent.encodeRaw, V1State.Unchunked.Ct1Sent.encodedLen,
    v.receivingEk, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32, b479_enc_polydec_tag2, 385, 434,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 wU, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 l2)],
    437, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 dropPtr],
    (enc_uc_branch_fixed OptUnchunkedCt1SentPBOwn, UnchunkedCt1SentPBOwn, V1State.Unchunked.Ct1Sent.encodeRaw))

def_v1_arm enc_arm_ct1Received, V1State.Chunked.Ct1Received, ct1Received,
  ChunkedCt1ReceivedPBOwn, 336, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_std ChunkedCt1ReceivedPBOwn, V1State.Chunked.Ct1Received.encodeRaw, 4#32, 0x22#8,
    0x68#64, (ab 0 + 0x1350#64), 0xa0,
    OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn, uc_ekSentCt1Recv_peek_cap,
    V1State.Unchunked.EkSentCt1Received.encodeRaw, V1State.Unchunked.EkSentCt1Received.encodedLen,
    v.sendingEk, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b503_enc_polyenc_tag2, 389, 440,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 wU, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 l2)],
    443, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wP, .int .w64 dropPtr],
    (enc_uc_branch_fixed OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn,
      V1State.Unchunked.EkSentCt1Received.encodeRaw))

def_v1_arm enc_arm_noHeaderReceived, V1State.Chunked.NoHeaderReceived, noHeaderReceived,
  ChunkedNoHeaderReceivedPBOwn, 351, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_auth_poly ChunkedNoHeaderReceivedPBOwn, V1State.Chunked.NoHeaderReceived.encodeRaw, 6#32, 0x32#8,
    0x28#64, (ab 0 + 0x1310#64), (ab 0 + 0x1340#64), 0x60,
    OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, uc_noHdrRecv_peek_w0,
    V1State.Unchunked.NoHeaderReceived.encodeRaw, V1State.Unchunked.NoHeaderReceived.encodedLen,
    v.receivingHdr, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, b479_enc_polydec_tag2, 373, 405, 413, 411)

def_v1_arm enc_arm_ct2Sampled, V1State.Chunked.Ct2Sampled, ct2Sampled,
  ChunkedCt2SampledPBOwn, 358, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_auth_poly ChunkedCt2SampledPBOwn, V1State.Chunked.Ct2Sampled.encodeRaw, 11#32, 0x5a#8,
    0x38#64, (ab 0 + 0x1320#64), (ab 0 + 0x1350#64), 0x70,
    OptUnchunkedCt2SentPBOwn, UnchunkedCt2SentPBOwn, uc_ct2Sent_peek_w0,
    V1State.Unchunked.Ct2Sent.encodeRaw, V1State.Unchunked.Ct2Sent.encodedLen,
    v.sendingCt2, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, b503_enc_polyenc_tag2, 377, 416, 424, 422)

def_v1_arm enc_arm_headerReceived, V1State.Chunked.HeaderReceived, headerReceived,
  ChunkedHeaderReceivedPBOwn, 354, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 a7, .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_std ChunkedHeaderReceivedPBOwn, V1State.Chunked.HeaderReceived.encodeRaw, 7#32, 0x3a#8,
    0x50#64, (ab 0 + 0x1338#64), 0x78,
    OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn, uc_hdrRecv_peek_cap,
    V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen,
    v.receivingEk, OptPolyDecoderPBOwn, PolynomialDecoderPBOwn, polyDec_peek_cap,
    PolynomialDecoder.encodeRaw, PolynomialDecoder.encodedLen, 2#32, b479_enc_polydec_tag2, 397, 465,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 wU, .int .w64 wP, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 l2)],
    477, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP, .int .w64 dropPtr],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn,
      V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, (
        dsimp only [UnchunkedHeaderReceivedPBOwn] at hk_poly ⊢
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun hbu => ?_)
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega] at hk_poly ⊢
        let U_uc := SpqrByteVecOwn m.Block (ab 0 + 0x12e8#64) .full u.hdr ∗
            OptProtoAuthenticatorOwn m.Block (ab 0 + 0x1300#64) .full u.auth ∗ ptsToU64 (ab 0 + 0x1330#64) .full u.epoch
        have hpackU : U_uc ⊢ (⌜(ab 0 + 0x12e8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗ U_uc) := pure_sepConj_intro_left hbu Entails.rfl
        prog_steps 8
        let F_uc := U_uc ∗ OptPolyDecoderPBOwn m.Block (ab 0 + 0x1338#64) .full v.receivingEk ∗
            ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R
        have hk473 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth) ∗ F_uc) ⊢
            spqrWP 473, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
              .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP, .int .w64 dropPtr] := by
          enc_uc_final_bytes 477, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
              .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP, .int .w64 dropPtr],
            (bs2 ++ encodeUint64Field 1#32 u.epoch ++ encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
            0x1a#8, u.hdr, 3#32, (ab 0 + 0x12e8#64),
            V1State.Unchunked.HeaderReceived.encodeRaw, V1State.Unchunked.HeaderReceived.encodedLen, hpackU, hk_poly
        have hk471 : (VecCap (bs2 ++ encodeUint64Field 1#32 u.epoch) ∗ F_uc) ⊢
            spqrWP 471, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
              .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP, .int .w64 dropPtr] := by
          dsimp only [F_uc, U_uc] at hk473 ⊢
          have hcapA : (bs2 ++ encodeUint64Field 1#32 u.epoch).length +
              (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth).length ≤ capS := by
            dsimp only [V1State.Unchunked.HeaderReceived.encodeRaw] at hbs2_len; simp only [List.length_append] at hbs2_len ⊢; omega
          enc_step_opt_auth bufPtr capS (bs2 ++ encodeUint64Field 1#32 u.epoch), u.auth, (ab 0 + 0x1300#64), hk473
        dsimp only [F_uc, U_uc] at hk471
        enc_step_epoch_of_uc V1State.Unchunked.HeaderReceived.encodeRaw, hk471)))

def_v1_arm enc_arm_keysSampled, V1State.Chunked.KeysSampled, keysSampled,
  ChunkedKeysSampledPBOwn, 347, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_dp ChunkedKeysSampledPBOwn, V1State.Chunked.KeysSampled.encodeRaw, 2#32, 0x12#8,
    0x68#64, (ab 0 + 0x1350#64), 0xa0,
    OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn, uc_hdrSent_peek_cap,
    V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen,
    v.sendingHdr, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b503_enc_polyenc_tag2, 393, 446,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 (ab 0 + 0x1260#64), .int .w64 dropPtr, .int .w64 wU, .int .w64 (ab 0 + 0x1060#64),
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 l2)],
    462, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1260#64),
      .int .w64 dropPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedHeaderSentPBOwn, UnchunkedHeaderSentPBOwn,
      V1State.Unchunked.HeaderSent.encodeRaw, V1State.Unchunked.HeaderSent.encodedLen, (
        dsimp only [UnchunkedHeaderSentPBOwn] at hk_poly ⊢
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun hbu => ?_)
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x60#64 = ab 0 + 0x1348#64 by bv_omega] at hk_poly ⊢
        prog_steps 8
        have hk452 := enc_uc_hdrSent_tail pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ u bufPtr capS bs1 bs2 rfl hvf hbu
          wP dropPtr sretPtr dropCap chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1350#64) .full v.sendingHdr ∗ R) hbs2_len
          (Entails.trans (by sep_perm) hk_poly)
        enc_step_epoch_of_uc V1State.Unchunked.HeaderSent.encodeRaw, hk452)))

def_v1_arm enc_arm_ekReceivedCt1Sampled, V1State.Chunked.EkReceivedCt1Sampled, ekReceivedCt1Sampled,
  ChunkedEkReceivedCt1SampledPBOwn, 361, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr],
  (ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R), (
  enc_arm_cap_poly_dp ChunkedEkReceivedCt1SampledPBOwn, V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, 9#32, 0x4a#8,
    0x80#64, (ab 0 + 0x1368#64), 0xb8,
    OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn, uc_ct1SentEkRecv_peek_cap,
    V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen,
    v.sendingCt1, OptPolyEncoderPBOwn, PolynomialEncoderPBOwn, polyEnc_peek_cap,
    PolynomialEncoder.encodeRaw, PolynomialEncoder.encodedLen, 2#32, b503_enc_polyenc_tag2, 401, 481,
    [lenArg, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
      .int .w64 dropPtr, .int .w64 wU, .int .w64 (ab 0 + 0x1060#64),
      .int .w64 (BitVec.ofNat 64 l1), .int .w64 (ab 0 + 0x1260#64), .int .w64 wP, .int .w64 (BitVec.ofNat 64 l2)],
    501, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 dropPtr,
      .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 wP],
    (enc_uc_branch_inline (ab 0 + 0x12e8#64), OptUnchunkedCt1SentEkReceivedPBOwn, UnchunkedCt1SentEkReceivedPBOwn,
      V1State.Unchunked.Ct1SentEkReceived.encodeRaw, V1State.Unchunked.Ct1SentEkReceived.encodedLen, (
        dsimp only [UnchunkedCt1SentEkReceivedPBOwn] at hk_poly ⊢
        refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0 + 0x12e8#64).toNat + 0x80 ≤ 2 ^ 64⌝ ∗ _)
          (pure_sepConj_elim_left fun hbu => ?_)
        rw [show ab 0 + 0x12e8#64 + 0x18#64 = ab 0 + 0x1300#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x30#64 = ab 0 + 0x1318#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x48#64 = ab 0 + 0x1330#64 by bv_omega,
            show ab 0 + 0x12e8#64 + 0x78#64 = ab 0 + 0x1360#64 by bv_omega] at hk_poly ⊢
        prog_steps 8
        have hk487 := enc_uc_ct1SentEkRecv_tail pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ u bufPtr capS bs1 bs2 rfl hvf hbu
          wP dropPtr sretPtr dropCap chainCap x23
          (OptPolyEncoderPBOwn m.Block (ab 0 + 0x1368#64) .full v.sendingCt1 ∗ R) hbs2_len
          (Entails.trans (by sep_perm) hk_poly)
        enc_step_epoch_of_uc V1State.Unchunked.Ct1SentEkReceived.encodeRaw, hk487)))

/-! ## 4. `B211` Jump-Table Dispatch (`b211_encode_v1_inner_ok`) -/

set_option hygiene false in
local macro "def_b211_arm" nm:ident "," tagW:term "," tgt:term "," tgtArgs:term : command =>
  `(private theorem $nm (dqJt : Dfrac) (sretPtr dropCap x23 a4 chainCap a7 dropPtr : BitVec 64) (R : SepProp)
      (hk : (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
        spqrWP $tgt, $tgtArgs) :
      (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
        spqrWP 211, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 $tagW,
          .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7, .int .w64 dropPtr] := by
    prog_steps 3
    exact hk)

def_b211_arm b211_arm_0, 0x8000000000000000#64, 212,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]
def_b211_arm b211_arm_1, 0x8000000000000001#64, 347,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr]
def_b211_arm b211_arm_2, 0x8000000000000002#64, 320,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]
def_b211_arm b211_arm_3, 0x8000000000000003#64, 336,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]
def_b211_arm b211_arm_4, 0x8000000000000004#64, 312,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]
def_b211_arm b211_arm_5, 0x8000000000000005#64, 351,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr]
def_b211_arm b211_arm_6, 0x8000000000000006#64, 354,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 0x8000000000000006#64, .int .w64 (ab 0 + 0x1060#64), .int .w64 a7, .int .w64 dropPtr]
def_b211_arm b211_arm_8, 0x8000000000000008#64, 361,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr]
def_b211_arm b211_arm_9, 0x8000000000000009#64, 316,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]
def_b211_arm b211_arm_10, 0x800000000000000a#64, 358,
  [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr]

private theorem b211_arm_7 (dqJt : Dfrac) (v1W0 sretPtr dropCap x23 a4 chainCap a7 dropPtr : BitVec 64)
    (hidx : (if (v1W0 ^^^ 0x8000000000000000#64).ult 11#64 = true
             then v1W0 ^^^ 0x8000000000000000#64 else 7#64) = 7#64)
    (R : SepProp)
    (hk : (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 340, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr]) :
    (ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 211, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7, .int .w64 dropPtr] := by
  prog_steps 3
  rw [hidx]
  prog_steps 1
  exact hk

set_option hygiene false in
local macro "step_b211_arm" tagWord:term "," b211Arm:ident "," tailOff:term ","
    ownPred:term "," valTerm:term "," armThm:term : tactic =>
  `(tactic| (
    dsimp only [V1InnerWord0] at hw; subst hw
    refine Entails.trans (by sep_perm : _ ⊢ V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some $valTerm⟩ ∗ _) ?_
    dsimp only [V1StatePBOwn]; rw [hadd8]
    elim_ex tail; elim_pure htail
    refine Entails.trans (by sep_perm)
      ($b211Arm pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt
        sretPtr dropCap x23 a4 chainCap a7 dropPtr _ ?_)
    refine Entails.trans (by sep_perm)
      ($armThm pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ c bufPtr capS bs0 hcap hvf
        sretPtr dropCap dropPtr chainCap x23 a4 a7 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full $tagWord ∗
        $ownPred m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + $tailOff) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some $valTerm⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]; apply sepExists_pure_intro tail; exact htail
    refine apply_lhs (by sep_perm) hre ?_
    exact Entails.trans (by sep_perm) hk))

/-- `B211..B503`: dispatches `JT2` on `v1Word0` and appends `V1State.InnerState.encode v` into
`ab 0 + 0x590`, joining `B187` with `V1StatePBOwn` intact. -/
theorem b211_encode_v1_inner_ok (dqJt : Dfrac)
    (v : V1State.InnerState) (v1Word0 : BitVec 64) (hw : V1InnerWord0 v v1Word0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (V1State.InnerState.encode v).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 a4 a7 : BitVec 64) (R : SepProp)
    (hk : (VecCap (bs0 ++ V1State.InnerState.encode v) ∗
      V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
      ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢ Enc187) :
    (VecCap bs0 ∗ V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some v⟩ ∗
     ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 211, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1Word0,
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7, .int .w64 dropPtr] := by
  have hadd8 : ab 0 + 0x12e0#64 + 8#64 = ab 0 + 0x12e8#64 := by bv_omega
  cases v with
  | keysUnsampled c =>
    step_b211_arm 0x8000000000000000#64, b211_arm_0, 0x40#64, ChunkedKeysUnsampledPBOwn, (.keysUnsampled c), enc_arm_keysUnsampled
  | keysSampled c =>
    step_b211_arm 0x8000000000000001#64, b211_arm_1, 0xa8#64, ChunkedKeysSampledPBOwn, (.keysSampled c), enc_arm_keysSampled
  | headerSent c =>
    step_b211_arm 0x8000000000000002#64, b211_arm_2, 0xb8#64, ChunkedHeaderSentPBOwn, (.headerSent c), enc_arm_headerSent
  | ct1Received c =>
    step_b211_arm 0x8000000000000003#64, b211_arm_3, 0xa8#64, ChunkedCt1ReceivedPBOwn, (.ct1Received c), enc_arm_ct1Received
  | ekSentCt1Received c =>
    step_b211_arm 0x8000000000000004#64, b211_arm_4, 0x98#64, ChunkedEkSentCt1ReceivedPBOwn, (.ekSentCt1Received c), enc_arm_ekSentCt1Received
  | noHeaderReceived c =>
    step_b211_arm 0x8000000000000005#64, b211_arm_5, 0x68#64, ChunkedNoHeaderReceivedPBOwn, (.noHeaderReceived c), enc_arm_noHeaderReceived
  | headerReceived c =>
    dsimp only [V1InnerWord0] at hw; subst hw
    refine Entails.trans (by sep_perm : _ ⊢ V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.headerReceived c)⟩ ∗ _) ?_
    dsimp only [V1StatePBOwn]; rw [hadd8]
    elim_ex tail; elim_pure htail
    refine Entails.trans (by sep_perm)
      (b211_arm_6 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt
        sretPtr dropCap x23 a4 chainCap a7 dropPtr _ ?_)
    refine Entails.trans (by sep_perm)
      (enc_arm_headerReceived pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ c bufPtr capS bs0 hcap hvf
        sretPtr dropCap dropPtr chainCap x23 0x8000000000000006#64 a7 _ ?_)
    have hre : (ptsToU64 (ab 0 + 0x12e0#64) .full 0x8000000000000006#64 ∗
        ChunkedHeaderReceivedPBOwn m.Block (ab 0 + 0x12e8#64) .full c ∗
        ptsTo (ab 0 + 0x12e0#64 + 0x80#64) .full tail) ⊢
        V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full ⟨some (.headerReceived c)⟩ := by
      dsimp only [V1StatePBOwn]; rw [hadd8]; apply sepExists_pure_intro tail; exact htail
    refine apply_lhs (by sep_perm) hre ?_
    exact Entails.trans (by sep_perm) hk
  | ct1Sampled c =>
    dsimp only [V1StatePBOwn] at hk ⊢
    have hidx : (if (v1Word0 ^^^ 0x8000000000000000#64).ult 11#64 = true
        then v1Word0 ^^^ 0x8000000000000000#64 else 7#64) = 7#64 := by
      dsimp only [V1InnerWord0] at hw
      cases huc : c.uc with
      | none => rw [huc] at hw; rw [hw]; decide
      | some _ =>
        rw [huc] at hw; obtain ⟨cap0, hcap0, hw_eq⟩ := hw; rw [hw_eq]
        have hnotlt := xor_msb_ge_of_lt cap0 hcap0
        have hult : (BitVec.ofNat 64 cap0 ^^^ 0x8000000000000000#64).ult 11#64 = false := by
          rw [BitVec.ult_eq_decide]; exact decide_eq_false hnotlt
        rw [hult]; rfl
    refine Entails.trans (by sep_perm)
      (b211_arm_7 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt
        v1Word0 sretPtr dropCap x23 a4 chainCap a7 dropPtr hidx _ ?_)
    exact Entails.trans (by sep_perm)
      (enc_arm_ct1Sampled pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ c v1Word0 hw bufPtr capS bs0 hcap hvf
        sretPtr dropCap dropPtr chainCap x23 _ (Entails.trans (by sep_perm) hk))
  | ekReceivedCt1Sampled c =>
    step_b211_arm 0x8000000000000008#64, b211_arm_8, 0xc0#64, ChunkedEkReceivedCt1SampledPBOwn, (.ekReceivedCt1Sampled c), enc_arm_ekReceivedCt1Sampled
  | ct1Acknowledged c =>
    step_b211_arm 0x8000000000000009#64, b211_arm_9, 0xb0#64, ChunkedCt1AcknowledgedPBOwn, (.ct1Acknowledged c), enc_arm_ct1Acknowledged
  | ct2Sampled c =>
    step_b211_arm 0x800000000000000a#64, b211_arm_10, 0x78#64, ChunkedCt2SampledPBOwn, (.ct2Sampled c), enc_arm_ct2Sampled

end StateEncode2

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2
