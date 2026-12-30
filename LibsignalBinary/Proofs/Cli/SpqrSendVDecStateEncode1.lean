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
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2
import LibsignalBinary.Proofs.Common.FastSep

/-!
# V5 `spqr::send::<Coins>` Top-Level `PqRatchetState` Encoding (`B77..B89`, `B105..B186`) (`Cli.SpqrSendVDecStateEncode1`)

Proves the inlined `PqRatchetState::encode_to_vec` path (`B77..B89`, `B105..B186`) on `cliSpqrSendCoins_l2`:
- `VersionNegotiation`, `Chain`, and `V1State` length computation (`B77..B119`),
- `Vec::with_capacity` allocation via `sym 9`/`sym 10` or empty-vec path (`B120..B128`),
- `VersionNegotiation` encoding (`B126..B157`),
- `Chain` encoding including the `links : List ChainEpochPB` loop (`B158..B183`),
- `V1State` outer header + dispatch to `b211_encode_v1_inner_ok` / `B187` (`B184..B186`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  ptsTo_nil ptsTo_uninit_of_full bupd_frame_r bupd_mono
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem VersionNegotiationPB ChainPB ChainEpochPB EpochDirectionPB ChainParamsPB
  V1State PqRatchetState
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType encodeVarint encodeVarintAux encodeKey encodeUint64Field encodeInt32Field
  encodeBytesField encodeMessage encodeOptMessage encodeRepeatedMessage encodeState
)
open CryptoVerification.SpqrV1.ProtoRepr (
  varintLen u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen versionNegotiationPBEncodedLen
  versionNegotiationPBEncodedLen_eq_proto
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn OptChainParamsPBOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn ChainPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  nicheMinus2Word nicheMinus3Word V1StatePBOwn OptPqRatchetInnerPBOwn SpqrByteVecCapOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendVarint (
  prostEncodeVarintCapSpec uninit_split_at bv64_cap_ne_len
)
open LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase (
  VecCapFacts prostEncodedLenSpec prostMsgEncodeChainParamsCapSpec prostMsgEncodeDynTagCapSpec
  spqrByteVecCapOwn_drop_pure spqrByteVecCapOwn_close_byte spqrByteVecCapOwn_close_slice
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge (
  optMsgFieldLen optVersionNegotiationPBFieldEncodedLen optChainPBFieldEncodedLen
  optPqRatchetInnerFieldEncodedLen
  pqRatchetStateEncodedLen_eq_encodeState_length pqRatchetState_subbounds_of_lt
  optVersionNegotiationPBFieldEncodedLen_eq_proto optChainPBFieldEncodedLen_eq_proto
  optPqRatchetInnerFieldEncodedLen_eq_proto chainPB_encodedLen_eq_encode_length
  u32_field_nonzero u32_maxjump_nonzero
  i32_field_zero i32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq cmn_one_ofNat_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  cliSpqrSendEnvCtx pack_spqrByteVecOwn
  listAt regsOfGpr frame_pure_pre
  call_gpr1 call_void ptsTo_split2 ptsToUninit_split2 ptsToU32_to_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2 (
  V1InnerWord0 encodeVarint_length_eq encodeMessage_length
  encodeBytesField_eq_of_ne_zero encodeBytesField_eq_nil_of_zero
  v5_bvClz_eq_countLeadingZeros v5_hw_clz_lsr6_eq_varintLen v5_hw_clz_wrap_eq
  uaddOverflow_ofNat_false wrap_ule_varintLen_false wrap_ugt_varintLen_true
  spqrByteVecOwn_unfold varintLen_ge_one varintLen_le_ten
  byteVec_peek_cap peek_cap_frame sepExists_pure_intro optNiche_pack
  b211_encode_v1_inner_ok
)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Pure Protobuf & Memory Peek Helpers -/

private theorem tag_varint_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 0#32).zeroExtend 64 < 128#64 := by
  rw [BitVec.or_zero]; bv_omega

private theorem encodeUint64Field_nil {tag : BitVec 32} {v : BitVec 64} (hz : (v == 0#64) = true) :
    encodeUint64Field tag v = [] := by simp [encodeUint64Field, hz]

private theorem encodeUint64Field_ne {tag : BitVec 32} {v : BitVec 64}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (v == 0#64) = false) :
    encodeUint64Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint v := by
  unfold encodeUint64Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, tag_varint_lt_128 ht]
  rw [show (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 by bv_omega]

private theorem trunc32_sext64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

private theorem i32_field_zero_v5 {v : BitVec 32} (h : (v == 0#32) = true) :
    BitVec.ofNat 64 (i32VarintFieldEncodedLen v) = 0#64 :=
  i32_field_zero (by rwa [trunc32_sext64])

private theorem i32_field_nonzero_v5 {v : BitVec 32} (h : (v == 0#32) = false) :
    ((BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) +
      (BitVec.ofNat 64 (Arm64.countLeadingZeros (v.signExtend 64 ||| 1#64)) ^^^ 63#64) <<< 3 + 73#64) >>> 6 + 1#64 =
      BitVec.ofNat 64 (i32VarintFieldEncodedLen v) :=
  i32_field_nonzero (by rwa [trunc32_sext64])

private theorem encodeInt32Field_nil {tag : BitVec 32} {v : BitVec 32}
    (hz : (v == 0#32) = true) :
    encodeInt32Field tag v = [] := by simp [encodeInt32Field, hz]

private theorem encodeInt32Field_ne {tag : BitVec 32} {v : BitVec 32}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16)
    (hne : (v == 0#32) = false) :
    encodeInt32Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint (v.signExtend 64) := by
  unfold encodeInt32Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, tag_varint_lt_128 ht]
  rw [show (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 by bv_omega]

private theorem bv64_and_msb_zero {x : BitVec 64} (h : x.toNat < 2 ^ 63) :
    x &&& 0x8000000000000000#64 = 0#64 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_and, BitVec.getElem_zero]
  by_cases h63 : i = 63
  · subst h63
    have hmsb : x[63] = false := by
      have := BitVec.msb_eq_decide x
      rw [BitVec.msb_eq_getLsbD_last] at this
      change x.getLsbD 63 = decide (2 ^ 63 ≤ x.toNat) at this
      rw [BitVec.getLsbD_eq_getElem (by omega)] at this
      rw [this]; exact decide_eq_false (by omega)
    simp [hmsb]
  · have hmask : (0x8000000000000000#64 : BitVec 64)[i] = false := by
      have hi' : i < 63 := by omega
      revert i hi hi'; decide
    simp [hmask]

private theorem wpBlockTerm_args_congr {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : ProofLib.V4.V4Fn}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {P : SepProp} {blkId : ProofLib.V4.BlockId} {args1 args2 : List Val}
    (h : P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args2)
    (hArgs : args1 = args2) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args1 := by
  subst hArgs; exact h

private theorem encodeRepeatedMessage_nil {M : Type} (enc : M → List (BitVec 8)) (tag : BitVec 32) :
    encodeRepeatedMessage enc tag [] = [] := rfl

private theorem encodeRepeatedMessage_cons {M : Type} (enc : M → List (BitVec 8)) (tag : BitVec 32)
    (m : M) (ms : List M) :
    encodeRepeatedMessage enc tag (m :: ms) = encodeMessage enc tag m ++ encodeRepeatedMessage enc tag ms := by
  simp [encodeRepeatedMessage]

private theorem epochDir_peek_cap (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (ed : EpochDirectionPB) :
    EpochDirectionPBOwn block ptr .full ed ⊢
      ∃ₛ cap : Nat, ∃ₛ rest : SepProp,
        ⌜cap < 2 ^ 63⌝ ∗ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ∗
        ⌜(ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ rest ⊢ EpochDirectionPBOwn block ptr .full ed)⌝ := by
  conv_lhs => unfold EpochDirectionPBOwn
  exact sepExists_elim fun pad => pure_sepConj_elim_left fun hbd =>
    peek_cap_frame (byteVec_peek_cap block ptr ed.next)
      (by unfold EpochDirectionPBOwn; apply sepExists_pure_intro pad; exact hbd)

private abbrev InnerWord0Pred (opt : Option PqRatchetState.Inner) (w : BitVec 64) : Prop :=
  (opt = none → w = nicheMinus3Word) ∧
  (∀ pb : V1State, opt = some (.v1 pb) →
    w + 3#64 ≠ 0#64 ∧
    (pb.innerState = none → w = nicheMinus2Word) ∧
    (∀ is : V1State.InnerState, pb.innerState = some is → w + 2#64 ≠ 0#64 ∧ V1InnerWord0 is w))

private theorem peek_inner_intro (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option PqRatchetState.Inner) (w : BitVec 64) (rest : SepProp)
    (hp : InnerWord0Pred opt w)
    (hback : (ptsToU64 ptr .full w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block ptr .full opt) :
    (ptsToU64 ptr .full w ∗ rest) ⊢
      ∃ₛ w' : BitVec 64, ∃ₛ r' : SepProp,
        ⌜InnerWord0Pred opt w'⌝ ∗ ptsToU64 ptr .full w' ∗ r' ∗
        ⌜(ptsToU64 ptr .full w' ∗ r' ⊢ OptPqRatchetInnerPBOwn block ptr .full opt)⌝ := by
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine Entails.trans ?_ (sepExists_intro _ rest)
  exact pure_sepConj_intro_left hp (Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm))

private theorem peek_tagged_v1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : V1State) (is : V1State.InnerState) (w : BitVec 64) (rest : SepProp)
    (his : pb.innerState = some is) (hw3 : w + 3#64 ≠ 0#64) (hw2 : w + 2#64 ≠ 0#64)
    (hw0 : V1InnerWord0 is w)
    (hback : (ptsToU64 ptr .full w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb))) :
    (ptsToU64 ptr .full w ∗ rest) ⊢
      ∃ₛ w' : BitVec 64, ∃ₛ r' : SepProp,
        ⌜InnerWord0Pred (some (.v1 pb)) w'⌝ ∗ ptsToU64 ptr .full w' ∗ r' ∗
        ⌜(ptsToU64 ptr .full w' ∗ r' ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)))⌝ :=
  peek_inner_intro block ptr (some (.v1 pb)) w rest ⟨by simp, fun pb' h => by
    injection h with h1; injection h1 with h2; subst h2
    refine ⟨hw3, (fun h3 => by rw [his] at h3; cases h3), fun is' h3 => ?_⟩
    rw [his] at h3; injection h3 with h4; subst h4; exact ⟨hw2, hw0⟩⟩ hback

/-- Peek the leading 64-bit discriminant word of `OptPqRatchetInnerPBOwn` at `ptr`. -/
private theorem optPqRatchetInner_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option PqRatchetState.Inner) :
    OptPqRatchetInnerPBOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜InnerWord0Pred opt w⌝ ∗ ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptPqRatchetInnerPBOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    conv_lhs => dsimp only [OptPqRatchetInnerPBOwn]
    exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
      peek_inner_intro block ptr none nicheMinus3Word _ ⟨fun _ => rfl, fun _ h => by cases h⟩ (optNiche_pack ht)
  | some inn =>
    cases inn with
    | v1 pb =>
      conv_lhs => dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
      cases his : pb.innerState with
      | none =>
        refine sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
          peek_inner_intro block ptr (some (.v1 pb)) nicheMinus2Word _ ⟨by simp, fun pb' h => ?_⟩ ?_
        · injection h with h1; injection h1 with h2; subst h2
          exact ⟨by decide, fun _ => rfl, fun _ h3 => by rw [his] at h3; cases h3⟩
        · dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]; exact optNiche_pack ht
      | some is =>
        cases is with
        | ct1Sampled v =>
          conv_lhs => dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]
          apply pure_sepConj_elim_left; intro hbd
          cases huc : v.uc with
          | none =>
            conv_lhs => dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn]
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro tailU
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro htU
            set rest := ptsTo (ptr + 8#64) .full tailU ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk
            refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢ ptsToU64 ptr .full vecNoneNicheWord ∗ rest)
              (peek_tagged_v1 block ptr pb (.ct1Sampled v) vecNoneNicheWord rest his
                (by decide) (by decide) (by dsimp only [V1InnerWord0]; rw [huc]) ?_)
            dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
            dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
            refine pure_sepConj_intro_left hbd ?_
            have hU : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tailU) ⊢
                SpqrSendOwn.OptUnchunkedCt1SentPBOwn block ptr .full none := optNiche_pack htU
            dsimp only [rest]; sep_rw [hU]; sep_perm
          | some u =>
            conv_lhs => dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbu
            have hpeek := peek_cap_frame (ptr := ptr) (Q := OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)))
              (tail := (SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗
                SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk)
              (byteVec_peek_cap block ptr u.hdr) (by
                dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
                dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
                dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
                refine pure_sepConj_intro_left hbd ?_
                have hU : (SpqrByteVecOwn block ptr .full u.hdr ∗ SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                    SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                    SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                    ptsToU64 (ptr + 0x78#64) .full u.epoch) ⊢
                    (⌜ptr.toNat + 0x80 ≤ 2 ^ 64⌝ ∗ SpqrByteVecOwn block ptr .full u.hdr ∗
                     SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                     SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                     SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                     ptsToU64 (ptr + 0x78#64) .full u.epoch) := pure_sepConj_intro_left hbu Entails.rfl
                sep_rw [hU]; sep_perm)
            refine Entails.trans (Entails.trans (by sep_perm) hpeek) ?_
            refine sepExists_elim fun capU => sepExists_elim fun rest => pure_sepConj_elim_left fun hcapU => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              ⌜ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ rest ⊢
                OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb))⌝ ∗
              (ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ rest)) ?_
            exact pure_sepConj_elim_left fun hback =>
              peek_tagged_v1 block ptr pb (.ct1Sampled v) (BitVec.ofNat 64 capU) rest his
                (by bv_omega) (by bv_omega) (by dsimp only [V1InnerWord0]; rw [huc]; exact ⟨capU, hcapU, rfl⟩) hback
        | keysUnsampled v | keysSampled v | headerSent v | ct1Received v | ekSentCt1Received v
        | noHeaderReceived v | headerReceived v | ekReceivedCt1Sampled v | ct1Acknowledged v | ct2Sampled v =>
          exact sepExists_elim fun tail => pure_sepConj_elim_left fun ht =>
            peek_tagged_v1 block ptr pb _ _ _ his (by decide) (by decide) rfl
              (by dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]; apply sepExists_pure_intro tail; exact ht)

private theorem vecHdr_alloc_to_capOwn (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (hvf : VecCapFacts vecPtr bufPtr cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗ ptsToUninit bufPtr cap) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap [] := by
  unfold SpqrByteVecCapOwn
  refine pure_sepConj_intro_left ⟨hvf.1, Nat.zero_le _, hvf.2.1, hvf.2.2.1, hvf.2.2.2⟩ ?_
  simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
  by_cases hc : cap = 0
  · subst hc; simp only [ite_true]
    sep_rw [show ptsToUninit bufPtr 0 ⊢ emp by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl]; sep_perm
  · simp only [hc, ite_false]
    sep_rw [show emp ⊢ ptsTo bufPtr .full ([] : List (BitVec 8)) by rw [ptsTo_nil]; exact Entails.rfl]; sep_perm

private theorem w128_0_1_to_u64_pair (p : BitVec 64) (hbd : p.toNat + 16 ≤ 2 ^ 64) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128)) ⊢
      ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full 1#64 := by
  have hlen : (Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128)).length = 16 := rfl
  have hsp := ptsTo_split2 p (Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128)) 8 8 hlen hbd
  rw [hsp]
  have hlo : (Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128)).take 8 =
      leBytes64 0#64 := rfl
  have hhi : (Val.encodeLE .w128 (.v128 0x00000000000000010000000000000000#128)).drop 8 =
      leBytes64 1#64 := rfl
  rw [hlo, hhi]; exact Entails.rfl

private theorem pack_vn_pb_at_1260 (block : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (vn : VersionNegotiationPB) (capA : Nat) (ptrA : BitVec 64) (padV : List (BitVec 8))
    (hbdV : (ab0 + 0x1260#64).toNat + 0x30 ≤ 2 ^ 64 ∧ padV.length = 4)
    (hcA : (ab0 + 0x1260#64).toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ capA ∧ capA < 2 ^ 63 ∧
      ptrA ≠ 0#64 ∧ ptrA.toNat + capA ≤ 2 ^ 64) :
    (ptsToU64 (ab0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (ab0 + 0x1268#64) .full ptrA ∗
     ptsToU64 (ab0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
     (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
       ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ block ptrA capA) ∗
     OptChainParamsPBOwn (ab0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab0 + 0x1284#64) .full vn.direction ∗
     ptsToU32 (ab0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab0 + 0x128c#64) .full padV) ⊢
    VersionNegotiationPBOwn block (ab0 + 0x1260#64) .full vn := by
  dsimp only [VersionNegotiationPBOwn]
  rw [show ab0 + 0x1260#64 + 0x18#64 = ab0 + 0x1278#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x24#64 = ab0 + 0x1284#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x28#64 = ab0 + 0x1288#64 by bv_omega,
      show ab0 + 0x1260#64 + 0x2c#64 = ab0 + 0x128c#64 by bv_omega]
  refine Entails.trans ?_ (sepExists_intro _ padV); refine pure_sepConj_intro_left hbdV ?_
  have hA := pack_spqrByteVecOwn block (ab0 + 0x1260#64) ptrA capA vn.authKey hcA
  rw [show ab0 + 0x1260#64 + 8#64 = ab0 + 0x1268#64 by bv_omega,
      show ab0 + 0x1260#64 + 16#64 = ab0 + 0x1270#64 by bv_omega] at hA
  sep_rw [hA]; sep_perm

private theorem mul112_ne_112 (n : Nat) (hn : 2 ≤ n) (hlt : n * 112 < 2 ^ 63)
    (h : (BitVec.ofNat 64 (n * 112) == 112#64) = true) : False := by
  have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  have hlt64 : n * 112 < 2 ^ 64 := lt_trans hlt (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, show (112#64 : BitVec 64).toNat = 112 from rfl] at h1; omega

/-- Shared pure equality for `VersionNegotiationPB`'s inlined 4-field length calculation (`B77..B110` & `B126..B146`). -/
private theorem vn_encodedLen_split (vn : VersionNegotiationPB) :
    versionNegotiationPBEncodedLen vn =
      bytesFieldEncodedLen vn.authKey + i32VarintFieldEncodedLen vn.direction +
      i32VarintFieldEncodedLen vn.minVersion +
      match vn.chainParams with
      | none => 0
      | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by
  unfold versionNegotiationPBEncodedLen CryptoVerification.SpqrV1.ProtoRepr.optChainParamsPBFieldEncodedLen
  cases vn.chainParams with
  | none => simp
  | some p =>
    dsimp only [CryptoVerification.SpqrV1.ProtoRepr.chainParamsPBEncodedLen]
    have h1 := CryptoVerification.SpqrV1.ProtoRepr.u32VarintFieldEncodedLen_le_six p.maxJump
    have h2 := CryptoVerification.SpqrV1.ProtoRepr.u32VarintFieldEncodedLen_le_six p.maxOooKeys
    have hv1 : varintLen (BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys)) = 1 := by
      unfold varintLen
      have hclz : ((BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys) ||| 1#64).clz ^^^ 63#64).toNat < 7 :=
        (by decide : ∀ n : Nat, n < 128 → ((BitVec.ofNat 64 n ||| 1#64).clz ^^^ 63#64).toNat < 7) _ (by omega)
      omega
    rw [hv1]; omega

private theorem wp_if_split {P Q1 Q2 : SepProp} {c : Bool}
    (ht : c = true → P ⊢ Q1) (hf : c = false → P ⊢ Q2) :
    P ⊢ (if c = true then Q1 else Q2) := by
  cases hc : c with
  | true => simpa using ht hc
  | false => simpa using hf hc

private theorem apply_lhs {P A B Frame Q : SepProp}
    (hSplit : P ⊢ A ∗ Frame) (hStep : A ⊢ B) (hCont : (B ∗ Frame) ⊢ Q) : P ⊢ Q :=
  Entails.trans hSplit (Entails.trans (sepConj_mono hStep Entails.rfl) hCont)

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

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); (try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

/-! ## 2. Local Macros & Stage 3: `V1State` Outer Header (`B184..B186`) -/

section StateEncode1

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
  (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
  (retQ tailQ : List Val → SepProp)

local macro "spqrWP" b:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
    (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem)
    cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) $b $args)

set_option hygiene false in
local macro "VecCap" bs:term:max : term =>
  `(SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS $bs)

set_option hygiene false in
local macro "Enc187" : term =>
  `(spqrWP 187, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr])

set_option hygiene false in
local macro "StateEncodeCont" : term =>
  `(∀ (bufPtr : BitVec 64) (capS : Nat),
      (capS = (encodeState st).length ∧
       (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState st) ∗
       (if capS = 0 then emp else m.Block bufPtr capS) ∗
       m.Heap (pa - (if capS = 0 then 0 else mallocPhysCost capS))
              (sa - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢ Enc187)

local macro "enc1_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs
      (by (try simp only [List.length_append, List.length_singleton]); omega)]
    sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS
      (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    prog_steps_block
    refine wp_if_split (fun hcap_eq => ?_) (fun _ => ?_)
    · exfalso; exact bv64_cap_ne_len
        (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq))

set_option hygiene false in
local macro "enc1_len_varint_step" curBs:term "," tagByte:term "," slot:term "," ownPred:term ","
    val:term "," encLen:term "," stk:term "," outBs:ident "," hpush:term "," hfit:term ","
    hcapV:term "," body:tactic : tactic =>
  `(tactic| (
    enc1_open_push bufPtr capS hvf $curBs
    · prog_steps 12
      refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte $curBs $tagByte hvf $hpush) ?_
      apply call_gpr1 (xs := [$slot])
        (abi := prostEncodedLenSpec $slot ($ownPred m.Block $slot .full $val) ($encLen $val) $stk)
      · dsimp only [prostEncodedLenSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, $hfit⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨$slot, .full, $val, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
          List.getD_cons_succ, List.getD_cons_zero]
        try rfl
        try (congr 1; congr 1; bv_omega)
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

local macro "enc1_step_varint" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," encVal:term "," nilLem:ident "," neLem:ident ","
    enterTac:tactic "," htot:term "," hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; have htot' := $htot
    $enterTac; refine wp_if_split (fun hv0 => ?_) (fun hv0 => ?_)
    · try rw [trunc32_sext64] at hv0
      have hf : $fldVar = [] := $nilLem hv0
      rw [hf, List.append_nil] at hk'; exact Entails.trans (by sep_perm) hk'
    · try rw [trunc32_sext64] at hv0
      have hf : $fldVar = [$tagByte] ++ encodeVarint $encVal := $neLem (by decide) hv0
      have hf_len : ($fldVar).length = 1 + (encodeVarint $encVal).length := by rw [hf]; simp; omega
      set bsCur := $curBs
      have hbsCur_len : bsCur.length + ($fldVar).length ≤ $capS := by
        simp only [bsCur, List.length_append] at htot' ⊢; omega
      enc1_open_push $bufPtr $capS $hvf bsCur
      · prog_steps 12
        refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bsCur $tagByte $hvf (by omega)) ?_
        apply call_gpr1 (xs := [$encVal, ab 0 + 0x590#64])
          (abi := prostEncodeVarintCapSpec $encVal (ab 0 + 0x590#64) $bufPtr $capS (bsCur ++ [$tagByte]))
        · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
          exact frame_pure_pre ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨$encVal, ab 0 + 0x590#64, $bufPtr, $capS, bsCur ++ [$tagByte], rfl⟩
        · rfl
        · intro _; dsimp only [prostEncodeVarintCapSpec]; prog_steps 2; rw [hf] at hk'
          exact Entails.trans (by simp only [bsCur, List.append_assoc]; sep_perm) hk'))

local macro "enc1_step_u64" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," val:term "," htot:term "," hkNext:term : tactic =>
  `(tactic| enc1_step_varint $bufPtr $capS $hvf $curBs, $tagByte, $fldVar, $val,
      encodeUint64Field_nil, encodeUint64Field_ne, (prog_steps 8), $htot, $hkNext)

local macro "enc1_step_i32" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," val:term "," htot:term "," hkNext:term : tactic =>
  `(tactic| enc1_step_varint $bufPtr $capS $hvf $curBs, $tagByte, $fldVar, (($val).signExtend 64),
      encodeInt32Field_nil, encodeInt32Field_ne, skip, $htot, $hkNext)

local macro "enc1_step_i32_len" hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; prog_steps_block; refine wp_if_split (fun hv0 => ?_) (fun hv0 => ?_)
    · prog_steps_block
      rw [i32_field_zero_v5 hv0] at hk'; exact Entails.trans (by sep_perm) hk'
    · prog_steps_block
      rw [v5_bvClz_eq_countLeadingZeros, i32_field_nonzero_v5 hv0]
      exact Entails.trans (by sep_perm) hk'))

local macro "enc1_step_bytes_body" bufPtr:ident capS:ident hvf:ident curBs:term ","
    tagByte:term "," fldVar:term "," xs:term "," htot:term "," capX:term "," ptrX:term "," hbz:term ","
    preCloseTac:tactic "," postTac:tactic "," hkNext:term : tactic =>
  `(tactic| (
    have hk' := $hkNext; have htot' := $htot; have hbz' := $hbz
    have hnz : ($xs).length ≠ 0 := by intro h; rw [h] at hbz'; simp at hbz'
    have hcapX_nz : $capX ≠ 0 := by omega
    simp only [hcapX_nz, ite_false] at hk' ⊢
    have hf : $fldVar = [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length) ++ $xs :=
      encodeBytesField_eq_of_ne_zero (by decide) hbz'
    have hf_len : ($fldVar).length = 1 + (encodeVarint (BitVec.ofNat 64 ($xs).length)).length + ($xs).length := by
      rw [hf]; simp [List.length_append]; omega
    set bsCur := $curBs
    have hbsCur_len : bsCur.length + ($fldVar).length ≤ $capS := by
      simp only [bsCur, List.length_append] at htot' ⊢; omega
    enc1_open_push $bufPtr $capS $hvf bsCur
    · prog_steps 12
      refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_byte bsCur $tagByte $hvf (by omega)) ?_
      apply call_gpr1 (xs := [BitVec.ofNat 64 ($xs).length, ab 0 + 0x590#64])
        (abi := prostEncodeVarintCapSpec (BitVec.ofNat 64 ($xs).length) (ab 0 + 0x590#64) $bufPtr $capS (bsCur ++ [$tagByte]))
      · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨BitVec.ofNat 64 ($xs).length, ab 0 + 0x590#64, $bufPtr, $capS, bsCur ++ [$tagByte], rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
          List.getD_cons_succ, List.getD_cons_zero, BitVec.zero_or]
      · intro _; dsimp only [prostEncodeVarintCapSpec]
        sep_rw [spqrByteVecCapOwn_drop_pure $capS
          (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) (by omega)]
        prog_steps 12; refine wp_if_split (fun hhi => ?_) (fun _ => ?_)
        · exfalso
          have hlen_t : (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length + ($xs).length ≤ $capS := by
            simp only [List.length_append, List.length_singleton]; omega
          simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi
          have := ($hvf).2.1; omega
        · sep_rw [uninit_split_at $bufPtr
            (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length
            ($xs).length $capS (by simp only [List.length_append, List.length_singleton]; omega) ($hvf).2.2.2]
          have hlen_bv : (BitVec.ofNat 64 ($xs).length).toNat = ($xs).length := by rw [BitVec.toNat_ofNat]; omega
          prog_steps 12
          apply call_gpr1 (xs := [$bufPtr + BitVec.ofNat 64 (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)).length,
              $ptrX, BitVec.ofNat 64 ($xs).length])
            (abi := memcpyUninitSpec .full $xs)
          · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
            rw [hlen_bv]
            exact frame_pure_pre ⟨rfl, by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              simp only [List.length_append, List.length_singleton]; have := ($hvf).2.1; have := ($hvf).2.2.2; omega,
              by omega⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨.full, $xs, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
              List.getD_cons_succ, List.getD_cons_zero, BitVec.zero_or]
          · intro _; dsimp only [memcpyUninitSpec, regsOfGpr, listAt]; ($preCloseTac:tactic)
            refine apply_lhs (by sep_perm) (spqrByteVecCapOwn_close_slice
              (bsCur ++ [$tagByte] ++ encodeVarint (BitVec.ofNat 64 ($xs).length)) $xs
              (by omega) $hvf (by simp only [List.length_append, List.length_singleton]; omega)) ?_
            $postTac; rw [hf] at hk'
            first
              | exact Entails.trans (by simp only [bsCur, List.append_assoc]; sep_perm) hk'
              | (prog_steps 4; exact Entails.trans (by simp only [bsCur, List.append_assoc]; sep_perm) hk')))

set_option hygiene false in
local macro "enc1_step_opt_chain_params" opt:term "," slot:term "," pOff1:term "," pOff2:term ","
    tagLit:term "," curBs:term "," targetBs:term "," fldVar:term "," htot:term ","
    nonePreTac:tactic "," nonePackTac:tactic "," somePreTac:tactic "," heqNone:tactic "," heqSome:tactic ","
    hpack:ident "," hkFinal:term : tactic =>
  `(tactic| (
    cases hp : $opt:term with
    | none =>
      ($nonePreTac:tactic); try simp only [↓reduceIte]
      ($nonePackTac:tactic); rw [hp] at $hpack:ident; refine apply_lhs (by sep_perm) $hpack ?_
      rw [show $curBs = $targetBs by ($heqNone:tactic)]
      exact Entails.trans (by sep_perm) $hkFinal
    | some p =>
      ($somePreTac:tactic)
      refine Entails.trans (by sep_perm : _ ⊢ OptChainParamsPBOwn $slot .full (some p) ∗ _) ?_
      dsimp only [OptChainParamsPBOwn]; elim_pure hbp
      have hp1 : $slot + 4#64 = $pOff1 := by bv_omega
      have hp2 : $slot + 8#64 = $pOff2 := by bv_omega
      rw [hp1, hp2]; prog_steps_block; try simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block
      apply call_gpr1 (xs := [($tagLit : BitVec 32).zeroExtend 64,
          p.maxJump.zeroExtend 64, p.maxOooKeys.zeroExtend 64, ab 0 + 0x590#64])
        (abi := prostMsgEncodeChainParamsCapSpec $tagLit p (ab 0 + 0x590#64) bufPtr capS $curBs)
      · dsimp only [prostMsgEncodeChainParamsCapSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨by simp, by simp, by simp, rfl, by decide, by decide, by
          simp only [$fldVar:term, hp, encodeOptMessage, List.length_append] at $htot ⊢; omega⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨$tagLit, p, ab 0 + 0x590#64, bufPtr, capS, $curBs, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
          List.getD_cons_succ, List.getD_cons_zero]; try rfl
      · intro _; dsimp only [prostMsgEncodeChainParamsCapSpec]; prog_steps 2
        have hreP : (ptsToU32 $slot .full 1#32 ∗ ptsToU32 $pOff1 .full p.maxJump ∗
            ptsToU32 $pOff2 .full p.maxOooKeys) ⊢ OptChainParamsPBOwn $slot .full (some p) := by
          dsimp only [OptChainParamsPBOwn]; rw [hp1, hp2]; exact pure_sepConj_intro_left hbp Entails.rfl
        refine apply_lhs (by sep_perm) hreP ?_
        rw [hp] at $hpack:ident; refine apply_lhs (by sep_perm) $hpack ?_
        rw [show $curBs ++ encodeMessage ChainParamsPB.encodeRaw $tagLit p = $targetBs by ($heqSome:tactic)]
        exact Entails.trans (by sep_perm) $hkFinal))

set_option hygiene false in
local macro "enc1_open_vn_pb" : tactic =>
  `(tactic| (
    refine Entails.trans (by sep_perm : _ ⊢ VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗ _) ?_
    dsimp only [VersionNegotiationPBOwn]; elim_ex padV; elim_pure hbdV
    rw [show ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1278#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x24#64 = ab 0 + 0x1284#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 by bv_omega,
        show ab 0 + 0x1260#64 + 0x2c#64 = ab 0 + 0x128c#64 by bv_omega]
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
    elim_ex capA; elim_ex ptrA; elim_pure hcA
    rw [show ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 by bv_omega,
        show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by bv_omega]
    have hpackV := pack_vn_pb_at_1260 m.Block (ab 0) vn capA ptrA padV hbdV hcA))

set_option hygiene false in
local macro "enc1_vn_chainParams_len" bidMid:term "," argsMid:term "," preMid:term ","
    hkNext:ident "," noneRw:tactic "," someRw:tactic : tactic =>
  `(tactic| (
    cases hp : vn.chainParams with
    | none =>
      ($noneRw:tactic)
      refine Entails.trans (by sep_perm : _ ⊢ OptChainParamsPBOwn (ab 0 + 0x1278#64) .full none ∗ _) ?_
      dsimp only [OptChainParamsPBOwn]; elim_ex tailP; elim_pure htailP
      prog_steps_block; try simp only [↓reduceIte]
      prog_steps_block
      have hreP : (ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tailP) ⊢
          OptChainParamsPBOwn (ab 0 + 0x1278#64) .full none := by
        unfold OptChainParamsPBOwn; apply sepExists_pure_intro tailP; exact htailP
      refine apply_lhs (by sep_perm) hreP ?_; exact Entails.trans (by sep_perm) $hkNext
    | some p =>
      have hlP : lP = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by simp [lP, hp]
      ($someRw:tactic)
      refine Entails.trans (by sep_perm : _ ⊢ OptChainParamsPBOwn (ab 0 + 0x1278#64) .full (some p) ∗ _) ?_
      dsimp only [OptChainParamsPBOwn] at $hkNext:ident ⊢; elim_pure hbp
      rw [show ab 0 + 0x1278#64 + 4#64 = ab 0 + 0x127c#64 by bv_omega,
          show ab 0 + 0x1278#64 + 8#64 = ab 0 + 0x1280#64 by bv_omega] at $hkNext:ident ⊢
      have hreB : (ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
          ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) ⊢
          (⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗
           ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗ ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) :=
        pure_sepConj_intro_left hbp Entails.rfl
      have hkMid : ($preMid) ⊢ spqrWP $bidMid, $argsMid := by
        prog_steps_block
        try rw [show BitVec.truncate 32 (p.maxOooKeys.zeroExtend 64) = p.maxOooKeys by bv_omega]
        refine wp_if_split (fun hmo0 => ?_) (fun hmo0 => ?_)
        · have hu : u32VarintFieldEncodedLen p.maxOooKeys = 0 := by simp [u32VarintFieldEncodedLen, beq_iff_eq.mp hmo0]
          prog_steps_block; prog_steps_block
          refine apply_lhs (by sep_perm) hreB ?_
          exact wpBlockTerm_args_congr (Entails.trans (by sep_perm) $hkNext) (by
            simp only [List.cons.injEq, Val.int.injEq, true_and, and_true]
            try rw [BitVec.add_zero]
            rw [show 2 + u32VarintFieldEncodedLen p.maxJump = lP by omega])
        · prog_steps_block; rw [v5_bvClz_eq_countLeadingZeros, u32_field_nonzero hmo0]
          prog_steps_block
          try rw [ofNat_add_comm_eq]
          try rw [← BitVec.ofNat_add]
          rw [← hlP]
          refine apply_lhs (by sep_perm) hreB ?_; exact Entails.trans (by sep_perm) $hkNext
      prog_steps_block; try simp only [Bool.false_eq_true, ↓reduceIte]
      prog_steps_block; refine wp_if_split (fun hmj0 => ?_) (fun hmj0 => ?_)
      · have hu : u32VarintFieldEncodedLen p.maxJump = 0 := by simp [u32VarintFieldEncodedLen, beq_iff_eq.mp hmj0]
        prog_steps_block; rw [hu] at hkMid; exact Entails.trans (by sep_perm) hkMid
      · prog_steps_block; rw [v5_bvClz_eq_countLeadingZeros, u32_maxjump_nonzero hmj0]
        exact Entails.trans (by sep_perm) hkMid))

/-- `B184..B186`: encodes `st.inner : Option PqRatchetState.Inner` (tag 3 = `0x1a`), dispatching `B211`. -/
private theorem b184_encode_v1_ok (dqJt : Dfrac)
    (inn : Option PqRatchetState.Inner) (v1W0 : BitVec 64) (hw : InnerWord0Pred inn v1W0)
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (match inn with | none => [] | some i => PqRatchetState.Inner.encode i).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 a4 a7 : BitVec 64) (R : SepProp)
    (hk : (VecCap (bs0 ++ match inn with | none => [] | some i => PqRatchetState.Inner.encode i) ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢ Enc187) :
    (VecCap bs0 ∗ OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
     ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 184, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7, .int .w64 dropPtr] := by
  cases inn with
  | none =>
    rw [hw.1 rfl]; prog_steps 6; refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · simp only [List.append_nil] at hk; exact Entails.trans (by sep_perm) hk
    · exfalso; simp [nicheMinus3Word] at hbr
  | some i =>
    cases i with
    | v1 pb =>
      dsimp only at hcap; obtain ⟨hne3, hnone2, hsome2⟩ := hw.2 pb rfl
      have hlen_v1 : (PqRatchetState.Inner.encode (.v1 pb)).length =
          1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
        dsimp only [PqRatchetState.Inner.encode, V1State.encodedLen]
        exact encodeMessage_length V1State.encodeRaw 3#32 (by decide) pb
      prog_steps 6; refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
      · exfalso; exact hne3 (beq_iff_eq.mp hbr)
      · dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
        enc1_len_varint_step bs0, 0x1a#8, (ab 0 + 0x12e0#64), V1StatePBOwn, pb, V1State.encodedLen, 80, bs1,
          (by omega), (by have := hvf.2.1; omega),
          (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega), (
          have hbs1_len : bs1.length + (V1State.encodeRaw pb).length ≤ capS := by
            simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
            dsimp only [V1State.encodedLen] at hlen_v1 ⊢; omega
          prog_steps 6; refine wp_if_split (fun hne2 => ?_) (fun hne2 => ?_)
          · cases his : pb.innerState with
            | none => exfalso; rw [hnone2 his] at hne2; simp [nicheMinus2Word] at hne2
            | some is =>
              obtain ⟨_, hwis⟩ := hsome2 is his
              have hpb_eq : pb = ⟨some is⟩ := by cases pb; simp_all
              rw [hpb_eq] at hk ⊢
              refine Entails.trans (by sep_perm)
                (b211_encode_v1_inner_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                  dqJt is v1W0 hwis bufPtr capS bs1 (by rw [hpb_eq] at hbs1_len; exact hbs1_len) hvf
                  sretPtr dropCap dropPtr chainCap x23 a4 a7 _ ?_)
              have heq : bs1 ++ V1State.InnerState.encode is = bs0 ++ PqRatchetState.Inner.encode (.v1 ⟨some is⟩) := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                  V1State.encodeRaw, hpb_eq, List.append_assoc]
              rw [heq]; exact Entails.trans (by sep_perm) hk
          · cases his : pb.innerState with
            | some is =>
              exfalso; exact (hsome2 is his).1 (beq_iff_eq.mp (by cases h : (v1W0 + 2#64 == 0#64) <;> simp_all))
            | none =>
              have heq : bs1 = bs0 ++ PqRatchetState.Inner.encode (.v1 pb) := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                  V1State.encodeRaw, his, List.append_nil, List.append_assoc]
              rw [heq]; exact Entails.trans (by sep_perm) hk)

/-! ## 3. Stage 2B: `ChainPB` Encoding & `links` Induction Loop (`B158..B183`) -/

set_option maxHeartbeats 800000 in
/-- `B169..B174, B168 -> B175`: encodes a non-empty suffix `e :: es` of `ChainPB.links` (`0x70` B stride). -/
private theorem b169_chain_links_loop_ok (bufPtr : BitVec 64) (capS : Nat)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr v1W0 x23 : BitVec 64)
    (epochs : List ChainEpochPB) (hne : epochs ≠ []) (curPtr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp)
    (hrem_lt : epochs.length * 112 < 2 ^ 63)
    (hcap : bs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs).length ≤ capS)
    (hk : (VecCap (bs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs) ∗
       ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R) ⊢
      spqrWP 175, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 0#64, .int .w64 dropPtr]) :
    (VecCap bs ∗ ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R) ⊢
      spqrWP 169, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 curPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 0x1a#64,
        .int .w64 (BitVec.ofNat 64 (epochs.length * 112)), .int .w64 dropPtr] := by
  induction epochs generalizing curPtr bs R with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    rw [encodeRepeatedMessage_cons] at hcap hk
    have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 (by decide) e
    dsimp only [ChainEpochPBSliceOwn] at hk ⊢
    have hk168 : (VecCap (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗
         ChainEpochPBOwn m.Block curPtr .full e ∗ ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) ⊢
        spqrWP 168, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
          .int .w64 curPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 0x1a#64,
          .int .w64 (BitVec.ofNat 64 ((e :: rest).length * 112)), .int .w64 dropPtr] := by
      have hsub : BitVec.ofNat 64 ((e :: rest).length * 112) - 0x70#64 = BitVec.ofNat 64 (rest.length * 112) := by
        apply BitVec.eq_of_toNat_eq; simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      prog_steps 6; refine wp_if_split (fun hdone => ?_) (fun hdone => ?_)
      · cases rest with
        | nil =>
          rw [hsub]; simp only [List.length_nil, Nat.zero_mul]
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
          simp only [encodeRepeatedMessage_nil, List.append_nil] at hk
          exact Entails.trans (by sep_perm) hk
        | cons e2 rest2 => exact False.elim (mul112_ne_112 (e :: e2 :: rest2).length (by simp) hrem_lt (by rw [beq_iff_eq] at hdone ⊢; exact hdone))
      · cases rest with
        | nil => exfalso; simp at hdone
        | cons e2 rest2 =>
          rw [hsub]; set R' := ChainEpochPBOwn m.Block curPtr .full e ∗ R; rw [(List.append_assoc _ _ _).symm] at hk
          have hrem_lt2 : (e2 :: rest2).length * 112 < 2 ^ 63 :=
            lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)) hrem_lt
          have hcap2 : (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length +
              (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: rest2)).length ≤ capS := by
            rw [List.length_append, Nat.add_assoc]; rw [List.length_append] at hcap; exact hcap
          exact Entails.trans (by dsimp only [R']; sep_perm)
            (ih (by simp) (curPtr + 0x70#64) (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) R'
              hrem_lt2 hcap2 (Entails.trans (by dsimp only [R']; sep_perm) hk))
    have hcap_e : bs.length + (encodeMessage ChainEpochPB.encodeRaw 3#32 e).length ≤ capS := by
      simp only [List.length_append] at hcap; omega
    enc1_len_varint_step bs, 0x1a#8, curPtr, ChainEpochPBOwn, e, ChainEpochPB.encodedLen, 16, bs1,
      (by omega), (by dsimp only [ChainEpochPB.encodedLen]; have := hvf.2.1; omega),
      (by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq,
          ChainEpochPB.encodedLen] at hcap_e he_len ⊢; omega), (
      have hbs1_len : bs1.length + (ChainEpochPB.encodeRaw e).length ≤ capS := by
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
          ChainEpochPB.encodedLen] at hcap_e he_len ⊢; omega
      refine Entails.trans (by sep_perm : _ ⊢ ChainEpochPBOwn m.Block curPtr .full e ∗ _) ?_
      dsimp only [ChainEpochPBOwn]; elim_pure hbdE
      have hpackE : (OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
          OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv) ⊢
          ChainEpochPBOwn m.Block curPtr .full e := pure_sepConj_intro_left hbdE Entails.rfl
      have hk172 : (VecCap (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) ∗
           OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
           OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv ∗
           ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) ⊢
          spqrWP 172, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
            .int .w64 curPtr, .int .w64 (ab 0 + 0x1060#64), .int .w64 0x1a#64,
            .int .w64 (BitVec.ofNat 64 ((e :: rest).length * 112)), .int .w64 dropPtr] := by
        cases hrecv : e.recv with
        | none =>
          refine Entails.trans (by sep_perm : _ ⊢ OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full none ∗ _) ?_
          conv_lhs => arg 1; dsimp only [OptEpochDirectionPBOwn]
          elim_ex tailR; elim_pure htailR
          prog_steps_block
          have hoptR : (ptsToU64 (curPtr + 0x38#64) .full vecNoneNicheWord ∗
              ptsTo (curPtr + 0x38#64 + 8#64) .full tailR) ⊢
              OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full none := by
            unfold OptEpochDirectionPBOwn; exact optNiche_pack htailR
          refine apply_lhs (by sep_perm) hoptR ?_
          rw [hrecv] at hpackE; refine apply_lhs (by sep_perm) hpackE ?_
          have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send =
              bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
            have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
            simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
              hrecv, encodeOptMessage, List.append_nil, List.append_assoc]
          rw [heq]; exact Entails.trans (by sep_perm) hk168
        | some edR =>
          refine Entails.trans (by sep_perm : _ ⊢ OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full (some edR) ∗ _) ?_
          conv_lhs => arg 1; dsimp only [OptEpochDirectionPBOwn]
          refine peek_elim (epochDir_peek_cap m.Block (curPtr + 0x38#64) edR) (by sep_perm) fun capR restR hcapR hbackR => ?_
          prog_steps 12; refine wp_if_split (fun hbrR => ?_) (fun _ => ?_)
          · exfalso; exact cmn_one_ofNat_false hcapR hbrR
          · refine apply_lhs (by sep_perm) hbackR ?_; prog_steps 6
            apply call_gpr1 (xs := [2#64, curPtr + 0x38#64, ab 0 + 0x590#64])
              (abi := prostMsgEncodeDynTagCapSpec 2#32 (curPtr + 0x38#64) (ab 0 + 0x590#64) bufPtr
                (EpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full edR)
                (encodeMessage EpochDirectionPB.encodeRaw 2#32 edR) capS
                (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) 112)
            · dsimp only [prostMsgEncodeDynTagCapSpec, regsOfGpr, listAt]
              exact frame_pure_pre ⟨by decide, rfl, rfl, by decide, by decide, by
                dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hrecv] at hbs1_len
                simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩ (by sep_perm)
            · dsimp only [cliSpqrSendEnvCtx]
              exact ⟨2#32, curPtr + 0x38#64, ab 0 + 0x590#64, bufPtr, .full, edR, capS,
                bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send, rfl⟩
            · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
              List.getD_cons_succ, List.getD_cons_zero]
            · intro _; dsimp only [prostMsgEncodeDynTagCapSpec]; prog_steps 2; rw [hrecv] at hpackE
              conv at hpackE in OptEpochDirectionPBOwn _ (curPtr + 0x38#64) _ _ => dsimp only [OptEpochDirectionPBOwn]
              refine apply_lhs (by sep_perm) hpackE ?_
              have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
                  encodeMessage EpochDirectionPB.encodeRaw 2#32 edR = bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
                have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
                  hrecv, encodeOptMessage, List.append_assoc]
              rw [heq]; exact Entails.trans (by sep_perm) hk168
      cases hsend : e.send with
      | none =>
        rw [hsend] at hk172; simp only [encodeOptMessage, List.append_nil] at hk172
        refine Entails.trans (by sep_perm : _ ⊢ OptEpochDirectionPBOwn m.Block curPtr .full none ∗ _) ?_
        dsimp only [OptEpochDirectionPBOwn]; elim_ex tailS; elim_pure htailS
        prog_steps 10; refine wp_if_split (fun _ => ?_) (fun hbrS => ?_)
        · refine apply_lhs (by sep_perm) (optNiche_pack htailS :
              _ ⊢ OptEpochDirectionPBOwn m.Block curPtr .full none) ?_
          exact Entails.trans (by dsimp only [OptEpochDirectionPBOwn]; sep_perm) hk172
        · exfalso; simp [vecNoneNicheWord] at hbrS
      | some edS =>
        rw [hsend] at hk172; dsimp only [encodeOptMessage, OptEpochDirectionPBOwn] at hk172 ⊢
        refine peek_elim (epochDir_peek_cap m.Block curPtr edS) (by sep_perm) fun capS0 restS0 hcapS0 hbackS0 => ?_
        prog_steps 10; refine wp_if_split (fun hbrS => ?_) (fun _ => ?_)
        · exfalso; exact cmn_one_ofNat_false hcapS0 hbrS
        · refine apply_lhs (by sep_perm) hbackS0 ?_; prog_steps 8
          apply call_gpr1 (xs := [1#64, curPtr, ab 0 + 0x590#64])
            (abi := prostMsgEncodeDynTagCapSpec 1#32 curPtr (ab 0 + 0x590#64) bufPtr
              (EpochDirectionPBOwn m.Block curPtr .full edS)
              (encodeMessage EpochDirectionPB.encodeRaw 1#32 edS) capS bs1 112)
          · dsimp only [prostMsgEncodeDynTagCapSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨by decide, rfl, rfl, by decide, by decide, by
              dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hsend] at hbs1_len
              simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨1#32, curPtr, ab 0 + 0x590#64, bufPtr, .full, edS, capS, bs1, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
              List.getD_cons_succ, List.getD_cons_zero]
          · intro _; dsimp only [prostMsgEncodeDynTagCapSpec]; prog_steps 2
            exact Entails.trans (by sep_perm) hk172)

set_option maxHeartbeats 800000 in
/-- `B175..B183 -> B184`: encodes the tail 3 fields of `ChainPB` (`nextRoot`, `sendEpoch`, `params`). -/
private theorem b175_encode_chain_tail_ok (ch : ChainPB) (capCh : Nat) (bufPtr : BitVec 64) (capS : Nat)
    (bs0 : List (BitVec 8)) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (v1W0 sretPtr dropCap dropPtr x23 a7 : BitVec 64) (ChHead R : SepProp)
    (htot : (bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))).length +
      ((encodeInt32Field 1#32 ch.direction).length + (encodeUint64Field 2#32 ch.currentEpoch).length +
       (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links).length +
       (encodeBytesField 4#32 ch.nextRoot).length + (encodeUint64Field 5#32 ch.sendEpoch).length +
       (encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params).length) ≤ capS)
    (hpackCh : (ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
        ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
        OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params) ⊢
        ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
    (hk : (VecCap (bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch) ∗
       ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch ∗
       ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R) ⊢
      spqrWP 184, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (BitVec.ofNat 64 ch.nextRoot.length), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (BitVec.ofNat 64 capCh), .int .w64 a7, .int .w64 dropPtr]) :
    (VecCap (bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch)) ++
      encodeInt32Field 1#32 ch.direction ++ encodeUint64Field 2#32 ch.currentEpoch ++
      encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links) ∗
     ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
     ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
     OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
     ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R) ⊢
      spqrWP 175, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 a7, .int .w64 dropPtr] := by
  set bs1 := bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
  set f1 := encodeInt32Field 1#32 ch.direction
  set f2 := encodeUint64Field 2#32 ch.currentEpoch
  set f3 := encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links
  set f4 := encodeBytesField 4#32 ch.nextRoot
  set f5 := encodeUint64Field 5#32 ch.sendEpoch
  set f6 := encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params
  set tailRest := ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
      ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
      OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
      ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R
  have hk182 : (VecCap (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5) ∗ tailRest) ⊢
      spqrWP 182, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (BitVec.ofNat 64 ch.nextRoot.length), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (BitVec.ofNat 64 capCh), .int .w64 a7, .int .w64 dropPtr] := by
    dsimp only [tailRest]
    enc1_step_opt_chain_params ch.params, (ab 0 + 0x12d0#64), (ab 0 + 0x12d4#64), (ab 0 + 0x12d8#64),
      6#32, (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5), (bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch), f6, htot,
      (refine Entails.trans (by sep_perm : _ ⊢ OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full none ∗ _) ?_;
       dsimp only [OptChainParamsPBOwn]; elim_ex tailP; elim_pure htailP; prog_steps_block),
      (have hreP : (ptsToU32 (ab 0 + 0x12d0#64) .full 0#32 ∗ ptsTo (ab 0 + 0x12d0#64 + 4#64) .full tailP) ⊢
           OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full none := by
         unfold OptChainParamsPBOwn; apply sepExists_pure_intro tailP; exact htailP
       refine apply_lhs (by sep_perm) hreP ?_),
      (have _ := hp),
      (have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
       simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
         hp, encodeOptMessage, List.append_nil, List.append_assoc]),
      (have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
       simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
         hp, encodeOptMessage, List.append_assoc]),
      hpackCh, hk
  have hk179 : (VecCap (bs1 ++ f1 ++ f2 ++ f3 ++ f4) ∗ tailRest) ⊢
      spqrWP 179, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 (BitVec.ofNat 64 ch.nextRoot.length), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 a7, .int .w64 dropPtr] := by
    dsimp only [tailRest] at hk182 ⊢
    enc1_step_u64 bufPtr capS hvf (bs1 ++ f1 ++ f2 ++ f3 ++ f4), 0x28#8, f5, ch.sendEpoch, htot, hk182
  dsimp only [tailRest] at hk179 ⊢
  sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12a8#64) ch.nextRoot]
  elim_ex capR; elim_ex ptrR; elim_pure hcR
  have hr1 : ab 0 + 0x12a8#64 + 8#64 = ab 0 + 0x12b0#64 := by bv_omega
  have hr2 : ab 0 + 0x12a8#64 + 16#64 = ab 0 + 0x12b8#64 := by bv_omega
  have hreR := pack_spqrByteVecOwn m.Block (ab 0 + 0x12a8#64) ptrR capR ch.nextRoot hcR
  rw [hr1, hr2] at hreR
  rw [show ab 0 + 0x12a8#64 + 8#64 = ab 0 + 0x12b0#64 from hr1,
      show ab 0 + 0x12a8#64 + 16#64 = ab 0 + 0x12b8#64 from hr2]
  prog_steps 8; refine wp_if_split (fun hbz => ?_) (fun hbz => ?_)
  · have hf4 : f4 = [] := encodeBytesField_eq_nil_of_zero (by omega) hbz
    rw [hf4, List.append_nil] at hk179; refine apply_lhs (by sep_perm) hreR ?_
    exact Entails.trans (by sep_perm) hk179
  · enc1_step_bytes_body bufPtr capS hvf (bs1 ++ f1 ++ f2 ++ f3), 0x22#8, f4, ch.nextRoot, htot, capR, ptrR, hbz,
      (prog_steps 4),
      (have hnzR : ch.nextRoot.length ≠ 0 := by intro h; rw [h] at hbz; simp at hbz
       simp only [show capR ≠ 0 by omega, ite_false] at hreR; refine apply_lhs (by sep_perm) hreR ?_), hk179

set_option maxHeartbeats 800000 in
/-- `B158..B183 -> B184`: encodes `optChain : Option ChainPB` (tag 2 = `0x12`), joining `B184`. -/
private theorem b158_encode_chain_ok (optChain : Option ChainPB) (chainCap : BitVec 64)
    (hchW : (optChain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, optChain = some ch → ∃ cap : Nat, cap * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 cap))
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (v1W0 sretPtr dropCap dropPtr x23 a4 a7 : BitVec 64) (R : SepProp)
    (hk : ∀ a4' a7', (VecCap (bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 184, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 a4', .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7', .int .w64 dropPtr]) :
    (VecCap bs0 ∗ OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
     ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) ⊢
      spqrWP 158, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7, .int .w64 dropPtr] := by
  cases optChain with
  | none =>
    rw [hchW.1 rfl] at hk ⊢; prog_steps 6; refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · have hk' := hk a4 a7; simp only [encodeOptMessage, List.append_nil] at hk'
      exact Entails.trans (by sep_perm) hk'
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨capCh, hcapCh, hw⟩ := hchW.2 ch rfl
    dsimp only [encodeOptMessage, OptChainPBOwn] at hcap hk ⊢
    have hch_msg_len := encodeMessage_length ChainPB.encodeRaw 2#32 (by decide) ch
    rw [hw]; prog_steps 6; refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · enc1_len_varint_step bs0, 0x12#8, (ab 0 + 0x1290#64), ChainPBOwn, ch, ChainPB.encodedLen, 96, bs1,
        (by omega), (by dsimp only [ChainPB.encodedLen]; have := hvf.2.1; omega),
        (by dsimp only [ChainPB.encodedLen]
            simp only [List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢; omega), (
        have hbs1_len : bs1.length + (ChainPB.encodeRaw ch).length ≤ capS := by
          simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
            ChainPB.encodedLen] at hcap hch_msg_len ⊢; omega
        refine Entails.trans (by sep_perm : _ ⊢ ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch ∗ _) ?_
        dsimp only [ChainPBOwn]; elim_ex capL; elim_ex ptrL; elim_pure hcL
        have ha1 : ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 := by bv_omega
        have ha2 : ab 0 + 0x1290#64 + 0x10#64 = ab 0 + 0x12a0#64 := by bv_omega
        have ha3 : ab 0 + 0x1290#64 + 0x18#64 = ab 0 + 0x12a8#64 := by bv_omega
        have ha4 : ab 0 + 0x1290#64 + 0x30#64 = ab 0 + 0x12c0#64 := by bv_omega
        have ha5 : ab 0 + 0x1290#64 + 0x38#64 = ab 0 + 0x12c8#64 := by bv_omega
        have ha6 : ab 0 + 0x1290#64 + 0x40#64 = ab 0 + 0x12d0#64 := by bv_omega
        have ha7 : ab 0 + 0x1290#64 + 0x4c#64 = ab 0 + 0x12dc#64 := by bv_omega
        rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
        let ChHead := ptsToU64 (ab 0 + 0x1290#64) .full (BitVec.ofNat 64 capL) ∗
            ptsToU64 (ab 0 + 0x1298#64) .full ptrL ∗
            ptsToU64 (ab 0 + 0x12a0#64) .full (BitVec.ofNat 64 ch.links.length) ∗
            (if capL = 0 then emp else ChainEpochPBSliceOwn m.Block ptrL .full ch.links ∗
              (if Dfrac.full = .full then ptsToUninit (ptrL + BitVec.ofNat 64 (ch.links.length * 112))
                  ((capL - ch.links.length) * 112) ∗ m.Block ptrL (capL * 112) else emp)) ∗
            ptsToU64 (ab 0 + 0x12c0#64) .full ch.currentEpoch ∗ ptsToU32 (ab 0 + 0x12dc#64) .full ch.direction
        have hpackCh : (ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params) ⊢
            ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch := by
          dsimp only [ChHead, ChainPBOwn]; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
          refine Entails.trans ?_ (sepExists_intro _ capL); refine Entails.trans ?_ (sepExists_intro _ ptrL)
          exact pure_sepConj_intro_left hcL (by sep_perm)
        set f1 := encodeInt32Field 1#32 ch.direction
        set f2 := encodeUint64Field 2#32 ch.currentEpoch
        set f3 := encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links
        set f4 := encodeBytesField 4#32 ch.nextRoot
        set f5 := encodeUint64Field 5#32 ch.sendEpoch
        set f6 := encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params
        have htot : bs1.length + (f1.length + f2.length + f3.length + f4.length + f5.length + f6.length) ≤ capS := by
          dsimp only [ChainPB.encodeRaw] at hbs1_len
          simp only [f1, f2, f3, f4, f5, f6, List.length_append] at hbs1_len ⊢; omega
        rw [hw] at hk
        have hk175 : ∀ a7', (VecCap (bs1 ++ f1 ++ f2 ++ f3) ∗ ChHead ∗
            SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
            ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R) ⊢
            spqrWP 175, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
              .int .w64 (ab 0 + 0x1060#64), .int .w64 a7', .int .w64 dropPtr] :=
          fun a7' => b175_encode_chain_tail_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            ch capCh bufPtr capS bs0 hvf v1W0 sretPtr dropCap dropPtr x23 a7' ChHead R htot hpackCh
            (hk (BitVec.ofNat 64 ch.nextRoot.length) a7')
        set chRest := ChHead ∗ SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
            ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
            OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
            ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R
        have hk166 : (VecCap (bs1 ++ f1 ++ f2) ∗ chRest) ⊢
            spqrWP 166, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
              .int .w64 (ab 0 + 0x1060#64), .int .w64 a7, .int .w64 dropPtr] := by
          dsimp only [chRest, ChHead] at hk175 ⊢; prog_steps 8; refine wp_if_split (fun hln0 => ?_) (fun hln0 => ?_)
          · have hl0 : ch.links = [] := by
              cases h : ch.links with
              | nil => rfl
              | cons hd tl =>
                rw [h] at hln0 hcL
                have : (BitVec.ofNat 64 (hd :: tl).length).toNat = 0 := by rw [beq_iff_eq.mp hln0]; rfl
                simp [BitVec.toNat_ofNat] at this hcL; omega
            have h175 := hk175 a7
            dsimp only [f3] at h175
            rw [hl0] at h175 ⊢; rw [encodeRepeatedMessage_nil, List.append_nil] at h175
            exact Entails.trans (by sep_perm) h175
          · have hl_nz : ch.links ≠ [] := by intro h; rw [h] at hln0; simp at hln0
            have hcapL_nz : capL ≠ 0 := by
              cases h : ch.links with | nil => exact absurd h hl_nz | cons _ _ => rw [h] at hcL; simp at hcL; omega
            have h175 := hk175 0#64
            simp only [hcapL_nz, ite_false] at h175 ⊢; prog_steps_block
            have hmul : (BitVec.ofNat 64 ch.links.length <<< 7) - (BitVec.ofNat 64 ch.links.length <<< 4) =
                BitVec.ofNat 64 (ch.links.length * 112) := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
            rw [hmul]
            refine Entails.trans (by sep_perm)
              (b169_chain_links_loop_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                bufPtr capS hvf sretPtr dropCap dropPtr v1W0 x23 ch.links hl_nz ptrL (bs1 ++ f1 ++ f2) _
                (by omega) (by simp only [f3, List.length_append] at htot ⊢; omega) ?_)
            dsimp only [f3] at h175; exact Entails.trans (by sep_perm) h175
        have hk163 : (VecCap (bs1 ++ f1) ∗ chRest) ⊢
            spqrWP 163, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
              .int .w64 (ab 0 + 0x1060#64), .int .w64 a7, .int .w64 dropPtr] := by
          dsimp only [chRest, ChHead] at hk166 ⊢
          enc1_step_u64 bufPtr capS hvf (bs1 ++ f1), 0x10#8, f2, ch.currentEpoch, htot, hk166
        dsimp only [chRest, ChHead] at hk163; prog_steps 10
        enc1_step_i32 bufPtr capS hvf bs1, 0x08#8, f1, ch.direction, htot, hk163)

/-! ## 4. Stage 2A: `VersionNegotiationPB` Encoding (`B126..B157`) -/

set_option maxHeartbeats 1200000 in
/-- `B126..B157 -> B158`: encodes `vn : VersionNegotiationPB` (tag 1 = `0x0a`), joining `B158`. -/
private theorem b126_encode_vn_ok (vn : VersionNegotiationPB) (bufPtr : BitVec 64) (capS : Nat)
    (hcap : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (chainCap v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (R : SepProp)
    (hk : ∀ a4' a7', (VecCap (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗
       VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R) ⊢
      spqrWP 158, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
        .int .w64 a4', .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7', .int .w64 dropPtr]) :
    (VecCap [] ∗ VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
     ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R) ⊢
      spqrWP 126, [.int .w64 bufPtr, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 v1W0, .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr] := by
  have hvn_msg_len := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 (by decide) vn
  have hvn_len := versionNegotiationPBEncodedLen_eq_proto vn
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey; set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have hcap_pos : 0 < capS := by omega
  enc1_open_vn_pb
  set vnRest := ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
      ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R
  set pTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  have hk146 : (VecCap [0x0a#8] ∗ vnRest) ⊢
      spqrWP 146, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 v1W0,
        .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (vn.direction.signExtend 64), .int .w64 (pTag.zeroExtend 64), .int .w64 dropPtr,
        .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD),
        .int .w64 (BitVec.ofNat 64 lM), .int .w64 (BitVec.ofNat 64 lP)] := by
    prog_steps 6
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
      dsimp only [VersionNegotiationPB.encodedLen] at hvn_len
      rw [hvn_len, hvn_split]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv]
    apply call_gpr1 (xs := [BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length, ab 0 + 0x590#64])
      (abi := prostEncodeVarintCapSpec (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
        (ab 0 + 0x590#64) bufPtr capS [0x0a#8])
    · dsimp only [prostEncodeVarintCapSpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨rfl, rfl, by simp only [List.length_singleton, encodeVarint_length_eq]; omega⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact ⟨BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length, ab 0 + 0x590#64, bufPtr, capS, [0x0a#8], rfl⟩
    · rfl
    · intro _; dsimp only [prostEncodeVarintCapSpec]
      set bs1 := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
      set g1 := encodeBytesField 1#32 vn.authKey; set g2 := encodeInt32Field 2#32 vn.direction
      set g3 := encodeInt32Field 3#32 vn.minVersion; set g4 := encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams
      have hgtot : bs1.length + (g1.length + g2.length + g3.length + g4.length) ≤ capS := by
        have hraw : (VersionNegotiationPB.encodeRaw vn).length = g1.length + g2.length + g3.length + g4.length := by
          simp only [VersionNegotiationPB.encodeRaw, g1, g2, g3, g4, List.length_append]
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap hvn_msg_len ⊢; omega
      have hk156 : (VecCap (bs1 ++ g1 ++ g2 ++ g3) ∗ vnRest) ⊢
          spqrWP 156, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
            .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
            .int .w64 chainCap, .int .w64 (pTag.zeroExtend 64), .int .w64 dropPtr] := by
        dsimp only [vnRest]
        enc1_step_opt_chain_params vn.chainParams, (ab 0 + 0x1278#64), (ab 0 + 0x127c#64), (ab 0 + 0x1280#64),
          4#32, (bs1 ++ g1 ++ g2 ++ g3), (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn), g4, hgtot,
          (rw [show pTag = 0#32 by simp [pTag, hp]]; prog_steps_block),
          (have _ := hp),
          (rw [show pTag = 1#32 by simp [pTag, hp]]),
          (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
           simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
             encodeOptMessage, List.append_nil, List.append_assoc]),
          (have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
           simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
             encodeOptMessage, List.append_assoc]),
          hpackV, (hk (vn.minVersion.signExtend 64) _)
      have hk153 : (VecCap (bs1 ++ g1 ++ g2) ∗ vnRest) ⊢
          spqrWP 153, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
            .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
            .int .w64 (pTag.zeroExtend 64), .int .w64 dropPtr] := by
        dsimp only [vnRest] at hk156 ⊢; prog_steps 8
        enc1_step_i32 bufPtr capS hvf (bs1 ++ g1 ++ g2), 0x18#8, g3, vn.minVersion, hgtot, hk156
      have hk150 : (VecCap (bs1 ++ g1) ∗ vnRest) ⊢
          spqrWP 150, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
            .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
            .int .w64 (vn.direction.signExtend 64), .int .w64 (pTag.zeroExtend 64), .int .w64 dropPtr] := by
        dsimp only [vnRest] at hk153 ⊢; prog_steps 6
        enc1_step_i32 bufPtr capS hvf (bs1 ++ g1), 0x10#8, g2, vn.direction, hgtot, hk153
      prog_steps 6; refine wp_if_split (fun hbz => ?_) (fun hbz => ?_)
      · have hg1 : g1 = [] := encodeBytesField_eq_nil_of_zero (by omega) hbz
        rw [hg1, List.append_nil] at hk150; exact Entails.trans (by sep_perm) hk150
      · dsimp only [vnRest] at hk150 ⊢
        enc1_step_bytes_body bufPtr capS hvf bs1, 0x0a#8, g1, vn.authKey, hgtot, capA, ptrA, hbz,
          (prog_steps 3
           refine ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased
             (Entails.trans (by sep_perm : _ ⊢ ptsToU32 (ab 0 + 4#64) .full pTag ∗ _)
               (Entails.trans (sepConj_mono_left _ (ptsToU32_to_uninit (ab 0 + 4#64) pTag))
                 (bupd_frame_r _ _))) ?_
             (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd
           prog_steps 1),
          (prog_steps 2), hk150
  have hk137 : (VecCap [0x0a#8] ∗ vnRest) ⊢
      spqrWP 137, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 v1W0,
        .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 (vn.direction.signExtend 64), .int .w64 dropPtr,
        .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD),
        .int .w64 (BitVec.ofNat 64 lM)] := by
    dsimp only [vnRest] at hk146 ⊢
    enc1_vn_chainParams_len 142,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
       .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 v1W0,
       .int .w64 (vn.minVersion.signExtend 64), .int .w64 (ab 0 + 0x1060#64),
       .int .w64 (vn.direction.signExtend 64), .int .w64 (BitVec.zeroExtend 64 1#32), .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD),
       .int .w64 (BitVec.ofNat 64 lM), .int .w64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
       .int .w64 (p.maxOooKeys.zeroExtend 64)],
      (VecCap [0x0a#8] ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
       ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
       (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
         ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
       ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
       ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
       ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R),
      hk146,
      (rw [show lP = 0 by simp [lP, hp], show pTag = 0#32 by simp [pTag, hp], hp] at hk146),
      (rw [show pTag = 1#32 by simp [pTag, hp], hp] at hk146)
  have hk134 : (VecCap [0x0a#8] ∗ vnRest) ⊢
      spqrWP 134, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 v1W0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 (vn.direction.signExtend 64), .int .w64 dropPtr,
        .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD)] := by
    dsimp only [vnRest] at hk137 ⊢; enc1_step_i32_len hk137
  have hk131 : (VecCap [0x0a#8] ∗ vnRest) ⊢
      spqrWP 131, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23,
        .int .w64 (BitVec.ofNat 64 vn.authKey.length), .int .w64 v1W0,
        .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 lA)] := by
    dsimp only [vnRest] at hk134 ⊢; enc1_step_i32_len hk134
  sep_rw [spqrByteVecCapOwn_drop_pure capS [] hcap_pos]
  sep_rw [uninit_split_at bufPtr 0 1 capS (by omega) hvf.2.2.2]
  rw [BitVec.add_zero]
  prog_steps_block
  have hcl := spqrByteVecCapOwn_close_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)
  simp only [List.length_nil, BitVec.add_zero, BitVec.zero_add, ptsToU64] at hcl
  refine wp_if_split (fun hak0 => ?_) (fun hak0 => ?_)
  · refine apply_lhs (by sep_perm) hcl ?_
    prog_steps_block
    rw [show BitVec.ofNat 64 lA = 0#64 by rw [← bytes_field_zero (bs := vn.authKey) (by omega) hak0]; exact beq_iff_eq.mp hak0] at hk131
    exact Entails.trans (by dsimp only [vnRest]; sep_perm) hk131
  · refine apply_lhs (by sep_perm) hcl ?_
    prog_steps_block; rw [v5_bvClz_eq_countLeadingZeros, bytes_field_nonzero hak0]
    exact Entails.trans (by dsimp only [vnRest]; sep_perm) hk131

/-! ## 5. Stage 1: Total Length (`B77..B119`), Allocation (`B120..B128`), & Top Entry Points -/

set_option maxHeartbeats 1200000 in
/-- `B111..B186`: computes `chain` + `v1` lengths, allocates `Vec<u8>` via `sym 9`/`sym 10` (or empty
path `B128`), encodes `versionNegotiation`, `chain`, and `v1`, and joins `B187`. -/
private theorem b111_len_alloc_encode_ok (dqJt : Dfrac)
    (st : PqRatchetState) (vnW0 chainCap : BitVec 64)
    (hvnW : (st.versionNegotiation = none → vnW0 = vecNoneNicheWord) ∧
            (∀ vn : VersionNegotiationPB, st.versionNegotiation = some vn → ∃ c : Nat, c < 2 ^ 63 ∧ vnW0 = BitVec.ofNat 64 c))
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont) :
    (m.Heap pa sa ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
     OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
     ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
     ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 111, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vnW0,
        .int .w64 (BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen st.versionNegotiation)),
        .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr] := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide
  have hsub := pqRatchetState_subbounds_of_lt (st := st) (B := MAX_MALLOC_REQ + 1) (by omega)
  have hsum_eq : optVersionNegotiationPBFieldEncodedLen st.versionNegotiation +
      optChainPBFieldEncodedLen st.chain + optPqRatchetInnerFieldEncodedLen st.inner =
      (encodeState st).length := (pqRatchetStateEncodedLen_eq_encodeState_length st).1
  set lVn := optVersionNegotiationPBFieldEncodedLen st.versionNegotiation
  set lCh := optChainPBFieldEncodedLen st.chain
  set lV1 := optPqRatchetInnerFieldEncodedLen st.inner
  set totalLen := (encodeState st).length
  let StPbCore := OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
      OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner
  let statePre := m.Heap pa sa ∗ StPbCore ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
      ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗ ptsToUninit (ab 0 + 4#64) 4 ∗
      ptsToUninit (ab 0 + 0x590#64) 24 ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R
  have hk123 : ∀ (v1W0 a8 : BitVec 64), InnerWord0Pred st.inner v1W0 →
      statePre ⊢ spqrWP 123, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vnW0,
        .int .w64 v1W0, .int .w64 (BitVec.ofNat 64 totalLen), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 chainCap, .int .w64 a8, .int .w64 dropPtr] := by
    intro v1W0 a8 hv1W; dsimp only [statePre, StPbCore]
    have hrun_after_vn : ∀ (bufPtr : BitVec 64) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr totalLen)
        (a4' a7' : BitVec 64),
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr totalLen
           (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
         (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗
         m.Heap (pa - (if totalLen = 0 then 0 else mallocPhysCost totalLen))
                (sa - (if totalLen = 0 then 0 else mallocSlotsCost totalLen)) ∗ StPbCore ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
        spqrWP 158, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 v1W0,
          .int .w64 a4', .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 a7', .int .w64 dropPtr] := by
      intro bufPtr hvf a4' a7'; dsimp only [StPbCore]
      have hlen_vn_eq := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩
      have hlen_ch_eq := optChainPBFieldEncodedLen_eq_proto 2#32 st.chain ⟨by decide, by decide⟩
      have hlen_v1_eq := optPqRatchetInnerFieldEncodedLen_eq_proto st.inner
      refine Entails.trans (by sep_perm)
        (b158_encode_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          st.chain chainCap hchW bufPtr totalLen
          (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation)
          (by omega) hvf v1W0 sretPtr dropCap dropPtr x23 a4' a7' _ fun a4'' a7'' => ?_)
      refine Entails.trans (by sep_perm)
        (b184_encode_v1_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          dqJt st.inner v1W0 hv1W bufPtr totalLen
          (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
           encodeOptMessage ChainPB.encodeRaw 2#32 st.chain)
          (by simp only [List.length_append]
              have h1 := hsum_eq; dsimp only [lVn, lCh, lV1] at h1
              rw [← hlen_vn_eq, ← hlen_ch_eq, ← hlen_v1_eq] at h1; exact Nat.le_of_eq h1)
          hvf sretPtr dropCap dropPtr chainCap x23 a4'' a7'' _ ?_)
      have hst_eq : encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
          encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
          (match st.inner with | none => [] | some i => PqRatchetState.Inner.encode i) = encodeState st := by
        simp only [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, List.append_assoc]; rfl
      rw [hst_eq]; exact Entails.trans (by sep_perm) (hk bufPtr totalLen ⟨rfl, hvf⟩)
    have h598 : ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 := by bv_omega
    have h5a0 : ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 := by bv_omega
    have hsp590_16 : ptsToUninit (ab 0 + 0x590#64) 24 =
        (ptsToUninit (ab 0 + 0x590#64) 16 ∗ ptsToUninit (ab 0 + 0x5a0#64) 8) := by
      have h := ptsToUninit_split2 (ab 0 + 0x590#64) 16 8 (by decide)
      rw [h5a0] at h; exact h
    prog_steps 8; refine wp_if_split (fun htot0 => ?_) (fun htot0 => ?_)
    · have ht0 : totalLen = 0 := by
        have : (BitVec.ofNat 64 totalLen).toNat = 0 := by rw [beq_iff_eq.mp htot0]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      have hvn_none : st.versionNegotiation = none := by
        cases h : st.versionNegotiation with
        | none => rfl
        | some vn =>
          exfalso; have hv := varintLen_ge_one (BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn))
          have h1 := hsum_eq; dsimp only [lVn, optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at h1
          rw [h] at h1; dsimp only at h1; omega
      rw [hsp590_16]
      rw [hvnW.1 hvn_none]; prog_steps_block; simp only [vecNoneNicheWord]
      have hvf0 : VecCapFacts (ab 0 + 0x590#64) 1#64 totalLen := ⟨h590_bd, by omega, by decide, by rw [ht0]; decide⟩
      refine apply_lhs (by sep_perm) (w128_0_1_to_u64_pair (ab 0 + 0x590#64) (by omega)) ?_
      have hcap0 : (ptsToU64 (ab 0 + 0x590#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x598#64) .full 1#64 ∗
          ptsToU64 (ab 0 + 0x5a0#64) .full 0#64) ⊢ SpqrByteVecCapOwn (ab 0 + 0x590#64) 1#64 totalLen [] := by
        rw [ht0]
        have h1 := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) 1#64 0 (by simpa [ht0] using hvf0)
        rw [h598, h5a0] at h1
        sep_rw [show emp ⊢ ptsToUninit 1#64 0 by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl]
        exact Entails.trans (by sep_perm) h1
      refine apply_lhs (by sep_perm) hcap0 ?_
      have hrun0 := hrun_after_vn 1#64 hvf0 (BitVec.ofNat 64 totalLen) a8
      dsimp only [StPbCore] at hrun0
      simp only [ht0, ite_true, Nat.sub_zero, hvn_none, encodeOptMessage] at hrun0 ⊢
      exact Entails.trans (by sep_perm) hrun0
    · have htot_pos : 0 < totalLen := by
        by_contra h0; push Not at h0
        have : totalLen = 0 := Nat.eq_zero_of_le_zero h0
        rw [this] at htot0; simp at htot0
      have hsp590_8 : ptsToUninit (ab 0 + 0x590#64) 16 =
          (ptsToUninit (ab 0 + 0x590#64) 8 ∗ ptsToUninit (ab 0 + 0x598#64) 8) := by
        have h := ptsToUninit_split2 (ab 0 + 0x590#64) 8 8 (by decide)
        rw [h598] at h; exact h
      rw [hsp590_8] at hsp590_16; rw [hsp590_16]
      prog_steps_block
      apply call_void (xs := []) (abi := rustNoAllocShimSpec)
      · dsimp only [rustNoAllocShimSpec]; exact Entails.trans (by sep_perm) Entails.rfl
      · dsimp only [cliSpqrSendEnvCtx]; rfl
      · rfl
      · dsimp only [rustNoAllocShimSpec]; prog_steps_block
        have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by
          rw [BitVec.toNat_ofNat]; omega
        apply call_gpr1 (xs := [BitVec.ofNat 64 totalLen, 1#64])
          (abi := rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
        · dsimp only [rdlAllocSpec, regsOfGpr, listAt]
          rw [htot_toNat]
          exact frame_pure_pre ⟨htot_pos, hfit, by decide, by change 1 ≤ totalLen; omega, hpa, hsa⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]; exact ⟨pa, sa, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
            List.getD_cons_succ, List.getD_cons_zero]
        · intro bufPtr; dsimp only [rdlAllocSpec, regsOfGpr, listAt]
          rw [htot_toNat]; elim_pure hbuf
          obtain ⟨hbuf_ne, hbuf_align, _, hbuf_bd⟩ := hbuf
          prog_steps_block; refine wp_if_split (fun hnull => ?_) (fun _ => ?_)
          · exfalso; exact hbuf_ne (beq_iff_eq.mp hnull)
          · prog_steps_block
            have hvfP : VecCapFacts (ab 0 + 0x590#64) bufPtr totalLen := ⟨h590_bd, by omega, hbuf_ne, hbuf_bd⟩
            have hcapP := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) bufPtr totalLen hvfP
            rw [h598, h5a0] at hcapP
            refine apply_lhs (by sep_perm) hcapP ?_
            cases hvn : st.versionNegotiation with
            | none =>
              rw [hvnW.1 hvn]; simp only [vecNoneNicheWord]
              have hrunP := hrun_after_vn bufPtr hvfP (BitVec.ofNat 64 totalLen) a8
              dsimp only [StPbCore] at hrunP
              simp only [show totalLen ≠ 0 by omega, ite_false, hvn, encodeOptMessage] at hrunP ⊢
              exact Entails.trans (by sep_perm) hrunP
            | some vn =>
              obtain ⟨cVn, hcVn, hwVn⟩ := hvnW.2 vn hvn; rw [hwVn]; refine wp_if_split (fun hvnbr => ?_) (fun _ => ?_)
              · exfalso; exact cmn_one_ofNat_false hcVn hvnbr
              · dsimp only [OptVersionNegotiationPBOwn]
                have hvn_fit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ totalLen := by
                  have h1 := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩
                  have h2 := hsum_eq; dsimp only [lVn] at h2
                  rw [hvn] at h1 h2; dsimp only [encodeOptMessage] at h1; omega
                refine Entails.trans (by sep_perm)
                  (b126_encode_vn_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    vn bufPtr totalLen hvn_fit hvfP chainCap v1W0 sretPtr dropCap dropPtr x23 _ fun a4' a7' => ?_)
                have hrunP := hrun_after_vn bufPtr hvfP a4' a7'
                dsimp only [StPbCore] at hrunP
                simp only [show totalLen ≠ 0 by omega, ite_false, hvn, encodeOptMessage, OptVersionNegotiationPBOwn] at hrunP
                exact Entails.trans (by sep_perm) hrunP
  have hk119 : ∀ (v1W0 : BitVec 64), InnerWord0Pred st.inner v1W0 →
      statePre ⊢ spqrWP 119, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vnW0,
        .int .w64 v1W0, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap,
        .int .w64 (BitVec.ofNat 64 (lVn + lCh)), .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 lV1)] := by
    intro v1W0 hv1W; dsimp only [statePre, StPbCore]
    prog_steps 10
    rw [uaddOverflow_ofNat_false (by omega)]; simp only [Bool.false_eq_true, ite_false]
    rw [ofNat_add_comm_eq]
    rw [show lVn + lCh + lV1 = totalLen by omega]
    prog_steps 6; refine wp_if_split (fun hle => ?_) (fun hle => ?_)
    · exact Entails.trans (by dsimp only [statePre, StPbCore]; sep_perm) (hk123 v1W0 (BitVec.ofNat 64 (lVn + lCh)) hv1W)
    · exfalso
      have hlt63 : (BitVec.ofNat 64 totalLen).toNat < 2 ^ 63 := by rw [BitVec.toNat_ofNat]; omega
      rw [bv64_and_msb_zero hlt63] at hle; simp at hle
  have hk116 : statePre ⊢
      spqrWP 116, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vnW0,
        .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap,
        .int .w64 (BitVec.ofNat 64 (lVn + lCh)), .int .w64 dropPtr] := by
    dsimp only [statePre, StPbCore]
    refine peek_elim (optPqRatchetInner_peek_word0 m.Block (ab 0 + 0x12e0#64) st.inner) (by sep_perm)
      fun v1W0 restV1 hv1W hbackV1 => ?_
    prog_steps 10; refine wp_if_split (fun hne3 => ?_) (fun hne3 => ?_)
    · cases hinn : st.inner with
      | none => exfalso; rw [hv1W.1 hinn] at hne3; simp [nicheMinus3Word] at hne3
      | some i =>
        cases i with
        | v1 pb =>
          refine apply_lhs (by sep_perm) hbackV1 ?_
          have h119 := hk119 v1W0 hv1W
          dsimp only [statePre, StPbCore] at h119 ⊢; rw [hinn] at h119 ⊢
          dsimp only [OptPqRatchetInnerPBOwn] at h119 ⊢
          have hpb_fit : V1State.encodedLen pb < 2 ^ 63 := by have := (hsub.2.2.2 pb hinn).2; omega
          have hlV1_eq : lV1 = 1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
            simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen, optMsgFieldLen]
          prog_steps 6
          apply call_gpr1 (xs := [ab 0 + 0x12e0#64])
            (abi := prostEncodedLenSpec (ab 0 + 0x12e0#64) (V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full pb)
              (V1State.encodedLen pb) 80)
          · dsimp only [prostEncodedLenSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨rfl, hpb_fit⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x12e0#64, .full, pb, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD_cons_zero]
          · intro r0; dsimp only [prostEncodedLenSpec]; elim_pure hr0; subst hr0
            prog_steps 16
            rw [v5_hw_clz_wrap_eq, v5_hw_clz_lsr6_eq_varintLen, wrap_ule_varintLen_false (by omega)]
            simp only [Bool.false_eq_true, ite_false]
            rw [← hlV1_eq]; exact Entails.trans (by sep_perm) h119
    · cases hinn : st.inner with
      | some i =>
        cases i with
        | v1 pb => exfalso; exact (hv1W.2 pb hinn).1 (beq_iff_eq.mp (by cases h : (v1W0 + 3#64 == 0#64) <;> simp_all))
      | none =>
        refine apply_lhs (by sep_perm) hbackV1 ?_; prog_steps 3
        have h119 := hk119 v1W0 hv1W
        rw [show lV1 = 0 by simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen]] at h119
        exact Entails.trans (by dsimp only [statePre, StPbCore]; sep_perm) h119
  have hk115 : ∀ (a0_115 : Val), statePre ⊢
      spqrWP 115, [a0_115, .int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vnW0,
        .int .w64 (BitVec.ofNat 64 lVn), .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64),
        .int .w64 chainCap, .int .w64 dropPtr, .int .w64 (BitVec.ofNat 64 lCh)] := by
    intro a0_115; dsimp only [statePre, StPbCore]
    prog_steps 6
    rw [uaddOverflow_ofNat_false (by omega)]; simp only [Bool.false_eq_true, ite_false]
    rw [ofNat_add_comm_eq]
    exact Entails.trans (by dsimp only [statePre, StPbCore]; sep_perm) hk116
  cases hch : st.chain with
  | none =>
    rw [hchW.1 hch] at hk115 ⊢; dsimp only [statePre, StPbCore] at hk115 ⊢; rw [hch] at hk115
    prog_steps 10; refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · prog_steps_block
      rw [show lCh = 0 by simp [lCh, hch, optChainPBFieldEncodedLen]] at hk115
      exact Entails.trans (by sep_perm) (hk115 _)
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨cCh, hcCh, hcw⟩ := hchW.2 ch hch; rw [hcw] at hk115 ⊢
    prog_steps 10; refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · dsimp only [statePre, StPbCore] at hk115 ⊢; rw [hch] at hk115; dsimp only [OptChainPBOwn] at hk115 ⊢
      have hch_fit : ChainPB.encodedLen ch < 2 ^ 63 := by have := (hsub.2.2.1 ch hch).2; omega
      have hlC_eq : lCh = 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodedLen ch)) + ChainPB.encodedLen ch := by
        simp [lCh, hch, optChainPBFieldEncodedLen, optMsgFieldLen, (chainPB_encodedLen_eq_encode_length ch).1,
          (chainPB_encodedLen_eq_encode_length ch).2.1]
      prog_steps 6
      apply call_gpr1 (xs := [ab 0 + 0x1290#64])
        (abi := prostEncodedLenSpec (ab 0 + 0x1290#64) (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
          (ChainPB.encodedLen ch) 96)
      · dsimp only [prostEncodedLenSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, hch_fit⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]; exact ⟨ab 0 + 0x1290#64, .full, ch, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD_cons_zero]
      · intro r0; dsimp only [prostEncodedLenSpec]; elim_pure hr0; subst hr0
        prog_steps 16
        rw [v5_hw_clz_wrap_eq, v5_hw_clz_lsr6_eq_varintLen, wrap_ugt_varintLen_true (by omega)]
        simp only [ite_true]
        rw [← hlC_eq]; exact Entails.trans (by sep_perm) (hk115 _)

/-- `B81 -> B111..B186`: top-level `PqRatchetState` encoding when `st.versionNegotiation = none`. -/
theorem b81_encode_state_ok (dqJt : Dfrac)
    (st : PqRatchetState) (hvn_none : st.versionNegotiation = none) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 a4 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont)
    (ha4 : a4 = ab 0 + 0x1260#64 := by rfl) :
    (m.Heap pa sa ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
     OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
     ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
     ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 81, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 vecNoneNicheWord,
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr] := by
  subst ha4
  prog_steps 3
  have h111 := b111_len_alloc_encode_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt st
    vecNoneNicheWord chainCap ⟨fun _ => rfl, fun _ h => by rw [hvn_none] at h; cases h⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [show optVersionNegotiationPBFieldEncodedLen st.versionNegotiation = 0 by
    simp [hvn_none, optVersionNegotiationPBFieldEncodedLen]] at h111
  exact Entails.trans (by sep_perm) h111

set_option maxHeartbeats 800000 in
/-- `B77..B110 -> B111..B186`: top-level `PqRatchetState` encoding when `st.versionNegotiation = some vn`. -/
theorem b77_encode_state_ok (dqJt : Dfrac)
    (st : PqRatchetState) (vn : VersionNegotiationPB) (hvn_some : st.versionNegotiation = some vn)
    (vnCap : Nat) (hvnCap : vnCap < 2 ^ 63) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa) (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 a4 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp) (hk : StateEncodeCont)
    (ha4 : a4 = ab 0 + 0x1260#64 := by rfl) :
    (m.Heap pa sa ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
     OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
     OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
     ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
     ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) ⊢
      spqrWP 77, [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
        .int .w64 a4, .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr] := by
  subst ha4
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey; set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have h111 := b111_len_alloc_encode_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ dqJt st
    (BitVec.ofNat 64 vnCap) chainCap
    ⟨(fun h => by rw [hvn_some] at h; cases h), fun _ _ => ⟨vnCap, hvnCap, rfl⟩⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [hvn_some] at h111 ⊢; dsimp only [OptVersionNegotiationPBOwn]; enc1_open_vn_pb
  set vnFrame := m.Heap pa sa ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
      OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
      ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
      ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R
  have hk110 : vnFrame ⊢ spqrWP 110,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
       .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD),
       .int .w64 (BitVec.ofNat 64 lM), .int .w64 (BitVec.ofNat 64 lP)] := by
    dsimp only [vnFrame]; prog_steps_block
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn) := by
      rw [hvn_split]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv]
    rw [v5_hw_clz_wrap_eq]
    dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen, OptVersionNegotiationPBOwn] at h111
    refine apply_lhs (by sep_perm) hpackV ?_; exact Entails.trans (by sep_perm) h111
  have hk86 : vnFrame ⊢ spqrWP 86,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
       .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD), .int .w64 (BitVec.ofNat 64 lM)] := by
    dsimp only [vnFrame] at hk110 ⊢
    enc1_vn_chainParams_len 106,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
       .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD), .int .w64 (BitVec.ofNat 64 lM),
       .int .w64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
       .int .w64 (p.maxOooKeys.zeroExtend 64)],
      (m.Heap pa sa ∗ ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
       ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗ ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
       (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
         ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
       ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
       ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗ ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
       ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗ ptsTo (ab 0 + 0x128c#64) .full padV ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R),
      hk110,
      (rw [show lP = 0 by simp [lP, hp], hp] at hk110),
      (rw [hp] at hk110)
  have hk83 : vnFrame ⊢ spqrWP 83,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
       .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA), .int .w64 (BitVec.ofNat 64 lD)] := by
    dsimp only [vnFrame] at hk86 ⊢; enc1_step_i32_len hk86
  have hk79 : vnFrame ⊢ spqrWP 79,
      [.int .w64 sretPtr, .int .w64 dropCap, .int .w64 x23, .int .w64 (BitVec.ofNat 64 vnCap),
       .int .w64 (ab 0 + 0x1260#64), .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 keyLen, .int .w64 dropPtr,
       .int .w64 (BitVec.ofNat 64 lA)] := by
    dsimp only [vnFrame] at hk83 ⊢; enc1_step_i32_len hk83
  prog_steps_block; refine wp_if_split (fun hak0 => ?_) (fun hak0 => ?_)
  · exact wpBlockTerm_args_congr (Entails.trans (by dsimp only [vnFrame]; sep_perm) hk79) (by
      simp only [List.cons.injEq, Val.int.injEq, true_and, and_true]
      exact heq_of_eq (bytes_field_zero (bs := vn.authKey) (by omega) hak0))
  · prog_steps_block; rw [v5_bvClz_eq_countLeadingZeros, bytes_field_nonzero hak0]
    exact Entails.trans (by dsimp only [vnFrame]; sep_perm) hk79

end StateEncode1

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
