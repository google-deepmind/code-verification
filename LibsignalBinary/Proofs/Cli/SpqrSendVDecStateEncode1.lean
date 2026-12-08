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
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.CliSpqrSendDecomp
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.SpqrV1.ProtoRepr.Defs
import LibsignalBinary.Proofs.Cli.SpqrSendVarint
import LibsignalBinary.Proofs.Cli.SpqrSendMsgEncodeBase
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenBridge
import LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode3

/-!
# VDec `spqr::send::<Coins>` Top-Level `PqRatchetState` Encoding (`B76..B88`, `B104..B185`) (`Cli.SpqrSendVDecStateEncode1`)

Proves the inlined `PqRatchetState::encode_to_vec` path (`B76..B88`, `B104..B185`):
- `VersionNegotiation`, `Chain`, and `V1State` length computation (`B76..B118`),
- `Vec::with_capacity` allocation via `#3`/`#0` or empty-vec path (`B119..B127`),
- `VersionNegotiation` encoding (`B125..B156`),
- `Chain` encoding including the `links : List ChainEpochPB` loop (`B157..B182`),
- `V1State` outer header + dispatch to `b210_encode_v1_inner_ok` / `B186` (`B183..B185`),
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_comm sepConj_emp emp_sepConj
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pure_sepConj_intro_right
  sepExists_intro sepExists_elim sepExists_sepConj_left
  ptsTo_nil ptsTo_uninit_of_full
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
  varintLen varintLen_bounds u32VarintFieldEncodedLen i32VarintFieldEncodedLen
  bytesFieldEncodedLen versionNegotiationPBEncodedLen chainPBEncodedLen
  versionNegotiationPBEncodedLen_eq_proto chainPBEncodedLen_eq_proto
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
  optPqRatchetInnerFieldEncodedLen pqRatchetStateEncodedLen
  pqRatchetStateEncodedLen_eq_encodeState_length pqRatchetState_subbounds_of_lt
  optVersionNegotiationPBFieldEncodedLen_eq_proto optChainPBFieldEncodedLen_eq_proto
  optPqRatchetInnerFieldEncodedLen_eq_proto chainPB_encodedLen_eq_encode_length
)
open LibsignalBinary.Proofs.Cli.SpqrSendEncodedLenDefs (
  hw_clz_lsr6_eq_varintLen u32_field_nonzero u32_maxjump_nonzero
  i32_field_zero i32_field_nonzero bytes_field_zero bytes_field_nonzero
  ofNat_add_comm_eq ofNat_add_eq cmn_one_ofNat_false adds_ofNat_hs_false
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (cliSpqrSendCallees)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode2 (
  V1InnerWord0 encodeVarint_length_eq encodeMessage_length
  encodeBytesField_eq_of_ne_zero encodeBytesField_eq_nil_of_zero
  hw_clz_wrap_eq spqrByteVecOwn_unfold varintLen_ge_one varintLen_le_ten byteVec_peek_cap
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode3 (b210_encode_v1_inner_ok)
open GeneratedLean.VDec.CliSpqrSendDecomp (cliSpqrSendIR)
open VDec.IR (AllocaId IRReaches Val)

/-! ## 1. Pure Protobuf & Memory Peek Helpers -/

private theorem tag_varint_lt_128 {tag : BitVec 32} (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) :
    ((tag <<< 3) ||| 0#32).zeroExtend 64 < 128#64 := by
  rw [BitVec.or_zero]; bv_omega

private theorem encodeUint64Field_nil {tag : BitVec 32} {v : BitVec 64} (hz : (v == 0#64) = true) :
    encodeUint64Field tag v = [] := by
  simp [encodeUint64Field, hz]

private theorem encodeUint64Field_ne {tag : BitVec 32} {v : BitVec 64}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16) (hne : (v == 0#64) = false) :
    encodeUint64Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint v := by
  have hlt := tag_varint_lt_128 ht
  unfold encodeUint64Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]
  have hb : (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 := by bv_omega
  rw [hb]

private theorem encodeInt32Field_nil {tag : BitVec 32} {v : BitVec 32}
    (hz : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = true) :
    encodeInt32Field tag v = [] := by
  have htr : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega
  rw [htr] at hz
  simp [encodeInt32Field, hz]

private theorem encodeInt32Field_ne {tag : BitVec 32} {v : BitVec 32}
    (ht : 1 ≤ tag.toNat ∧ tag.toNat < 16)
    (hne : (BitVec.truncate 32 (BitVec.signExtend 64 v) == 0#32) = false) :
    encodeInt32Field tag v = [((tag <<< 3) ||| 0#32).truncate 8] ++ encodeVarint (v.signExtend 64) := by
  have htr : BitVec.truncate 32 (BitVec.signExtend 64 v) = v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_signExtend, hi]; omega
  rw [htr] at hne
  have hlt := tag_varint_lt_128 ht
  unfold encodeInt32Field encodeKey encodeVarint encodeVarintAux WireType.toU32
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlt]
  have hb : (((tag <<< 3) ||| 0#32).zeroExtend 64).truncate 8 = ((tag <<< 3) ||| 0#32).truncate 8 := by bv_omega
  rw [hb]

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
  apply sepExists_elim; intro pad
  apply pure_sepConj_elim_left; intro hbd
  refine Entails.trans (sepConj_mono_left _ (byteVec_peek_cap block ptr ed.next)) ?_
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
  rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcap
  set tail := SpqrByteVecOwn block (ptr + 0x18#64) .full ed.prev ∗
      ptsToU32 (ptr + 0x30#64) .full ed.ctr ∗ ptsTo (ptr + 0x34#64) .full pad
  have hmove : ((ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ∗
      ⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full ed.next⌝) ∗ tail) ⊢
      (⌜ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full ed.next⌝ ∗
       ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) := by sep_perm
  refine Entails.trans hmove ?_
  apply pure_sepConj_elim_left; intro hback0
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ (r0 ∗ tail))
  refine pure_sepConj_intro_left hcap ?_
  have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ (r0 ∗ tail)) ⊢
      EpochDirectionPBOwn block ptr .full ed := by
    unfold EpochDirectionPBOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    refine pure_sepConj_intro_left hbd ?_
    dsimp only [tail]; sep_rw [hback0]; sep_perm
  exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

private theorem peek_tagged_v1 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (pb : V1State) (is : V1State.InnerState) (w : BitVec 64) (rest : SepProp)
    (his : pb.innerState = some is) (hw3 : w + 3#64 ≠ 0#64) (hw2 : w + 2#64 ≠ 0#64)
    (hw0 : V1InnerWord0 is w)
    (hback : (ptsToU64 ptr .full w ∗ rest) ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (PqRatchetState.Inner.v1 pb))) :
    (ptsToU64 ptr .full w ∗ rest) ⊢
      ∃ₛ w' : BitVec 64, ∃ₛ r' : SepProp,
        ⌜(some (PqRatchetState.Inner.v1 pb) = none → w' = nicheMinus3Word) ∧
         (∀ pb' : V1State, some (PqRatchetState.Inner.v1 pb) = some (PqRatchetState.Inner.v1 pb') →
            w' + 3#64 ≠ 0#64 ∧
            (pb'.innerState = none → w' = nicheMinus2Word) ∧
            (∀ is' : V1State.InnerState, pb'.innerState = some is' → w' + 2#64 ≠ 0#64 ∧ V1InnerWord0 is' w'))⌝ ∗
        ptsToU64 ptr .full w' ∗ r' ∗
        ⌜(ptsToU64 ptr .full w' ∗ r' ⊢ OptPqRatchetInnerPBOwn block ptr .full (some (PqRatchetState.Inner.v1 pb)))⌝ := by
  refine Entails.trans ?_ (sepExists_intro _ w)
  refine Entails.trans ?_ (sepExists_intro _ rest)
  refine pure_sepConj_intro_left ⟨by simp, fun pb' h => ?_⟩ ?_
  · injection h with h1; injection h1 with h2; subst h2
    refine ⟨hw3, ?_, ?_⟩
    · intro h3; rw [his] at h3; cases h3
    · intro is' h3; rw [his] at h3; injection h3 with h4; subst h4; exact ⟨hw2, hw0⟩
  · exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)

/-- Peek the leading 64-bit discriminant word of `OptPqRatchetInnerPBOwn` at `ptr`. -/
private theorem optPqRatchetInner_peek_word0 (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (opt : Option PqRatchetState.Inner) :
    OptPqRatchetInnerPBOwn block ptr .full opt ⊢
      ∃ₛ w : BitVec 64, ∃ₛ rest : SepProp,
        ⌜(opt = none → w = nicheMinus3Word) ∧
         (∀ pb : V1State, opt = some (.v1 pb) →
            w + 3#64 ≠ 0#64 ∧
            (pb.innerState = none → w = nicheMinus2Word) ∧
            (∀ is : V1State.InnerState, pb.innerState = some is → w + 2#64 ≠ 0#64 ∧ V1InnerWord0 is w))⌝ ∗
        ptsToU64 ptr .full w ∗ rest ∗
        ⌜(ptsToU64 ptr .full w ∗ rest ⊢ OptPqRatchetInnerPBOwn block ptr .full opt)⌝ := by
  cases opt with
  | none =>
    conv_lhs => dsimp only [OptPqRatchetInnerPBOwn]
    apply sepExists_elim; intro tail
    apply pure_sepConj_elim_left; intro ht
    refine Entails.trans ?_ (sepExists_intro _ nicheMinus3Word)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full tail))
    refine pure_sepConj_intro_left ⟨fun _ => rfl, fun _ h => by cases h⟩ ?_
    have hback : (ptsToU64 ptr .full nicheMinus3Word ∗ ptsTo (ptr + 8#64) .full tail) ⊢
        OptPqRatchetInnerPBOwn block ptr .full none := by
      dsimp only [OptPqRatchetInnerPBOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ht Entails.rfl
    exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)
  | some inn =>
    cases inn with
    | v1 pb =>
      conv_lhs => dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]
      cases his : pb.innerState with
      | none =>
        apply sepExists_elim; intro tail
        apply pure_sepConj_elim_left; intro ht
        refine Entails.trans ?_ (sepExists_intro _ nicheMinus2Word)
        refine Entails.trans ?_ (sepExists_intro _ (ptsTo (ptr + 8#64) .full tail))
        refine pure_sepConj_intro_left ⟨by simp, fun pb' h => ?_⟩ ?_
        · injection h with h1; injection h1 with h2; subst h2
          exact ⟨by decide, fun _ => rfl, fun _ h3 => by rw [his] at h3; cases h3⟩
        · have hback : (ptsToU64 ptr .full nicheMinus2Word ∗ ptsTo (ptr + 8#64) .full tail) ⊢
              OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)) := by
            dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
            refine Entails.trans ?_ (sepExists_intro _ tail)
            exact pure_sepConj_intro_left ht Entails.rfl
          exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)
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
            refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
            refine Entails.trans ?_ (sepExists_intro _ rest)
            refine pure_sepConj_intro_left ⟨by simp, fun pb' h => ?_⟩ ?_
            · injection h with h1; injection h1 with h2; subst h2
              refine ⟨by decide, ?_, ?_⟩
              · intro h3; rw [his] at h3; cases h3
              · intro is' h3; rw [his] at h3; injection h3 with h4; subst h4
                exact ⟨by decide, by dsimp only [V1InnerWord0]; rw [huc]⟩
            · have hback : (ptsToU64 ptr .full vecNoneNicheWord ∗ rest) ⊢
                  OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)) := by
                dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
                dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
                refine pure_sepConj_intro_left hbd ?_
                have hU : (ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tailU) ⊢
                    SpqrSendOwn.OptUnchunkedCt1SentPBOwn block ptr .full none := by
                  dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn]
                  refine Entails.trans ?_ (sepExists_intro _ tailU)
                  exact pure_sepConj_intro_left htU Entails.rfl
                dsimp only [rest]; sep_rw [hU]; sep_perm
              have hre0 : ((ptsToU64 ptr .full vecNoneNicheWord ∗ ptsTo (ptr + 8#64) .full tailU) ∗
                  SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                  SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk) ⊢
                  (ptsToU64 ptr .full vecNoneNicheWord ∗ rest) := by dsimp only [rest]; sep_perm
              exact Entails.trans (Entails.trans hre0 (pure_sepConj_intro_right hback Entails.rfl)) (by sep_perm)
          | some u =>
            conv_lhs => dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hbu
            have hassoc : ((SpqrByteVecOwn block ptr .full u.hdr ∗
                SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗
                (SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                 SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk)) ⊢
                (SpqrByteVecOwn block ptr .full u.hdr ∗
                ((SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                  SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                  SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                  ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗
                 (SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                  SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk))) := by sep_perm
            refine Entails.trans hassoc (Entails.trans (sepConj_mono_left _ (byteVec_peek_cap block ptr u.hdr)) ?_)
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro capU
            rw [sepExists_sepConj_left]; apply sepExists_elim; intro r0
            rw [sepConj_assoc]; apply pure_sepConj_elim_left; intro hcapU
            set tail := (SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                ptsToU64 (ptr + 0x78#64) .full u.epoch) ∗
                (SpqrSendOwn.OptPolyEncoderPBOwn block (ptr + 0x80#64) .full v.sendingCt1 ∗
                 SpqrSendOwn.OptPolyDecoderPBOwn block (ptr + 0xb8#64) .full v.receivingEk)
            have hmove : ((ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ r0 ∗
                ⌜ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full u.hdr⌝) ∗ tail) ⊢
                (⌜ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ r0 ⊢ SpqrByteVecOwn block ptr .full u.hdr⌝ ∗
                 ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ (r0 ∗ tail)) := by sep_perm
            refine Entails.trans (Entails.trans (by dsimp only [tail]; sep_perm) hmove) ?_
            apply pure_sepConj_elim_left; intro hback0
            refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capU))
            refine Entails.trans ?_ (sepExists_intro _ (r0 ∗ tail))
            refine pure_sepConj_intro_left ⟨by simp, fun pb' h => ?_⟩ ?_
            · injection h with h1; injection h1 with h2; subst h2
              refine ⟨by bv_omega, ?_, ?_⟩
              · intro h3; rw [his] at h3; cases h3
              · intro is' h3
                rw [his] at h3; injection h3 with h4; subst h4
                exact ⟨by bv_omega, by dsimp only [V1InnerWord0]; rw [huc]; exact ⟨capU, hcapU, rfl⟩⟩
            · have hback : (ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ (r0 ∗ tail)) ⊢
                  OptPqRatchetInnerPBOwn block ptr .full (some (.v1 pb)) := by
                dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
                dsimp only [SpqrSendOwn.ChunkedCt1SampledPBOwn]; rw [huc]
                refine pure_sepConj_intro_left hbd ?_
                have hU : (ptsToU64 ptr .full (BitVec.ofNat 64 capU) ∗ r0 ∗
                    SpqrByteVecOwn block (ptr + 0x18#64) .full u.es ∗
                    SpqrByteVecOwn block (ptr + 0x30#64) .full u.ct1 ∗
                    SpqrSendOwn.OptProtoAuthenticatorOwn block (ptr + 0x48#64) .full u.auth ∗
                    ptsToU64 (ptr + 0x78#64) .full u.epoch) ⊢
                    SpqrSendOwn.OptUnchunkedCt1SentPBOwn block ptr .full (some u) := by
                  dsimp only [SpqrSendOwn.OptUnchunkedCt1SentPBOwn, SpqrSendOwn.UnchunkedCt1SentPBOwn]
                  refine pure_sepConj_intro_left hbu ?_
                  sep_rw [hback0]; sep_perm
                dsimp only [tail]; sep_rw [hU]; sep_perm
              exact Entails.trans (pure_sepConj_intro_right hback Entails.rfl) (by sep_perm)
        | keysUnsampled v | keysSampled v | headerSent v | ct1Received v | ekSentCt1Received v
        | noHeaderReceived v | headerReceived v | ekReceivedCt1Sampled v | ct1Acknowledged v | ct2Sampled v =>
          apply sepExists_elim; intro tail
          apply pure_sepConj_elim_left; intro ht
          refine peek_tagged_v1 block ptr pb _ _ _ his (by decide) (by decide) rfl ?_
          dsimp only [OptPqRatchetInnerPBOwn, V1StatePBOwn]; rw [his]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          exact pure_sepConj_intro_left ht Entails.rfl

private theorem vecHdr_alloc_to_capOwn (vecPtr bufPtr : BitVec 64) (cap : Nat)
    (hvf : VecCapFacts vecPtr bufPtr cap) :
    (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
     ptsToU64 (vecPtr + 16#64) .full 0#64 ∗
     ptsToUninit bufPtr cap) ⊢
    SpqrByteVecCapOwn vecPtr bufPtr cap [] := by
  unfold SpqrByteVecCapOwn
  refine pure_sepConj_intro_left ⟨hvf.1, Nat.zero_le _, hvf.2.1, hvf.2.2.1, hvf.2.2.2⟩ ?_
  simp only [List.length_nil, Nat.sub_zero, BitVec.add_zero]
  by_cases hc : cap = 0
  · subst hc; simp only [ite_true]
    have hu : ptsToUninit bufPtr 0 ⊢ emp := by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl
    sep_rw [hu]; sep_perm
  · simp only [hc, ite_false]
    have hnil : emp ⊢ ptsTo bufPtr .full ([] : List (BitVec 8)) := by rw [ptsTo_nil]; exact Entails.rfl
    sep_rw [hnil]; sep_perm

private theorem ptsToUninit_split3_24 (ptr : BitVec 64) (hbd : ptr.toNat + 24 ≤ 2 ^ 64) :
    ptsToUninit ptr 24 ⊢
      ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 8 ∗ ptsToUninit (ptr + 16#64) 8 := by
  have h1 := uninit_split_at ptr 0 8 24 (by omega) hbd
  simp only [BitVec.add_zero, Nat.zero_add] at h1
  have h2 := uninit_split_at ptr 8 8 24 (by omega) hbd
  have h88 : BitVec.ofNat 64 (8 + 8) = 16#64 := rfl
  rw [h88] at h2
  rw [h1, h2]; exact Entails.rfl

/-! ## 2. Local Push Macro & Stage 3: `V1State` Outer Header (`B183..B185`) -/

local macro "enc1_open_push" bufPtr:ident capS:ident hvf:ident curBs:term : tactic =>
  `(tactic| (
    ir_sep_rw [spqrByteVecCapOwn_drop_pure $capS $curBs (by (try simp only [List.length_append, List.length_singleton]); omega)]
    ir_sep_rw [uninit_split_at $bufPtr (List.length $curBs) 1 $capS (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.2.2]
    ir_enter; ir_steps; ir_branch_bv hcap_eq
    · exfalso; exact bv64_cap_ne_len (by (try simp only [List.length_append, List.length_singleton]); omega) ($hvf).2.1 hcap_eq
  ))

/-- `B183..B185`: encodes `st.inner : Option PqRatchetState.Inner` (tag 3 = `0x1a`), dispatching
`B210` via `b210_encode_v1_inner_ok` and joining `B186`. -/
private theorem b183_encode_v1_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (inn : Option PqRatchetState.Inner) (v1W0 : BitVec 64)
    (hw : (inn = none → v1W0 = nicheMinus3Word) ∧
          (∀ pb : V1State, inn = some (.v1 pb) →
             v1W0 + 3#64 ≠ 0#64 ∧
             (pb.innerState = none → v1W0 = nicheMinus2Word) ∧
             (∀ is : V1State.InnerState, pb.innerState = some is → v1W0 + 2#64 ≠ 0#64 ∧ V1InnerWord0 is v1W0)))
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (match inn with | none => [] | some i => PqRatchetState.Inner.encode i).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr chainCap x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
         (bs0 ++ match inn with | none => [] | some i => PqRatchetState.Inner.encode i) ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 183
      [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full inn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  cases inn with
  | none =>
    have hw3 : v1W0 = nicheMinus3Word := hw.1 rfl
    subst hw3; ir_enter; ir_branch_bv hbr
    · simp only [List.append_nil] at hk
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [nicheMinus3Word] at hbr
  | some i =>
    cases i with
    | v1 pb =>
      dsimp only at hcap
      obtain ⟨hne3, hnone2, hsome2⟩ := hw.2 pb rfl
      have hlen_v1 : (PqRatchetState.Inner.encode (.v1 pb)).length =
          1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
        dsimp only [PqRatchetState.Inner.encode, V1State.encodedLen]
        exact encodeMessage_length V1State.encodeRaw 3#32 (by decide) pb
      have hfit_pb : V1State.encodedLen pb < 2 ^ 63 := by have := hvf.2.1; omega
      ir_enter; ir_branch_bv hbr
      · exfalso; exact hne3 (of_decide_eq_true hbr)
      · dsimp only [OptPqRatchetInnerPBOwn] at hk ⊢
        enc1_open_push bufPtr capS hvf bs0
        · ir_enter; ir_steps
          ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x1a#8 hvf (by omega)]
          ir_call (prostEncodedLenSpec (ab 0 + 0x12e0#64) (V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full pb)
            (V1State.encodedLen pb) 80)
          · ir_pure_left hr0; subst hr0
            ir_steps
            ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (V1State.encodedLen pb))
              (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x1a#8]))
            · set bs1 := bs0 ++ [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (V1State.encodedLen pb))
              have hbs1_len : bs1.length + (V1State.encodeRaw pb).length ≤ capS := by
                simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢
                dsimp only [V1State.encodedLen] at hlen_v1 ⊢; omega
              ir_steps; ir_branch_bv hne2
              · cases his : pb.innerState with
                | none =>
                  exfalso; have hw2 := hnone2 his; rw [hw2] at hne2; simp [nicheMinus2Word] at hne2
                | some is =>
                  obtain ⟨_, hwis⟩ := hsome2 is his
                  have hpb_eq : pb = ⟨some is⟩ := by cases pb; simp_all
                  rw [hpb_eq] at hk ⊢
                  refine VDec.IR.IRReaches.conseq (by sep_perm)
                    (b210_encode_v1_inner_ok pl m F K B abortPre callocStack ab retQ dqJt is v1W0 hwis
                      bufPtr capS bs1 (by rw [hpb_eq] at hbs1_len; exact hbs1_len) hvf
                      sretPtr dropCap dropPtr chainCap x23 _ ?_)
                  have heq : bs1 ++ V1State.InnerState.encode is =
                      bs0 ++ PqRatchetState.Inner.encode (.v1 ⟨some is⟩) := by
                    have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                    simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                      V1State.encodeRaw, hpb_eq, List.append_assoc]
                  rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
              · cases his : pb.innerState with
                | some is =>
                  exfalso; exact (hsome2 is his).1 (by
                    have : (v1W0 + 2#64 == 0#64) = true := by
                      cases h : (v1W0 + 2#64 == 0#64) <;> simp_all
                    exact of_decide_eq_true this)
                | none =>
                  have heq : bs1 = bs0 ++ PqRatchetState.Inner.encode (.v1 pb) := by
                    have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                    simp only [bs1, PqRatchetState.Inner.encode, encodeMessage, hk3, V1State.encodedLen,
                      V1State.encodeRaw, his, List.append_nil, List.append_assoc]
                  rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
            · exact ⟨BitVec.ofNat 64 (V1State.encodedLen pb), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x1a#8], rfl⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton, encodeVarint_length_eq]; omega⟩
          · exact ⟨ab 0 + 0x12e0#64, .full, pb, rfl⟩
          · exact ⟨rfl, hfit_pb⟩

/-! ## 3. Stage 2B: `ChainPB` Encoding & `links` Induction Loop (`B157..B182`) -/

private theorem mul112_ne_112 (n : Nat) (hn : 2 ≤ n) (hlt : n * 112 < 2 ^ 63)
    (h : (BitVec.ofNat 64 (n * 112) == 112#64) = true) : False := by
  have h1 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  have h2 : (112#64 : BitVec 64).toNat = 112 := rfl
  have hlt64 : n * 112 < 2 ^ 64 := lt_trans hlt (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, h2] at h1
  omega

set_option maxHeartbeats 1600000 in
/-- `B168..B173, B167 -> B174`: encodes a non-empty suffix `e :: es` of `ChainPB.links` (`0x70` B stride). -/
private theorem b168_chain_links_loop_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (bufPtr : BitVec 64) (capS : Nat) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (sretPtr dropCap dropPtr v1W0 x23 : BitVec 64)
    (epochs : List ChainEpochPB) (hne : epochs ≠ [])
    (curPtr : BitVec 64) (bs : List (BitVec 8)) (R : SepProp)
    (hrem_lt : epochs.length * 112 < 2 ^ 63)
    (hcap : bs.length + (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs).length ≤ capS)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 174
      [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
         (bs ++ encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 epochs) ∗
       ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 168
      [.i64 curPtr, .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 (BitVec.ofNat 64 (epochs.length * 112)),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs ∗
       ChainEpochPBSliceOwn m.Block curPtr .full epochs ∗ R) := by
  induction epochs generalizing curPtr bs R with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    rw [encodeRepeatedMessage_cons] at hcap hk
    have he_len := encodeMessage_length ChainEpochPB.encodeRaw 3#32 (by decide) e
    have hfit_e : ChainEpochPB.encodedLen e < 2 ^ 63 := by
      dsimp only [ChainEpochPB.encodedLen]; simp only [List.length_append] at hcap; have := hvf.2.1; omega
    dsimp only [ChainEpochPBSliceOwn] at hk ⊢
    -- CPS join at B167 (step rem -= 0x70, curPtr += 0x70)
    have hk167 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 167
        [.i64 (BitVec.ofNat 64 ((e :: rest).length * 112)), .i64 curPtr,
         .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ∗
         ChainEpochPBOwn m.Block curPtr .full e ∗ ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) := by
      have hsub : BitVec.ofNat 64 ((e :: rest).length * 112) - 0x70#64 = BitVec.ofNat 64 (rest.length * 112) := by
        apply BitVec.eq_of_toNat_eq; simp only [List.length_cons, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      ir_enter; ir_branch_bv hdone
      · cases rest with
        | nil =>
          simp only [encodeRepeatedMessage_nil, List.append_nil] at hk
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk
        | cons e2 rest2 =>
          exact False.elim (mul112_ne_112 (e :: e2 :: rest2).length (by simp) hrem_lt hdone)
      · cases rest with
        | nil => exfalso; simp at hdone
        | cons e2 rest2 =>
          rw [hsub]
          set R' := ChainEpochPBOwn m.Block curPtr .full e ∗ R
          have hcat : bs ++ (encodeMessage ChainEpochPB.encodeRaw 3#32 e ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: rest2)) =
              (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) ++
              encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: rest2) :=
            (List.append_assoc _ _ _).symm
          rw [hcat] at hk
          have hrem_lt2 : (e2 :: rest2).length * 112 < 2 ^ 63 :=
            lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by decide)) hrem_lt
          have hcap2 : (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e).length +
              (encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 (e2 :: rest2)).length ≤ capS := by
            rw [List.length_append, Nat.add_assoc]; rw [List.length_append] at hcap; exact hcap
          have hsub_ih := ih (by simp) (curPtr + 0x70#64) (bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e) R'
            hrem_lt2 hcap2 (VDec.IR.IRReaches.conseq (by dsimp only [R']; sep_perm) hk)
          exact VDec.IR.IRReaches.conseq (by dsimp only [R']; sep_perm) hsub_ih
    have hpush_len : bs.length + 1 ≤ capS := by simp only [List.length_append] at hcap; omega
    enc1_open_push bufPtr capS hvf bs
    · ir_enter; ir_steps
      ir_sep_rw [spqrByteVecCapOwn_close_byte bs 0x1a#8 hvf hpush_len]
      ir_call (prostEncodedLenSpec curPtr (ChainEpochPBOwn m.Block curPtr .full e) (ChainEpochPB.encodedLen e) 16)
      · ir_pure_left hr0; subst hr0
        ir_steps
        ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
          (ab 0 + 0x590#64) bufPtr capS (bs ++ [0x1a#8]))
        · set bs1 := bs ++ [0x1a#8] ++ encodeVarint (BitVec.ofNat 64 (ChainEpochPB.encodedLen e))
          have hbs1_len : bs1.length + (ChainEpochPB.encodeRaw e).length ≤ capS := by
            simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
              ChainEpochPB.encodedLen] at hcap he_len ⊢; omega
          dsimp only [ChainEpochPBOwn]
          ir_pure_left hbdE
          have hpackE : (OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
              OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv) ⊢
              ChainEpochPBOwn m.Block curPtr .full e :=
            pure_sepConj_intro_left hbdE Entails.rfl
          -- CPS join at B171 (recv field, tag 2)
          have hk171 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 171
              [.i64 curPtr, .i64 (BitVec.ofNat 64 ((e :: rest).length * 112)),
               .i64 (BitVec.zeroExtend 64 0x1a#32), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 v1W0, .i64 x23]
              (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
                 (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) ∗
               OptEpochDirectionPBOwn m.Block curPtr .full e.send ∗
               OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full e.recv ∗
               ChainEpochPBSliceOwn m.Block (curPtr + 0x70#64) .full rest ∗ R) := by
            cases hrecv : e.recv with
            | none =>
              have hopenR : OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full none ⊢
                ∃ₛ tailR, ⌜(curPtr + 0x38#64).toNat + 56 ≤ 2 ^ 64 ∧ tailR.length = 48⌝ ∗
                  ptsToU64 (curPtr + 0x38#64) .full vecNoneNicheWord ∗
                  ptsTo (curPtr + 0x38#64 + 8#64) .full tailR := Entails.rfl
              ir_sep_rw [hopenR]
              ir_exists tailR; ir_pure_left htailR
              ir_enter; ir_steps; ir_branch_bv hbrR
              · have hreR : (ptsToU64 (curPtr + 0x38#64) .full vecNoneNicheWord ∗
                    ptsTo (curPtr + 0x38#64 + 8#64) .full tailR) ⊢
                    OptEpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full none := by
                  dsimp only [OptEpochDirectionPBOwn]
                  refine Entails.trans ?_ (sepExists_intro _ tailR)
                  exact pure_sepConj_intro_left htailR Entails.rfl
                ir_sep_rw [hreR]
                rw [hrecv] at hpackE
                ir_sep_rw [hpackE]
                have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send =
                    bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
                  have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                  simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
                    hrecv, encodeOptMessage, List.append_nil, List.append_assoc]
                rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk167
              · exfalso; simp [vecNoneNicheWord] at hbrR
            | some edR =>
              dsimp only [OptEpochDirectionPBOwn]
              ir_sep_rw [epochDir_peek_cap m.Block (curPtr + 0x38#64) edR]
              ir_exists capR; ir_exists restR; ir_pure_left hcapR; ir_pure_left hbackR
              ir_enter; ir_steps; ir_branch_bv hbrR
              · exfalso; exact cmn_one_ofNat_false hcapR hbrR
              · ir_sep_rw [hbackR]; ir_enter
                ir_call (prostMsgEncodeDynTagCapSpec 2#32 (curPtr + 0x38#64) (ab 0 + 0x590#64) bufPtr
                  (EpochDirectionPBOwn m.Block (curPtr + 0x38#64) .full edR)
                  (encodeMessage EpochDirectionPB.encodeRaw 2#32 edR) capS
                  (bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send) 112)
                · ir_steps
                  rw [hrecv] at hpackE; dsimp only [OptEpochDirectionPBOwn] at hpackE
                  ir_sep_rw [hpackE]
                  have heq : bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send ++
                      encodeMessage EpochDirectionPB.encodeRaw 2#32 edR =
                      bs ++ encodeMessage ChainEpochPB.encodeRaw 3#32 e := by
                    have hk3 : encodeKey 3#32 .lengthDelimited = [0x1a#8] := rfl
                    simp only [bs1, encodeMessage, hk3, ChainEpochPB.encodedLen, ChainEpochPB.encodeRaw,
                      hrecv, encodeOptMessage, List.append_assoc]
                  rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk167
                · exact ⟨2#32, curPtr + 0x38#64, ab 0 + 0x590#64, bufPtr, .full, edR, capS,
                    bs1 ++ encodeOptMessage EpochDirectionPB.encodeRaw 1#32 e.send, rfl⟩
                · exact ⟨by decide, rfl, rfl, by decide, by decide, by
                    dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hrecv] at hbs1_len
                    simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
          -- send field (tag 1)
          cases hsend : e.send with
          | none =>
            rw [hsend] at hk171; simp only [encodeOptMessage, List.append_nil] at hk171
            have hopenS : OptEpochDirectionPBOwn m.Block curPtr .full none ⊢
              ∃ₛ tailS, ⌜curPtr.toNat + 56 ≤ 2 ^ 64 ∧ tailS.length = 48⌝ ∗
                ptsToU64 curPtr .full vecNoneNicheWord ∗
                ptsTo (curPtr + 8#64) .full tailS := Entails.rfl
            ir_sep_rw [hopenS]
            ir_exists tailS; ir_pure_left htailS
            ir_steps; ir_branch_bv hbrS
            · have hreS : (ptsToU64 curPtr .full vecNoneNicheWord ∗ ptsTo (curPtr + 8#64) .full tailS) ⊢
                  OptEpochDirectionPBOwn m.Block curPtr .full none := by
                dsimp only [OptEpochDirectionPBOwn]
                refine Entails.trans ?_ (sepExists_intro _ tailS)
                exact pure_sepConj_intro_left htailS Entails.rfl
              ir_sep_rw [hreS]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk171
            · exfalso; simp [vecNoneNicheWord] at hbrS
          | some edS =>
            rw [hsend] at hk171; dsimp only [encodeOptMessage, OptEpochDirectionPBOwn] at hk171 ⊢
            ir_sep_rw [epochDir_peek_cap m.Block curPtr edS]
            ir_exists capS0; ir_exists restS0; ir_pure_left hcapS0; ir_pure_left hbackS0
            ir_steps; ir_branch_bv hbrS
            · exfalso; exact cmn_one_ofNat_false hcapS0 hbrS
            · ir_sep_rw [hbackS0]; ir_enter
              ir_call (prostMsgEncodeDynTagCapSpec 1#32 curPtr (ab 0 + 0x590#64) bufPtr
                (EpochDirectionPBOwn m.Block curPtr .full edS)
                (encodeMessage EpochDirectionPB.encodeRaw 1#32 edS) capS bs1 112)
              · ir_steps; exact VDec.IR.IRReaches.conseq (by sep_perm) hk171
              · exact ⟨1#32, curPtr, ab 0 + 0x590#64, bufPtr, .full, edS, capS, bs1, rfl⟩
              · exact ⟨by decide, rfl, rfl, by decide, by decide, by
                  dsimp only [ChainEpochPB.encodeRaw] at hbs1_len; rw [hsend] at hbs1_len
                  simp only [encodeOptMessage, List.length_append] at hbs1_len ⊢; omega⟩
        · exact ⟨BitVec.ofNat 64 (ChainEpochPB.encodedLen e), ab 0 + 0x590#64, bufPtr, capS, bs ++ [0x1a#8], rfl⟩
        · exact ⟨rfl, rfl, by
            simp only [List.length_append, List.length_singleton, encodeVarint_length_eq,
              ChainEpochPB.encodedLen] at hcap he_len ⊢; omega⟩
      · exact ⟨curPtr, .full, e, rfl⟩

set_option maxHeartbeats 1600000 in
/-- `B157..B182 -> B183`: encodes `optChain : Option ChainPB` (tag 2 = `0x12`), joining `B183`. -/
private theorem b157_encode_chain_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (optChain : Option ChainPB) (chainCap : BitVec 64)
    (hchW : (optChain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, optChain = some ch → ∃ cap : Nat, cap * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 cap))
    (bufPtr : BitVec 64) (capS : Nat) (bs0 : List (BitVec 8))
    (hcap : bs0.length + (encodeOptMessage ChainPB.encodeRaw 2#32 optChain).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 183
      [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS
         (bs0 ++ encodeOptMessage ChainPB.encodeRaw 2#32 optChain) ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 157
      [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS bs0 ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full optChain ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ R) := by
  cases optChain with
  | none =>
    have hw := hchW.1 rfl; subst hw
    ir_enter; ir_branch_bv hbr
    · simp only [encodeOptMessage, List.append_nil] at hk
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨capCh, hcapCh, hw⟩ := hchW.2 ch rfl
    dsimp only [encodeOptMessage, OptChainPBOwn] at hcap hk ⊢
    have hch_msg_len := encodeMessage_length ChainPB.encodeRaw 2#32 (by decide) ch
    have hfit_ch : ChainPB.encodedLen ch < 2 ^ 63 := by
      dsimp only [ChainPB.encodedLen]; have := hvf.2.1; omega
    ir_enter; rw [hw]; ir_branch_bv hbr
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · enc1_open_push bufPtr capS hvf bs0
      · ir_enter; ir_steps
        ir_sep_rw [spqrByteVecCapOwn_close_byte bs0 0x12#8 hvf (by omega)]
        ir_call (prostEncodedLenSpec (ab 0 + 0x1290#64) (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
          (ChainPB.encodedLen ch) 96)
        · ir_pure_left hr0; subst hr0
          ir_steps
          ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (ChainPB.encodedLen ch))
            (ab 0 + 0x590#64) bufPtr capS (bs0 ++ [0x12#8]))
          · set bs1 := bs0 ++ [0x12#8] ++ encodeVarint (BitVec.ofNat 64 (ChainPB.encodedLen ch))
            have hbs1_len : bs1.length + (ChainPB.encodeRaw ch).length ≤ capS := by
              simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq,
                ChainPB.encodedLen] at hcap hch_msg_len ⊢; omega
            dsimp only [ChainPBOwn]
            ir_exists capL; ir_exists ptrL; ir_pure_left hcL
            have ha1 : ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 := by bv_omega
            have ha2 : ab 0 + 0x1290#64 + 0x10#64 = ab 0 + 0x12a0#64 := by bv_omega
            have ha3 : ab 0 + 0x1290#64 + 0x18#64 = ab 0 + 0x12a8#64 := by bv_omega
            have ha4 : ab 0 + 0x1290#64 + 0x30#64 = ab 0 + 0x12c0#64 := by bv_omega
            have ha5 : ab 0 + 0x1290#64 + 0x38#64 = ab 0 + 0x12c8#64 := by bv_omega
            have ha6 : ab 0 + 0x1290#64 + 0x40#64 = ab 0 + 0x12d0#64 := by bv_omega
            have ha7 : ab 0 + 0x1290#64 + 0x4c#64 = ab 0 + 0x12dc#64 := by bv_omega
            rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
            have hpackCh : (ptsToU64 (ab 0 + 0x1290#64) .full (BitVec.ofNat 64 capL) ∗
                ptsToU64 (ab 0 + 0x1298#64) .full ptrL ∗
                ptsToU64 (ab 0 + 0x12a0#64) .full (BitVec.ofNat 64 ch.links.length) ∗
                (if capL = 0 then emp else ChainEpochPBSliceOwn m.Block ptrL .full ch.links ∗
                  (if Dfrac.full = .full then ptsToUninit (ptrL + BitVec.ofNat 64 (ch.links.length * 112))
                      ((capL - ch.links.length) * 112) ∗ m.Block ptrL (capL * 112) else emp)) ∗
                SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
                ptsToU64 (ab 0 + 0x12c0#64) .full ch.currentEpoch ∗
                ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
                OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
                ptsToU32 (ab 0 + 0x12dc#64) .full ch.direction) ⊢
                ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch := by
              dsimp only [ChainPBOwn]; rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7]
              refine Entails.trans ?_ (sepExists_intro _ capL)
              refine Entails.trans ?_ (sepExists_intro _ ptrL)
              exact pure_sepConj_intro_left hcL Entails.rfl
            set f1 := encodeInt32Field 1#32 ch.direction
            set f2 := encodeUint64Field 2#32 ch.currentEpoch
            set f3 := encodeRepeatedMessage ChainEpochPB.encodeRaw 3#32 ch.links
            set f4 := encodeBytesField 4#32 ch.nextRoot
            set f5 := encodeUint64Field 5#32 ch.sendEpoch
            set f6 := encodeOptMessage ChainParamsPB.encodeRaw 6#32 ch.params
            have htot : bs1.length + (f1.length + f2.length + f3.length + f4.length + f5.length + f6.length) ≤ capS := by
              dsimp only [ChainPB.encodeRaw] at hbs1_len
              simp only [f1, f2, f3, f4, f5, f6, List.length_append] at hbs1_len ⊢; omega
            -- Frame for the remaining chain fields
            set chRest := ptsToU64 (ab 0 + 0x1290#64) .full (BitVec.ofNat 64 capL) ∗
                ptsToU64 (ab 0 + 0x1298#64) .full ptrL ∗
                ptsToU64 (ab 0 + 0x12a0#64) .full (BitVec.ofNat 64 ch.links.length) ∗
                (if capL = 0 then emp else ChainEpochPBSliceOwn m.Block ptrL .full ch.links ∗
                  (if Dfrac.full = .full then ptsToUninit (ptrL + BitVec.ofNat 64 (ch.links.length * 112))
                      ((capL - ch.links.length) * 112) ∗ m.Block ptrL (capL * 112) else emp)) ∗
                SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot ∗
                ptsToU64 (ab 0 + 0x12c0#64) .full ch.currentEpoch ∗
                ptsToU64 (ab 0 + 0x12c8#64) .full ch.sendEpoch ∗
                OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full ch.params ∗
                ptsToU32 (ab 0 + 0x12dc#64) .full ch.direction ∗
                ptsToU64 (ab 0 + 0x10#64) .full (BitVec.ofNat 64 capCh) ∗ R
            -- CPS B181: params (field 6)
            have hk181 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 181
                [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 (BitVec.ofNat 64 capCh), .i64 x23]
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5) ∗ chRest) := by
              dsimp only [chRest]
              cases hp : ch.params with
              | none =>
                dsimp only [OptChainParamsPBOwn]
                ir_exists tailP; ir_pure_left htailP
                ir_enter; ir_steps; ir_branch_bv hbrP
                · have hreP : (ptsToU32 (ab 0 + 0x12d0#64) .full 0#32 ∗ ptsTo (ab 0 + 0x12d0#64 + 4#64) .full tailP) ⊢
                      OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full none := by
                    dsimp only [OptChainParamsPBOwn]
                    refine Entails.trans ?_ (sepExists_intro _ tailP)
                    exact pure_sepConj_intro_left htailP Entails.rfl
                  ir_sep_rw [hreP]; rw [hp] at hpackCh; ir_sep_rw [hpackCh]
                  have heq : bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 = bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch := by
                    have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
                    simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
                      hp, encodeOptMessage, List.append_nil, List.append_assoc]
                  rw [heq]; rw [hw] at hk; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
                · exfalso; simp at hbrP
              | some p =>
                dsimp only [OptChainParamsPBOwn]
                ir_pure_left hbp
                have hp1 : ab 0 + 0x12d0#64 + 4#64 = ab 0 + 0x12d4#64 := by bv_omega
                have hp2 : ab 0 + 0x12d0#64 + 8#64 = ab 0 + 0x12d8#64 := by bv_omega
                rw [hp1, hp2]
                ir_enter; ir_steps; ir_branch_bv hbrP
                · exfalso; simp at hbrP
                · ir_enter; ir_steps
                  ir_call (prostMsgEncodeChainParamsCapSpec 6#32 p (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5))
                  · ir_steps
                    have hreP : (ptsToU32 (ab 0 + 0x12d0#64) .full 1#32 ∗
                        ptsToU32 (ab 0 + 0x12d4#64) .full p.maxJump ∗
                        ptsToU32 (ab 0 + 0x12d8#64) .full p.maxOooKeys) ⊢
                        OptChainParamsPBOwn (ab 0 + 0x12d0#64) .full (some p) := by
                      dsimp only [OptChainParamsPBOwn]; rw [hp1, hp2]
                      exact pure_sepConj_intro_left hbp Entails.rfl
                    ir_sep_rw [hreP]; rw [hp] at hpackCh; ir_sep_rw [hpackCh]
                    have heq : bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ encodeMessage ChainParamsPB.encodeRaw 6#32 p =
                        bs0 ++ encodeMessage ChainPB.encodeRaw 2#32 ch := by
                      have hk2 : encodeKey 2#32 .lengthDelimited = [0x12#8] := rfl
                      simp only [bs1, f1, f2, f3, f4, f5, encodeMessage, hk2, ChainPB.encodedLen, ChainPB.encodeRaw,
                        hp, encodeOptMessage, List.append_assoc]
                    rw [heq]; rw [hw] at hk; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
                  · exact ⟨6#32, p, ab 0 + 0x590#64, bufPtr, capS, bs1 ++ f1 ++ f2 ++ f3 ++ f4 ++ f5, rfl⟩
                  · exact ⟨by decide, by simp, by simp, rfl, by decide, by decide, by
                      simp only [f6, hp, encodeOptMessage, List.length_append] at htot ⊢; omega⟩
            -- CPS B178: sendEpoch (field 5, tag 0x28)
            have hk178 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 178
                [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1 ++ f2 ++ f3 ++ f4) ∗ chRest) := by
              dsimp only [chRest] at hk181 ⊢
              ir_enter; ir_steps; ir_branch_bv hse0
              · have hf5 : f5 = [] := encodeUint64Field_nil hse0
                rw [hf5, List.append_nil] at hk181
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk181
              · have hf5 : f5 = [0x28#8] ++ encodeVarint ch.sendEpoch := encodeUint64Field_ne (by decide) hse0
                have hf5_len : f5.length = 1 + (encodeVarint ch.sendEpoch).length := by rw [hf5]; simp; omega
                set bs4 := bs1 ++ f1 ++ f2 ++ f3 ++ f4
                have hbs4_len : bs4.length + f5.length ≤ capS := by
                  simp only [bs4, List.length_append] at htot ⊢; omega
                enc1_open_push bufPtr capS hvf bs4
                · ir_enter; ir_steps
                  ir_sep_rw [spqrByteVecCapOwn_close_byte bs4 0x28#8 hvf (by omega)]
                  ir_call (prostEncodeVarintCapSpec ch.sendEpoch (ab 0 + 0x590#64) bufPtr capS (bs4 ++ [0x28#8]))
                  · ir_steps; rw [hf5] at hk181
                    exact VDec.IR.IRReaches.conseq (by simp only [bs4, List.append_assoc]; sep_perm) hk181
                  · exact ⟨ch.sendEpoch, ab 0 + 0x590#64, bufPtr, capS, bs4 ++ [0x28#8], rfl⟩
                  · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            -- CPS B174: nextRoot (field 4, tag 0x22)
            have hk174 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 174
                [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1 ++ f2 ++ f3) ∗ chRest) := by
              dsimp only [chRest] at hk178 ⊢
              ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x12a8#64) ch.nextRoot]
              ir_exists capR; ir_exists ptrR; ir_pure_left hcR
              have hr1 : ab 0 + 0x12a8#64 + 8#64 = ab 0 + 0x12b0#64 := by bv_omega
              have hr2 : ab 0 + 0x12a8#64 + 16#64 = ab 0 + 0x12b8#64 := by bv_omega
              have hr1' : ab 0 + OfNat.ofNat 4776 + OfNat.ofNat 8 = ab 0 + 0x12b0#64 := hr1
              have hr2' : ab 0 + OfNat.ofNat 4776 + OfNat.ofNat 16 = ab 0 + 0x12b8#64 := hr2
              rw [hr1', hr2']
              have hreR : (ptsToU64 (ab 0 + 0x12a8#64) .full (BitVec.ofNat 64 capR) ∗
                  ptsToU64 (ab 0 + 0x12b0#64) .full ptrR ∗
                  ptsToU64 (ab 0 + 0x12b8#64) .full (BitVec.ofNat 64 ch.nextRoot.length) ∗
                  (if capR = 0 then emp else ptsTo ptrR .full ch.nextRoot ∗
                    ptsToUninit (ptrR + BitVec.ofNat 64 ch.nextRoot.length) (capR - ch.nextRoot.length) ∗ m.Block ptrR capR)) ⊢
                  SpqrByteVecOwn m.Block (ab 0 + 0x12a8#64) .full ch.nextRoot := by
                rw [spqrByteVecOwn_unfold, hr1, hr2]
                refine Entails.trans ?_ (sepExists_intro _ capR)
                refine Entails.trans ?_ (sepExists_intro _ ptrR)
                exact pure_sepConj_intro_left hcR Entails.rfl
              ir_enter; ir_steps; ir_branch_bv hnr0
              · have hf4 : f4 = [] := encodeBytesField_eq_nil_of_zero (by omega) hnr0
                rw [hf4, List.append_nil] at hk178
                ir_sep_rw [hreR]
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk178
              · have hnr_nz : ch.nextRoot.length ≠ 0 := by intro h; rw [h] at hnr0; simp at hnr0
                have hcapR_nz : capR ≠ 0 := by omega
                simp only [hcapR_nz, ite_false] at hreR ⊢
                have hf4 : f4 = [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length) ++ ch.nextRoot :=
                  encodeBytesField_eq_of_ne_zero (by decide) hnr0
                have hf4_len : f4.length = 1 + (encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length + ch.nextRoot.length := by
                  rw [hf4]; simp [List.length_append]; omega
                set bs3 := bs1 ++ f1 ++ f2 ++ f3
                have hbs3_len : bs3.length + f4.length ≤ capS := by
                  simp only [bs3, List.length_append] at htot ⊢; omega
                enc1_open_push bufPtr capS hvf bs3
                · ir_enter; ir_steps
                  ir_sep_rw [spqrByteVecCapOwn_close_byte bs3 0x22#8 hvf (by omega)]
                  ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 ch.nextRoot.length) (ab 0 + 0x590#64) bufPtr capS (bs3 ++ [0x22#8]))
                  · ir_sep_rw [spqrByteVecCapOwn_drop_pure capS (bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length))
                      (by omega)]
                    ir_steps; ir_branch_bv hhi
                    · exfalso; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi; have := hvf.2.1; omega
                    · ir_sep_rw [uninit_split_at bufPtr
                        (bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length
                        ch.nextRoot.length capS (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.2.2]
                      have hlen_bv : (BitVec.ofNat 64 ch.nextRoot.length).toNat = ch.nextRoot.length := by
                        rw [BitVec.toNat_ofNat]; omega
                      ir_sep_rw [show ptsToUninit
                          (bufPtr + BitVec.ofNat 64 (bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length)
                          ch.nextRoot.length ⊢
                        ptsToUninit
                          (bufPtr + BitVec.ofNat 64 (bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)).length)
                          (BitVec.ofNat 64 ch.nextRoot.length).toNat from by rw [hlen_bv]; exact Entails.rfl]
                      ir_enter; ir_steps
                      ir_call (memcpyUninitSpec .full ch.nextRoot)
                      · ir_steps
                        ir_sep_rw [spqrByteVecCapOwn_close_slice
                          (bs3 ++ [0x22#8] ++ encodeVarint (BitVec.ofNat 64 ch.nextRoot.length)) ch.nextRoot
                          (by omega) hvf (by simp only [List.length_append, List.length_singleton]; omega)]
                        ir_sep_rw [hreR]; rw [hf4] at hk178
                        exact VDec.IR.IRReaches.conseq (by simp only [bs3, List.append_assoc]; sep_perm) hk178
                      · exact ⟨.full, ch.nextRoot, rfl⟩
                      · exact ⟨hlen_bv.symm, by
                          rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
                          simp only [List.length_append, List.length_singleton]; have := hvf.2.1; have := hvf.2.2.2; omega,
                          by rw [hlen_bv]; omega⟩
                  · exact ⟨BitVec.ofNat 64 ch.nextRoot.length, ab 0 + 0x590#64, bufPtr, capS, bs3 ++ [0x22#8], rfl⟩
                  · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            -- CPS B165: links (field 3)
            have hk165 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 165
                [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1 ++ f2) ∗ chRest) := by
              dsimp only [chRest] at hk174 ⊢
              ir_enter; ir_steps; ir_branch_bv hln0
              · have hl0 : ch.links = [] := by
                  cases h : ch.links with
                  | nil => rfl
                  | cons hd tl =>
                    rw [h] at hln0 hcL
                    have : (BitVec.ofNat 64 (hd :: tl).length).toNat = 0 := by rw [of_decide_eq_true hln0]; rfl
                    simp [BitVec.toNat_ofNat] at this hcL; omega
                have hf3 : f3 = [] := by simp [f3, hl0, encodeRepeatedMessage_nil]
                rw [hf3, List.append_nil] at hk174
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk174
              · have hl_nz : ch.links ≠ [] := by intro h; rw [h] at hln0; simp at hln0
                have hcapL_nz : capL ≠ 0 := by cases h : ch.links with | nil => exact absurd h hl_nz | cons _ _ => rw [h] at hcL; simp at hcL; omega
                simp only [hcapL_nz, ite_false] at hk174 ⊢
                ir_enter; ir_steps
                have hmul : (BitVec.ofNat 64 ch.links.length <<< 7) - (BitVec.ofNat 64 ch.links.length <<< 4) =
                    BitVec.ofNat 64 (ch.links.length * 112) := by
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
                  have : ch.links.length * 112 < 2 ^ 63 := by omega
                  omega
                rw [hmul]
                refine VDec.IR.IRReaches.conseq (by sep_perm)
                  (b168_chain_links_loop_ok pl m F K B abortPre callocStack ab retQ bufPtr capS hvf
                    v1W0 sretPtr dropCap dropPtr x23 ch.links hl_nz ptrL (bs1 ++ f1 ++ f2) _
                    (by omega) (by simp only [f3, List.length_append] at htot ⊢; omega) ?_)
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk174
            -- CPS B162: currentEpoch (field 2, tag 0x10)
            have hk162 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 162
                [.i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ f1) ∗ chRest) := by
              dsimp only [chRest] at hk165 ⊢
              ir_enter; ir_steps; ir_branch_bv hce0
              · have hf2 : f2 = [] := encodeUint64Field_nil hce0
                rw [hf2, List.append_nil] at hk165
                exact VDec.IR.IRReaches.conseq (by sep_perm) hk165
              · have hf2 : f2 = [0x10#8] ++ encodeVarint ch.currentEpoch := encodeUint64Field_ne (by decide) hce0
                have hf2_len : f2.length = 1 + (encodeVarint ch.currentEpoch).length := by rw [hf2]; simp; omega
                set bs2 := bs1 ++ f1
                have hbs2_len : bs2.length + f2.length ≤ capS := by
                  simp only [bs2, List.length_append] at htot ⊢; omega
                enc1_open_push bufPtr capS hvf bs2
                · ir_enter; ir_steps
                  ir_sep_rw [spqrByteVecCapOwn_close_byte bs2 0x10#8 hvf (by omega)]
                  ir_call (prostEncodeVarintCapSpec ch.currentEpoch (ab 0 + 0x590#64) bufPtr capS (bs2 ++ [0x10#8]))
                  · ir_steps; rw [hf2] at hk165
                    exact VDec.IR.IRReaches.conseq (by simp only [bs2, List.append_assoc]; sep_perm) hk165
                  · exact ⟨ch.currentEpoch, ab 0 + 0x590#64, bufPtr, capS, bs2 ++ [0x10#8], rfl⟩
                  · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
            -- B159 tail: direction (field 1, tag 0x08)
            ir_steps; ir_branch_bv hdir0
            · have hf1 : f1 = [] := encodeInt32Field_nil hdir0
              rw [hf1, List.append_nil] at hk162
              exact VDec.IR.IRReaches.conseq (by dsimp only [chRest]; sep_perm) hk162
            · have hf1 : f1 = [0x08#8] ++ encodeVarint (ch.direction.signExtend 64) :=
                encodeInt32Field_ne (by decide) hdir0
              have hf1_len : f1.length = 1 + (encodeVarint (ch.direction.signExtend 64)).length := by
                rw [hf1]; simp; omega
              have hbs1_f1 : bs1.length + f1.length ≤ capS := by omega
              enc1_open_push bufPtr capS hvf bs1
              · ir_enter; ir_steps
                ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x08#8 hvf (by omega)]
                ir_call (prostEncodeVarintCapSpec (ch.direction.signExtend 64) (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x08#8]))
                · ir_steps; rw [hf1] at hk162
                  exact VDec.IR.IRReaches.conseq (by dsimp only [chRest]; simp only [List.append_assoc]; sep_perm) hk162
                · exact ⟨ch.direction.signExtend 64, ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x08#8], rfl⟩
                · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
          · exact ⟨BitVec.ofNat 64 (ChainPB.encodedLen ch), ab 0 + 0x590#64, bufPtr, capS, bs0 ++ [0x12#8], rfl⟩
          · exact ⟨rfl, rfl, by dsimp only [ChainPB.encodedLen]; simp only [List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap ⊢; omega⟩
        · exact ⟨ab 0 + 0x1290#64, .full, ch, rfl⟩
        · exact ⟨rfl, hfit_ch⟩

/-! ## 4. Stage 2A: `VersionNegotiationPB` Encoding (`B125..B156`) & Length (`B76..B109`) -/

/-- Shared pure equality for `VersionNegotiationPB`'s inlined 4-field length calculation (`B76..B109` & `B125..B145`). -/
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
      have hlt : u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys < 128 := by omega
      have hclz : ((BitVec.ofNat 64 (u32VarintFieldEncodedLen p.maxJump + u32VarintFieldEncodedLen p.maxOooKeys) ||| 1#64).clz ^^^ 63#64).toNat < 7 := by
        have : ∀ n : Nat, n < 128 → ((BitVec.ofNat 64 n ||| 1#64).clz ^^^ 63#64).toNat < 7 := by decide
        exact this _ hlt
      omega
    rw [hv1]; omega

set_option maxHeartbeats 800000 in
/-- `B125..B156 -> B157`: encodes `vn : VersionNegotiationPB` (tag 1 = `0x0a`), joining `B157`. -/
private theorem b125_encode_vn_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp)
    (vn : VersionNegotiationPB) (bufPtr : BitVec 64) (capS : Nat)
    (hcap : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ capS)
    (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr capS)
    (chainCap v1W0 sretPtr dropCap dropPtr x23 : BitVec 64) (R : SepProp)
    (hk : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 157
      [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn) ∗
       VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 125
      [.i64 bufPtr, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [] ∗
       VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn ∗
       ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R) := by
  have hvn_msg_len := encodeMessage_length VersionNegotiationPB.encodeRaw 1#32 (by decide) vn
  have hvn_len := versionNegotiationPBEncodedLen_eq_proto vn
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey
  set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have hvn_sum : versionNegotiationPBEncodedLen vn = lA + lD + lM + lP := hvn_split
  have hcap_pos : 0 < capS := by omega
  dsimp only [VersionNegotiationPBOwn]
  ir_exists padV; ir_pure_left hbdV
  have hv1 : ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1278#64 := by bv_omega
  have hv2 : ab 0 + 0x1260#64 + 0x24#64 = ab 0 + 0x1284#64 := by bv_omega
  have hv3 : ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 := by bv_omega
  have hv4 : ab 0 + 0x1260#64 + 0x2c#64 = ab 0 + 0x128c#64 := by bv_omega
  rw [hv1, hv2, hv3, hv4]
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
  ir_exists capA; ir_exists ptrA; ir_pure_left hcA
  have ha1 : ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 := by bv_omega
  have ha2 : ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 := by bv_omega
  have ha1' : ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 8 = ab 0 + 0x1268#64 := ha1
  have ha2' : ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 16 = ab 0 + 0x1270#64 := ha2
  rw [ha1', ha2']
  have hpackV : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
      ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗
      ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
      ptsTo (ab 0 + 0x128c#64) .full padV) ⊢
      VersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full vn := by
    dsimp only [VersionNegotiationPBOwn]; rw [hv1, hv2, hv3, hv4]
    refine Entails.trans ?_ (sepExists_intro _ padV)
    refine pure_sepConj_intro_left hbdV ?_
    have hA : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
          ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA)) ⊢
        SpqrByteVecOwn m.Block (ab 0 + 0x1260#64) .full vn.authKey := by
      rw [spqrByteVecOwn_unfold, ha1, ha2]
      refine Entails.trans ?_ (sepExists_intro _ capA)
      refine Entails.trans ?_ (sepExists_intro _ ptrA)
      exact pure_sepConj_intro_left hcA Entails.rfl
    sep_rw [hA]; sep_perm
  set vnRest := ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
      ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗
      ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
      ptsTo (ab 0 + 0x128c#64) .full padV ∗
      ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R
  set pTag : BitVec 32 := match vn.chainParams with | none => 0#32 | some _ => 1#32
  -- CPS B145: varint(vn.encodedLen) + 4 fields
  have hk145 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 145
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 lP), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 (vn.direction.signExtend 64), .i64 (pTag.zeroExtend 64), .i64 (vn.minVersion.signExtend 64),
       .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [0x0a#8] ∗ vnRest) := by
    ir_enter
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length := by
      dsimp only [VersionNegotiationPB.encodedLen] at hvn_len
      rw [hvn_len, hvn_sum]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv]
    ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
      (ab 0 + 0x590#64) bufPtr capS [0x0a#8])
    · set bs1 := [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length)
      set g1 := encodeBytesField 1#32 vn.authKey
      set g2 := encodeInt32Field 2#32 vn.direction
      set g3 := encodeInt32Field 3#32 vn.minVersion
      set g4 := encodeOptMessage ChainParamsPB.encodeRaw 4#32 vn.chainParams
      have hgtot : bs1.length + (g1.length + g2.length + g3.length + g4.length) ≤ capS := by
        have hraw : (VersionNegotiationPB.encodeRaw vn).length = g1.length + g2.length + g3.length + g4.length := by
          simp only [VersionNegotiationPB.encodeRaw, g1, g2, g3, g4, List.length_append]
        simp only [bs1, List.length_append, List.length_singleton, encodeVarint_length_eq] at hcap hvn_msg_len ⊢
        omega
      -- CPS B155: chainParams (field 4)
      have hk155 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 155
          [.i64 (pTag.zeroExtend 64), .i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ g1 ++ g2 ++ g3) ∗ vnRest) := by
        dsimp only [vnRest]
        cases hp : vn.chainParams with
        | none =>
          have hpt : pTag = 0#32 := by simp [pTag, hp]
          rw [hpt]; ir_enter; ir_branch_bv hbrP
          · rw [hp] at hpackV; ir_sep_rw [hpackV]
            have heq : bs1 ++ g1 ++ g2 ++ g3 = encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn := by
              have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
              simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
                encodeOptMessage, List.append_nil, List.append_assoc]
            rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
          · exfalso; simp at hbrP
        | some p =>
          have hpt : pTag = 1#32 := by simp [pTag, hp]
          rw [hpt]; dsimp only [OptChainParamsPBOwn]
          ir_pure_left hbp
          have hp1 : ab 0 + 0x1278#64 + 4#64 = ab 0 + 0x127c#64 := by bv_omega
          have hp2 : ab 0 + 0x1278#64 + 8#64 = ab 0 + 0x1280#64 := by bv_omega
          rw [hp1, hp2]
          ir_enter; ir_branch_bv hbrP
          · exfalso; simp at hbrP
          · ir_enter; ir_steps
            ir_call (prostMsgEncodeChainParamsCapSpec 4#32 p (ab 0 + 0x590#64) bufPtr capS (bs1 ++ g1 ++ g2 ++ g3))
            · ir_steps
              have hreP : (ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗
                  ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
                  ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) ⊢
                  OptChainParamsPBOwn (ab 0 + 0x1278#64) .full (some p) := by
                dsimp only [OptChainParamsPBOwn]; rw [hp1, hp2]
                exact pure_sepConj_intro_left hbp Entails.rfl
              ir_sep_rw [hreP]; rw [hp] at hpackV; ir_sep_rw [hpackV]
              have heq : bs1 ++ g1 ++ g2 ++ g3 ++ encodeMessage ChainParamsPB.encodeRaw 4#32 p =
                  encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn := by
                have hk1 : encodeKey 1#32 .lengthDelimited = [0x0a#8] := rfl
                simp only [bs1, g1, g2, g3, encodeMessage, hk1, VersionNegotiationPB.encodeRaw, hp,
                  encodeOptMessage, List.append_assoc]
              rw [heq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk
            · exact ⟨4#32, p, ab 0 + 0x590#64, bufPtr, capS, bs1 ++ g1 ++ g2 ++ g3, rfl⟩
            · exact ⟨by decide, by simp, by simp, rfl, by decide, by decide, by
                simp only [g4, hp, encodeOptMessage, List.length_append] at hgtot ⊢; omega⟩
      -- CPS B152: minVersion (field 3, tag 0x18)
      have hk152 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 152
          [.i64 (vn.minVersion.signExtend 64), .i64 (pTag.zeroExtend 64),
           .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ g1 ++ g2) ∗ vnRest) := by
        dsimp only [vnRest] at hk155 ⊢
        ir_enter; ir_steps; ir_branch_bv hmv0
        · have hg3 : g3 = [] := encodeInt32Field_nil hmv0
          rw [hg3, List.append_nil] at hk155
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk155
        · have hg3 : g3 = [0x18#8] ++ encodeVarint (vn.minVersion.signExtend 64) :=
            encodeInt32Field_ne (by decide) hmv0
          have hg3_len : g3.length = 1 + (encodeVarint (vn.minVersion.signExtend 64)).length := by
            rw [hg3]; simp; omega
          set bs3 := bs1 ++ g1 ++ g2
          have hbs3_len : bs3.length + g3.length ≤ capS := by
            simp only [bs3, List.length_append] at hgtot ⊢; omega
          enc1_open_push bufPtr capS hvf bs3
          · ir_enter; ir_steps
            ir_sep_rw [spqrByteVecCapOwn_close_byte bs3 0x18#8 hvf (by omega)]
            ir_call (prostEncodeVarintCapSpec (vn.minVersion.signExtend 64) (ab 0 + 0x590#64) bufPtr capS (bs3 ++ [0x18#8]))
            · ir_steps; rw [hg3] at hk155
              exact VDec.IR.IRReaches.conseq (by simp only [bs3, List.append_assoc]; sep_perm) hk155
            · exact ⟨vn.minVersion.signExtend 64, ab 0 + 0x590#64, bufPtr, capS, bs3 ++ [0x18#8], rfl⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
      -- CPS B149: direction (field 2, tag 0x10)
      have hk149 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 149
          [.i64 (vn.direction.signExtend 64), .i64 (vn.minVersion.signExtend 64), .i64 (pTag.zeroExtend 64),
           .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (bs1 ++ g1) ∗ vnRest) := by
        dsimp only [vnRest] at hk152 ⊢
        ir_enter; ir_branch_bv hd0
        · have hg2 : g2 = [] := encodeInt32Field_nil hd0
          rw [hg2, List.append_nil] at hk152
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk152
        · have hg2 : g2 = [0x10#8] ++ encodeVarint (vn.direction.signExtend 64) :=
            encodeInt32Field_ne (by decide) hd0
          have hg2_len : g2.length = 1 + (encodeVarint (vn.direction.signExtend 64)).length := by
            rw [hg2]; simp; omega
          set bs2 := bs1 ++ g1
          have hbs2_len : bs2.length + g2.length ≤ capS := by
            simp only [bs2, List.length_append] at hgtot ⊢; omega
          enc1_open_push bufPtr capS hvf bs2
          · ir_enter; ir_steps
            ir_sep_rw [spqrByteVecCapOwn_close_byte bs2 0x10#8 hvf (by omega)]
            ir_call (prostEncodeVarintCapSpec (vn.direction.signExtend 64) (ab 0 + 0x590#64) bufPtr capS (bs2 ++ [0x10#8]))
            · ir_steps; rw [hg2] at hk152
              exact VDec.IR.IRReaches.conseq (by simp only [bs2, List.append_assoc]; sep_perm) hk152
            · exact ⟨vn.direction.signExtend 64, ab 0 + 0x590#64, bufPtr, capS, bs2 ++ [0x10#8], rfl⟩
            · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
      -- B145 tail: authKey (field 1, tag 0x0a)
      ir_steps; ir_branch_bv hak0
      · have hg1 : g1 = [] := encodeBytesField_eq_nil_of_zero (by omega) hak0
        rw [hg1, List.append_nil] at hk149
        exact VDec.IR.IRReaches.conseq (by sep_perm) hk149
      · dsimp only [vnRest] at hk149 ⊢
        have hak_nz : vn.authKey.length ≠ 0 := by intro h; rw [h] at hak0; simp at hak0
        have hcapA_nz : capA ≠ 0 := by omega
        simp only [hcapA_nz, ite_false] at hk149 ⊢
        have hg1 : g1 = [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length) ++ vn.authKey :=
          encodeBytesField_eq_of_ne_zero (by decide) hak0
        have hg1_len : g1.length = 1 + (encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length + vn.authKey.length := by
          rw [hg1]; simp [List.length_append]; omega
        have hbs1_g1 : bs1.length + g1.length ≤ capS := by omega
        enc1_open_push bufPtr capS hvf bs1
        · ir_enter; ir_steps
          ir_sep_rw [spqrByteVecCapOwn_close_byte bs1 0x0a#8 hvf (by omega)]
          ir_call (prostEncodeVarintCapSpec (BitVec.ofNat 64 vn.authKey.length) (ab 0 + 0x590#64) bufPtr capS (bs1 ++ [0x0a#8]))
          · ir_sep_rw [spqrByteVecCapOwn_drop_pure capS (bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length))
              (by omega)]
            ir_steps; ir_branch_bv hhi
            · exfalso; simp [BitVec.toNat_sub, BitVec.toNat_ofNat] at hhi; have := hvf.2.1; omega
            · ir_sep_rw [uninit_split_at bufPtr
                (bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length
                vn.authKey.length capS (by simp only [List.length_append, List.length_singleton]; omega) hvf.2.2.2]
              have hlen_bv : (BitVec.ofNat 64 vn.authKey.length).toNat = vn.authKey.length := by
                rw [BitVec.toNat_ofNat]; omega
              ir_sep_rw [show ptsToUninit
                  (bufPtr + BitVec.ofNat 64 (bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length)
                  vn.authKey.length ⊢
                ptsToUninit
                  (bufPtr + BitVec.ofNat 64 (bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)).length)
                  (BitVec.ofNat 64 vn.authKey.length).toNat from by rw [hlen_bv]; exact Entails.rfl]
              ir_enter; ir_steps
              ir_call (memcpyUninitSpec .full vn.authKey)
              · ir_steps
                ir_sep_rw [spqrByteVecCapOwn_close_slice
                  (bs1 ++ [0x0a#8] ++ encodeVarint (BitVec.ofNat 64 vn.authKey.length)) vn.authKey
                  (by omega) hvf (by simp only [List.length_append, List.length_singleton]; omega)]
                have hpt_rt : BitVec.truncate 32 (BitVec.zeroExtend 64 pTag) = pTag := by bv_omega
                rw [hpt_rt]
                ir_alloca_reclaim (ab 0 + 4#64), 4
                rw [hg1] at hk149
                exact VDec.IR.IRReaches.conseq (by simp only [List.append_assoc]; sep_perm) hk149
              · exact ⟨.full, vn.authKey, rfl⟩
              · exact ⟨hlen_bv.symm, by
                  rw [hlen_bv, BitVec.toNat_add, BitVec.toNat_ofNat]
                  simp only [List.length_append, List.length_singleton]; have := hvf.2.1; have := hvf.2.2.2; omega,
                  by rw [hlen_bv]; omega⟩
          · exact ⟨BitVec.ofNat 64 vn.authKey.length, ab 0 + 0x590#64, bufPtr, capS, bs1 ++ [0x0a#8], rfl⟩
          · exact ⟨rfl, rfl, by simp only [List.length_append, List.length_singleton]; omega⟩
    · exact ⟨BitVec.ofNat 64 (VersionNegotiationPB.encodeRaw vn).length, ab 0 + 0x590#64, bufPtr, capS, [0x0a#8], rfl⟩
    · exact ⟨rfl, rfl, by simp only [List.length_singleton, encodeVarint_length_eq]; omega⟩
  -- CPS B136: chainParams length
  have hk136 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 136
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (vn.direction.signExtend 64),
       .i64 (vn.minVersion.signExtend 64), .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [0x0a#8] ∗ vnRest) := by
    dsimp only [vnRest] at hk145 ⊢
    cases hp : vn.chainParams with
    | none =>
      have hlP : lP = 0 := by simp [lP, hp]
      have hpt : pTag = 0#32 := by simp [pTag, hp]
      rw [hlP, hpt, hp] at hk145
      dsimp only [OptChainParamsPBOwn] at hk145 ⊢
      ir_exists tailP; ir_pure_left htailP
      ir_enter; ir_steps; ir_branch_bv hne1
      · ir_enter
        have hreP : (ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tailP) ⊢
            ∃ₛ tail : List (BitVec 8), ⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
              ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tail := by
          refine Entails.trans ?_ (sepExists_intro _ tailP); exact pure_sepConj_intro_left htailP Entails.rfl
        ir_sep_rw [hreP]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk145
      · exfalso; simp at hne1
    | some p =>
      have hlP : lP = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by simp [lP, hp]
      have hpt : pTag = 1#32 := by simp [pTag, hp]
      rw [hpt, hp] at hk145
      dsimp only [OptChainParamsPBOwn] at hk145 ⊢
      ir_pure_left hbp
      have hp1 : ab 0 + 0x1278#64 + 4#64 = ab 0 + 0x127c#64 := by bv_omega
      have hp2 : ab 0 + 0x1278#64 + 8#64 = ab 0 + 0x1280#64 := by bv_omega
      rw [hp1, hp2] at hk145 ⊢
      -- CPS B141: maxOooKeys
      have hk141 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 141
          [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
           .i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
           .i64 (BitVec.ofNat 64 vn.authKey.length), .i64 (vn.direction.signExtend 64),
           .i64 (BitVec.zeroExtend 64 1#32), .i64 (vn.minVersion.signExtend 64),
           .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [0x0a#8] ∗
           ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
           ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
           ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
           (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
             ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
           ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
           ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗
           ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗ ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
           ptsTo (ab 0 + 0x128c#64) .full padV ∗ ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToUninit (ab 0 + 4#64) 4 ∗ R) := by
        have hreB : (ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
            ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) ⊢
            (⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗
             ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗ ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) :=
          pure_sepConj_intro_left hbp Entails.rfl
        have htr : BitVec.truncate 32 (p.maxOooKeys.zeroExtend 64) = p.maxOooKeys := by bv_omega
        ir_enter; rw [htr]; ir_branch_bv hmo0
        · have hmo : p.maxOooKeys = 0#32 := of_decide_eq_true hmo0
          have hu : u32VarintFieldEncodedLen p.maxOooKeys = 0 := by simp [u32VarintFieldEncodedLen, hmo]
          ir_enter; ir_enter; rw [BitVec.zero_add]; rw [hlP, hu, Nat.add_zero] at hk145
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk145
        · ir_enter; rw [u32_field_nonzero hmo0]
          ir_enter; rw [ofNat_add_comm_eq, ← hlP]
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk145
      ir_enter; ir_steps; ir_branch_bv hne1
      · exfalso; simp at hne1
      · ir_enter; ir_steps; ir_branch_bv hmj0
        · have hmj : p.maxJump = 0#32 := of_decide_eq_true hmj0
          have hu : u32VarintFieldEncodedLen p.maxJump = 0 := by simp [u32VarintFieldEncodedLen, hmj]
          ir_enter; rw [hu] at hk141
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk141
        · ir_enter; rw [u32_maxjump_nonzero hmj0]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk141
  -- CPS B133: minVersion length
  have hk133 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 133
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 (vn.direction.signExtend 64), .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [0x0a#8] ∗ vnRest) := by
    dsimp only [vnRest] at hk136 ⊢
    ir_enter; ir_steps; ir_branch_bv hmv0
    · ir_enter
      have hlM : BitVec.ofNat 64 lM = 0#64 := i32_field_zero hmv0
      rw [hlM] at hk136; exact VDec.IR.IRReaches.conseq (by sep_perm) hk136
    · ir_enter; rw [i32_field_nonzero hmv0]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk136
  -- CPS B130: direction length
  have hk130 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 130
      [.i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 vn.authKey.length),
       .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS [0x0a#8] ∗ vnRest) := by
    dsimp only [vnRest] at hk133 ⊢
    ir_enter; ir_steps; ir_branch_bv hd0
    · ir_enter
      have hlD : BitVec.ofNat 64 lD = 0#64 := i32_field_zero hd0
      rw [hlD] at hk133; exact VDec.IR.IRReaches.conseq (by sep_perm) hk133
    · ir_enter; rw [i32_field_nonzero hd0]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk133
  -- B125: write 0x0a at bufPtr + 0, compute authKey length
  ir_sep_rw [spqrByteVecCapOwn_drop_pure capS [] hcap_pos]
  ir_sep_rw [uninit_split_at bufPtr 0 1 capS (by omega) hvf.2.2.2]
  ir_enter; ir_steps; ir_branch_bv hak0
  · ir_sep_rw [spqrByteVecCapOwn_close_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)]
    ir_enter
    have hlA : BitVec.ofNat 64 lA = 0#64 := by
      have h1 := bytes_field_zero (bs := vn.authKey) (by omega) hak0
      rw [← h1]; exact of_decide_eq_true hak0
    rw [hlA] at hk130; exact VDec.IR.IRReaches.conseq (by dsimp only [vnRest]; sep_perm) hk130
  · ir_sep_rw [spqrByteVecCapOwn_close_byte [] 0x0a#8 hvf (by simp only [List.length_nil]; omega)]
    ir_enter; rw [bytes_field_nonzero hak0]
    exact VDec.IR.IRReaches.conseq (by dsimp only [vnRest]; sep_perm) hk130

/-! ## 5. Stage 1: Total Length (`B76..B118`), Allocation (`B119..B127`), & Top Entry Points -/

set_option maxHeartbeats 800000 in
/-- `B110..B185`: computes `chain` + `v1` lengths, allocates `Vec<u8>` via `#3`/`#0` (or empty
path `B127`), encodes `versionNegotiation`, `chain`, and `v1`, and joins `B186` with
`SpqrByteVecOwn` (represented via `capS`, `bufPtr`, `stateBs = encodeState st`). -/
private theorem b110_len_alloc_encode_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (st : PqRatchetState) (vnW0 chainCap : BitVec 64)
    (hvnW : (st.versionNegotiation = none → vnW0 = vecNoneNicheWord) ∧
            (∀ vn : VersionNegotiationPB, st.versionNegotiation = some vn →
               ∃ c : Nat, c < 2 ^ 63 ∧ vnW0 = BitVec.ofNat 64 c))
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa)
    (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64)
    (R : SepProp)
    (hk : ∀ (bufPtr : BitVec 64) (capS : Nat),
      (capS = (encodeState st).length ∧
       (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
        [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState st) ∗
         (if capS = 0 then emp else m.Block bufPtr capS) ∗
         m.Heap (pa - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
         ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 110
      [.i64 chainCap, .i64 keyLen,
       .i64 (BitVec.ofNat 64 (optVersionNegotiationPBFieldEncodedLen st.versionNegotiation)),
       .i64 vnW0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hmax63 : MAX_MALLOC_REQ < 2 ^ 63 := by unfold MAX_MALLOC_REQ; decide
  have hsub := pqRatchetState_subbounds_of_lt (st := st) (B := MAX_MALLOC_REQ + 1) (by omega)
  have htot_eq : optVersionNegotiationPBFieldEncodedLen st.versionNegotiation +
      optChainPBFieldEncodedLen st.chain + optPqRatchetInnerFieldEncodedLen st.inner =
      (encodeState st).length := (pqRatchetStateEncodedLen_eq_encodeState_length st).1
  set lVn := optVersionNegotiationPBFieldEncodedLen st.versionNegotiation
  set lCh := optChainPBFieldEncodedLen st.chain
  set lV1 := optPqRatchetInnerFieldEncodedLen st.inner
  set totalLen := (encodeState st).length
  have hsum_eq : lVn + lCh + lV1 = totalLen := htot_eq
  -- CPS B122: store chainCap at ab 0 + 0x10, branch totalLen == 0
  have hk122 : ∀ (v1W0 : BitVec 64),
      ((st.inner = none → v1W0 = nicheMinus3Word) ∧
       (∀ pb : V1State, st.inner = some (.v1 pb) →
          v1W0 + 3#64 ≠ 0#64 ∧
          (pb.innerState = none → v1W0 = nicheMinus2Word) ∧
          (∀ is : V1State.InnerState, pb.innerState = some is → v1W0 + 2#64 ≠ 0#64 ∧ V1InnerWord0 is v1W0))) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 122
        [.i64 chainCap, .i64 (BitVec.ofNat 64 totalLen), .i64 vnW0, .i64 v1W0,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (m.Heap pa sa ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
    intro v1W0 hv1W
    -- Shared post-alloc chain+v1 encoding starting at B157 for any (bufPtr, capS)
    have hrun_after_vn : ∀ (bufPtr : BitVec 64) (hvf : VecCapFacts (ab 0 + 0x590#64) bufPtr totalLen),
        IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 157
          [.i64 chainCap, .i64 v1W0, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr totalLen
             (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation) ∗
           (if totalLen = 0 then emp else m.Block bufPtr totalLen) ∗
           m.Heap (pa - (if totalLen = 0 then 0 else mallocPhysCost totalLen))
                  (sa - (if totalLen = 0 then 0 else mallocSlotsCost totalLen)) ∗
           OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
           OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
           OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
           ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
           ptsToUninit (ab 0 + 4#64) 4 ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
      intro bufPtr hvf
      have hlen_vn_eq := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 st.versionNegotiation ⟨by decide, by decide⟩
      have hlen_ch_eq := optChainPBFieldEncodedLen_eq_proto 2#32 st.chain ⟨by decide, by decide⟩
      have hlen_v1_eq := optPqRatchetInnerFieldEncodedLen_eq_proto st.inner
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b157_encode_chain_ok pl m F K B abortPre callocStack ab retQ st.chain chainCap hchW
          bufPtr totalLen (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation)
          (by omega) hvf v1W0 sretPtr dropCap dropPtr x23 _ ?_)
      refine VDec.IR.IRReaches.conseq (by sep_perm)
        (b183_encode_v1_ok pl m F K B abortPre callocStack ab retQ dqJt st.inner v1W0 hv1W
          bufPtr totalLen
          (encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
           encodeOptMessage ChainPB.encodeRaw 2#32 st.chain)
          (by
            simp only [List.length_append]
            have h1 := hsum_eq; dsimp only [lVn, lCh, lV1] at h1
            rw [← hlen_vn_eq, ← hlen_ch_eq, ← hlen_v1_eq] at h1
            exact Nat.le_of_eq h1)
          hvf sretPtr dropCap dropPtr chainCap x23 _ ?_)
      have hst_eq : encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 st.versionNegotiation ++
          encodeOptMessage ChainPB.encodeRaw 2#32 st.chain ++
          (match st.inner with | none => [] | some i => PqRatchetState.Inner.encode i) =
          encodeState st := by
        simp only [encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw, List.append_assoc]; rfl
      rw [hst_eq]
      exact VDec.IR.IRReaches.conseq (by sep_perm) (hk bufPtr totalLen ⟨rfl, hvf⟩)
    ir_sep_rw [ptsToUninit_split3_24 (ab 0 + 0x590#64) h590_bd]
    have h598 : ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 := by bv_omega
    have h5a0 : ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 := by bv_omega
    ir_enter; ir_steps; ir_branch_bv htot0
    · -- totalLen = 0 -> B127 (cap=0, ptr=1, len=0)
      have ht0 : totalLen = 0 := by
        have : (BitVec.ofNat 64 totalLen).toNat = 0 := by rw [of_decide_eq_true htot0]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      have hvn_none : st.versionNegotiation = none := by
        cases h : st.versionNegotiation with
        | none => rfl
        | some vn =>
          exfalso
          have hv := varintLen_ge_one (BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn))
          have h1 := hsum_eq; dsimp only [lVn, optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at h1
          rw [h] at h1; dsimp only at h1; omega
      have hvnw := hvnW.1 hvn_none
      ir_enter; ir_steps; rw [hvnw]; ir_branch_bv hvnbr
      · have hvf0 : VecCapFacts (ab 0 + 0x590#64) 1#64 totalLen :=
          ⟨h590_bd, by omega, by decide, by rw [ht0]; decide⟩
        have hcap0 : (ptsToU64 (ab 0 + 0x590#64) .full 0#64 ∗ ptsToU64 (ab 0 + 0x598#64) .full (BitVec.zeroExtend 64 1#32) ∗
            ptsToU64 (ab 0 + 0x5a0#64) .full 0#64) ⊢ SpqrByteVecCapOwn (ab 0 + 0x590#64) 1#64 totalLen [] := by
          have hz1 : BitVec.zeroExtend 64 1#32 = 1#64 := rfl
          rw [hz1, ht0]
          have h1 := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) 1#64 0 (by simpa [ht0] using hvf0)
          rw [h598, h5a0] at h1
          have hu0 : emp ⊢ ptsToUninit 1#64 0 := by rw [AtomSep.ptsToUninit_zero]; exact Entails.rfl
          sep_rw [hu0]; exact Entails.trans (by sep_perm) h1
        ir_sep_rw [hcap0]
        have hrun0 := hrun_after_vn 1#64 hvf0
        simp only [hvn_none, encodeOptMessage, ht0, ite_true, Nat.sub_zero] at hrun0
        rw [hvn_none, ht0]
        exact VDec.IR.IRReaches.conseq (by sep_perm) hrun0
      · exfalso; simp [vecNoneNicheWord] at hvnbr
    · -- totalLen ≠ 0 -> B123 (#3, #0 __rdl_alloc) -> B124
      have ht_pos : 0 < totalLen := by
        cases Nat.eq_zero_or_pos totalLen with
        | inl h => exfalso; rw [h] at htot0; simp at htot0
        | inr h => exact h
      have ht_nz : totalLen ≠ 0 := by omega
      ir_enter
      ir_call rustNoAllocShimSpec
      · ir_steps
        ir_call (rdlAllocSpec m.Heap m.Block pa sa m.mallocStackNeed)
        · ir_pure_left halloc
          obtain ⟨hbuf_nz, hbuf_align, hbuf_va, hbuf_bd⟩ := halloc
          have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat]; omega
          rw [htot_toNat] at hbuf_bd ⊢
          ir_steps; ir_branch_bv hnull
          · exfalso; exact hbuf_nz (of_decide_eq_true hnull)
          · ir_enter; ir_steps
            have hvfA : VecCapFacts (ab 0 + 0x590#64) r0 totalLen :=
              ⟨h590_bd, by omega, hbuf_nz, hbuf_bd⟩
            have hcapA : (ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 totalLen) ∗
                ptsToU64 (ab 0 + 0x598#64) .full r0 ∗
                ptsToU64 (ab 0 + 0x5a0#64) .full 0#64 ∗
                ptsToUninit r0 totalLen) ⊢
                SpqrByteVecCapOwn (ab 0 + 0x590#64) r0 totalLen [] := by
              have h1 := vecHdr_alloc_to_capOwn (ab 0 + 0x590#64) r0 totalLen hvfA
              rw [h598, h5a0] at h1; exact Entails.trans (by sep_perm) h1
            have h598' : ab 0 + OfNat.ofNat 1424 + OfNat.ofNat 8 = ab 0 + 0x598#64 := h598
            have h5a0' : ab 0 + OfNat.ofNat 1424 + OfNat.ofNat 16 = ab 0 + 0x5a0#64 := h5a0
            have hrunA := hrun_after_vn r0 hvfA
            simp only [ht_nz, ite_false] at hrunA
            cases hvn : st.versionNegotiation with
            | none =>
              have hvnw := hvnW.1 hvn; rw [hvnw]
              ir_branch_bv hvnbr
              · rw [h598', h5a0']; ir_sep_rw [hcapA]
                rw [hvn] at hrunA; simp only [encodeOptMessage] at hrunA
                exact VDec.IR.IRReaches.conseq (by sep_perm) hrunA
              · exfalso; simp [vecNoneNicheWord] at hvnbr
            | some vn =>
              obtain ⟨cvn, hcvn, hvnw⟩ := hvnW.2 vn hvn; rw [hvnw]
              ir_branch_bv hvnbr
              · exfalso; exact cmn_one_ofNat_false hcvn hvnbr
              · rw [h598', h5a0']; ir_sep_rw [hcapA]
                rw [hvn] at hrunA; dsimp only [OptVersionNegotiationPBOwn, encodeOptMessage] at hrunA ⊢
                have hvn_fit : (encodeMessage VersionNegotiationPB.encodeRaw 1#32 vn).length ≤ totalLen := by
                  have := optVersionNegotiationPBFieldEncodedLen_eq_proto 1#32 (some vn) ⟨by decide, by decide⟩
                  dsimp only [encodeOptMessage] at this
                  have : lVn = optVersionNegotiationPBFieldEncodedLen (some vn) := by simp [lVn, hvn]
                  omega
                exact VDec.IR.IRReaches.conseq (by sep_perm)
                  (b125_encode_vn_ok pl m F K B abortPre callocStack ab retQ vn r0 totalLen hvn_fit hvfA
                    chainCap v1W0 sretPtr dropCap dropPtr x23 _
                    (VDec.IR.IRReaches.conseq (by sep_perm) hrunA))
        · exact ⟨pa, sa, rfl⟩
        · have htot_toNat : (BitVec.ofNat 64 totalLen).toNat = totalLen := by rw [BitVec.toNat_ofNat]; omega
          have hz1 : (BitVec.zeroExtend 64 1#32).toNat = 1 := rfl
          refine ⟨by rw [htot_toNat]; exact ht_pos, by rw [htot_toNat]; exact hfit,
            by rw [hz1]; omega, by rw [hz1, htot_toNat]; exact ht_pos, ?_, ?_⟩
          · rw [htot_toNat]; exact hpa
          · rw [htot_toNat]; exact hsa
      · rfl
  -- CPS B115: v1 length (B115..B119)
  have hk115 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 115
      [.i64 (BitVec.ofNat 64 (lVn + lCh)), .i64 chainCap, .i64 vnW0,
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
    ir_sep_rw [optPqRatchetInner_peek_word0 m.Block (ab 0 + 0x12e0#64) st.inner]
    ir_exists v1W0; ir_exists restV1; ir_pure_left hv1W; ir_pure_left hbackV1
    -- CPS B118: add lV1 + (lVn + lCh), bit63 check -> B122
    have hk118 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 118
        [.i64 (BitVec.ofNat 64 lV1), .i64 (BitVec.ofNat 64 (lVn + lCh)), .i64 chainCap, .i64 vnW0, .i64 v1W0,
         .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
        (m.Heap pa sa ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
      ir_enter; ir_branch_bv hcs
      · exfalso; exact adds_ofNat_hs_false (by omega) hcs
      · ir_enter; rw [ofNat_add_comm_eq, hsum_eq]; ir_branch_bv hbit
        · exact VDec.IR.IRReaches.conseq (by sep_perm) (hk122 v1W0 hv1W)
        · exfalso
          have hb63 : (BitVec.ofNat 64 totalLen).getLsbD 63 = false := by
            rw [BitVec.getLsbD_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
          rw [hb63] at hbit; simp at hbit
    ir_enter; ir_steps; ir_branch_bv hne3
    · cases hinn : st.inner with
      | none =>
        exfalso; have := hv1W.1 hinn; rw [this] at hne3; simp [nicheMinus3Word] at hne3
      | some i =>
        cases i with
        | v1 pb =>
          ir_sep_rw [hbackV1]
          rw [hinn] at hk118 ⊢; dsimp only [OptPqRatchetInnerPBOwn] at hk118 ⊢
          have hpb_fit : V1State.encodedLen pb < 2 ^ 63 := by
            have := (hsub.2.2.2 pb hinn).2; omega
          have hlV1_eq : lV1 = 1 + varintLen (BitVec.ofNat 64 (V1State.encodedLen pb)) + V1State.encodedLen pb := by
            simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen, optMsgFieldLen]
          ir_enter
          ir_call (prostEncodedLenSpec (ab 0 + 0x12e0#64) (V1StatePBOwn m.Block (ab 0 + 0x12e0#64) .full pb)
            (V1State.encodedLen pb) 80)
          · ir_pure_left hr0; subst hr0
            ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hls
            · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hls
              have := varintLen_le_ten (BitVec.ofNat 64 (V1State.encodedLen pb))
              simp [BitVec.toNat_ofNat] at hls; omega
            · rw [← hlV1_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk118
          · exact ⟨ab 0 + 0x12e0#64, .full, pb, rfl⟩
    · cases hinn : st.inner with
      | some i =>
        cases i with
        | v1 pb =>
          exfalso; exact (hv1W.2 pb hinn).1 (by
            have : (v1W0 + 3#64 == 0#64) = true := by cases h : (v1W0 + 3#64 == 0#64) <;> simp_all
            exact of_decide_eq_true this)
      | none =>
        ir_sep_rw [hbackV1]; ir_enter
        have hlV1 : lV1 = 0 := by simp [lV1, hinn, optPqRatchetInnerFieldEncodedLen]
        rw [hlV1] at hk118; exact VDec.IR.IRReaches.conseq (by sep_perm) hk118
  -- CPS B114: add lCh + lVn -> B115
  have hk114 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 114
      [.i64 (BitVec.ofNat 64 lCh), .i64 (BitVec.ofNat 64 lVn), .i64 chainCap, .i64 vnW0,
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
    ir_enter; ir_branch_bv hcs
    · exfalso; exact adds_ofNat_hs_false (by omega) hcs
    · rw [ofNat_add_comm_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk115
  -- B110: store keyLen at ab 0 + 0x18, compute chain length
  cases hch : st.chain with
  | none =>
    have hcw := hchW.1 hch; rw [hcw] at hk114 ⊢
    rw [hch] at hk114
    ir_enter; ir_steps; ir_branch_bv hbr
    · ir_enter
      have hlC : lCh = 0 := by simp [lCh, hch, optChainPBFieldEncodedLen]
      rw [hlC] at hk114; exact VDec.IR.IRReaches.conseq (by sep_perm) hk114
    · exfalso; simp [vecNoneNicheWord] at hbr
  | some ch =>
    obtain ⟨cCh, hcCh, hcw⟩ := hchW.2 ch hch; rw [hcw] at hk114 ⊢
    ir_enter; ir_steps; ir_branch_bv hbr
    · exfalso; exact cmn_one_ofNat_false (by omega) hbr
    · rw [hch] at hk114; dsimp only [OptChainPBOwn] at hk114 ⊢
      have hch_fit : ChainPB.encodedLen ch < 2 ^ 63 := by
        have := (hsub.2.2.1 ch hch).2; omega
      have hlC_eq : lCh = 1 + varintLen (BitVec.ofNat 64 (ChainPB.encodedLen ch)) + ChainPB.encodedLen ch := by
        simp [lCh, hch, optChainPBFieldEncodedLen, optMsgFieldLen, (chainPB_encodedLen_eq_encode_length ch).1,
          (chainPB_encodedLen_eq_encode_length ch).2.1]
      ir_enter
      ir_call (prostEncodedLenSpec (ab 0 + 0x1290#64) (ChainPBOwn m.Block (ab 0 + 0x1290#64) .full ch)
        (ChainPB.encodedLen ch) 96)
      · ir_pure_left hr0; subst hr0
        ir_steps; rw [hw_clz_wrap_eq]; ir_branch_bv hhi
        · rw [← hlC_eq]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk114
        · exfalso; rw [hw_clz_lsr6_eq_varintLen] at hhi
          have := varintLen_le_ten (BitVec.ofNat 64 (ChainPB.encodedLen ch))
          simp [BitVec.toNat_ofNat] at hhi; omega
      · exact ⟨ab 0 + 0x1290#64, .full, ch, rfl⟩

/-- `B80 -> B110..B185`: top-level `PqRatchetState` encoding when `st.versionNegotiation = none`. -/
theorem b80_encode_state_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (st : PqRatchetState) (hvn_none : st.versionNegotiation = none) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa)
    (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (bufPtr : BitVec 64) (capS : Nat),
      (capS = (encodeState st).length ∧
       (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
        [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState st) ∗
         (if capS = 0 then emp else m.Block bufPtr capS) ∗
         m.Heap (pa - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
         ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 80
      [.i64 chainCap, .i64 keyLen, .i64 vecNoneNicheWord, .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  ir_enter
  have hlVn : optVersionNegotiationPBFieldEncodedLen st.versionNegotiation = 0 := by
    simp [hvn_none, optVersionNegotiationPBFieldEncodedLen]
  have h110 := b110_len_alloc_encode_ok pl m F K B abortPre callocStack ab retQ dqJt st
    vecNoneNicheWord chainCap ⟨fun _ => rfl, fun _ h => by rw [hvn_none] at h; cases h⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [hlVn] at h110
  exact VDec.IR.IRReaches.conseq (by sep_perm) h110

set_option maxHeartbeats 800000 in
/-- `B76..B109 -> B110..B185`: top-level `PqRatchetState` encoding when `st.versionNegotiation = some vn`. -/
theorem b76_encode_state_ok {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
    (abortPre : SepProp) (callocStack : Nat)
    (ab : AllocaId → BitVec 64) (retQ : List Val → SepProp) (dqJt : Dfrac)
    (st : PqRatchetState) (vn : VersionNegotiationPB) (hvn_some : st.versionNegotiation = some vn)
    (vnCap : Nat) (hvnCap : vnCap < 2 ^ 63) (chainCap : BitVec 64)
    (hchW : (st.chain = none → chainCap = vecNoneNicheWord) ∧
            (∀ ch : ChainPB, st.chain = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hfit : (encodeState st).length ≤ MAX_MALLOC_REQ)
    (pa sa : Nat) (hpa : mallocPhysCost (encodeState st).length ≤ pa)
    (hsa : mallocSlotsCost (encodeState st).length ≤ sa)
    (keyLen sretPtr dropCap dropPtr x23 : BitVec 64)
    (h590_bd : (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64) (R : SepProp)
    (hk : ∀ (bufPtr : BitVec 64) (capS : Nat),
      (capS = (encodeState st).length ∧
       (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
      IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 186
        [.i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 chainCap, .i64 x23]
        (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState st) ∗
         (if capS = 0 then emp else m.Block bufPtr capS) ∗
         m.Heap (pa - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
         OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
         OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
         ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
         ptsToU64 (ab 0 + 0x18#64) .full keyLen ∗
         ptsToUninit (ab 0 + 4#64) 4 ∗
         ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R)) :
    IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 76
      [.i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap), .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
      (m.Heap pa sa ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full st.versionNegotiation ∗
       OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
       OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
       ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
       ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
  have hvn_split := vn_encodedLen_split vn
  set lA := bytesFieldEncodedLen vn.authKey
  set lD := i32VarintFieldEncodedLen vn.direction
  set lM := i32VarintFieldEncodedLen vn.minVersion
  set lP := match vn.chainParams with | none => 0 | some p => (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys
  have h110 := b110_len_alloc_encode_ok pl m F K B abortPre callocStack ab retQ dqJt st
    (BitVec.ofNat 64 vnCap) chainCap
    ⟨(fun h => by rw [hvn_some] at h; cases h), fun _ _ => ⟨vnCap, hvnCap, rfl⟩⟩
    hchW hfit pa sa hpa hsa keyLen sretPtr dropCap dropPtr x23 h590_bd R hk
  rw [hvn_some] at h110 ⊢
  dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
  ir_exists padV; ir_pure_left hbdV
  have hv1 : ab 0 + 0x1260#64 + 0x18#64 = ab 0 + 0x1278#64 := by bv_omega
  have hv2 : ab 0 + 0x1260#64 + 0x24#64 = ab 0 + 0x1284#64 := by bv_omega
  have hv3 : ab 0 + 0x1260#64 + 0x28#64 = ab 0 + 0x1288#64 := by bv_omega
  have hv4 : ab 0 + 0x1260#64 + 0x2c#64 = ab 0 + 0x128c#64 := by bv_omega
  rw [hv1, hv2, hv3, hv4]
  ir_sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1260#64) vn.authKey]
  ir_exists capA; ir_exists ptrA; ir_pure_left hcA
  have ha1 : ab 0 + 0x1260#64 + 8#64 = ab 0 + 0x1268#64 := by bv_omega
  have ha2 : ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 := by bv_omega
  have ha1' : ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 8 = ab 0 + 0x1268#64 := ha1
  have ha2' : ab 0 + OfNat.ofNat 4704 + OfNat.ofNat 16 = ab 0 + 0x1270#64 := ha2
  rw [ha1', ha2']
  have hpackV : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
      ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗
      ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
      ptsTo (ab 0 + 0x128c#64) .full padV) ⊢
      OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full (some vn) := by
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]; rw [hv1, hv2, hv3, hv4]
    refine Entails.trans ?_ (sepExists_intro _ padV)
    refine pure_sepConj_intro_left hbdV ?_
    have hA : (ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
        ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
        (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
          ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA)) ⊢
        SpqrByteVecOwn m.Block (ab 0 + 0x1260#64) .full vn.authKey := by
      rw [spqrByteVecOwn_unfold, ha1, ha2]
      refine Entails.trans ?_ (sepExists_intro _ capA)
      refine Entails.trans ?_ (sepExists_intro _ ptrA)
      exact pure_sepConj_intro_left hcA Entails.rfl
    sep_rw [hA]; sep_perm
  set vnFrame := m.Heap pa sa ∗
      ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
      ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
        ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
      OptChainParamsPBOwn (ab 0 + 0x1278#64) .full vn.chainParams ∗
      ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗
      ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
      ptsTo (ab 0 + 0x128c#64) .full padV ∗
      OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
      OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
      ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
      ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
      ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R
  -- CPS B109: wrap vn inner length -> B110
  have hk109 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 109
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 (BitVec.ofNat 64 lP), .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23] vnFrame := by
    dsimp only [vnFrame]
    ir_enter
    have hsum_bv : BitVec.ofNat 64 lD + BitVec.ofNat 64 lA + (BitVec.ofNat 64 lM + BitVec.ofNat 64 lP) =
        BitVec.ofNat 64 (versionNegotiationPBEncodedLen vn) := by
      rw [hvn_split]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hsum_bv, hw_clz_wrap_eq]
    dsimp only [optVersionNegotiationPBFieldEncodedLen, optMsgFieldLen] at h110
    ir_sep_rw [hpackV]; exact VDec.IR.IRReaches.conseq (by sep_perm) h110
  -- CPS B85: chainParams length -> B109
  have hk85 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 85
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
       .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23] vnFrame := by
    dsimp only [vnFrame] at hk109 ⊢
    cases hp : vn.chainParams with
    | none =>
      have hlP : lP = 0 := by simp [lP, hp]
      rw [hlP, hp] at hk109; dsimp only [OptChainParamsPBOwn] at hk109 ⊢
      ir_exists tailP; ir_pure_left htailP
      ir_enter; ir_steps; ir_branch_bv hne1
      · ir_enter
        have hreP : (ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tailP) ⊢
            ∃ₛ tail : List (BitVec 8), ⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64 ∧ tail.length = 8⌝ ∗
              ptsToU32 (ab 0 + 0x1278#64) .full 0#32 ∗ ptsTo (ab 0 + 0x1278#64 + 4#64) .full tail := by
          refine Entails.trans ?_ (sepExists_intro _ tailP); exact pure_sepConj_intro_left htailP Entails.rfl
        ir_sep_rw [hreP]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk109
      · exfalso; simp at hne1
    | some p =>
      have hlP : lP = (2 + u32VarintFieldEncodedLen p.maxJump) + u32VarintFieldEncodedLen p.maxOooKeys := by simp [lP, hp]
      rw [hp] at hk109; dsimp only [OptChainParamsPBOwn] at hk109 ⊢
      ir_pure_left hbp
      have hp1 : ab 0 + 0x1278#64 + 4#64 = ab 0 + 0x127c#64 := by bv_omega
      have hp2 : ab 0 + 0x1278#64 + 8#64 = ab 0 + 0x1280#64 := by bv_omega
      rw [hp1, hp2] at hk109 ⊢
      have hreB : (ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
          ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) ⊢
          (⌜(ab 0 + 0x1278#64).toNat + 12 ≤ 2 ^ 64⌝ ∗ ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗
           ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗ ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys) :=
        pure_sepConj_intro_left hbp Entails.rfl
      have hk105 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 105
          [.i64 (p.maxOooKeys.zeroExtend 64), .i64 (BitVec.ofNat 64 (2 + u32VarintFieldEncodedLen p.maxJump)),
           .i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA), .i64 (BitVec.ofNat 64 lM),
           .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
           .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23]
          (m.Heap pa sa ∗
           ptsToU64 (ab 0 + 0x1260#64) .full (BitVec.ofNat 64 capA) ∗
           ptsToU64 (ab 0 + 0x1268#64) .full ptrA ∗
           ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
           (if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
             ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ m.Block ptrA capA) ∗
           ptsToU32 (ab 0 + 0x1278#64) .full 1#32 ∗ ptsToU32 (ab 0 + 0x127c#64) .full p.maxJump ∗
           ptsToU32 (ab 0 + 0x1280#64) .full p.maxOooKeys ∗
           ptsToU32 (ab 0 + 0x1284#64) .full vn.direction ∗ ptsToU32 (ab 0 + 0x1288#64) .full vn.minVersion ∗
           ptsTo (ab 0 + 0x128c#64) .full padV ∗
           OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full st.chain ∗
           OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full st.inner ∗
           ptsToUninit (ab 0 + 0x10#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 8 ∗
           ptsToUninit (ab 0 + 4#64) 4 ∗ ptsToUninit (ab 0 + 0x590#64) 24 ∗
           ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ R) := by
        have htr : BitVec.truncate 32 (p.maxOooKeys.zeroExtend 64) = p.maxOooKeys := by bv_omega
        ir_enter; rw [htr]; ir_branch_bv hmo0
        · have hmo : p.maxOooKeys = 0#32 := of_decide_eq_true hmo0
          have hu : u32VarintFieldEncodedLen p.maxOooKeys = 0 := by simp [u32VarintFieldEncodedLen, hmo]
          ir_enter; ir_enter; rw [BitVec.zero_add]; rw [hlP, hu, Nat.add_zero] at hk109
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk109
        · ir_enter; rw [u32_field_nonzero hmo0]
          ir_enter; rw [ofNat_add_comm_eq, ← hlP]
          ir_sep_rw [hreB]; exact VDec.IR.IRReaches.conseq (by sep_perm) hk109
      ir_enter; ir_steps; ir_branch_bv hne1
      · exfalso; simp at hne1
      · ir_enter; ir_steps; ir_branch_bv hmj0
        · have hmj : p.maxJump = 0#32 := of_decide_eq_true hmj0
          have hu : u32VarintFieldEncodedLen p.maxJump = 0 := by simp [u32VarintFieldEncodedLen, hmj]
          ir_enter; rw [hu] at hk105
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk105
        · ir_enter; rw [u32_maxjump_nonzero hmj0]
          exact VDec.IR.IRReaches.conseq (by sep_perm) hk105
  -- CPS B82: minVersion length
  have hk82 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 82
      [.i64 (BitVec.ofNat 64 lD), .i64 (BitVec.ofNat 64 lA),
       .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23] vnFrame := by
    dsimp only [vnFrame] at hk85 ⊢
    ir_enter; ir_steps; ir_branch_bv hmv0
    · ir_enter
      have hlM : BitVec.ofNat 64 lM = 0#64 := i32_field_zero hmv0
      rw [hlM] at hk85; exact VDec.IR.IRReaches.conseq (by sep_perm) hk85
    · ir_enter; rw [i32_field_nonzero hmv0]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk85
  -- CPS B78: direction length
  have hk78 : IRReaches cliSpqrSendIR (cliSpqrSendCallees pl m F K B abortPre callocStack) ab retQ 78
      [.i64 (BitVec.ofNat 64 lA), .i64 chainCap, .i64 keyLen, .i64 (BitVec.ofNat 64 vnCap),
       .i64 sretPtr, .i64 dropCap, .i64 dropPtr, .i64 x23] vnFrame := by
    dsimp only [vnFrame] at hk82 ⊢
    ir_enter; ir_steps; ir_branch_bv hd0
    · ir_enter
      have hlD : BitVec.ofNat 64 lD = 0#64 := i32_field_zero hd0
      rw [hlD] at hk82; exact VDec.IR.IRReaches.conseq (by sep_perm) hk82
    · ir_enter; rw [i32_field_nonzero hd0]
      exact VDec.IR.IRReaches.conseq (by sep_perm) hk82
  -- B76: authKey length
  ir_enter; ir_steps; ir_branch_bv hak0
  · have hlA : BitVec.ofNat 64 vn.authKey.length = BitVec.ofNat 64 lA :=
      bytes_field_zero (by omega) hak0
    rw [← hlA] at hk78; exact VDec.IR.IRReaches.conseq (by dsimp only [vnFrame]; sep_perm) hk78
  · ir_enter; rw [bytes_field_nonzero hak0]
    exact VDec.IR.IRReaches.conseq (by dsimp only [vnFrame]; sep_perm) hk78

end LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
