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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendRelocStates -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendVDecBase -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendPureBridge
import LibsignalBinary.Proofs.Cli.SpqrSendReloc
import LibsignalBinary.Proofs.Cli.SpqrSendDropBase
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop
import LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1
import LibsignalBinary.Proofs.Common.FastSep

/-!
# V5 Chain & Post-Arm Tail (`B58..B60`, `B65..B76`, `B90..B104`) (`Cli.SpqrSendVDecChainTail`)

Proves the post-`States::send` error-cleanup, `Chain::into_pb`, `Message::serialize`, and
`States::into_pb` + state-encoding handoff blocks on `cliSpqrSendCoins_l2`
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail

attribute [local irreducible] LibsignalBinary.Proofs.Cli.SpqrSendOwn.StatesOwn

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsToUninit_add bupd_intro bupd_mono bupd_frame_r bupd_sepConj bupd_trans
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem Error Chain ChainPB ChainEpoch EpochSecret VersionNegotiationPB
  PqRatchetState Send States Message spqrPolyApi spqrAuthApi
)
open CryptoVerification.LibsignalSpqrV1.Proto (encodeState)
open CryptoVerification.SpqrV1Sync.SendTotal (BOkTight)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsJtAtom)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (
  SpqrByteVecOwn ChainEpochSliceOwn VecDequeChainEpochOwn
  ChainOwn ChainPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  MessageOwn SpqrErrorBytesMatch SpqrErrorOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (
  StatesOwn OptPqRatchetInnerPBOwn PqRatchetStatePBOwn SendResultOwn
  SpqrByteVecCapOwn spqrByteVecCapOwn_to_byteVecOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (
  optAllocPhysCost optAllocSlotsCost
  chainIntoPbSpec messageSerializeCallSpec statesIntoPbSpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendPureBridge (message_serialize_cons_one)
open LibsignalBinary.Proofs.Cli.SpqrSendReloc (
  Relocatable relocatable_ptsTo relocatable_ptsToU64 relocatable_ptsToU32
  relocatable_spqrByteVecOwn relocatable_optChainParamsPBOwn relocatable_chainOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendRelocStates (
  statesTagWord relocatable_statesBodyOwn statesOwn_iff_tag_and_body
  relocatable_v1StatePBOwn
)
open LibsignalBinary.Proofs.Cli.SpqrSendDropBase (
  freeBlockNoRefundSpec dropGlueFixedSpec dropSliceChainEpochFixedSpec dropSliceChainEpochEmptySpec
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecBase (
  SpqrSendAbOk cliSpqrSendEnvCtx listAt regsOfGpr
  call_sret call_gpr1 call_gpr1_bupd call_void call_void_bupd frame_pure_pre
  b103_ret_ok b100_check_chain_ok
  ptsTo_split2 ptsTo_join2 ptsToUninit_split2 ptsToUninit_join2
  q16_roundtrip w64_roundtrip v4_w128_rt v4_w64_rt
  spqrByteVecOwn_unfold pack_spqrByteVecOwn
  ptsTo_full_to_uninit_len ptsToU64_to_uninit ptsToU32_to_uninit ptsToU8_to_uninit
  byteVec_buf_to_uninit uninit_pair optNiche_to_uninit vecHdr_to_uninit optChainParams_to_uninit
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateDrop (
  b98_dealloc_to_b100 b187_store_send_and_drop_ok
)
open LibsignalBinary.Proofs.Cli.SpqrSendVDecStateEncode1 (b77_encode_state_ok b81_encode_state_ok)
open GeneratedLean.VDec.CliV5SpqrSendCoinsDecomp (cliSpqrSendCoins_l2)
open ProofLib.V4 (AllocaId Val wpBlockTerm wpOps)
open ProofLib.Arm64.V4 (arm64V4Arch Arm64EnvCtx Arm64CallCfg)

/-! ## 1. Byte-Slice, Uninit, & Word0-Relocation Helpers -/

theorem ptsToU64_eq_ptsTo (a w : BitVec 64) :
    ptsToU64 a .full w = ptsTo a .full (leBytes64 w) := rfl

private theorem apply_lhs {P Q R T S : SepProp}
    (hperm : P ⊢ Q ∗ R) (h : Q ⊢ T) (hk : (T ∗ R) ⊢ S) : P ⊢ S :=
  Entails.trans hperm (Entails.trans (sepConj_mono_left R h) hk)

private theorem wp_if_split {P T F : SepProp} {b : Bool}
    (ht : b = true → P ⊢ T) (hf : b = false → P ⊢ F) :
    P ⊢ (if b = true then T else F) := by
  cases b with
  | true => simp only [↓reduceIte]; exact ht rfl
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hf rfl

private theorem sepExists_pure_intro {α : Type*} {φ : α → Prop} {P : α → SepProp}
    (x : α) (hx : φ x) : P x ⊢ ∃ₛ a : α, ⌜φ a⌝ ∗ P a :=
  Entails.trans (pure_sepConj_intro_left hx Entails.rfl) (sepExists_intro (fun a => ⌜φ a⌝ ∗ P a) x)

set_option hygiene false in
local macro "elim_ex" x:ident : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); (try rw [sepExists_sepConj_left]); refine sepExists_elim fun $x => ?_))

set_option hygiene false in
local macro "elim_pure" h:term : tactic =>
  `(tactic| ((repeat rw [sepConj_assoc]); refine pure_sepConj_elim_left fun $h => ?_))

@[expose] def errPayloadProp (err : Error) (errBs : List (BitVec 8)) : SepProp :=
  match err with
  | .invalidParams msg =>
    ∃ₛ sPtr : BitVec 64,
      let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
      ⌜errBs.extract 8 16 = leBytes64 sPtr ∧
        errBs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧
        sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo sPtr .discarded msgBytes
  | _ => emp

theorem spqrErrorOwn_eq (ptr : BitVec 64) (dq : Dfrac) (err : Error) :
    SpqrErrorOwn ptr dq err =
      (∃ₛ errBs : List (BitVec 8),
        ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch errBs err⌝ ∗
        ptsTo ptr dq errBs ∗ errPayloadProp err errBs) := by
  unfold SpqrErrorOwn errPayloadProp; cases err <;> rfl

private theorem pack_sendErr (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64) (err : Error) (errBs tail40 : List (BitVec 8))
    (herrBs : SpqrErrorBytesMatch errBs err) (htail40 : tail40.length = 40) :
    (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
     ptsTo (sretPtr + 8#64) .full errBs ∗ errPayloadProp err errBs ∗
     ptsTo (sretPtr + 32#64) .full tail40) ⊢
    SendResultOwn block sretPtr .full (.error (.err err)) := by
  unfold SendResultOwn; dsimp only; rw [spqrErrorOwn_eq]
  refine Entails.trans ?_ (sepExists_intro _ tail40)
  refine pure_sepConj_intro_left ⟨hsret, htail40⟩ ?_
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 sretPtr .full vecNoneNicheWord ∗
    (ptsTo (sretPtr + 8#64) .full errBs ∗ errPayloadProp err errBs) ∗
    ptsTo (sretPtr + 0x20#64) .full tail40) ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  refine Entails.trans ?_ (sepExists_intro _ errBs)
  exact pure_sepConj_intro_left ⟨by bv_omega, herrBs⟩ Entails.rfl

private theorem pure_pull_3 (A B R : SepProp) (φ : Prop) :
    (A ∗ B ∗ (⌜φ⌝ ∗ R)) ⊢ ⌜φ⌝ ∗ A ∗ B ∗ R := by sep_perm

private theorem w32_roundtrip {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)]; simp [h]

private theorem v4_w32_rt {bs : List (BitVec 8)} (h : bs.length = 4) :
    Val.encodeLE .w32 (Val.decodeLE .w32 bs) = bs := by
  simpa [Val.encodeLE, Val.decodeLE, leBytes32] using w32_roundtrip h

private theorem bvInsertBits_32_32_u32_pair (lo hi : BitVec 32) :
    ProofLib.V4.bvInsertBits 32 32 (BitVec.zeroExtend 64 lo) (BitVec.zeroExtend 64 hi) =
      (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) := by
  dsimp only [ProofLib.V4.bvInsertBits]
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hi_lt, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · have hlt32 : i - 32 < 32 := by omega
    have hlo : lo.getLsbD i = false := by
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hm : (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD (i - 32) = true := by
      have : ∀ k < 32, (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD k = true := by decide
      exact this (i - 32) hlt32
    simp only [decide_eq_false h32, hlo, hm, Bool.false_and, Bool.false_or, Bool.true_and, Bool.and_true, Bool.not_false]

private theorem leBytes64_of_u32_pair (lo hi : BitVec 32) :
    leBytes64 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
      leBytes32 lo ++ leBytes32 hi := by
  have hb : ∀ (k : Nat), k < 8 →
      BitVec.extractLsb' (8 * k) 8 (BitVec.zeroExtend 64 lo ||| BitVec.zeroExtend 64 hi <<< 32) =
      (if k < 4 then BitVec.extractLsb' (8 * k) 8 lo else BitVec.extractLsb' (8 * (k - 4)) 8 hi) := by
    intro k hk; apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi_lt, decide_true, Bool.true_and]
    split
    · have : 8 * k + i < 32 := by omega
      have : 8 * k + i < 64 := by omega
      simp_all
    · have h1 : ¬(8 * k + i < 32) := by omega
      have h2 : 32 ≤ 8 * k + i := by omega
      have h3 : 8 * k + i - 32 = 8 * (k - 4) + i := by omega
      have h4 : 8 * (k - 4) + i < 32 := by omega
      have h5 : 8 * k + i < 64 := by omega
      have h6 : 8 * (k - 4) + i < 64 := by omega
      simp [h1, h2, h3, h4, h5, h6, hi_lt]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨by simpa using hb 0 (by omega), by simpa using hb 1 (by omega),
    by simpa using hb 2 (by omega), by simpa using hb 3 (by omega),
    by simpa using hb 4 (by omega), by simpa using hb 5 (by omega),
    by simpa using hb 6 (by omega), by simpa using hb 7 (by omega)⟩

private theorem ptsTo_split_3x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 48) (hbd : p.toNat + 48 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full (bs.drop 32)) := by
  have h1 := ptsTo_split2 p bs 16 32 (by omega) hbd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 16 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop]

private theorem ptsTo_split_4x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 72) (hbd : p.toNat + 72 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full (bs.drop 64)) := by
  have h1 := ptsTo_split2 p bs 16 56 (by omega) hbd
  have h2 := ptsTo_split2 (p + 16#64) (bs.drop 16) 16 40 (by simp [hlen]) (by bv_omega)
  have h3 := ptsTo_split2 (p + 32#64) (bs.drop 32) 16 24 (by simp [hlen]) (by bv_omega)
  have h4 := ptsTo_split2 (p + 48#64) (bs.drop 48) 16 8 (by simp [hlen]) (by bv_omega)
  rw [h1, h2, show p + 16#64 + 16#64 = p + 32#64 by bv_omega, List.drop_drop,
      h3, show p + 32#64 + 16#64 = p + 48#64 by bv_omega, List.drop_drop,
      h4, show p + 48#64 + 16#64 = p + 64#64 by bv_omega, List.drop_drop]

private theorem ptsTo_split_5x16_8 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 88) (hbd : p.toNat + 88 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full (bs.drop 80)) := by
  have h1 := ptsTo_split2 p bs 16 72 (by omega) hbd
  have h2 := ptsTo_split_4x16_8 (p + 16#64) (bs.drop 16) (by simp [hlen]) (by bv_omega)
  rw [h1, h2,
      show p + 16#64 + 16#64 = p + 32#64 by bv_omega,
      show p + 16#64 + 32#64 = p + 48#64 by bv_omega,
      show p + 16#64 + 48#64 = p + 64#64 by bv_omega,
      show p + 16#64 + 64#64 = p + 80#64 by bv_omega]
  simp only [List.drop_drop]

private theorem ptsTo_split_7x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 112) (hbd : p.toNat + 112 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  have h1 := ptsTo_split2 p bs 48 64 (by omega) hbd
  have h2 := ptsTo_split_3x16 p (bs.take 48) (by simp [hlen]) (by omega)
  have h3 := ptsTo_split2 (p + 48#64) (bs.drop 48) 16 48 (by simp [hlen]) (by bv_omega)
  have h4 := ptsTo_split_3x16 (p + 64#64) (bs.drop 64) (by simp [hlen]) (by bv_omega)
  rw [h1, h2, h3, show p + 48#64 + 16#64 = p + 64#64 by bv_omega, List.drop_drop, h4,
      show p + 64#64 + 16#64 = p + 80#64 by bv_omega,
      show p + 64#64 + 32#64 = p + 96#64 by bv_omega]
  simp only [List.take_take, List.drop_take, List.drop_drop, Nat.min_eq_left (by omega : 16 ≤ 48),
    show 48 - 16 = 32 from rfl, Nat.min_eq_left (by omega : 16 ≤ 32), show 48 - 32 = 16 from rfl,
    sepConj_assoc]

private theorem ptsTo_split_14x16 (p : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 224) (hbd : p.toNat + 224 ≤ 2 ^ 64) :
    ptsTo p .full bs =
      ((ptsTo p .full ((bs.take 112).take 16) ∗
        ptsTo (p + 16#64) .full (((bs.take 112).drop 16).take 16) ∗
        ptsTo (p + 32#64) .full (((bs.take 112).drop 32).take 16) ∗
        ptsTo (p + 48#64) .full (((bs.take 112).drop 48).take 16) ∗
        ptsTo (p + 64#64) .full (((bs.take 112).drop 64).take 16) ∗
        ptsTo (p + 80#64) .full (((bs.take 112).drop 80).take 16) ∗
        ptsTo (p + 96#64) .full ((bs.take 112).drop 96)) ∗
       (ptsTo (p + 112#64) .full ((bs.drop 112).take 16) ∗
        ptsTo (p + 128#64) .full (((bs.drop 112).drop 16).take 16) ∗
        ptsTo (p + 144#64) .full (((bs.drop 112).drop 32).take 16) ∗
        ptsTo (p + 160#64) .full (((bs.drop 112).drop 48).take 16) ∗
        ptsTo (p + 176#64) .full (((bs.drop 112).drop 64).take 16) ∗
        ptsTo (p + 192#64) .full (((bs.drop 112).drop 80).take 16) ∗
        ptsTo (p + 208#64) .full ((bs.drop 112).drop 96))) := by
  have h1 := ptsTo_split2 p bs 112 112 (by omega) hbd
  have h2 := ptsTo_split_7x16 p (bs.take 112) (by simp [hlen]) (by omega)
  have h3 := ptsTo_split_7x16 (p + 112#64) (bs.drop 112) (by simp [hlen]) (by bv_omega)
  rw [h1, h2, h3,
      show p + 112#64 + 16#64 = p + 128#64 by bv_omega,
      show p + 112#64 + 32#64 = p + 144#64 by bv_omega,
      show p + 112#64 + 48#64 = p + 160#64 by bv_omega,
      show p + 112#64 + 64#64 = p + 176#64 by bv_omega,
      show p + 112#64 + 80#64 = p + 192#64 by bv_omega,
      show p + 112#64 + 96#64 = p + 208#64 by bv_omega]

private theorem mul112_bv64 (cap : Nat) (hcap : cap * 112 < 2 ^ 63) :
    (BitVec.ofNat 64 cap <<< 7) - (BitVec.ofNat 64 cap <<< 4) =
      BitVec.ofNat 64 (cap * 112) := by
  have _ := hcap
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega

private theorem madd112_bv64 (bufPtr : BitVec 64) (head : Nat) (hhead : head * 112 < 2 ^ 63) :
    bufPtr + BitVec.ofNat 64 head * 0x70#64 =
      bufPtr + BitVec.ofNat 64 (head * 112) := by
  have _ := hhead; congr 1
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

private theorem sub_bv64_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

private theorem add_bv64_ofNat (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  have _ := hab; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem reloc_tail_with_w0 {sz : Nat} {P_tail : BitVec 64 → SepProp}
    (hrel : Relocatable sz P_tail) (ptr : BitVec 64) (w0 : BitVec 64) (H0 : SepProp)
    (hbd : (ptr + 8#64).toNat + sz ≤ 2 ^ 64) :
    (ptsToU64 ptr .full w0 ∗ H0 ∗ P_tail (ptr + 8#64)) ⊢
      ∃ₛ (tail : List (BitVec 8)) (H : SepProp),
        ⌜tail.length = sz ∧
          ∀ dst : BitVec 64, (dst + 8#64).toNat + sz ≤ 2 ^ 64 →
            (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full tail ∗ H) ⊢
              ptsToU64 dst .full w0 ∗ H0 ∗ P_tail (dst + 8#64)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full tail ∗ H := by
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (hrel (ptr + 8#64) hbd))) ?_
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro tail
  rw [sepExists_sepConj_right, sepExists_sepConj_right]; apply sepExists_elim; intro H1
  refine Entails.trans (pure_pull_3 _ _ _ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨htail, hrec⟩
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 ptr .full w0 ∗ ptsTo (ptr + 8#64) .full tail ∗ (H0 ∗ H1)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine Entails.trans ?_ (sepExists_intro _ (H0 ∗ H1))
  refine pure_sepConj_intro_left ⟨htail, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 dst .full w0 ∗ H0 ∗ (ptsTo (dst + 8#64) .full tail ∗ H1)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (hrec (dst + 8#64) hdst))

private theorem optVn_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (optVn : Option VersionNegotiationPB) (hbd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    OptVersionNegotiationPBOwn block ptr .full optVn ⊢
      ∃ₛ (w0 : BitVec 64) (tail40 : List (BitVec 8)) (H : SepProp),
        ⌜tail40.length = 40 ∧
          (optVn = none → w0 = vecNoneNicheWord) ∧
          (∀ vn, optVn = some vn → ∃ c : Nat, c < 2 ^ 63 ∧ w0 = BitVec.ofNat 64 c) ∧
          (∀ dst : BitVec 64, dst.toNat + 0x30 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0 ++ tail40) ∗ H) ⊢ OptVersionNegotiationPBOwn block dst .full optVn)⌝ ∗
        ptsTo ptr .full (leBytes64 w0 ++ tail40) ∗ H := by
  cases optVn with
  | none =>
    unfold OptVersionNegotiationPBOwn
    apply sepExists_elim; intro tail; apply pure_sepConj_elim_left; intro ⟨_, htail⟩
    have hj := ptsTo_join2 ptr (ptr + 8#64) (leBytes64 vecNoneNicheWord) tail 8 40 rfl rfl htail hbd
    refine Entails.trans ?_ (sepExists_intro _ vecNoneNicheWord)
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left ⟨htail, (fun _ => rfl), (fun _ h => by cases h), fun dst hdst => ?_⟩
      (by change (ptsTo ptr .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (ptr + 8#64) .full tail) ⊢ _; rw [hj]; sep_perm)
    have hsp := ptsTo_split2 dst (leBytes64 vecNoneNicheWord ++ tail) 8 40 (by simp [leBytes64, htail]) hdst
    rw [List.take_left' (by decide : (leBytes64 vecNoneNicheWord).length = 8),
        List.drop_left' (by decide : (leBytes64 vecNoneNicheWord).length = 8)] at hsp
    refine Entails.trans (by rw [hsp]; sep_perm : _ ⊢ ptsToU64 dst .full vecNoneNicheWord ∗ ptsTo (dst + 8#64) .full tail) ?_
    refine Entails.trans ?_ (sepExists_intro _ tail)
    exact pure_sepConj_intro_left ⟨hdst, htail⟩ Entails.rfl
  | some vn =>
    unfold OptVersionNegotiationPBOwn VersionNegotiationPBOwn
    apply sepExists_elim; intro padV; apply pure_sepConj_elim_left; intro ⟨_, hpadV⟩
    rw [spqrByteVecOwn_unfold, sepExists_sepConj_left]; apply sepExists_elim; intro capA
    rw [sepExists_sepConj_left]; apply sepExists_elim; intro ptrA
    let Tail (p : BitVec 64) : SepProp :=
      ptsToU64 p .full ptrA ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗
      SpqrSendDefs.OptChainParamsPBOwn (p + 16#64) .full vn.chainParams ∗
      ptsToU32 (p + 28#64) .full vn.direction ∗ ptsToU32 (p + 32#64) .full vn.minVersion ∗
      ptsTo (p + 36#64) .full padV
    have hrel40 : Relocatable 40 Tail := by
      have h5 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
        (Relocatable.seq (relocatable_ptsToU64 ptrA) (relocatable_ptsToU64 (BitVec.ofNat 64 vn.authKey.length)))
        (relocatable_optChainParamsPBOwn vn.chainParams))
        (relocatable_ptsToU32 vn.direction)) (relocatable_ptsToU32 vn.minVersion)) (relocatable_ptsTo padV hpadV)
      refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h5 <;> (dsimp only [Tail]; sep_perm)
    set Hbuf := if capA = 0 then emp else ptsTo ptrA .full vn.authKey ∗
      ptsToUninit (ptrA + BitVec.ofNat 64 vn.authKey.length) (capA - vn.authKey.length) ∗ block ptrA capA
    rw [show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega, show ptr + 0x24#64 = ptr + 8#64 + 28#64 by bv_omega,
        show ptr + 0x28#64 = ptr + 8#64 + 32#64 by bv_omega, show ptr + 0x2c#64 = ptr + 8#64 + 36#64 by bv_omega,
        show ptr + 16#64 = ptr + 8#64 + 8#64 by bv_omega]
    refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢
      ⌜ptr.toNat + 24 ≤ 2 ^ 64 ∧ vn.authKey.length ≤ capA ∧ capA < 2 ^ 63 ∧ ptrA ≠ 0#64 ∧ ptrA.toNat + capA ≤ 2 ^ 64⌝ ∗
      (ptsToU64 ptr .full (BitVec.ofNat 64 capA) ∗ Hbuf ∗ Tail (ptr + 8#64))) ?_
    apply pure_sepConj_elim_left; intro hcA
    refine Entails.trans (reloc_tail_with_w0 hrel40 ptr (BitVec.ofNat 64 capA) Hbuf (by bv_omega)) ?_
    apply sepExists_elim; intro tail40; apply sepExists_elim; intro H40
    apply pure_sepConj_elim_left; rintro ⟨htail40, hrec40⟩
    have hj := ptsTo_join2 ptr (ptr + 8#64) (leBytes64 (BitVec.ofNat 64 capA)) tail40 8 40 rfl rfl htail40 hbd
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 capA))
    refine Entails.trans ?_ (sepExists_intro _ tail40)
    refine Entails.trans ?_ (sepExists_intro _ H40)
    refine pure_sepConj_intro_left ⟨htail40, (fun h => by cases h), (fun _ _ => ⟨capA, hcA.2.2.1, rfl⟩),
      fun dst hdst => ?_⟩ (by change (ptsTo ptr .full (leBytes64 _) ∗ ptsTo (ptr + 8#64) .full tail40 ∗ H40) ⊢ _; rw [← sepConj_assoc, hj]; exact Entails.rfl)
    have hsp := ptsTo_split2 dst (leBytes64 (BitVec.ofNat 64 capA) ++ tail40) 8 40 (by simp [leBytes64, htail40]) hdst
    rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp
    refine Entails.trans (by rw [hsp]; sep_perm : _ ⊢ ptsToU64 dst .full (BitVec.ofNat 64 capA) ∗ ptsTo (dst + 8#64) .full tail40 ∗ H40) ?_
    refine Entails.trans (hrec40 dst (by bv_omega)) ?_
    dsimp only [Tail]; refine Entails.trans ?_ (sepExists_intro _ padV)
    refine pure_sepConj_intro_left ⟨hdst, hpadV⟩ ?_
    have hA := pack_spqrByteVecOwn block dst ptrA capA vn.authKey ⟨by omega, hcA.2⟩
    sep_rw [hA]; simp only [BitVec.add_assoc]; sep_perm

theorem chainPB_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (pb : ChainPB) (hbd : ptr.toNat + 0x50 ≤ 2 ^ 64) :
    ChainPBOwn block ptr .full pb ⊢
      ∃ₛ (cap : Nat) (tail72 : List (BitVec 8)) (H : SepProp),
        ⌜cap * 112 < 2 ^ 63 ∧ tail72.length = 72 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full tail72 ∗ H) ⊢
              ChainPBOwn block dst .full pb)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full tail72 ∗ H := by
  unfold ChainPBOwn
  apply sepExists_elim; intro cap; apply sepExists_elim; intro bufPtr
  apply pure_sepConj_elim_left; intro hch
  let Tail (p : BitVec 64) : SepProp :=
    ptsToU64 p .full bufPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 pb.links.length) ∗
    SpqrByteVecOwn block (p + 16#64) .full pb.nextRoot ∗
    ptsToU64 (p + 40#64) .full pb.currentEpoch ∗ ptsToU64 (p + 48#64) .full pb.sendEpoch ∗
    SpqrSendDefs.OptChainParamsPBOwn (p + 56#64) .full pb.params ∗ ptsToU32 (p + 68#64) .full pb.direction
  have hrel72 : Relocatable 72 Tail := by
    have h6 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (relocatable_ptsToU64 bufPtr) (relocatable_ptsToU64 (BitVec.ofNat 64 pb.links.length)))
      (relocatable_spqrByteVecOwn block pb.nextRoot)) (relocatable_ptsToU64 pb.currentEpoch))
      (relocatable_ptsToU64 pb.sendEpoch)) (relocatable_optChainParamsPBOwn pb.params))
      (relocatable_ptsToU32 pb.direction)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h6 <;> (dsimp only [Tail]; sep_perm)
  set Hlinks := if cap = 0 then emp else SpqrSendDefs.ChainEpochPBSliceOwn block bufPtr .full pb.links ∗
    (if Dfrac.full = .full then
       ptsToUninit (bufPtr + BitVec.ofNat 64 (pb.links.length * 112)) ((cap - pb.links.length) * 112) ∗
       block bufPtr (cap * 112) else emp)
  rw [show ptr + 0x10#64 = ptr + 8#64 + 8#64 by bv_omega, show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega,
      show ptr + 0x30#64 = ptr + 8#64 + 40#64 by bv_omega, show ptr + 0x38#64 = ptr + 8#64 + 48#64 by bv_omega,
      show ptr + 0x40#64 = ptr + 8#64 + 56#64 by bv_omega, show ptr + 0x4c#64 = ptr + 8#64 + 68#64 by bv_omega]
  refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢ ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ Hlinks ∗ Tail (ptr + 8#64)) ?_
  refine Entails.trans (reloc_tail_with_w0 hrel72 ptr (BitVec.ofNat 64 cap) Hlinks (by bv_omega)) ?_
  apply sepExists_elim; intro tail72; apply sepExists_elim; intro H72
  apply pure_sepConj_elim_left; rintro ⟨htail72, hrec72⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ tail72)
  refine Entails.trans ?_ (sepExists_intro _ H72)
  refine pure_sepConj_intro_left ⟨hch.2.2.1, htail72, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (hrec72 dst (by bv_omega)) ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine pure_sepConj_intro_left ⟨hdst, hch.2⟩ ?_
  dsimp only [Tail, Hlinks]; simp only [BitVec.add_assoc]; sep_perm

theorem chainOwn_reloc_with_word0 (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (ch : Chain) (hbd : ptr.toNat + 0x58 ≤ 2 ^ 64) :
    ChainOwn block ptr .full ch ⊢
      ∃ₛ (cap : Nat) (tail80 : List (BitVec 8)) (H : SepProp),
        ⌜cap * 112 < 2 ^ 63 ∧ tail80.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x58 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsTo (dst + 8#64) .full tail80 ∗ H) ⊢
              ChainOwn block dst .full ch)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsTo (ptr + 8#64) .full tail80 ∗ H := by
  unfold ChainOwn VecDequeChainEpochOwn
  apply sepExists_elim; intro padC; apply pure_sepConj_elim_left; intro ⟨_, hpadC⟩
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro cap
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro head
  rw [sepExists_sepConj_left]; apply sepExists_elim; intro bufPtr
  let Tail (p : BitVec 64) : SepProp :=
    ptsToU64 p .full bufPtr ∗ ptsToU64 (p + 8#64) .full (BitVec.ofNat 64 head) ∗
    ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ch.links.length) ∗
    SpqrByteVecOwn block (p + 24#64) .full ch.nextRoot ∗
    ptsToU64 (p + 48#64) .full ch.currentEpoch ∗ ptsToU64 (p + 56#64) .full ch.sendEpoch ∗
    ptsToU32 (p + 64#64) .full ch.params.maxJump ∗ ptsToU32 (p + 68#64) .full ch.params.maxOooKeys ∗
    ptsToU32 (p + 72#64) .full ch.dir.toI32 ∗ ptsTo (p + 76#64) .full padC
  have hrel80 : Relocatable 80 Tail := by
    have h9 := Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (Relocatable.seq (Relocatable.seq
      (Relocatable.seq (relocatable_ptsToU64 bufPtr) (relocatable_ptsToU64 (BitVec.ofNat 64 head)))
      (relocatable_ptsToU64 (BitVec.ofNat 64 ch.links.length)))
      (relocatable_spqrByteVecOwn block ch.nextRoot))
      (relocatable_ptsToU64 ch.currentEpoch)) (relocatable_ptsToU64 ch.sendEpoch))
      (relocatable_ptsToU32 ch.params.maxJump)) (relocatable_ptsToU32 ch.params.maxOooKeys))
      (relocatable_ptsToU32 ch.dir.toI32)) (relocatable_ptsTo padC hpadC)
    refine Relocatable.congr (fun p _ => ⟨?_, ?_⟩) h9 <;> (dsimp only [Tail]; sep_perm)
  set Hvd := if cap = 0 then emp else
    (if head + ch.links.length ≤ cap then
       ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full ch.links ∗
       (if Dfrac.full = .full then ptsToUninit bufPtr (head * 112) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112)) ((cap - (head + ch.links.length)) * 112) ∗
          block bufPtr (cap * 112) else emp)
     else
       let firstLen := cap - head
       let wrapLen := ch.links.length - firstLen
       ChainEpochSliceOwn block (bufPtr + BitVec.ofNat 64 (head * 112)) .full (ch.links.take firstLen) ∗
       ChainEpochSliceOwn block bufPtr .full (ch.links.drop firstLen) ∗
       (if Dfrac.full = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 (wrapLen * 112)) ((head - wrapLen) * 112) ∗
          block bufPtr (cap * 112) else emp))
  rw [show ptr + 0x10#64 = ptr + 8#64 + 8#64 by bv_omega, show ptr + 0x18#64 = ptr + 8#64 + 16#64 by bv_omega,
      show ptr + 0x20#64 = ptr + 8#64 + 24#64 by bv_omega, show ptr + 0x38#64 = ptr + 8#64 + 48#64 by bv_omega,
      show ptr + 0x40#64 = ptr + 8#64 + 56#64 by bv_omega, show ptr + 0x48#64 = ptr + 8#64 + 64#64 by bv_omega,
      show ptr + 0x4c#64 = ptr + 8#64 + 68#64 by bv_omega, show ptr + 0x50#64 = ptr + 8#64 + 72#64 by bv_omega,
      show ptr + 0x54#64 = ptr + 8#64 + 76#64 by bv_omega]
  refine Entails.trans (by dsimp only [Tail]; sep_perm : _ ⊢
    ⌜ptr.toNat + 0x20 ≤ 2 ^ 64 ∧ ch.links.length ≤ cap ∧ cap * 112 < 2 ^ 63 ∧
      (cap = 0 → head = 0) ∧ (0 < cap → head < cap) ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + cap * 112 ≤ 2 ^ 64⌝ ∗
    (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ Hvd ∗ Tail (ptr + 8#64))) ?_
  apply pure_sepConj_elim_left; intro hvd
  refine Entails.trans (reloc_tail_with_w0 hrel80 ptr (BitVec.ofNat 64 cap) Hvd (by bv_omega)) ?_
  apply sepExists_elim; intro tail80; apply sepExists_elim; intro H80
  apply pure_sepConj_elim_left; rintro ⟨htail80, hrec80⟩
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ tail80)
  refine Entails.trans ?_ (sepExists_intro _ H80)
  refine pure_sepConj_intro_left ⟨hvd.2.2.1, htail80, fun dst hdst => ?_⟩ Entails.rfl
  refine Entails.trans (hrec80 dst (by bv_omega)) ?_
  dsimp only [Tail]; refine Entails.trans ?_ (sepExists_intro _ padC)
  refine pure_sepConj_intro_left ⟨hdst, hpadC⟩ ?_
  have hvd_re : (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
      ptsToU64 (dst + 8#64 + 8#64) .full (BitVec.ofNat 64 head) ∗
      ptsToU64 (dst + 8#64 + 16#64) .full (BitVec.ofNat 64 ch.links.length) ∗ Hvd) ⊢
      VecDequeChainEpochOwn block dst .full ch.links := by
    unfold VecDequeChainEpochOwn
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ head)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine pure_sepConj_intro_left ⟨by omega, hvd.2⟩ ?_
    dsimp only [Hvd]; simp only [BitVec.add_assoc]; sep_perm
  refine Entails.trans ?_ (sepConj_mono_left _ hvd_re)
  simp only [BitVec.add_assoc]
  rw [show (8#64 : BitVec 64) + 24#64 = 32#64 from rfl, show (8#64 : BitVec 64) + 48#64 = 56#64 from rfl,
      show (8#64 : BitVec 64) + 56#64 = 64#64 from rfl, show (8#64 : BitVec 64) + 64#64 = 72#64 from rfl,
      show (8#64 : BitVec 64) + 68#64 = 76#64 from rfl, show (8#64 : BitVec 64) + 72#64 = 80#64 from rfl,
      show (8#64 : BitVec 64) + 76#64 = 84#64 from rfl]
  sep_perm

private theorem cap_eq_zero_of_ovf_addU {cap : Nat} (hlt : cap < 2 ^ 63)
    (h : ProofLib.V4.evalOvfPred .addU .w64 (BitVec.ofNat 64 cap - 1#64) 2#64 = true) :
    cap = 0 := by
  by_contra hne
  have hsub : (BitVec.ofNat 64 cap - 1#64).toNat = cap - 1 := by bv_omega
  dsimp only [ProofLib.V4.evalOvfPred, ProofLib.V4.W.bits] at h
  rw [decide_eq_true_eq, hsub] at h
  have h2 : (2#64 : BitVec 64).toNat = 2 := rfl
  rw [h2] at h; omega

private theorem bupd_pair {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
    (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)

private theorem reclaim_vn_hdr (p : BitVec 64) (capA : Nat) (ptrA : BitVec 64)
    (lenA : Nat) (cp : Option CryptoVerification.LibsignalSpqrV1.ChainParamsPB)
    (dir minV : BitVec 32) (padV : List (BitVec 8)) (hpadV : padV.length = 4)
    (_hbd : p.toNat + 0x30 ≤ 2 ^ 64) :
    (ptsToU64 p .full (BitVec.ofNat 64 capA) ∗
     ptsToU64 (p + 8#64) .full ptrA ∗
     ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 lenA) ∗
     SpqrSendDefs.OptChainParamsPBOwn (p + 0x18#64) .full cp ∗
     ptsToU32 (p + 0x24#64) .full dir ∗
     ptsToU32 (p + 0x28#64) .full minV ∗
     ptsTo (p + 0x2c#64) .full padV) ⊢ |==> ptsToUninit p 0x30 := by
  have h1 : (ptsToU64 p .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (p + 8#64) .full ptrA ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 lenA)) ⊢ |==> ptsToUninit p 0x18 := by
    refine Entails.trans (bupd_pair (ptsToU64_to_uninit p _)
      (bupd_pair (ptsToU64_to_uninit (p + 8#64) _) (ptsToU64_to_uninit (p + 16#64) _))) (bupd_mono ?_)
    rw [← sepConj_assoc, ptsToUninit_join2 p (p + 8#64) 8 8 rfl (by omega),
        ptsToUninit_join2 p (p + 16#64) 16 8 rfl (by omega)]
    exact Entails.rfl
  have h2 : (ptsToU32 (p + 0x24#64) .full dir ∗ ptsToU32 (p + 0x28#64) .full minV ∗
      ptsTo (p + 0x2c#64) .full padV) ⊢ |==> ptsToUninit (p + 0x24#64) 12 := by
    refine Entails.trans (bupd_pair (ptsToU32_to_uninit (p + 0x24#64) _)
      (bupd_pair (ptsToU32_to_uninit (p + 0x28#64) _) (ptsTo_full_to_uninit_len (p + 0x2c#64) padV 4 hpadV))) (bupd_mono ?_)
    rw [← sepConj_assoc, ptsToUninit_join2 (p + 0x24#64) (p + 0x28#64) 4 4 (by bv_omega) (by omega),
        ptsToUninit_join2 (p + 0x24#64) (p + 0x2c#64) 8 4 (by bv_omega) (by omega)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    SpqrSendDefs.OptChainParamsPBOwn (p + 0x18#64) .full cp ∗
    ((ptsToU64 p .full (BitVec.ofNat 64 capA) ∗ ptsToU64 (p + 8#64) .full ptrA ∗
      ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 lenA)) ∗
     (ptsToU32 (p + 0x24#64) .full dir ∗ ptsToU32 (p + 0x28#64) .full minV ∗
      ptsTo (p + 0x2c#64) .full padV))) ?_
  refine Entails.trans (bupd_pair (optChainParams_to_uninit (p + 0x18#64) cp) (bupd_pair h1 h2)) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢ (ptsToUninit p 0x18 ∗ ptsToUninit (p + 0x18#64) 12) ∗ ptsToUninit (p + 0x24#64) 12) ?_
  rw [ptsToUninit_join2 p (p + 0x18#64) 0x18 12 rfl (by omega),
      ptsToUninit_join2 p (p + 0x24#64) 0x24 12 rfl (by omega)]
  exact Entails.rfl

private theorem reclaim_chain_tail_32 (p : BitVec 64)
    (ce se : BitVec 64) (mj mo dir : BitVec 32) (padC : List (BitVec 8)) (hpadC : padC.length = 4) :
    (ptsToU64 (p + 0x38#64) .full ce ∗ ptsToU64 (p + 0x40#64) .full se ∗
     ptsToU32 (p + 0x48#64) .full mj ∗ ptsToU32 (p + 0x4c#64) .full mo ∗
     ptsToU32 (p + 0x50#64) .full dir ∗ ptsTo (p + 0x54#64) .full padC) ⊢
    |==> ptsToUninit (p + 0x38#64) 32 := by
  refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _)
    (bupd_pair (ptsToU64_to_uninit _ _)
      (bupd_pair (ptsToU32_to_uninit _ _)
        (bupd_pair (ptsToU32_to_uninit _ _)
          (bupd_pair (ptsToU32_to_uninit _ _) (ptsTo_full_to_uninit_len _ padC 4 hpadC)))))) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    ((((ptsToUninit (p + 0x38#64) 8 ∗ ptsToUninit (p + 0x40#64) 8) ∗
       ptsToUninit (p + 0x48#64) 4) ∗ ptsToUninit (p + 0x4c#64) 4) ∗
     ptsToUninit (p + 0x50#64) 4) ∗ ptsToUninit (p + 0x54#64) 4) ?_
  rw [ptsToUninit_join2 (p + 0x38#64) (p + 0x40#64) 8 8 (by bv_omega) (by omega),
      ptsToUninit_join2 (p + 0x38#64) (p + 0x48#64) 16 4 (by bv_omega) (by omega),
      ptsToUninit_join2 (p + 0x38#64) (p + 0x4c#64) 20 4 (by bv_omega) (by omega),
      ptsToUninit_join2 (p + 0x38#64) (p + 0x50#64) 24 4 (by bv_omega) (by omega),
      ptsToUninit_join2 (p + 0x38#64) (p + 0x54#64) 28 4 (by bv_omega) (by omega)]
  exact Entails.rfl

private theorem reclaim_uninit_3 (p p1 p2 : BitVec 64) (n0 n1 n2 : Nat)
    (hp1 : p1 = p + BitVec.ofNat 64 n0) (hp2 : p2 = p + BitVec.ofNat 64 (n0 + n1))
    (hb : n0 + n1 + n2 ≤ 2 ^ 64) :
    (ptsToUninit p n0 ∗ ptsToUninit p1 n1 ∗ ptsToUninit p2 n2) ⊢ ptsToUninit p (n0 + n1 + n2) := by
  rw [← sepConj_assoc, ptsToUninit_join2 p p1 n0 n1 hp1.symm (by omega),
      ptsToUninit_join2 p p2 (n0 + n1) n2 hp2.symm hb]
  exact Entails.rfl

section ChainTail

variable {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
  (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (B : CliSpqrSendBudgets)
  (abortPre : SepProp) (callocStack : Nat) (useMlKem : Bool)
  (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
  (retQ tailQ : List Val → SepProp)

local macro "spqrWP" b:term "," args:term : term =>
  `(wpBlockTerm arm64V4Arch .erased
    (cliSpqrSendEnvCtx pl m F K B abortPre callocStack useMlKem) cfg cliSpqrSendCoins_l2 ab retQ tailQ (fun out _ => onExit out) $b $args)

theorem b100_finish_chain (x23 : BitVec 64) (isNone : Bool) (pa sa : Nat) (R : SepProp)
    (hx23 : (isNone = true → x23 = vecNoneNicheWord) ∧ (isNone = false → x23 + 1#64 ≠ 0#64))
    (hElim : (|==> retQ []) ⊢ retQ [])
    (hret : (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R) ⊢ |==> retQ []) :
    ((if isNone then OptChainPBOwn m.Block (ab 0 + 0x60#64) .full none
      else ptsToUninit (ab 0 + 0x60#64) 0x50) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23] := by
  cases isNone with
  | true =>
    simp only [↓reduceIte]; have h1 := hx23.1 rfl; subst h1
    exact b100_check_chain_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
      vecNoneNicheWord none pa sa R (fun hne => absurd (by decide) hne) (fun _ => hret) hElim
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]; have hne := hx23.2 rfl
    prog_steps 5
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · exact b103_ret_ok _ _ _ _ _ (ptsToUninit (ab 0 + 0x60#64) 0x50 ∗ m.Heap pa sa ∗ R)
        (Entails.trans hret hElim)
    · exfalso; exact hne (by simpa [bne] using hbr)

/-! ## 2. Error-Cleanup Blocks (`B96..B99`, `B67..B70`, `B58..B60`, `B71`, `B90..B95`) -/

/-- `B96 -> B97..B99 -> B100`: drops `OptVersionNegotiationPBOwn` at `0x30..0x60` and joins `B100`. -/
private theorem b96_drop_vn_to_b100 (optVn : Option VersionNegotiationPB) (x23 : BitVec 64)
    (pa sa : Nat) (R : SepProp)
    (hk : ((|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ m.Heap pa sa ∗ R) ⊢ spqrWP 100, [.int .w64 x23]) :
    (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 96, [.int .w64 x23] := by
  cases optVn with
  | none =>
    dsimp only [OptVersionNegotiationPBOwn]
    elim_ex tail; elim_pure ⟨_, htail⟩
    prog_steps 5
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · refine apply_lhs (by sep_perm) (optNiche_to_uninit (ab 0 + 0x30#64) vecNoneNicheWord tail 40 htail (by omega)) ?_
      exact Entails.trans (by sep_perm) hk
    · exfalso; revert hbr; decide
  | some vn =>
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    elim_ex padV; elim_pure ⟨h30bd, hpadV⟩
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    elim_ex capA; elim_ex ptrA; elim_pure hcA
    have ha1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by bv_omega
    have hreclaim_vn := reclaim_vn_hdr (ab 0 + 0x30#64) capA ptrA vn.authKey.length
      vn.chainParams vn.direction vn.minVersion padV hpadV h30bd
    prog_steps 5
    refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
    · have hc0 : capA = 0 := by
        have hlt : capA < 2 ^ 63 := hcA.2.2.1
        have h1 : (BitVec.ofNat 64 capA).toInt < (1#64 : BitVec 64).toInt := by
          simpa [BitVec.slt] using hbr
        have h2 : (BitVec.ofNat 64 capA).toInt = capA := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; simp; omega
        rw [h2] at h1; change (capA : Int) < 1 at h1; omega
      subst hc0; simp only [↓reduceIte]
      refine apply_lhs (by sep_perm) hreclaim_vn ?_
      exact Entails.trans (by sep_perm) hk
    · have hcnz : capA ≠ 0 := by intro h; subst h; cases hbr
      simp only [hcnz, ↓reduceIte]
      rw [ha1]; prog_steps 4; rw [← ha1]
      refine apply_lhs (by sep_perm) hreclaim_vn ?_
      exact Entails.trans (by sep_perm)
        (b98_dealloc_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          ptrA capA x23 pa sa _ _ hcA.2.2.2.1
          (byteVec_buf_to_uninit ptrA vn.authKey capA hcA.2.1 (by omega))
          (Entails.trans (by sep_perm) hk))

/-- Like `b96_drop_vn_to_b100`, additionally materializing `ptsToUninit uAddr uLen` at `B96`'s entry `.load`. -/
private theorem b96_drop_vn_to_b100_uninit (optVn : Option VersionNegotiationPB) (x23 : BitVec 64)
    (pa sa : Nat) (uAddr : BitVec 64) (uLen : Nat) (R : SepProp)
    (hk : ∀ bs : List (BitVec 8), bs.length = uLen →
      (ptsTo uAddr .full bs ∗ (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit uAddr uLen ∗ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 96, [.int .w64 x23] := by
  prog_steps 2
  refine (ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_uninit uAddr uLen _ fun bs hbs => ?_
  change (ptsTo uAddr .full bs ∗ _) ⊢ _
  cases optVn with
  | none =>
    refine Entails.trans (by sep_perm : _ ⊢ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full none ∗ _) ?_
    dsimp only [OptVersionNegotiationPBOwn]
    elim_ex tail; elim_pure ⟨_, htail⟩
    prog_steps 3
    refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
    · refine apply_lhs (by sep_perm) (optNiche_to_uninit (ab 0 + 0x30#64) vecNoneNicheWord tail 40 htail (by omega)) ?_
      exact Entails.trans (by sep_perm) (hk bs hbs)
    · exfalso; revert hbr; decide
  | some vn =>
    refine Entails.trans (by sep_perm : _ ⊢ OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full (some vn) ∗ _) ?_
    dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    elim_ex padV; elim_pure ⟨h30bd, hpadV⟩
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x30#64) vn.authKey]
    elim_ex capA; elim_ex ptrA; elim_pure hcA
    have ha1 : ab 0 + 0x30#64 + 8#64 = ab 0 + 0x38#64 := by bv_omega
    have hreclaim_vn := reclaim_vn_hdr (ab 0 + 0x30#64) capA ptrA vn.authKey.length
      vn.chainParams vn.direction vn.minVersion padV hpadV h30bd
    prog_steps 3
    refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
    · have hc0 : capA = 0 := by
        have hlt : capA < 2 ^ 63 := hcA.2.2.1
        have h1 : (BitVec.ofNat 64 capA).toInt < (1#64 : BitVec 64).toInt := by
          simpa [BitVec.slt] using hbr
        have h2 : (BitVec.ofNat 64 capA).toInt = capA := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]; simp; omega
        rw [h2] at h1; change (capA : Int) < 1 at h1; omega
      subst hc0; simp only [↓reduceIte]
      refine apply_lhs (by sep_perm) hreclaim_vn ?_
      exact Entails.trans (by sep_perm) (hk bs hbs)
    · have hcnz : capA ≠ 0 := by intro h; subst h; cases hbr
      simp only [hcnz, ↓reduceIte]
      rw [ha1]; prog_steps 4; rw [← ha1]
      refine apply_lhs (by sep_perm) hreclaim_vn ?_
      exact Entails.trans (by sep_perm)
        (b98_dealloc_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          ptrA capA x23 pa sa _ _ hcA.2.2.2.1
          (byteVec_buf_to_uninit ptrA vn.authKey capA hcA.2.1 (by omega))
          (Entails.trans (by sep_perm) (hk bs hbs)))

-- Shared `dropGlueFixedSpec(StatesOwn)` + optional `EpochSecret` free + `h96`.
set_option hygiene false in
local macro "step_err_drop_states_es" skipTac:tactic "," st:ident optEs:ident x27:ident
    pa:ident sa:ident "," h96:ident : tactic =>
  `(tactic| (
    cases ($optEs : Option _) with
    | none =>
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢ ⌜esCap = vecNoneNicheWord⌝ ∗ _)
        (pure_sepConj_elim_left fun hesCap => ?_)
      subst hesCap
      apply call_void (xs := [ab 0 + 0x190#64])
        (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0
          (StatesOwn m.Block (ab 0 + 0x190#64) .full $st) $pa $sa (64 + m.freeStackNeed))
      · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
        exact frame_pure_pre rfl (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨ab 0 + 0x190#64, $st, $pa, $sa, rfl⟩
      · rfl
      · dsimp only [dropGlueFixedSpec]
        prog_steps 5
        refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
        · ($skipTac:tactic)
          exact Entails.trans (by sep_perm) $h96
        · exfalso; revert hbr; decide
    | some es =>
      dsimp only
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ cap : Nat,
          ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
            $x27 ≠ 0#64 ∧ ($x27).toNat + cap ≤ 2 ^ 64⌝ ∗
          (if cap = 0 then emp
           else ptsTo $x27 .full es.secret ∗
             ptsToUninit ($x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
             m.Block $x27 cap)) ∗ _) ?_
      elim_ex cap; elim_pure ⟨hesCap, hle, hlt, hnz, hbnd⟩; subst hesCap
      apply call_void (xs := [ab 0 + 0x190#64])
        (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0
          (StatesOwn m.Block (ab 0 + 0x190#64) .full $st) $pa $sa (64 + m.freeStackNeed))
      · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
        exact frame_pure_pre rfl (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨ab 0 + 0x190#64, $st, $pa, $sa, rfl⟩
      · rfl
      · dsimp only [dropGlueFixedSpec]
        prog_steps 5
        refine wp_if_split (fun hbr => ?_) (fun hbr => ?_)
        · have hc0 : cap = 0 := cap_eq_zero_of_ovf_addU hlt hbr
          subst hc0; simp only [↓reduceIte]
          ($skipTac:tactic)
          exact Entails.trans (by sep_perm) $h96
        · have hcnz : cap ≠ 0 := by intro h; subst h; revert hbr; decide
          simp only [hcnz, ↓reduceIte]
          prog_steps 8
          apply call_void_bupd (xs := [$x27, BitVec.ofNat 64 cap, 1#64])
            (abi := freeBlockNoRefundSpec m.Heap m.Block $x27 cap $pa $sa m.freeStackNeed)
            (hSplit := (by sep_perm : _ ⊢ ((ptsTo $x27 .full es.secret ∗
              ptsToUninit ($x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length)) ∗
              m.Block $x27 cap ∗ m.Heap $pa $sa) ∗ _))
          · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
            refine Entails.trans (sepConj_mono_left _ (byteVec_buf_to_uninit $x27 es.secret cap hle (by omega)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            exact pure_sepConj_intro_left ⟨rfl, hnz⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨$x27, cap, $pa, $sa, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, List.getD, BitVec.zero_or]; rfl
          · dsimp only [freeBlockNoRefundSpec]
            prog_steps 2
            exact Entails.trans (by sep_perm) $h96
  ))

/-- `B67 -> B68/B70 -> B96 -> B100`: stores `Err(err)` into `sretPtr`, drops `StatesOwn` at `0x190`,
drops optional `EpochSecret` buffer if `some`, drops `OptVn`, and joins `B100`. -/
theorem b67_err_drop_to_b100 (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (err : Error) (errBs : List (BitVec 8)) (herrBs : SpqrErrorBytesMatch errBs err)
    (st : States spqrPolyApi (spqrAuthApi F))
    (optEs : Option EpochSecret) (esCap x27 x23 : BitVec 64)
    (optVn : Option VersionNegotiationPB) (pa sa : Nat) (R : SepProp)
    (hk : (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
       (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit sretPtr 0x48 ∗ errPayloadProp err errBs ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     (match optEs with
      | none => ⌜esCap = vecNoneNicheWord⌝
      | some es =>
        ∃ₛ cap : Nat,
          ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
            x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
          (if cap = 0 then emp
           else ptsTo x27 .full es.secret ∗
             ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
             m.Block x27 cap)) ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 67,
        [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 x27,
         .int .w64 (word64OfBytesLE (errBs.drop 16) 0),
         .v128 (word128OfBytesLE (errBs.take 16) 0)] := by
  have hlen24 : errBs.length = 24 := herrBs.1
  have hsp1 := ptsToUninit_split2 sretPtr 8 64 (by omega)
  have hsp2 := ptsToUninit_split2 (sretPtr + 8#64) 16 48 (by omega)
  have hsp3 := ptsToUninit_split2 (sretPtr + 0x18#64) 8 40 (by omega)
  rw [show sretPtr + 8#64 + 16#64 = sretPtr + 0x18#64 by bv_omega] at hsp2
  rw [show sretPtr + 0x18#64 + 8#64 = sretPtr + 32#64 by bv_omega] at hsp3
  sep_rw [hsp1, hsp2, hsp3]
  prog_steps 11
  rw [show Val.encodeLE .w128 (.v128 (word128OfBytesLE (errBs.take 16) 0)) =
      leBytes128 (word128OfBytesLE (errBs.take 16) 0) from rfl,
      q16_roundtrip (by simp [hlen24])]
  rw [show Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (errBs.drop 16) 0)) =
      leBytes64 (word64OfBytesLE (errBs.drop 16) 0) from rfl,
      w64_roundtrip (by simp [hlen24])]
  have hj_err := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x18#64) (errBs.take 16) (errBs.drop 16) 16 8
    (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
  rw [List.take_append_drop] at hj_err
  have h96 := b96_drop_vn_to_b100_uninit pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
    optVn x23 pa sa (sretPtr + 32#64) 40
    (ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗
     ptsTo (sretPtr + 8#64) .full (errBs.take 16) ∗
     ptsTo (sretPtr + 0x18#64) .full (errBs.drop 16) ∗
     errPayloadProp err errBs ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ R)
    fun tail40 htail40 => by
      have hpack : (ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗
          ptsTo (sretPtr + 8#64) .full (errBs.take 16) ∗
          ptsTo (sretPtr + 0x18#64) .full (errBs.drop 16) ∗
          errPayloadProp err errBs ∗ ptsTo (sretPtr + 32#64) .full tail40) ⊢
          SendResultOwn m.Block sretPtr .full (.error (.err err)) := by
        refine Entails.trans ?_ (pack_sendErr m.Block sretPtr hsret err errBs tail40 herrBs htail40)
        change _ ⊢ ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗ _
        rw [← hj_err]; sep_perm
      refine apply_lhs (by sep_perm) hpack ?_
      exact Entails.trans (by sep_perm) hk
  step_err_drop_states_es (prog_steps 2), st optEs x27 pa sa, h96

/-- `B69 -> B96/B70 -> B96 -> B100`: `Error.chainNotAvailable`. -/
theorem b69_chain_not_avail_to_b100 (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (optEs : Option EpochSecret) (esCap x27 x23 : BitVec 64)
    (optVn : Option VersionNegotiationPB) (pa sa : Nat) (R : SepProp)
    (hk : (SendResultOwn m.Block sretPtr .full (.error (.err .chainNotAvailable)) ∗
       (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit sretPtr 0x48 ∗ StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     (match optEs with
      | none => ⌜esCap = vecNoneNicheWord⌝
      | some es =>
        ∃ₛ cap : Nat,
          ⌜esCap = BitVec.ofNat 64 cap ∧ es.secret.length ≤ cap ∧ cap < 2 ^ 63 ∧
            x27 ≠ 0#64 ∧ x27.toNat + cap ≤ 2 ^ 64⌝ ∗
          (if cap = 0 then emp
           else ptsTo x27 .full es.secret ∗
             ptsToUninit (x27 + BitVec.ofNat 64 es.secret.length) (cap - es.secret.length) ∗
             m.Block x27 cap)) ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 69, [.int .w64 sretPtr, .int .w64 esCap, .int .w64 x23, .int .w64 x27] := by
  have hsp1 := ptsToUninit_split2 sretPtr 8 64 (by omega)
  have hsp2 := ptsToUninit_split2 (sretPtr + 8#64) 1 63 (by omega)
  rw [show sretPtr + 8#64 + 1#64 = sretPtr + 9#64 by bv_omega] at hsp2
  sep_rw [hsp1, hsp2]
  prog_steps 11
  have h96 := b96_drop_vn_to_b100_uninit pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
    optVn x23 pa sa (sretPtr + 9#64) 63
    (ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗
     ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w8 (.int .w8 0xf#8)) ∗
     ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗ R)
    fun bs63 hbs63 => by
      have hsp63 := ptsTo_split2 (sretPtr + 9#64) bs63 23 40 hbs63 (by bv_omega)
      rw [show sretPtr + 9#64 + 23#64 = sretPtr + 32#64 by bv_omega] at hsp63
      sep_rw [hsp63]
      let errRest := bs63.take 23; let tail40 := bs63.drop 23
      have herrRest : errRest.length = 23 := by simp [errRest, hbs63]
      have htail40 : tail40.length = 40 := by simp [tail40, hbs63]
      have hj_err := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 9#64) [0xf#8] errRest 1 23
        (by bv_omega) rfl herrRest (by bv_omega)
      have hmatch_err : SpqrErrorBytesMatch (0xf#8 :: errRest) .chainNotAvailable := by
        dsimp only [SpqrErrorBytesMatch, SpqrSendDefs.spqrErrorTag]; exact ⟨by simp [herrRest], rfl, trivial⟩
      have hsendErr : (ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗
          ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w8 (.int .w8 0xf#8)) ∗
          ptsTo (sretPtr + 9#64) .full errRest ∗ ptsTo (sretPtr + 32#64) .full tail40) ⊢
          SendResultOwn m.Block sretPtr .full (.error (.err .chainNotAvailable)) := by
        refine Entails.trans ?_ (pack_sendErr m.Block sretPtr hsret .chainNotAvailable (0xf#8 :: errRest) tail40 hmatch_err htail40)
        change _ ⊢ ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
          ptsTo (sretPtr + 8#64) .full ([0xf#8] ++ errRest) ∗ emp ∗ _
        rw [← hj_err]
        sep_perm
      refine apply_lhs (by sep_perm) hsendErr ?_
      exact Entails.trans (by sep_perm) hk
  step_err_drop_states_es (have _ := hsret), st optEs x27 pa sa, h96

set_option hygiene false in
local macro "drop_es2_and_join" nilLhs:term "," consLhs:term : tactic =>
  `(tactic| (
    cases hes2_eq : es2 with
    | nil =>
      have hs20 : s2Len = 0 := by simp [hes2_eq] at hs2; omega
      simp only [List.isEmpty_nil, ↓reduceIte, hs20]
      apply call_void (xs := [bufPtr, 0#64])
        (abi := dropSliceChainEpochEmptySpec m.Heap bufPtr pa sa (32 + m.freeStackNeed))
      · dsimp only [dropSliceChainEpochEmptySpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inr ⟨bufPtr, pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map, BitVec.zero_or]; rfl
      · dsimp only [dropSliceChainEpochEmptySpec]
        prog_steps 4
        refine wp_if_split (fun hcz => ?_) (fun _ => ?_)
        · exfalso; rw [hfin_cap] at hcz; cases hcz
        · have hm := hmerge hcap0
          simp only [hes1_eq, hes2_eq, List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hm
          refine apply_lhs (by sep_perm : _ ⊢ $nilLhs ∗ _) (Entails.trans (by sep_perm) hm) ?_
          exact Entails.trans (by sep_perm) hcont_after_1
    | cons e2 tl2 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hs2_eq : s2Len = (e2 :: tl2).length := by rw [← hes2_eq]; exact hs2.2.symm
      apply call_void (xs := [bufPtr, BitVec.ofNat 64 s2Len])
        (abi := dropSliceChainEpochFixedSpec m.Heap m.Block bufPtr (e2 :: tl2) pa sa (32 + m.freeStackNeed))
      · dsimp only [dropSliceChainEpochFixedSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, by rw [hs2_eq], by omega, by omega⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inl ⟨bufPtr, e2 :: tl2, pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
          List.getD_cons_succ, List.getD_cons_zero]
      · dsimp only [dropSliceChainEpochFixedSpec]
        prog_steps 4
        refine wp_if_split (fun hcz => ?_) (fun _ => ?_)
        · exfalso; rw [hfin_cap] at hcz; cases hcz
        · have hm := hmerge hcap0
          simp only [hes1_eq, hes2_eq, List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero] at hm
          refine apply_lhs (by sep_perm : _ ⊢ $consLhs ∗ _) (Entails.trans (by sep_perm) hm) ?_
          exact Entails.trans (by sep_perm) hcont_after_1
  ))

/-- `B91..B95 -> B96 -> B100`: drops `VecDeque<ChainEpoch>` slices + backing buffer, `nextRoot`,
`StatesOwn` at `0x190`, and `OptVn` at `0x30`. -/
private theorem b91_drop_chain_to_b100 (cap : Nat) (bufPtr : BitVec 64)
    (s1Start s1End s2Len : Nat) (es1 es2 : List ChainEpoch)
    (hcap_lt : cap * 112 < 2 ^ 63) (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_bd : bufPtr.toNat + cap * 112 ≤ 2 ^ 64)
    (hs1 : s1Start ≤ s1End ∧ s1End ≤ cap ∧ es1.length = s1End - s1Start)
    (hs2 : s2Len ≤ cap ∧ es2.length = s2Len)
    (nextRoot : List (BitVec 8)) (st : States spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (x23 : BitVec 64) (pa sa : Nat)
    (UninitRest R : SepProp)
    (hmerge : cap ≠ 0 →
      (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) (es1.length * 112) ∗
       ptsToUninit bufPtr (es2.length * 112) ∗ UninitRest) ⊢ ptsToUninit bufPtr (cap * 112))
    (hk : ((|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       (|==> ptsToUninit (ab 0 + 0x598#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5b0#64) 24) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (ptsToU64 (ab 0 + 0x598#64) .full bufPtr ∗
     (if cap = 0 then emp
      else (if es1.isEmpty then emp else ChainEpochSliceOwn m.Block (bufPtr + BitVec.ofNat 64 (s1Start * 112)) .full es1) ∗
           (if es2.isEmpty then emp else ChainEpochSliceOwn m.Block bufPtr .full es2) ∗
           UninitRest ∗ m.Block bufPtr (cap * 112)) ∗
     SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 91,
        [.int .w64 (BitVec.ofNat 64 s2Len), .int .w64 (BitVec.ofNat 64 cap), .int .w64 x23,
         .int .w64 (BitVec.ofNat 64 s1Start), .int .w64 (BitVec.ofNat 64 s1End)] := by
  have hk93 : ((|==> ptsToUninit (ab 0 + 0x598#64) 8) ∗ SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
       StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
       OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 93, [.int .w64 x23] := by
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗ _) ?_
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x5b0#64) nextRoot]
    elim_ex capR; elim_ex ptrR; elim_pure hcR
    have ha1 : ab 0 + 0x5b0#64 + 8#64 = ab 0 + 0x5b8#64 := by bv_omega
    have hk95 : ((|==> ptsToUninit (ab 0 + 0x598#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5b0#64) 24) ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 95, [.int .w64 x23] := by
      prog_steps 3
      apply call_void (xs := [ab 0 + 0x190#64])
        (abi := dropGlueFixedSpec m.Heap (ab 0 + 0x190#64) 0x3a0
          (StatesOwn m.Block (ab 0 + 0x190#64) .full st) pa sa (64 + m.freeStackNeed))
      · dsimp only [dropGlueFixedSpec, regsOfGpr, listAt]
        exact frame_pure_pre rfl (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨ab 0 + 0x190#64, st, pa, sa, rfl⟩
      · rfl
      · dsimp only [dropGlueFixedSpec]; prog_steps 2
        exact Entails.trans (by sep_perm)
          (b96_drop_vn_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
            optVn x23 pa sa _ (Entails.trans (by sep_perm) hk))
    prog_steps 5
    refine wp_if_split (fun hrz => ?_) (fun hrz => ?_)
    · have hr0 : capR = 0 := by
        have : (BitVec.ofNat 64 capR).toNat = 0 := by rw [beq_iff_eq.mp hrz]; rfl
        rw [BitVec.toNat_ofNat] at this; omega
      subst hr0; simp only [↓reduceIte]
      refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x5b0#64) 0#64 ptrR (BitVec.ofNat 64 nextRoot.length)) ?_
      exact Entails.trans (by sep_perm) hk95
    · have hrnz : capR ≠ 0 := by intro h; subst h; simp at hrz
      simp only [hrnz, ↓reduceIte]
      rw [ha1]; prog_steps 5; rw [← ha1]
      refine apply_lhs (by sep_perm) (vecHdr_to_uninit (ab 0 + 0x5b0#64) (BitVec.ofNat 64 capR) ptrR (BitVec.ofNat 64 nextRoot.length)) ?_
      apply call_void_bupd (xs := [ptrR, BitVec.ofNat 64 capR, 1#64])
        (abi := freeBlockNoRefundSpec m.Heap m.Block ptrR capR pa sa m.freeStackNeed)
        (hSplit := (by sep_perm : _ ⊢ ((ptsTo ptrR .full nextRoot ∗
          ptsToUninit (ptrR + BitVec.ofNat 64 nextRoot.length) (capR - nextRoot.length)) ∗
          m.Block ptrR capR ∗ m.Heap pa sa) ∗ _))
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        refine Entails.trans (sepConj_mono_left _ (byteVec_buf_to_uninit ptrR nextRoot capR hcR.2.1 (by omega)))
          (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
        exact pure_sepConj_intro_left ⟨rfl, hcR.2.2.2.1⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨ptrR, capR, pa, sa, rfl⟩
      · rfl
      · dsimp only [freeBlockNoRefundSpec]; prog_steps 2
        exact Entails.trans (by sep_perm) hk95
  prog_steps 9
  by_cases hcap0 : cap = 0
  · subst hcap0
    have hs10 : s1End - s1Start = 0 := by omega
    have hs20 : s2Len = 0 := by omega
    simp only [↓reduceIte, hs20]
    apply call_void (xs := [bufPtr + BitVec.ofNat 64 (s1Start * 112), 0#64])
      (abi := dropSliceChainEpochEmptySpec m.Heap (bufPtr + BitVec.ofNat 64 (s1Start * 112)) pa sa (32 + m.freeStackNeed))
    · dsimp only [dropSliceChainEpochEmptySpec, regsOfGpr, listAt]
      exact frame_pure_pre ⟨rfl, rfl⟩ (by sep_perm)
    · dsimp only [cliSpqrSendEnvCtx]
      exact Or.inr ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), pa, sa, rfl⟩
    · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
      rw [madd112_bv64 bufPtr s1Start (by omega), sub_bv64_ofNat s1End s1Start hs1.1 (by omega), hs10]; rfl
    · dsimp only [dropSliceChainEpochEmptySpec]; prog_steps 5
      apply call_void (xs := [bufPtr, 0#64])
        (abi := dropSliceChainEpochEmptySpec m.Heap bufPtr pa sa (32 + m.freeStackNeed))
      · dsimp only [dropSliceChainEpochEmptySpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inr ⟨bufPtr, pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
      · dsimp only [dropSliceChainEpochEmptySpec]; prog_steps 2
        refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x598#64) bufPtr) ?_
        exact Entails.trans (by sep_perm) hk93
  · simp only [hcap0, ↓reduceIte]
    have hcont_after_1 : (ptsToU64 (ab 0 + 0x598#64) .full bufPtr ∗ ptsToUninit bufPtr (cap * 112) ∗
         m.Block bufPtr (cap * 112) ∗
         SpqrByteVecOwn m.Block (ab 0 + 0x5b0#64) .full nextRoot ∗
         StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
         OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
        spqrWP 92, [.int .w64 (BitVec.ofNat 64 cap), .int .w64 x23, .int .w64 bufPtr] := by
      prog_steps 10
      apply call_void (xs := [bufPtr, BitVec.ofNat 64 (cap * 112), 8#64])
        (abi := freeBlockNoRefundSpec m.Heap m.Block bufPtr (cap * 112) pa sa m.freeStackNeed)
      · dsimp only [freeBlockNoRefundSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, hbuf_nz⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact ⟨bufPtr, cap * 112, pa, sa, rfl⟩
      · change [Val.int .w64 bufPtr, Val.int .w64 (BitVec.ofNat 64 cap <<< 7 - BitVec.ofNat 64 cap <<< 4),
            Val.int .w64 8#64] = _
        simp only [List.map]
        rw [mul112_bv64 cap hcap_lt]
      · dsimp only [freeBlockNoRefundSpec]; prog_steps 2
        refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x598#64) bufPtr) ?_
        exact Entails.trans (by sep_perm) hk93
    have hfin_cap : (BitVec.ofNat 64 cap == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h
      have h1 := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at h1; omega
    cases hes1_eq : es1 with
    | nil =>
      have hs10 : s1End - s1Start = 0 := by simp [hes1_eq] at hs1; omega
      simp only [List.isEmpty_nil, ↓reduceIte]
      apply call_void (xs := [bufPtr + BitVec.ofNat 64 (s1Start * 112), 0#64])
        (abi := dropSliceChainEpochEmptySpec m.Heap (bufPtr + BitVec.ofNat 64 (s1Start * 112)) pa sa (32 + m.freeStackNeed))
      · dsimp only [dropSliceChainEpochEmptySpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, rfl⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inr ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]
        rw [madd112_bv64 bufPtr s1Start (by omega), sub_bv64_ofNat s1End s1Start hs1.1 (by omega), hs10]; rfl
      · dsimp only [dropSliceChainEpochEmptySpec]; prog_steps 5
        drop_es2_and_join UninitRest, (ptsToUninit bufPtr ((e2 :: tl2).length * 112) ∗ UninitRest)
    | cons e1 tl1 =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hs1_eq : s1End - s1Start = (e1 :: tl1).length := by rw [← hes1_eq]; exact hs1.2.2.symm
      apply call_void (xs := [bufPtr + BitVec.ofNat 64 (s1Start * 112), BitVec.ofNat 64 (s1End - s1Start)])
        (abi := dropSliceChainEpochFixedSpec m.Heap m.Block (bufPtr + BitVec.ofNat 64 (s1Start * 112)) (e1 :: tl1) pa sa (32 + m.freeStackNeed))
      · dsimp only [dropSliceChainEpochFixedSpec, regsOfGpr, listAt]
        exact frame_pure_pre ⟨rfl, by rw [hs1_eq], by omega, by
          have hb : (bufPtr + BitVec.ofNat 64 (s1Start * 112)).toNat = bufPtr.toNat + s1Start * 112 := by
            have hmul : s1Start * 112 + (e1 :: tl1).length * 112 ≤ cap * 112 := by
              have := Nat.mul_le_mul_right 112 (by omega : s1Start + (e1 :: tl1).length ≤ cap)
              rwa [Nat.add_mul] at this
            have : 112 ≤ (e1 :: tl1).length * 112 := by simp
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega⟩ (by sep_perm)
      · dsimp only [cliSpqrSendEnvCtx]
        exact Or.inl ⟨bufPtr + BitVec.ofNat 64 (s1Start * 112), e1 :: tl1, pa, sa, rfl⟩
      · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map,
          List.getD_cons_succ, List.getD_cons_zero]
        rw [madd112_bv64 bufPtr s1Start (by omega), sub_bv64_ofNat s1End s1Start hs1.1 (by omega)]
      · dsimp only [dropSliceChainEpochFixedSpec]; prog_steps 5
        drop_es2_and_join (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) ((e1 :: tl1).length * 112) ∗ UninitRest),
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (s1Start * 112)) ((e1 :: tl1).length * 112) ∗
           ptsToUninit bufPtr ((e2 :: tl2).length * 112) ∗ UninitRest)

/-- `B58 -> B59/B71 -> B60/B90 -> B91..B96 -> B100`: `Chain::send_key` returned `Err(err)`. -/
theorem b58_send_key_err_to_b100 (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (err : Error) (errBs : List (BitVec 8)) (herrBs : SpqrErrorBytesMatch errBs err)
    (ch : Chain) (st : States spqrPolyApi (spqrAuthApi F))
    (optVn : Option VersionNegotiationPB) (x23 : BitVec 64) (pa sa : Nat) (R : SepProp)
    (hk : (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
       (|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       (|==> ptsToUninit (ab 0 + 0x590#64) 0x58) ∗ (|==> ptsToUninit (ab 0 + 0x126c#64) 20) ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit sretPtr 0x48 ∗ ptsTo (ab 0 + 0x126c#64) .full (errBs.drop 4) ∗
     errPayloadProp err errBs ∗ ChainOwn m.Block (ab 0 + 0x590#64) .full ch ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 58, [.int .w64 sretPtr, .int .w64 x23, .int .w64 ((word32OfBytesLE (errBs.take 4) 0).zeroExtend 64)] := by
  have hlen24 : errBs.length = 24 := herrBs.1
  have hsp_e1 := ptsTo_split2 (ab 0 + 0x126c#64) (errBs.drop 4) 4 16 (by simp [hlen24]) (by bv_omega)
  have hsp_e2 := ptsTo_split2 (ab 0 + 0x1270#64) ((errBs.drop 4).drop 4) 8 8 (by simp [hlen24]) (by bv_omega)
  rw [show ab 0 + 0x126c#64 + 4#64 = ab 0 + 0x1270#64 by bv_omega] at hsp_e1
  rw [show ab 0 + 0x1270#64 + 8#64 = ab 0 + 0x1278#64 by bv_omega] at hsp_e2
  sep_rw [hsp_e1, hsp_e2]
  refine Entails.trans (by sep_perm : _ ⊢ ChainOwn m.Block (ab 0 + 0x590#64) .full ch ∗ _) ?_
  dsimp only [ChainOwn, VecDequeChainEpochOwn]
  elim_ex padC; elim_pure ⟨hch_bd, hpadC⟩
  elim_ex cap; elim_ex head; elim_ex bufPtr; elim_pure hvd
  rw [show ab 0 + 0x590#64 + 8#64 = ab 0 + 0x598#64 by bv_omega,
      show ab 0 + 0x590#64 + 16#64 = ab 0 + 0x5a0#64 by bv_omega,
      show ab 0 + 0x590#64 + 24#64 = ab 0 + 0x5a8#64 by bv_omega,
      show ab 0 + 0x590#64 + 32#64 = ab 0 + 0x5b0#64 by bv_omega]
  have hs1 := ptsToUninit_split2 sretPtr 8 64 (by omega)
  have hs2 := ptsToUninit_split2 (sretPtr + 8#64) 8 56 (by omega)
  have hs3 := ptsToUninit_split2 (sretPtr + 0x10#64) 8 48 (by omega)
  have hs4 := ptsToUninit_split2 (sretPtr + 0x18#64) 8 40 (by omega)
  rw [show sretPtr + 8#64 + 8#64 = sretPtr + 0x10#64 by bv_omega] at hs2
  rw [show sretPtr + 0x10#64 + 8#64 = sretPtr + 0x18#64 by bv_omega] at hs3
  rw [show sretPtr + 0x18#64 + 8#64 = sretPtr + 32#64 by bv_omega] at hs4
  sep_rw [hs1, hs2, hs3, hs4]
  have h126c_len : ((errBs.drop 4).take 4).length = 4 := by simp [hlen24]
  have h1270_len : (((errBs.drop 4).drop 4).take 8).length = 8 := by simp [hlen24]
  have h1278_len : (((errBs.drop 4).drop 4).drop 8).length = 8 := by simp [hlen24]
  prog_steps 2
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sretPtr + 32#64) 40 ∗ _)
    ((ProofLib.Arm64.V5.instElimUninitArm64WpOpsLoad _ _ _ _ _ _ _ _ _).elim_uninit (sretPtr + 32#64) 40 _ fun tail40 htail40 => ?_)
  change (ptsTo (sretPtr + 32#64) .full tail40 ∗ _) ⊢ _
  prog_steps 16
  conv_lhs =>
    simp only [ProofLib.V4.MemW.bytes, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq h126c_len),
      List.take_of_length_le (Nat.le_of_eq h1270_len),
      List.take_of_length_le (Nat.le_of_eq h1278_len),
      Val.decodeLE, ProofLib.V4.evalCorePureOp]
  have hpost58 : ∀ (bid : ProofLib.V4.BlockId) (args : List Val) (Q : SepProp),
      ((SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
        (|==> ptsToUninit (ab 0 + 0x126c#64) 20) ∗ (|==> ptsToUninit (ab 0 + 0x590#64) 8) ∗
        (|==> ptsToUninit (ab 0 + 0x5a8#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5c8#64) 32) ∗ Q) ⊢
        spqrWP bid, args) →
      ((ptsTo sretPtr .full (Val.encodeLE .w64 (.int .w64 0xffffffffffffffff#64)) ∗
        ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (.int .w64
          (ProofLib.V4.bvInsertBits 32 32
            (BitVec.zeroExtend 64 (word32OfBytesLE (errBs.take 4) 0))
            (BitVec.zeroExtend 64 (word32OfBytesLE ((errBs.drop 4).take 4) 0))))) ∗
        ptsTo (sretPtr + 0x10#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (((errBs.drop 4).drop 4).take 8) 0))) ∗
        ptsTo (sretPtr + 0x18#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (((errBs.drop 4).drop 4).drop 8) 0))) ∗
        ptsTo (sretPtr + 32#64) .full tail40 ∗ errPayloadProp err errBs ∗
        ptsTo (ab 0 + 0x126c#64) .full ((errBs.drop 4).take 4) ∗
        ptsTo (ab 0 + 0x1270#64) .full (((errBs.drop 4).drop 4).take 8) ∗
        ptsTo (ab 0 + 0x1278#64) .full (((errBs.drop 4).drop 4).drop 8) ∗
        ptsToU64 (ab 0 + 0x590#64) .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (ab 0 + 0x5a8#64) .full (BitVec.ofNat 64 ch.links.length) ∗
        ptsToU64 (ab 0 + 0x590#64 + 0x38#64) .full ch.currentEpoch ∗
        ptsToU64 (ab 0 + 0x590#64 + 0x40#64) .full ch.sendEpoch ∗
        ptsToU32 (ab 0 + 0x590#64 + 0x48#64) .full ch.params.maxJump ∗
        ptsToU32 (ab 0 + 0x590#64 + 0x4c#64) .full ch.params.maxOooKeys ∗
        ptsToU32 (ab 0 + 0x590#64 + 0x50#64) .full ch.dir.toI32 ∗
        ptsTo (ab 0 + 0x590#64 + 0x54#64) .full padC ∗ Q) ⊢
        spqrWP bid, args) := by
    intro bid args Q hcont
    rw [bvInsertBits_32_32_u32_pair]
    change (ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 _) ∗
        ptsTo (sretPtr + 0x10#64) .full (leBytes64 _) ∗
        ptsTo (sretPtr + 0x18#64) .full (leBytes64 _) ∗ _) ⊢ _
    rw [leBytes64_of_u32_pair, w32_roundtrip (by simp [hlen24]), w32_roundtrip (by simp [hlen24]),
        w64_roundtrip (by simp [hlen24]), w64_roundtrip (by simp [hlen24])]
    have hcat_err : errBs.take 4 ++ (errBs.drop 4).take 4 ++ ((errBs.drop 4).drop 4).take 8 ++
        ((errBs.drop 4).drop 4).drop 8 = errBs := by
      rw [List.append_assoc, List.take_append_drop, List.append_assoc, List.take_append_drop,
          List.take_append_drop]
    have hj1 := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x10#64)
      (errBs.take 4 ++ (errBs.drop 4).take 4) (((errBs.drop 4).drop 4).take 8) 8 8
      (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
    have hj2 := ptsTo_join2 (sretPtr + 8#64) (sretPtr + 0x18#64)
      ((errBs.take 4 ++ (errBs.drop 4).take 4) ++ ((errBs.drop 4).drop 4).take 8)
      (((errBs.drop 4).drop 4).drop 8) 16 8 (by bv_omega) (by simp [hlen24]) (by simp [hlen24]) (by bv_omega)
    rw [hcat_err] at hj2
    have hpack : (ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (sretPtr + 8#64) .full (errBs.take 4 ++ (errBs.drop 4).take 4) ∗
        ptsTo (sretPtr + 0x10#64) .full (((errBs.drop 4).drop 4).take 8) ∗
        ptsTo (sretPtr + 0x18#64) .full (((errBs.drop 4).drop 4).drop 8) ∗
        errPayloadProp err errBs ∗ ptsTo (sretPtr + 32#64) .full tail40) ⊢
        SendResultOwn m.Block sretPtr .full (.error (.err err)) := by
      refine Entails.trans ?_ (pack_sendErr m.Block sretPtr hsret err errBs tail40 herrBs htail40)
      change _ ⊢ ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) ∗ _
      rw [← hj2, ← hj1]; sep_perm
    have h126c_re : (ptsTo (ab 0 + 0x126c#64) .full ((errBs.drop 4).take 4) ∗
        ptsTo (ab 0 + 0x1270#64) .full (((errBs.drop 4).drop 4).take 8) ∗
        ptsTo (ab 0 + 0x1278#64) .full (((errBs.drop 4).drop 4).drop 8)) ⊢
        |==> ptsToUninit (ab 0 + 0x126c#64) 20 := by
      refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 4 h126c_len)
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 8 h1270_len)
          (ptsTo_full_to_uninit_len _ _ 8 h1278_len))) (bupd_mono ?_)
      exact reclaim_uninit_3 (ab 0 + 0x126c#64) (ab 0 + 0x1270#64) (ab 0 + 0x1278#64) 4 8 8
        (by bv_omega) (by bv_omega) (by omega)
    have htail32 := reclaim_chain_tail_32 (ab 0 + 0x590#64) ch.currentEpoch ch.sendEpoch
      ch.params.maxJump ch.params.maxOooKeys ch.dir.toI32 padC hpadC
    rw [show ab 0 + 0x590#64 + 0x38#64 = ab 0 + 0x5c8#64 by bv_omega] at htail32
    refine apply_lhs (by sep_perm) hpack ?_
    refine apply_lhs (by sep_perm) h126c_re ?_
    refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x590#64) (BitVec.ofNat 64 cap)) ?_
    refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x5a8#64) (BitVec.ofNat 64 ch.links.length)) ?_
    refine apply_lhs (by sep_perm) htail32 ?_
    exact Entails.trans (by sep_perm) hcont
  have hk100_re : ((|==> ptsToUninit (ab 0 + 0x30#64) 0x30) ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       (|==> ptsToUninit (ab 0 + 0x598#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5b0#64) 24) ∗ m.Heap pa sa ∗
       (SendResultOwn m.Block sretPtr .full (.error (.err err)) ∗
        (|==> ptsToUninit (ab 0 + 0x590#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5a0#64) 8) ∗
        (|==> ptsToUninit (ab 0 + 0x5a8#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5c8#64) 32) ∗
        (|==> ptsToUninit (ab 0 + 0x126c#64) 20) ∗ R)) ⊢
      spqrWP 100, [.int .w64 x23] := by
    have h590_re : ((|==> ptsToUninit (ab 0 + 0x590#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x598#64) 8) ∗
        (|==> ptsToUninit (ab 0 + 0x5a0#64) 8) ∗ (|==> ptsToUninit (ab 0 + 0x5a8#64) 8) ∗
        (|==> ptsToUninit (ab 0 + 0x5b0#64) 24) ∗ (|==> ptsToUninit (ab 0 + 0x5c8#64) 32)) ⊢
        |==> ptsToUninit (ab 0 + 0x590#64) 0x58 := by
      refine Entails.trans (bupd_pair Entails.rfl (bupd_pair Entails.rfl (bupd_pair Entails.rfl
        (bupd_pair Entails.rfl (bupd_pair Entails.rfl Entails.rfl))))) (bupd_mono ?_)
      refine Entails.trans (by sep_perm : _ ⊢
        ((((ptsToUninit (ab 0 + 0x590#64) 8 ∗ ptsToUninit (ab 0 + 0x598#64) 8) ∗
           ptsToUninit (ab 0 + 0x5a0#64) 8) ∗ ptsToUninit (ab 0 + 0x5a8#64) 8) ∗
         ptsToUninit (ab 0 + 0x5b0#64) 24) ∗ ptsToUninit (ab 0 + 0x5c8#64) 32) ?_
      rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x598#64) 8 8 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a0#64) 16 8 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5a8#64) 24 8 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5b0#64) 32 24 (by bv_omega) (by omega),
          ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x5c8#64) 56 32 (by bv_omega) (by omega)]
      exact Entails.rfl
    refine apply_lhs (by sep_perm) h590_re ?_
    exact Entails.trans (by sep_perm) hk
  refine wp_if_split (fun hlen0 => ?_) (fun hlen0 => ?_)
  · refine Entails.trans (by sep_perm) (hpost58 _ _ _ ?_)
    have hl0 : ch.links.length = 0 := by
      have : (BitVec.ofNat 64 ch.links.length).toNat = 0 := by rw [beq_iff_eq.mp hlen0]; rfl
      rw [BitVec.toNat_ofNat] at this; omega
    have hnil : ch.links = [] := List.eq_nil_of_length_eq_zero hl0
    prog_steps 3
    refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)) ?_
    have hle_cap : head ≤ cap := by
      by_cases hc0 : cap = 0
      · have := hvd.2.2.2.1 hc0; omega
      · have := hvd.2.2.2.2.1 (by omega); omega
    simp only [hnil, List.length_nil, Nat.add_zero, hle_cap, ↓reduceIte, ChainEpochSliceOwn]
    refine Entails.trans ?_
      (b91_drop_chain_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        cap bufPtr 0 0 0 [] []
        hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨Nat.le_refl _, Nat.zero_le _, rfl⟩ ⟨Nat.zero_le _, rfl⟩
        ch.nextRoot st optVn x23 pa sa
        (ptsToUninit bufPtr (head * 112) ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 (head * 112)) ((cap - head) * 112))
        _ (fun hc => by
          have hh : head < cap := hvd.2.2.2.2.1 (by omega)
          have hm := uninit_pair bufPtr (head * 112) ((cap - head) * 112) (by omega)
          rw [show head * 112 + (cap - head) * 112 = cap * 112 by omega] at hm
          simp only [List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero]
          exact Entails.trans (by sep_perm) (Entails.of_eq hm)) hk100_re)
    by_cases hc0 : cap = 0 <;> simp only [hc0, ↓reduceIte, List.isEmpty_nil] <;> sep_perm
  · refine Entails.trans (by sep_perm) (hpost58 _ _ _ ?_)
    have hlnz : ch.links.length ≠ 0 := by intro h; rw [h] at hlen0; simp at hlen0
    have hcap_nz : cap ≠ 0 := by omega
    have hhead_lt : head < cap := hvd.2.2.2.2.1 (by omega)
    simp only [hcap_nz, ↓reduceIte]
    prog_steps 10
    have hult : (BitVec.ofNat 64 head).ult (BitVec.ofNat 64 cap) = true := by
      rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
    rw [hult]; simp only [↓reduceIte, BitVec.sub_zero]
    rw [sub_bv64_ofNat cap head (by omega) (by omega)]
    refine wp_if_split (fun hls => ?_) (fun hls => ?_)
    · refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)) ?_
      have hnowrap : head + ch.links.length ≤ cap := by
        rw [BitVec.ule_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hls; omega
      simp only [hnowrap, ↓reduceIte]
      prog_steps 3
      rw [add_bv64_ofNat head ch.links.length (by omega)]
      refine Entails.trans ?_
        (b91_drop_chain_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          cap bufPtr head (head + ch.links.length) 0 ch.links []
          hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨by omega, hnowrap, by omega⟩ ⟨Nat.zero_le _, rfl⟩
          ch.nextRoot st optVn x23 pa sa
          (ptsToUninit bufPtr (head * 112) ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 ((head + ch.links.length) * 112)) ((cap - (head + ch.links.length)) * 112))
          _ (fun _ => by
            have hm1 := uninit_pair bufPtr (head * 112) (ch.links.length * 112) (by omega)
            rw [show head * 112 + ch.links.length * 112 = (head + ch.links.length) * 112 by omega] at hm1
            have hm2 := uninit_pair bufPtr ((head + ch.links.length) * 112) ((cap - (head + ch.links.length)) * 112) (by omega)
            rw [show (head + ch.links.length) * 112 + (cap - (head + ch.links.length)) * 112 = cap * 112 by omega] at hm2
            simp only [List.length_nil, Nat.zero_mul, AtomSep.ptsToUninit_zero]
            sep_rw [hm1, hm2]; sep_perm) hk100_re)
      have hne_emp : ch.links.isEmpty = false := by cases h : ch.links with | nil => simp [h] at hlnz | cons _ _ => rfl
      simp only [hcap_nz, hne_emp, List.isEmpty_nil, ↓reduceIte, Bool.false_eq_true]; sep_perm
    · refine apply_lhs (by sep_perm) (ptsToU64_to_uninit (ab 0 + 0x5a0#64) (BitVec.ofNat 64 head)) ?_
      have hwrap : ¬(head + ch.links.length ≤ cap) := by
        intro hle
        have h1 : (BitVec.ofNat 64 ch.links.length).ule (BitVec.ofNat 64 (cap - head)) = true := by
          rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
        rw [h1] at hls; cases hls
      simp only [hwrap, ↓reduceIte]
      prog_steps 3
      conv_rhs => rw [sub_bv64_ofNat ch.links.length (cap - head) (by omega) (by omega)]
      let es1 := ch.links.take (cap - head); let es2 := ch.links.drop (cap - head)
      have hes1_len : es1.length = cap - head := by simp [es1]; omega
      have hes2_len : es2.length = ch.links.length - (cap - head) := by simp [es2]
      have hes1_ne : es1.isEmpty = false := by cases h : es1 with | nil => simp [h] at hes1_len; omega | cons _ _ => rfl
      have hes2_ne : es2.isEmpty = false := by cases h : es2 with | nil => simp [h] at hes2_len; omega | cons _ _ => rfl
      refine Entails.trans ?_
        (b91_drop_chain_to_b100 pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
          cap bufPtr head cap (ch.links.length - (cap - head)) es1 es2
          hvd.2.2.1 hvd.2.2.2.2.2.1 hvd.2.2.2.2.2.2.2 ⟨by omega, Nat.le_refl _, hes1_len⟩ ⟨by omega, hes2_len⟩
          ch.nextRoot st optVn x23 pa sa
          (ptsToUninit (bufPtr + BitVec.ofNat 64 ((ch.links.length - (cap - head)) * 112))
            ((head - (ch.links.length - (cap - head))) * 112))
          _ (fun _ => by
            rw [hes1_len, hes2_len]; let wl := ch.links.length - (cap - head)
            have hwl_le : wl ≤ head := by have := hvd.2.1; omega
            have hm1 := uninit_pair bufPtr (wl * 112) ((head - wl) * 112) (by omega)
            rw [show wl * 112 + (head - wl) * 112 = head * 112 by omega] at hm1
            have hm2 := uninit_pair bufPtr (head * 112) ((cap - head) * 112) (by omega)
            rw [show head * 112 + (cap - head) * 112 = cap * 112 by omega] at hm2
            sep_rw [hm1, hm2]; sep_perm) hk100_re)
      simp only [hcap_nz, hes1_ne, hes2_ne, Bool.false_eq_true, ↓reduceIte]; sep_perm

/-! ## 3. Success Tail (`B74..B76 -> B77/B81 -> B187 -> B100`, `B65 -> B74`) -/

private theorem split_uninit_14x16 (p : BitVec 64) :
    ptsToUninit p 224 =
      ((ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗
        ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16) ∗
       (ptsToUninit (p + 112#64) 16 ∗ ptsToUninit (p + 128#64) 16 ∗ ptsToUninit (p + 144#64) 16 ∗
        ptsToUninit (p + 160#64) 16 ∗ ptsToUninit (p + 176#64) 16 ∗
        ptsToUninit (p + 192#64) 16 ∗ ptsToUninit (p + 208#64) 16)) := by
  have h7 (q : BitVec 64) : ptsToUninit q 112 =
      (ptsToUninit q 16 ∗ ptsToUninit (q + 16#64) 16 ∗ ptsToUninit (q + 32#64) 16 ∗
       ptsToUninit (q + 48#64) 16 ∗ ptsToUninit (q + 64#64) 16 ∗
       ptsToUninit (q + 80#64) 16 ∗ ptsToUninit (q + 96#64) 16) := by
    rw [ptsToUninit_split2 q 16 96 (by omega),
        ptsToUninit_split2 (q + 16#64) 16 80 (by omega),
        ptsToUninit_split2 (q + 16#64 + 16#64) 16 64 (by omega),
        ptsToUninit_split2 (q + 16#64 + 16#64 + 16#64) 16 48 (by omega),
        ptsToUninit_split2 (q + 16#64 + 16#64 + 16#64 + 16#64) 16 32 (by omega),
        ptsToUninit_split2 (q + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) 16 16 (by omega)]
    simp only [BitVec.add_assoc]; rfl
  rw [ptsToUninit_split2 p 112 112 (by omega), h7 p, h7 (p + 112#64)]
  simp only [BitVec.add_assoc]; rfl

private theorem reclaim_7x16 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 112) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
     ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗ ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
     ptsTo (p + 96#64) .full (bs.drop 96)) ⊢ |==> ptsToUninit p 112 := by
  refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
    (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
          (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
            (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
              (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen])))))))) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (((((ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) ∗ ptsToUninit (p + 32#64) 16) ∗
       ptsToUninit (p + 48#64) 16) ∗ ptsToUninit (p + 64#64) 16) ∗
     ptsToUninit (p + 80#64) 16) ∗ ptsToUninit (p + 96#64) 16) ?_
  rw [ptsToUninit_join2 p (p + 16#64) 16 16 rfl (by omega),
      ptsToUninit_join2 p (p + 32#64) 32 16 rfl (by omega),
      ptsToUninit_join2 p (p + 48#64) 48 16 rfl (by omega),
      ptsToUninit_join2 p (p + 64#64) 64 16 rfl (by omega),
      ptsToUninit_join2 p (p + 80#64) 80 16 rfl (by omega),
      ptsToUninit_join2 p (p + 96#64) 96 16 rfl (by omega)]
  exact Entails.rfl

private theorem reclaim_4x16_8 (p : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 72) :
    (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
     ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
     ptsTo (p + 64#64) .full (bs.drop 64)) ⊢ |==> ptsToUninit p 72 := by
  refine Entails.trans (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
    (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
      (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
        (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 (by simp [hlen]))
          (ptsTo_full_to_uninit_len _ _ 8 (by simp [hlen])))))) (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢
    (((ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) ∗ ptsToUninit (p + 32#64) 16) ∗
     ptsToUninit (p + 48#64) 16) ∗ ptsToUninit (p + 64#64) 8) ?_
  rw [ptsToUninit_join2 p (p + 16#64) 16 16 rfl (by omega),
      ptsToUninit_join2 p (p + 32#64) 32 16 rfl (by omega),
      ptsToUninit_join2 p (p + 48#64) 48 16 rfl (by omega),
      ptsToUninit_join2 p (p + 64#64) 64 8 rfl (by omega)]
  exact Entails.rfl

set_option maxHeartbeats 800000 in
/-- `B74..B76 -> B77/B81 -> B187 -> B100`: serializes `Message`, converts `States::into_pb`,
assembles `PqRatchetStatePBOwn` at `0x1260`, encodes it via `b77/b81`, packs `SendResultOwn` via
`b187`, and joins `B100`. -/
theorem b74_serialize_encode_drop_ok (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (msg : Message spqrPolyApi) (idx : BitVec 32)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbok : BOkTight (F := F) st)
    (optVn : Option VersionNegotiationPB) (optCh : Option ChainPB)
    (chainCap : BitVec 64) (chainTail : List (BitVec 8)) (chainHeap : SepProp)
    (hchainTail_len : chainTail.length = 72)
    (hchainW : (optCh = none → chainCap = vecNoneNicheWord) ∧
               (∀ ch : ChainPB, optCh = some ch → ∃ c : Nat, c * 112 < 2 ^ 63 ∧ chainCap = BitVec.ofNat 64 c))
    (hchainRec : ∀ dst : BitVec 64, dst.toNat + 0x50 ≤ 2 ^ 64 →
      (ptsToU64 dst .full chainCap ∗ ptsTo (dst + 8#64) .full chainTail ∗ chainHeap) ⊢
        OptChainPBOwn m.Block dst .full optCh)
    (keyBs : List (BitVec 8)) (keyCap : Nat) (keyPtr : BitVec 64)
    (hkey : keyBs.length ≤ keyCap ∧ keyCap < 2 ^ 63 ∧ keyPtr ≠ 0#64 ∧ keyPtr.toNat + keyCap ≤ 2 ^ 64)
    (dropCap : Nat) (dropPtr dropFlag x23 : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (encodePhysNeed encodeSlotsNeed pa sa : Nat)
    (letSt : PqRatchetState := { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := optCh })
    (hletSt : letSt = { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := optCh })
    (hfit : (encodeState letSt).length ≤ MAX_MALLOC_REQ)
    (henc_p : mallocPhysCost (encodeState letSt).length ≤ encodePhysNeed)
    (henc_s : mallocSlotsCost (encodeState letSt).length ≤ encodeSlotsNeed)
    (hpa : B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa : B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (R : SepProp)
    (hk : ∀ pa' sa',
      pa - (B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤ pa' →
      sa - (B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤ sa' →
      (SendResultOwn m.Block sretPtr .full
        (.ok { state := encodeState letSt, msg := msg.serialize idx,
               key := if keyBs.isEmpty then none else some keyBs }) ∗
       ptsToUninit (ab 0 + 0x04#64) 4 ∗
       ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       ptsToUninit (ab 0 + 0xd90#64) 72 ∗
       (|==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
              ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
              ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa' sa' ∗ R) ⊢
        spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0 + 0x04#64) 4 ∗
     ptsToU64 (ab 0 + 0x08#64) .full keyPtr ∗ ptsToUninit (ab 0 + 0x10#64) 0x18 ∗
     ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 keyCap) ∗
     (if keyCap = 0 then emp
      else ptsTo keyPtr .full keyBs ∗
        ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap) ∗
     (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
      then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗ ptsTo (ab 0 + 0xd90#64) .full chainTail ∗ chainHeap ∗
     ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
     ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
     MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 74,
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
         .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (idx.zeroExtend 64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 (BitVec.ofNat 64 keyBs.length),
         .int .w64 dropPtr] := by
  prog_steps 9
  apply call_sret (xs := [ab 0 + 0x1d70#64, idx.zeroExtend 64]) (x8 := ab 0 + 0xff0#64)
    (abi := messageSerializeCallSpec m.Heap m.Block (ab 0 + 0x1d70#64) (ab 0 + 0xff0#64)
      .full msg idx pa sa B.msgSerializePhys B.msgSerializeSlots B.msgSerializeStack)
  · dsimp only [messageSerializeCallSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, by bv_omega, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by omega, by omega⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨ab 0 + 0x1d70#64, ab 0 + 0xff0#64, .full, msg, idx, pa, sa, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · dsimp only [messageSerializeCallSpec]
    elim_ex pa1; elim_ex sa1; elim_pure ⟨hpa1, hsa1⟩
    obtain ⟨msgTl, hmsgCons⟩ := message_serialize_cons_one msg idx
    refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0xff0#64) .full (msg.serialize idx) ∗ _) ?_
    sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0xff0#64) (msg.serialize idx)]
    elim_ex capM; elim_ex ptrM; elim_pure hcM
    rw [show ab 0 + 0xff0#64 + 8#64 = ab 0 + 0xff8#64 by bv_omega,
        show ab 0 + 0xff0#64 + 16#64 = ab 0 + 0x1000#64 by bv_omega]
    prog_steps 5
    have hlen_pos : 0 < (msg.serialize idx).length := by rw [hmsgCons]; simp
    have hcapM_nz : capM ≠ 0 := by omega
    simp only [hcapM_nz, ↓reduceIte]
    refine wp_if_split (fun hml0 => ?_) (fun _ => ?_)
    · exfalso
      have : (BitVec.ofNat 64 (msg.serialize idx).length).toNat = 0 := by rw [beq_iff_eq.mp hml0]; rfl
      rw [BitVec.toNat_ofNat] at this; omega
    · have hsp1260 := ptsToUninit_split2 (ab 0 + 0x1260#64) 1 927 (by omega)
      sep_rw [hsp1260]
      have hml_eq : (msg.serialize idx).length = 1 + msgTl.length := by rw [hmsgCons]; simp; omega
      rw [hmsgCons]
      have hsp_m := ptsTo_split2 ptrM (1#8 :: msgTl) 1 msgTl.length (by simp; omega) (by omega)
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero] at hsp_m
      sep_rw [hsp_m]
      prog_steps 9
      refine wp_if_split (fun hb0_ne => ?_) (fun _ => ?_)
      · exfalso; revert hb0_ne; decide
      · have hjm := ptsTo_join2 ptrM (ptrM + 1#64) [1#8] msgTl 1 msgTl.length rfl rfl rfl (by omega)
        refine apply_lhs (by sep_perm : _ ⊢ (ptsTo ptrM .full [1#8] ∗ ptsTo (ptrM + 1#64) .full msgTl) ∗ _)
          (Entails.of_eq hjm) ?_
        rw [show [1#8] ++ msgTl = msg.serialize idx from hmsgCons.symm, ← hmsgCons]
        have h1260_re : (ptsTo (ab 0 + 0x1260#64) .full (Val.encodeLE .w8 (.int .w8 1#8)) ∗
            ptsToUninit (ab 0 + 0x1260#64 + 1#64) 927) ⊢ |==> ptsToUninit (ab 0 + 0x1260#64) 928 := by
          refine Entails.trans (sepConj_mono_left _ (ptsTo_full_to_uninit_len _ _ 1 rfl))
            (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
          rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 1#64) 1 927 rfl (by omega)]
          exact Entails.rfl
        refine apply_lhs (by sep_perm) h1260_re ?_
        have hreM := pack_spqrByteVecOwn m.Block (ab 0 + 0xff0#64) ptrM capM (msg.serialize idx) hcM
        simp only [hcapM_nz, ↓reduceIte] at hreM
        rw [show ab 0 + 0xff0#64 + 8#64 = ab 0 + 0xff8#64 by bv_omega,
            show ab 0 + 0xff0#64 + 16#64 = ab 0 + 0x1000#64 by bv_omega] at hreM
        refine apply_lhs (by sep_perm) hreM ?_
        have h190_bd : (ab 0 + 0x190#64).toNat + 0x3a0 ≤ 2 ^ 64 := by bv_omega
        refine apply_lhs (by sep_perm) (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x190#64) .full st h190_bd).1 ?_
        refine apply_lhs (by sep_perm) (relocatable_statesBodyOwn m.Block st (ab 0 + 0x190#64 + 8#64) (by bv_omega)) ?_
        elim_ex stBodyBs; elim_ex stH; elim_pure ⟨hstBodyLen, hstBodyRec⟩
        have hjst := ptsTo_join2 (ab 0 + 0x190#64) (ab 0 + 0x190#64 + 8#64)
          (leBytes64 (statesTagWord st)) stBodyBs 8 0x398 rfl rfl hstBodyLen h190_bd
        refine apply_lhs (by sep_perm : _ ⊢ (ptsToU64 (ab 0 + 0x190#64) .full (statesTagWord st) ∗ ptsTo (ab 0 + 0x190#64 + 8#64) .full stBodyBs) ∗ _)
          (Entails.of_eq hjst) ?_
        prog_steps 10
        apply call_gpr1_bupd (xs := [ab 0 + 0x1260#64, ab 0 + 0x190#64, 0x3a0#64])
          (abi := memcpyUninitSpec .full (leBytes64 (statesTagWord st) ++ stBodyBs))
          (hSplit := (by sep_perm : _ ⊢ ((|==> ptsToUninit (ab 0 + 0x1260#64) 928) ∗
            ptsTo (ab 0 + 0x190#64) .full (leBytes64 (statesTagWord st) ++ stBodyBs)) ∗ _))
        · dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
          exact pure_sepConj_intro_left ⟨by simp [leBytes64, hstBodyLen], by bv_omega, by bv_omega⟩ (by sep_perm)
        · dsimp only [cliSpqrSendEnvCtx]
          exact ⟨.full, leBytes64 (statesTagWord st) ++ stBodyBs, rfl⟩
        · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
        · intro _; dsimp only [memcpyUninitSpec, regsOfGpr, listAt]
          refine apply_lhs (by sep_perm) (ptsTo_full_to_uninit_len (ab 0 + 0x190#64) (leBytes64 (statesTagWord st) ++ stBodyBs) 0x3a0 (by simp [leBytes64, hstBodyLen])) ?_
          have hsp_st := ptsTo_split2 (ab 0 + 0x1260#64) (leBytes64 (statesTagWord st) ++ stBodyBs) 8 0x398
            (by simp [leBytes64, hstBodyLen]) (by bv_omega)
          rw [List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp_st
          sep_rw [hsp_st]
          refine apply_lhs (by sep_perm) (hstBodyRec (ab 0 + 0x1260#64 + 8#64) (by bv_omega)) ?_
          refine apply_lhs (by sep_perm) (statesOwn_iff_tag_and_body m.Block (ab 0 + 0x1260#64) .full st (by bv_omega)).2 ?_
          prog_steps 5
          apply call_sret (xs := [ab 0 + 0x1260#64]) (x8 := ab 0 + 0x590#64)
            (abi := statesIntoPbSpec m.Heap m.Block (ab 0 + 0x1260#64) (ab 0 + 0x590#64)
              st pa1 sa1 B.statesIntoPbPhys B.statesIntoPbSlots B.statesIntoPbStack)
          · dsimp only [statesIntoPbSpec, regsOfGpr, listAt]
            exact frame_pure_pre ⟨rfl, rfl, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by omega, by omega⟩ (by sep_perm)
          · dsimp only [cliSpqrSendEnvCtx]
            exact ⟨ab 0 + 0x1260#64, ab 0 + 0x590#64, st, pa1, sa1, hbok, rfl⟩
          · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
          · dsimp only [statesIntoPbSpec]
            elim_ex pa2; elim_ex sa2; elim_pure ⟨hpa2, hsa2⟩
            refine apply_lhs (by sep_perm) (optVn_reloc_with_word0 m.Block (ab 0 + 0x30#64) optVn (by bv_omega)) ?_
            elim_ex vnW0; elim_ex vnTail40; elim_ex vnH
            elim_pure ⟨hvnTailLen, hvnW0_none, hvnW0_some, hvnRec⟩
            let vnBs := leBytes64 vnW0 ++ vnTail40
            have hvnLen : vnBs.length = 48 := by simp [vnBs, leBytes64, hvnTailLen]
            refine apply_lhs (by sep_perm) (relocatable_v1StatePBOwn m.Block st.into_pb (ab 0 + 0x590#64) (by bv_omega)) ?_
            elim_ex v1Bs; elim_ex v1H; elim_pure ⟨hv1Len, hv1Rec⟩
            -- Split destination `ab 0 + 0x1260` (928 = 48 + 80 + 224 + 576) and `ab 0 + 0x10` (24 = 8 + 8 + 8)
            have hu_d0 := ptsToUninit_split2 (ab 0 + 0x1260#64) 48 880 (by omega)
            have hu_d1 := ptsToUninit_split2 (ab 0 + 0x1290#64) 80 800 (by omega)
            have hu_d2 := ptsToUninit_split2 (ab 0 + 0x12e0#64) 224 576 (by omega)
            rw [show ab 0 + 0x1260#64 + 48#64 = ab 0 + 0x1290#64 by bv_omega] at hu_d0
            rw [show ab 0 + 0x1290#64 + 80#64 = ab 0 + 0x12e0#64 by bv_omega] at hu_d1
            have hu_vn := ptsToUninit_split2 (ab 0 + 0x1260#64) 16 32 (by omega)
            have hu_vn2 := ptsToUninit_split2 (ab 0 + 0x1270#64) 16 16 (by omega)
            rw [show ab 0 + 0x1260#64 + 16#64 = ab 0 + 0x1270#64 by bv_omega] at hu_vn
            rw [show ab 0 + 0x1270#64 + 16#64 = ab 0 + 0x1280#64 by bv_omega] at hu_vn2
            have hu_ch0 := ptsToUninit_split2 (ab 0 + 0x1290#64) 8 72 (by omega)
            have hu_ch1 := ptsToUninit_split2 (ab 0 + 0x1298#64) 16 56 (by omega)
            have hu_ch2 := ptsToUninit_split2 (ab 0 + 0x12a8#64) 16 40 (by omega)
            have hu_ch3 := ptsToUninit_split2 (ab 0 + 0x12b8#64) 16 24 (by omega)
            have hu_ch4 := ptsToUninit_split2 (ab 0 + 0x12c8#64) 16 8 (by omega)
            rw [show ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 by bv_omega] at hu_ch0
            rw [show ab 0 + 0x1298#64 + 16#64 = ab 0 + 0x12a8#64 by bv_omega] at hu_ch1
            rw [show ab 0 + 0x12a8#64 + 16#64 = ab 0 + 0x12b8#64 by bv_omega] at hu_ch2
            rw [show ab 0 + 0x12b8#64 + 16#64 = ab 0 + 0x12c8#64 by bv_omega] at hu_ch3
            rw [show ab 0 + 0x12c8#64 + 16#64 = ab 0 + 0x12d8#64 by bv_omega] at hu_ch4
            have hu_10a := ptsToUninit_split2 (ab 0 + 0x10#64) 8 16 (by omega)
            have hu_10b := ptsToUninit_split2 (ab 0 + 0x18#64) 8 8 (by omega)
            rw [show ab 0 + 0x10#64 + 8#64 = ab 0 + 0x18#64 by bv_omega] at hu_10a
            rw [show ab 0 + 0x18#64 + 8#64 = ab 0 + 0x20#64 by bv_omega] at hu_10b
            sep_rw [hu_d0, hu_d1, hu_d2, hu_vn, hu_vn2, hu_ch0, hu_ch1, hu_ch2, hu_ch3, hu_ch4,
              split_uninit_14x16 (ab 0 + 0x12e0#64), hu_10a, hu_10b,
              ptsTo_split_3x16 (ab 0 + 0x30#64) vnBs hvnLen (by bv_omega),
              ptsTo_split_4x16_8 (ab 0 + 0xd90#64) chainTail hchainTail_len (by bv_omega),
              ptsTo_split_14x16 (ab 0 + 0x590#64) v1Bs hv1Len (by bv_omega)]
            conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
            have hvn0_l : (vnBs.take 16).length = 16 := by simp [hvnLen]
            have hvn1_l : ((vnBs.drop 16).take 16).length = 16 := by simp [hvnLen]
            have hvn2_l : (vnBs.drop 32).length = 16 := by simp [hvnLen]
            have hch0_l : (chainTail.take 16).length = 16 := by simp [hchainTail_len]
            have hch1_l : ((chainTail.drop 16).take 16).length = 16 := by simp [hchainTail_len]
            have hch2_l : ((chainTail.drop 32).take 16).length = 16 := by simp [hchainTail_len]
            have hch3_l : ((chainTail.drop 48).take 16).length = 16 := by simp [hchainTail_len]
            have hch4_l : (chainTail.drop 64).length = 8 := by simp [hchainTail_len]
            have hv1_a0 : ((v1Bs.take 112).take 16).length = 16 := by simp [hv1Len]
            have hv1_a1 : (((v1Bs.take 112).drop 16).take 16).length = 16 := by simp [hv1Len]
            have hv1_a2 : (((v1Bs.take 112).drop 32).take 16).length = 16 := by simp [hv1Len]
            have hv1_a3 : (((v1Bs.take 112).drop 48).take 16).length = 16 := by simp [hv1Len]
            have hv1_a4 : (((v1Bs.take 112).drop 64).take 16).length = 16 := by simp [hv1Len]
            have hv1_a5 : (((v1Bs.take 112).drop 80).take 16).length = 16 := by simp [hv1Len]
            have hv1_a6 : ((v1Bs.take 112).drop 96).length = 16 := by simp [hv1Len]
            have hv1_b0 : ((v1Bs.drop 112).take 16).length = 16 := by simp [hv1Len]
            have hv1_b1 : (((v1Bs.drop 112).drop 16).take 16).length = 16 := by simp [hv1Len]
            have hv1_b2 : (((v1Bs.drop 112).drop 32).take 16).length = 16 := by simp [hv1Len]
            have hv1_b3 : (((v1Bs.drop 112).drop 48).take 16).length = 16 := by simp [hv1Len]
            have hv1_b4 : (((v1Bs.drop 112).drop 64).take 16).length = 16 := by simp [hv1Len]
            have hv1_b5 : (((v1Bs.drop 112).drop 80).take 16).length = 16 := by simp [hv1Len]
            have hv1_b6 : ((v1Bs.drop 112).drop 96).length = 16 := by simp [hv1Len]
            -- Step ops 15..58 (up to `ld.w64(ab+0x1260)` at op 59!)
            prog_steps 36
            conv_lhs => rw [v4_w128_rt hvn0_l]
            have hvn_tk16 : vnBs.take 16 = leBytes64 vnW0 ++ vnTail40.take 8 := by
              simp only [vnBs, List.take_append, show (leBytes64 vnW0).length = 8 from rfl]; simp
            have hsp_1260_vn := ptsTo_split2 (ab 0 + 0x1260#64) (vnBs.take 16) 8 8 hvn0_l (by bv_omega)
            rw [hvn_tk16, List.take_left' (by simp [leBytes64]), List.drop_left' (by simp [leBytes64])] at hsp_1260_vn
            conv_lhs => rw [hvn_tk16]
            sep_rw [hsp_1260_vn]
            -- Step past `ld.w64(ab+0x1260)` up to the final `Op.store .w64 0 97` (op 117) of B76!
            prog_steps 57
            have hre30 : (ptsTo (ab 0 + 0x30#64) .full (vnBs.take 16) ∗
                ptsTo (ab 0 + 0x40#64) .full ((vnBs.drop 16).take 16) ∗
                ptsTo (ab 0 + 0x50#64) .full (vnBs.drop 32)) ⊢ |==> ptsToUninit (ab 0 + 0x30#64) 48 := by
              refine Entails.trans (sepConj_mono (ptsTo_full_to_uninit_len _ _ 16 hvn0_l)
                (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hvn1_l)
                  (ptsTo_full_to_uninit_len _ _ 16 hvn2_l))) ?_
              refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
              exact reclaim_uninit_3 (ab 0 + 0x30#64) (ab 0 + 0x40#64) (ab 0 + 0x50#64) 16 16 16
                (by bv_omega) (by bv_omega) (by omega)
            have hre590 : (ptsTo (ab 0 + 0x590#64) .full ((v1Bs.take 112).take 16) ∗
                ptsTo (ab 0 + 0x5a0#64) .full (((v1Bs.take 112).drop 16).take 16) ∗
                ptsTo (ab 0 + 0x5b0#64) .full (((v1Bs.take 112).drop 32).take 16) ∗
                ptsTo (ab 0 + 0x5c0#64) .full (((v1Bs.take 112).drop 48).take 16) ∗
                ptsTo (ab 0 + 0x5d0#64) .full (((v1Bs.take 112).drop 64).take 16) ∗
                ptsTo (ab 0 + 0x5e0#64) .full (((v1Bs.take 112).drop 80).take 16) ∗
                ptsTo (ab 0 + 0x5f0#64) .full ((v1Bs.take 112).drop 96) ∗
                ptsTo (ab 0 + 0x600#64) .full ((v1Bs.drop 112).take 16) ∗
                ptsTo (ab 0 + 0x610#64) .full (((v1Bs.drop 112).drop 16).take 16) ∗
                ptsTo (ab 0 + 0x620#64) .full (((v1Bs.drop 112).drop 32).take 16) ∗
                ptsTo (ab 0 + 0x630#64) .full (((v1Bs.drop 112).drop 48).take 16) ∗
                ptsTo (ab 0 + 0x640#64) .full (((v1Bs.drop 112).drop 64).take 16) ∗
                ptsTo (ab 0 + 0x650#64) .full (((v1Bs.drop 112).drop 80).take 16) ∗
                ptsTo (ab 0 + 0x660#64) .full ((v1Bs.drop 112).drop 96)) ⊢
                |==> ptsToUninit (ab 0 + 0x590#64) 224 := by
              have ha := reclaim_7x16 (ab 0 + 0x590#64) (v1Bs.take 112) (by simp [hv1Len])
              have hb := reclaim_7x16 (ab 0 + 0x600#64) (v1Bs.drop 112) (by simp [hv1Len])
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha hb
              refine Entails.trans (by sep_perm : _ ⊢ _ ∗ _) (bupd_pair ha hb) |>.trans (bupd_mono ?_)
              rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x600#64) 112 112 (by bv_omega) (by omega)]
              exact Entails.rfl
            have hred90 := reclaim_4x16_8 (ab 0 + 0xd90#64) chainTail hchainTail_len
            simp only [BitVec.add_assoc, BitVec.reduceAdd] at hred90
            have hreAll : (ptsTo (ab 0 + 0x30#64) .full (vnBs.take 16) ∗
                ptsTo (ab 0 + 0x40#64) .full ((vnBs.drop 16).take 16) ∗
                ptsTo (ab 0 + 0x50#64) .full (vnBs.drop 32) ∗
                ptsTo (ab 0 + 0xd90#64) .full (chainTail.take 16) ∗
                ptsTo (ab 0 + 0xda0#64) .full ((chainTail.drop 16).take 16) ∗
                ptsTo (ab 0 + 0xdb0#64) .full ((chainTail.drop 32).take 16) ∗
                ptsTo (ab 0 + 0xdc0#64) .full ((chainTail.drop 48).take 16) ∗
                ptsTo (ab 0 + 0xdd0#64) .full (chainTail.drop 64) ∗
                ptsTo (ab 0 + 0x590#64) .full ((v1Bs.take 112).take 16) ∗
                ptsTo (ab 0 + 0x5a0#64) .full (((v1Bs.take 112).drop 16).take 16) ∗
                ptsTo (ab 0 + 0x5b0#64) .full (((v1Bs.take 112).drop 32).take 16) ∗
                ptsTo (ab 0 + 0x5c0#64) .full (((v1Bs.take 112).drop 48).take 16) ∗
                ptsTo (ab 0 + 0x5d0#64) .full (((v1Bs.take 112).drop 64).take 16) ∗
                ptsTo (ab 0 + 0x5e0#64) .full (((v1Bs.take 112).drop 80).take 16) ∗
                ptsTo (ab 0 + 0x5f0#64) .full ((v1Bs.take 112).drop 96) ∗
                ptsTo (ab 0 + 0x600#64) .full ((v1Bs.drop 112).take 16) ∗
                ptsTo (ab 0 + 0x610#64) .full (((v1Bs.drop 112).drop 16).take 16) ∗
                ptsTo (ab 0 + 0x620#64) .full (((v1Bs.drop 112).drop 32).take 16) ∗
                ptsTo (ab 0 + 0x630#64) .full (((v1Bs.drop 112).drop 48).take 16) ∗
                ptsTo (ab 0 + 0x640#64) .full (((v1Bs.drop 112).drop 64).take 16) ∗
                ptsTo (ab 0 + 0x650#64) .full (((v1Bs.drop 112).drop 80).take 16) ∗
                ptsTo (ab 0 + 0x660#64) .full ((v1Bs.drop 112).drop 96) ∗
                (|==> ptsToUninit (ab 0 + 0x190#64) 0x3a0)) ⊢
                |==> (ptsToUninit (ab 0 + 0x30#64) 48 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
                      ptsToUninit (ab 0 + 0x590#64) 224 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0) := by
              refine Entails.trans (by sep_perm : _ ⊢ _ ∗ (_ ∗ (_ ∗ _)))
                (bupd_pair hre30 (bupd_pair hred90 (bupd_pair hre590
                  (Entails.rfl (P := |==> ptsToUninit (ab 0 + 0x190#64) 0x3a0))))) |>.trans (bupd_mono (by sep_perm))
            rw [hvn_tk16] at hreAll
            refine Entails.trans (by sep_perm)
              (Entails.trans (sepConj_mono_left _ hreAll)
                (Entails.trans (bupd_frame_r _ _)
                  (Entails.trans (bupd_mono ?_)
                    (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd)))
            prog_steps 5
            have hj_1260_vn : (ptsTo (ab 0 + 0x1260#64) .full (leBytes64 vnW0) ∗
                ptsTo (ab 0 + 0x1260#64 + 8#64) .full (vnTail40.take 8)) =
                ptsTo (ab 0 + 0x1260#64) .full (vnBs.take 16) := by
              rw [hvn_tk16, hsp_1260_vn]
            refine apply_lhs (by sep_perm) (Entails.of_eq hj_1260_vn) ?_
            conv_lhs =>
              rw [v4_w128_rt hvn1_l, v4_w128_rt hvn2_l,
                  v4_w128_rt hch0_l, v4_w128_rt hch1_l, v4_w128_rt hch2_l, v4_w128_rt hch3_l, v4_w64_rt hch4_l,
                  v4_w128_rt hv1_a0, v4_w128_rt hv1_a1, v4_w128_rt hv1_a2, v4_w128_rt hv1_a3,
                  v4_w128_rt hv1_a4, v4_w128_rt hv1_a5, v4_w128_rt hv1_a6,
                  v4_w128_rt hv1_b0, v4_w128_rt hv1_b1, v4_w128_rt hv1_b2, v4_w128_rt hv1_b3,
                  v4_w128_rt hv1_b4, v4_w128_rt hv1_b5, v4_w128_rt hv1_b6]
            -- Reconstruct OptVn at `0x1260`, OptChain at `0x1290`, V1StatePB at `0x12e0`
            have hvn_j := (ptsTo_split_3x16 (ab 0 + 0x1260#64) vnBs hvnLen (by bv_omega)).symm
            have hch_j := (ptsTo_split_4x16_8 (ab 0 + 0x1298#64) chainTail hchainTail_len (by bv_omega)).symm
            have hv1_j := (ptsTo_split_14x16 (ab 0 + 0x12e0#64) v1Bs hv1Len (by bv_omega)).symm
            simp only [BitVec.add_assoc] at hvn_j hch_j hv1_j
            refine apply_lhs (by sep_perm) (Entails.of_eq hvn_j) ?_
            refine apply_lhs (by sep_perm) (hvnRec (ab 0 + 0x1260#64) (by bv_omega)) ?_
            refine apply_lhs (by sep_perm) (Entails.of_eq hch_j) ?_
            have hch_re := hchainRec (ab 0 + 0x1290#64) (by bv_omega)
            rw [show ab 0 + 0x1290#64 + 8#64 = ab 0 + 0x1298#64 by bv_omega] at hch_re
            refine apply_lhs (by sep_perm) hch_re ?_
            refine apply_lhs (by sep_perm) (Entails.of_eq hv1_j) ?_
            refine apply_lhs (by sep_perm) (hv1Rec (ab 0 + 0x12e0#64) (by bv_omega)) ?_
            sep_rw [ptsToUninit_split2 (ab 0 + 0x590#64) 24 200 (by omega)]
            have hchain_isNone : (chainCap + 1#64 == 0#64) = letSt.chain.isNone := by
              cases hoptC : optCh with
              | none => simp [hletSt, hoptC, hchainW.1 hoptC, vecNoneNicheWord]
              | some ch =>
                obtain ⟨c, hc, rfl⟩ := hchainW.2 ch hoptC
                simp only [hletSt, hoptC, Option.isNone_some, beq_eq_false_iff_ne]
                intro h; have : (BitVec.ofNat 64 c + 1#64).toNat = 0 := by rw [h]; rfl
                rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this; have h1 : (1#64 : BitVec 64).toNat = 1 := rfl; omega
            have hk187 : ∀ (bufPtr : BitVec 64) (capS : Nat),
                (capS = (encodeState letSt).length ∧
                 (ab 0 + 0x590#64).toNat + 24 ≤ 2 ^ 64 ∧ capS < 2 ^ 63 ∧
                 bufPtr ≠ 0#64 ∧ bufPtr.toNat + capS ≤ 2 ^ 64) →
                (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) ∗
                 (if capS = 0 then emp else m.Block bufPtr capS) ∗
                 m.Heap (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                        (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS)) ∗
                 OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full letSt.versionNegotiation ∗
                 OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full letSt.chain ∗
                 OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full letSt.inner ∗
                 ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
                 ptsToU64 (ab 0 + 0x18#64) .full (BitVec.ofNat 64 keyBs.length) ∗
                 ptsToUninit (ab 0 + 4#64) 4 ∗
                 ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗
                 (ptsToUninit sretPtr 0x48 ∗
                  SpqrByteVecOwn m.Block (ab 0 + 0xff0#64) .full (msg.serialize idx) ∗
                  ptsToU64 (ab 0 + 0x08#64) .full keyPtr ∗ ptsToU64 (ab 0 + 0x20#64) .full dropFlag ∗
                  ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 keyCap) ∗
                  (if keyCap = 0 then emp
                   else ptsTo keyPtr .full keyBs ∗
                     ptsToUninit (keyPtr + BitVec.ofNat 64 keyBs.length) (keyCap - keyBs.length) ∗ m.Block keyPtr keyCap) ∗
                  (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
                   then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
                  ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
                  ptsToUninit (ab 0 + 0x590#64 + 24#64) 200 ∗ ptsToUninit (ab 0 + 0xd90#64) 72 ∗
                  ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x160#64) 0x240 ∗
                  ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗ MessageOwn (ab 0 + 0x1d70#64) .full msg ∗ R)) ⊢
                  spqrWP 187, [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
                    .int .w64 (ab 0 + 0x1060#64), .int .w64 chainCap, .int .w64 dropPtr] := by
              intro bufPtr capS ⟨hcapS, h590b, hcapS_lt, hbuf_nz, hbuf_bd⟩
              have hS_own : (SpqrByteVecCapOwn (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) ∗
                  (if capS = 0 then emp else m.Block bufPtr capS)) ⊢
                  SpqrByteVecOwn m.Block (ab 0 + 0x590#64) .full (encodeState letSt) := by
                by_cases h0 : capS = 0
                · subst h0; simp only [↓reduceIte]; unfold SpqrByteVecCapOwn; rw [sepConj_emp]
                  refine pure_sepConj_elim_left fun hp => ?_
                  exact Entails.trans (by simp only [↓reduceIte]; sep_perm)
                    (pack_spqrByteVecOwn m.Block (ab 0 + 0x590#64) bufPtr 0 (encodeState letSt) hp)
                · simp only [h0, ↓reduceIte]
                  exact spqrByteVecCapOwn_to_byteVecOwn m.Block (ab 0 + 0x590#64) bufPtr capS (encodeState letSt) (by omega)
              have hPb_own : (OptVersionNegotiationPBOwn m.Block (ab 0 + 0x1260#64) .full letSt.versionNegotiation ∗
                  OptChainPBOwn m.Block (ab 0 + 0x1290#64) .full letSt.chain ∗
                  OptPqRatchetInnerPBOwn m.Block (ab 0 + 0x12e0#64) .full letSt.inner) ⊢
                  PqRatchetStatePBOwn m.Block (ab 0 + 0x1260#64) .full letSt := by
                unfold PqRatchetStatePBOwn
                rw [show ab 0 + 0x1260#64 + 0x30#64 = ab 0 + 0x1290#64 by bv_omega,
                    show ab 0 + 0x1260#64 + 0x80#64 = ab 0 + 0x12e0#64 by bv_omega]
                exact pure_sepConj_intro_left (by bv_omega) Entails.rfl
              have hk100 := hk (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS))
                (by split <;> simp_all <;> omega) (by split <;> simp_all <;> omega)
              refine apply_lhs (by sep_perm) hS_own ?_
              refine apply_lhs (by sep_perm) hPb_own ?_
              refine Entails.trans (by sep_perm)
                (b187_store_send_and_drop_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                  dqJt sretPtr hsret (encodeState letSt) (msg.serialize idx) keyBs keyCap keyPtr hkey
                  dropCap dropPtr dropFlag hdropCap hdrop letSt chainCap x23 hchain_isNone
                  (pa2 - (if capS = 0 then 0 else mallocPhysCost capS))
                  (sa2 - (if capS = 0 then 0 else mallocSlotsCost capS)) ⟨hab_al, hab_bnd⟩ _ ?_)
              have hre187 : ((|==> (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x18#64) 24 ∗
                  ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
                  ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗
                  ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗
                  ptsToU64 (ab 0 + 0x10#64) .full chainCap ∗
                  ptsToUninit (ab 0 + 0x590#64 + 24#64) 200 ∗
                  ptsToUninit (ab 0 + 0x1260#64 + 0x160#64) 0x240) ⊢
                  |==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
                        ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
                        ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10) := by
                refine Entails.trans (sepConj_mono Entails.rfl
                  (sepConj_mono_left _ (ptsToU64_to_uninit (ab 0 + 0x10#64) chainCap))) ?_
                rw [← sepConj_assoc]
                refine Entails.trans (sepConj_mono_left _ (bupd_sepConj _ _))
                  (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
                have h08_re : (ptsToUninit (ab 0 + 0x08#64) 8 ∗ ptsToUninit (ab 0 + 0x10#64) 8 ∗
                    ptsToUninit (ab 0 + 0x18#64) 24) ⊢ ptsToUninit (ab 0 + 0x08#64) 0x28 :=
                  reclaim_uninit_3 (ab 0 + 0x08#64) (ab 0 + 0x10#64) (ab 0 + 0x18#64) 8 8 24
                    (by bv_omega) (by bv_omega) (by omega)
                have h590_j : (ptsToUninit (ab 0 + 0x590#64) 24 ∗ ptsToUninit (ab 0 + 0x590#64 + 24#64) 200) ⊢
                    ptsToUninit (ab 0 + 0x590#64) 0xe0 := by
                  rw [ptsToUninit_join2 (ab 0 + 0x590#64) (ab 0 + 0x590#64 + 24#64) 24 200 rfl (by omega)]
                  exact Entails.rfl
                have h1260_j : (ptsToUninit (ab 0 + 0x1260#64) 0x160 ∗ ptsToUninit (ab 0 + 0x1260#64 + 0x160#64) 0x240) ⊢
                    ptsToUninit (ab 0 + 0x1260#64) 0x3a0 := by
                  rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x1260#64 + 0x160#64) 0x160 0x240 rfl (by omega)]
                  exact Entails.rfl
                refine apply_lhs (by sep_perm) h08_re ?_
                refine apply_lhs (by sep_perm) h590_j ?_
                refine apply_lhs (by sep_perm) h1260_j ?_
                sep_perm
              refine apply_lhs (by sep_perm) hre187 ?_
              exact Entails.trans (by sep_perm) hk100
            cases hoptV : optVn with
            | none =>
              have hw0 : vnW0 = vecNoneNicheWord := hvnW0_none hoptV; subst hw0
              refine wp_if_split (fun _ => ?_) (fun hbr => ?_)
              · refine Entails.trans (by rw [hletSt]; dsimp only [OptPqRatchetInnerPBOwn]; rw [hoptV]; sep_perm)
                  (b81_encode_state_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    dqJt letSt (by rw [hletSt]; exact hoptV) chainCap (by rw [hletSt]; exact hchainW)
                    hfit pa2 sa2 (by omega) (by omega)
                    (BitVec.ofNat 64 keyBs.length) sretPtr (BitVec.ofNat 64 dropCap) dropPtr x23
                    (ab 0 + 0x1260#64) (by bv_omega) _ hk187)
              · exfalso; revert hbr; decide
            | some vn =>
              obtain ⟨vnCap, hvnCap, rfl⟩ := hvnW0_some vn hoptV
              refine wp_if_split (fun hbr => ?_) (fun _ => ?_)
              · exfalso
                have : (BitVec.ofNat 64 vnCap + 1#64).toNat = 0 := by rw [beq_iff_eq.mp hbr]; rfl
                have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1] at this; omega
              · refine Entails.trans (by rw [hletSt]; dsimp only [OptPqRatchetInnerPBOwn]; rw [hoptV]; sep_perm)
                  (b77_encode_state_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
                    dqJt letSt vn (by rw [hletSt]; exact hoptV) vnCap hvnCap chainCap (by rw [hletSt]; exact hchainW)
                    hfit pa2 sa2 (by omega) (by omega)
                    (BitVec.ofNat 64 keyBs.length) sretPtr (BitVec.ofNat 64 dropCap) dropPtr x23
                    (ab 0 + 0x1260#64) (by bv_omega) _ hk187)

set_option maxHeartbeats 800000 in
/-- `B65 -> B74`: converts `ch2` via `Chain::into_pb` (`sym 44`) and enters `b74_serialize_encode_drop_ok`. -/
theorem b65_into_pb_to_b74 (dqJt : Dfrac)
    (hab_al : (ab 0).toNat % 16 = 0) (hab_bnd : (ab 0).toNat + 0x1f20 ≤ 2 ^ 64)
    (sretPtr : BitVec 64) (hsret : sretPtr.toNat + 0x48 ≤ 2 ^ 64)
    (msg : Message spqrPolyApi) (idx : BitVec 32) (keyBs : List (BitVec 8))
    (ch2 : Chain) (hch2_mal : 112 * ch2.links.length ≤ MAX_MALLOC_REQ)
    (st : States spqrPolyApi (spqrAuthApi F)) (hbok : BOkTight (F := F) st)
    (optVn : Option VersionNegotiationPB)
    (dropCap : Nat) (dropPtr dropFlag x23 : BitVec 64)
    (hdropCap : dropCap = 0 ∨ BitVec.ofNat 64 dropCap = 0xffffffffffffffff#64 ∨ dropCap < 2 ^ 63)
    (hdrop : dropFlag.toNat % 2 = 1 → dropCap ≠ 0 → BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64 → dropPtr ≠ 0#64)
    (encodePhysNeed encodeSlotsNeed pa sa : Nat)
    (letSt : PqRatchetState := { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := some ch2.intoPb })
    (hletSt : letSt = { inner := some (.v1 st.into_pb), versionNegotiation := optVn, chain := some ch2.intoPb })
    (hfit : (encodeState letSt).length ≤ MAX_MALLOC_REQ)
    (henc_p : mallocPhysCost (encodeState letSt).length ≤ encodePhysNeed)
    (henc_s : mallocSlotsCost (encodeState letSt).length ≤ encodeSlotsNeed)
    (hpa : optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed ≤ pa)
    (hsa : optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed ≤ sa)
    (R : SepProp)
    (hk : ∀ pa' sa',
      pa - (optAllocPhysCost (112 * ch2.links.length) + B.msgSerializePhys + B.statesIntoPbPhys + encodePhysNeed) ≤ pa' →
      sa - (optAllocSlotsCost (112 * ch2.links.length) + B.msgSerializeSlots + B.statesIntoPbSlots + encodeSlotsNeed) ≤ sa' →
      (SendResultOwn m.Block sretPtr .full
        (.ok { state := encodeState letSt, msg := msg.serialize idx,
               key := if keyBs.isEmpty then none else some keyBs }) ∗
       ptsToUninit (ab 0 + 0x04#64) 4 ∗
       ptsToUninit (ab 0 + 0x30#64) 0x30 ∗ ptsToUninit (ab 0 + 0x190#64) 0x3a0 ∗
       ptsToUninit (ab 0 + 0xd90#64) 72 ∗
       (|==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
              ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗
              ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗
       MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
       ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa' sa' ∗ R) ⊢
        spqrWP 100, [.int .w64 x23]) :
    (ptsToUninit sretPtr 0x48 ∗ ptsToUninit (ab 0 + 0x04#64) 4 ∗ ptsToUninit (ab 0 + 0x08#64) 0x28 ∗
     (if dropFlag.toNat % 2 = 1 ∧ dropCap ≠ 0 ∧ BitVec.ofNat 64 dropCap ≠ 0xffffffffffffffff#64
      then ptsToUninit dropPtr dropCap ∗ m.Block dropPtr dropCap else emp) ∗
     OptVersionNegotiationPBOwn m.Block (ab 0 + 0x30#64) .full optVn ∗
     StatesOwn m.Block (ab 0 + 0x190#64) .full st ∗
     ChainOwn m.Block (ab 0 + 0x590#64) .full ch2 ∗
     ptsToUninit (ab 0 + 0x590#64 + 0x58#64) (0xe0 - 0x58) ∗
     ptsToUninit (ab 0 + 0xd90#64) 72 ∗ ptsToUninit (ab 0 + 0xff0#64) 24 ∗
     ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗ (|==> ptsToUninit (ab 0 + 0x1260#64) 16) ∗
     SpqrByteVecOwn m.Block (ab 0 + 0x1270#64) .full keyBs ∗
     ptsToUninit (ab 0 + 0x1288#64) (0x3a0 - 40) ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10 ∗
     MessageOwn (ab 0 + 0x1d70#64) .full msg ∗
     ptsTo (pl.atomAddr spqrSendCoinsJtAtom.id) dqJt spqrSendCoinsJtAtom.bytes ∗ m.Heap pa sa ∗ R) ⊢
      spqrWP 65,
        [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 dropCap), .int .w64 x23,
         .int .w64 (ab 0 + 0x1260#64), .int .w64 dropFlag, .int .w64 (idx.zeroExtend 64),
         .int .w64 (ab 0 + 0x1060#64), .int .w64 dropPtr] := by
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn m.Block (ab 0 + 0x1270#64) .full keyBs ∗ _) ?_
  sep_rw [spqrByteVecOwn_unfold m.Block (ab 0 + 0x1270#64) keyBs]
  elim_ex keyCap; elim_ex keyPtr; elim_pure hkey
  rw [show ab 0 + 0x1270#64 + 8#64 = ab 0 + 0x1278#64 by bv_omega,
      show ab 0 + 0x1270#64 + 16#64 = ab 0 + 0x1280#64 by bv_omega]
  refine apply_lhs (by sep_perm) (relocatable_chainOwn m.Block ch2 (ab 0 + 0x590#64) (by bv_omega)) ?_
  elim_ex chBs; elim_ex chH; elim_pure ⟨hchLen, hchRec⟩
  have hu08a := ptsToUninit_split2 (ab 0 + 0x08#64) 8 32 (by omega)
  have hu08b := ptsToUninit_split2 (ab 0 + 0x10#64) 24 8 (by omega)
  rw [show ab 0 + 0x08#64 + 8#64 = ab 0 + 0x10#64 by bv_omega] at hu08a
  rw [show ab 0 + 0x10#64 + 24#64 = ab 0 + 0x28#64 by bv_omega] at hu08b
  have hu1288a := ptsToUninit_split2 (ab 0 + 0x1288#64) 8 880 (by omega)
  have hu1288b := ptsToUninit_split2 (ab 0 + 0x1290#64) 16 864 (by omega)
  have hu1288c := ptsToUninit_split2 (ab 0 + 0x12a0#64) 16 848 (by omega)
  have hu1288d := ptsToUninit_split2 (ab 0 + 0x12b0#64) 8 840 (by omega)
  rw [show ab 0 + 0x1288#64 + 8#64 = ab 0 + 0x1290#64 by bv_omega] at hu1288a
  rw [show ab 0 + 0x1290#64 + 16#64 = ab 0 + 0x12a0#64 by bv_omega] at hu1288b
  rw [show ab 0 + 0x12a0#64 + 16#64 = ab 0 + 0x12b0#64 by bv_omega] at hu1288c
  rw [show ab 0 + 0x12b0#64 + 8#64 = ab 0 + 0x12b8#64 by bv_omega] at hu1288d
  sep_rw [hu08a, hu08b, hu1288a, hu1288b, hu1288c, hu1288d,
    ptsTo_split_5x16_8 (ab 0 + 0x590#64) chBs hchLen (by bv_omega)]
  simp only [BitVec.add_assoc]
  have hc0_l : (chBs.take 16).length = 16 := by simp [hchLen]
  have hc1_l : ((chBs.drop 16).take 16).length = 16 := by simp [hchLen]
  have hc2_l : ((chBs.drop 32).take 16).length = 16 := by simp [hchLen]
  have hc3_l : ((chBs.drop 48).take 16).length = 16 := by simp [hchLen]
  have hc4_l : ((chBs.drop 64).take 16).length = 16 := by simp [hchLen]
  have hc5_l : (chBs.drop 80).length = 8 := by simp [hchLen]
  -- Step ops 0..17 + op 18 pure allocaAddr, so head op is Op.store .w128 *(0x1280) before elim_bupd!
  prog_steps 16
  have h1280_u : (ptsToU64 (ab 0 + 0x1280#64) .full (BitVec.ofNat 64 keyBs.length) ∗
      ptsToUninit (ab 0 + 0x1288#64) 8) ⊢ |==> ptsToUninit (ab 0 + 0x1280#64) 16 := by
    refine Entails.trans (sepConj_mono_left _ (ptsToU64_to_uninit _ _))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [ptsToUninit_join2 (ab 0 + 0x1280#64) (ab 0 + 0x1288#64) 8 8 (by bv_omega) (by omega)]
    exact Entails.rfl
  refine ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_pair (Entails.rfl : (|==> ptsToUninit (ab 0 + 0x1260#64) 16) ⊢ _) h1280_u)) (bupd_frame_r _ _)))
    ?_ (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd
  rw [sepConj_assoc]
  -- Step ops 18..38 (up to op 39 `store.w128 *(0x1270)` after loading `0x1278` at op 24!)
  prog_steps 18
  have h1270_u : (ptsToU64 (ab 0 + 0x1270#64) .full (BitVec.ofNat 64 keyCap) ∗
      ptsToU64 (ab 0 + 0x1278#64) .full keyPtr) ⊢ |==> ptsToUninit (ab 0 + 0x1270#64) 16 := by
    refine Entails.trans (bupd_pair (ptsToU64_to_uninit _ _) (ptsToU64_to_uninit _ _)) (bupd_mono ?_)
    rw [ptsToUninit_join2 (ab 0 + 0x1270#64) (ab 0 + 0x1278#64) 8 8 (by bv_omega) (by omega)]
    exact Entails.rfl
  have h590_re : (ptsTo (ab 0 + 0x590#64) .full (chBs.take 16) ∗
      ptsTo (ab 0 + 0x5a0#64) .full ((chBs.drop 16).take 16) ∗
      ptsTo (ab 0 + 0x5b0#64) .full ((chBs.drop 32).take 16) ∗
      ptsTo (ab 0 + 0x5c0#64) .full ((chBs.drop 48).take 16) ∗
      ptsTo (ab 0 + 0x5d0#64) .full ((chBs.drop 64).take 16) ∗
      ptsTo (ab 0 + 0x5e0#64) .full (chBs.drop 80) ∗
      ptsToUninit (ab 0 + 0x5e8#64) 136) ⊢ |==> ptsToUninit (ab 0 + 0x590#64) 0xe0 := by
    have h4 := reclaim_4x16_8 (ab 0 + 0x5a0#64) (chBs.drop 16) (by simp [hchLen])
    simp only [List.drop_drop, BitVec.add_assoc] at h4
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo (ab 0 + 0x590#64) .full (chBs.take 16) ∗ _) ∗ ptsToUninit (ab 0 + 0x5e8#64) 136)
      (Entails.trans (sepConj_mono_left _ (bupd_pair (ptsTo_full_to_uninit_len _ _ 16 hc0_l) h4))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    exact Entails.trans (by sep_perm)
      (reclaim_uninit_3 (ab 0 + 0x590#64) (ab 0 + 0x5a0#64) (ab 0 + 0x5e8#64) 16 72 136
        (by bv_omega) (by bv_omega) (by omega))
  refine ProofLib.Arm64.V4.Bridges.wpOps_bupd_left_erased
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ (bupd_pair h1270_u h590_re)) (bupd_frame_r _ _)))
    ?_ (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd
  prog_steps 1
  conv_lhs =>
    simp only [List.drop_zero, List.take_take, Nat.min_self, Val.encodeLE, Val.decodeLE,
      q16_roundtrip hc0_l, q16_roundtrip hc1_l, q16_roundtrip hc2_l, q16_roundtrip hc3_l,
      q16_roundtrip hc4_l, w64_roundtrip hc5_l]
  have hch_j := (ptsTo_split_5x16_8 (ab 0 + 0x1260#64) chBs hchLen (by bv_omega)).symm
  simp only [BitVec.add_assoc] at hch_j
  refine apply_lhs (by sep_perm) (Entails.of_eq hch_j) ?_
  refine apply_lhs (by sep_perm) (hchRec (ab 0 + 0x1260#64) (by bv_omega)) ?_
  apply call_sret (xs := [ab 0 + 0x1260#64]) (x8 := ab 0 + 0x1060#64)
    (abi := chainIntoPbSpec m.Heap m.Block (ab 0 + 0x1260#64) (ab 0 + 0x1060#64)
      ch2 pa sa m.mallocStackNeed m.freeStackNeed)
  · dsimp only [chainIntoPbSpec, regsOfGpr, listAt]
    exact frame_pure_pre ⟨rfl, rfl, by bv_omega, hch2_mal, by omega, by omega⟩ (by sep_perm)
  · dsimp only [cliSpqrSendEnvCtx]
    exact ⟨ab 0 + 0x1260#64, ab 0 + 0x1060#64, ch2, pa, sa, rfl⟩
  · simp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; rfl
  · dsimp only [chainIntoPbSpec]
    have h1260_re : (ptsToUninit (ab 0 + 0x1260#64) 0x58 ∗ ptsToUninit (ab 0 + 0x12b8#64) 840) ⊢
        ptsToUninit (ab 0 + 0x1260#64) 0x3a0 := by
      rw [ptsToUninit_join2 (ab 0 + 0x1260#64) (ab 0 + 0x12b8#64) 0x58 840 (by bv_omega) (by omega)]
      exact Entails.rfl
    refine apply_lhs (by sep_perm) h1260_re ?_
    refine apply_lhs (by sep_perm) (chainPB_reloc_with_word0 m.Block (ab 0 + 0x1060#64) ch2.intoPb (by bv_omega)) ?_
    elim_ex chPbCap; elim_ex chPbTail; elim_ex chPbH
    elim_pure ⟨hchPbCap, hchPbTailLen, hchPbRec⟩
    have hud90_0 := ptsToUninit_split2 (ab 0 + 0xd90#64) 16 56 (by omega)
    have hud90_1 := ptsToUninit_split2 (ab 0 + 0xda0#64) 16 40 (by omega)
    have hud90_2 := ptsToUninit_split2 (ab 0 + 0xdb0#64) 16 24 (by omega)
    have hud90_3 := ptsToUninit_split2 (ab 0 + 0xdc0#64) 16 8 (by omega)
    rw [show ab 0 + 0xd90#64 + 16#64 = ab 0 + 0xda0#64 by bv_omega] at hud90_0
    rw [show ab 0 + 0xda0#64 + 16#64 = ab 0 + 0xdb0#64 by bv_omega] at hud90_1
    rw [show ab 0 + 0xdb0#64 + 16#64 = ab 0 + 0xdc0#64 by bv_omega] at hud90_2
    rw [show ab 0 + 0xdc0#64 + 16#64 = ab 0 + 0xdd0#64 by bv_omega] at hud90_3
    sep_rw [ptsTo_split_4x16_8 (ab 0 + 0x1060#64 + 8#64) chPbTail hchPbTailLen (by bv_omega),
      hud90_0, hud90_1, hud90_2, hud90_3]
    conv_lhs => simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hp0_l : (chPbTail.take 16).length = 16 := by simp [hchPbTailLen]
    have hp1_l : ((chPbTail.drop 16).take 16).length = 16 := by simp [hchPbTailLen]
    have hp2_l : ((chPbTail.drop 32).take 16).length = 16 := by simp [hchPbTailLen]
    have hp3_l : ((chPbTail.drop 48).take 16).length = 16 := by simp [hchPbTailLen]
    have hp4_l : (chPbTail.drop 64).length = 8 := by simp [hchPbTailLen]
    prog_steps 17
    have h1060_re : (ptsToU64 (ab 0 + 0x1060#64) .full (BitVec.ofNat 64 chPbCap) ∗
        ptsTo (ab 0 + 0x1068#64) .full (chPbTail.take 16) ∗
        ptsTo (ab 0 + 0x1078#64) .full ((chPbTail.drop 16).take 16) ∗
        ptsTo (ab 0 + 0x1088#64) .full ((chPbTail.drop 32).take 16) ∗
        ptsTo (ab 0 + 0x1098#64) .full ((chPbTail.drop 48).take 16) ∗
        ptsTo (ab 0 + 0x10a8#64) .full (chPbTail.drop 64)) ⊢
        |==> ptsToUninit (ab 0 + 0x1060#64) 0x50 := by
      have h4 := reclaim_4x16_8 (ab 0 + 0x1068#64) chPbTail hchPbTailLen
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4
      refine Entails.trans (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 0x1060#64) .full (BitVec.ofNat 64 chPbCap) ∗ _)
        (bupd_pair (ptsToU64_to_uninit _ _) h4) |>.trans (bupd_mono ?_)
      rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1068#64) 8 72 (by bv_omega) (by omega)]
      exact Entails.rfl
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono_left _ h1060_re)
        (Entails.trans (bupd_frame_r _ _)
          (Entails.trans (bupd_mono ?_)
            (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased _ _ _ _ _ _ _ _ _ _).elim_bupd)))
    prog_steps 5
    conv_lhs =>
      rw [v4_w128_rt hp0_l, v4_w128_rt hp1_l, v4_w128_rt hp2_l, v4_w128_rt hp3_l, v4_w64_rt hp4_l]
    sep_rw [ptsToUninit_split2 (ab 0 + 0x1060#64) 0x30 0x20 (by omega)]
    have hd90_j := (ptsTo_split_4x16_8 (ab 0 + 0xd90#64) chPbTail hchPbTailLen (by bv_omega)).symm
    simp only [BitVec.add_assoc] at hd90_j
    refine apply_lhs (by sep_perm) (Entails.of_eq hd90_j) ?_
    exact Entails.trans (by sep_perm)
      (b74_serialize_encode_drop_ok pl m F K B abortPre callocStack useMlKem cfg ab retQ tailQ
        dqJt hab_al hab_bnd sretPtr hsret msg idx st hbok optVn (some ch2.intoPb)
        (BitVec.ofNat 64 chPbCap) chPbTail chPbH hchPbTailLen
        ⟨(fun h => by cases h), fun _ _ => ⟨chPbCap, hchPbCap, rfl⟩⟩
        (fun dst hdst => hchPbRec dst hdst) keyBs keyCap keyPtr hkey.2 dropCap dropPtr dropFlag x23
        hdropCap hdrop encodePhysNeed encodeSlotsNeed
        (pa - optAllocPhysCost (112 * ch2.links.length)) (sa - optAllocSlotsCost (112 * ch2.links.length))
        letSt hletSt hfit henc_p henc_s (by omega) (by omega)
        (ptsToUninit (ab 0 + 0x1060#64 + 0x30#64) 0x20 ∗ R)
        fun pa' sa' hpa' hsa' => by
          have hk' := hk pa' sa' (by omega) (by omega)
          have hj1060 : ((|==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
              ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗
              ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10)) ∗
              ptsToUninit (ab 0 + 0x1060#64 + 0x30#64) 0x20) ⊢
              |==> (ptsToUninit (ab 0 + 0x08#64) 0x28 ∗ ptsToUninit (ab 0 + 0x590#64) 0xe0 ∗
                    ptsToUninit (ab 0 + 0xff0#64) 24 ∗ ptsToUninit (ab 0 + 0x1060#64) 0x50 ∗
                    ptsToUninit (ab 0 + 0x1260#64) 0x3a0 ∗ ptsToUninit (ab 0 + 0x1be0#64) 0x10) := by
            refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
            have hjoin : (ptsToUninit (ab 0 + 0x1060#64) 0x30 ∗ ptsToUninit (ab 0 + 0x1060#64 + 0x30#64) 0x20) ⊢
                ptsToUninit (ab 0 + 0x1060#64) 0x50 := by
              rw [ptsToUninit_join2 (ab 0 + 0x1060#64) (ab 0 + 0x1060#64 + 0x30#64) 0x30 0x20 rfl (by omega)]
              exact Entails.rfl
            refine apply_lhs (by sep_perm) hjoin ?_
            sep_perm
          refine apply_lhs (by sep_perm) hj1060 ?_
          exact Entails.trans (by sep_perm) hk')

end ChainTail

end LibsignalBinary.Proofs.Cli.SpqrSendVDecChainTail
