/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64ShallowBridges
import ProofLib.Arm64.V4.Arm64WpSteps
import VerifiedLibraries.MuslRust

/-!
# Shared V5 Helpers, Epilogue Combinators, & Ownership Openers for `States::recv`

Shared infrastructure for all `States::recv` ProofLib V5 arm proofs:
- pure comparison, ADRP+ADD, and byte-slice helpers (`rustOrd64_v5_eval`, `adrp_add_eq`,
  `word64OfBytesLE_readSlice`, `word128OfBytesLE_readSlice`, `norm_slice_words`);
- shared V5 postconditions, `StatesRecvReaches`, call/tail-call rules (`wpOps_call_v5_void`,
  `wpOps_call_v5_1`, `wpOps_call_v5_ct2next`, `wpTerm_tailCall_v5_void`), `pack_epilogue_result_none`,
  `finish_epilogue_ok`, and V5 tactic macros (`v5_statesRecv_lift`, `v5_statesRecv_dispatch`,
  `v5_open_log_filter`, `v5_prep_epilogue464`, `v5_prep_epilogue448`, `v5_prove_epilogue_174_raw`,
  `v5_prove_blk108_err`);
- shared ownership openers (`open_spqrErrorOwn`, `open_authenticator_cap_lt`,
  `open_authMidEpochDec`, `open_chunkedEkSentCt1ReceivedOwn`, `open_noHeaderReceivedOwn`,
  `open_headerReceivedOwn`, `open_ct1AcknowledgedOwn`, `open_epochSecretOwn`,
  `messageOwn_open_tag_ne`);
- `epilogueSliceBytes`, offset-parameterized `epilogueStateBytes_take*_off` collapses,
  and prefix `Relocatable` lemmas.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails subPState
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro bupd_mono ptsTo_append ptsToUninit_add
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_comm
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 (
  AllocaId BlockId CallConvId CallConvTable Op SymId Val V4CallSpec V4Fn
  envGet envGetList wpOps wpTerm wpBlockTerm wpFnTerm
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64CallCfg arm64V4Arch
  wpOps_cons_call_erased wpTerm_tailCall_erased wpTerm_switch_arm_erased wpTerm_ret_erased
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch MlKem States Message MessagePayload EpochSecret Error
  PolyDecoder spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMaxLogLevelFilterSym MessageOwn AuthenticatorOwn SpqrByteVecOwn
  PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn ChunkOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedNoHeaderReceivedOwn
  UnchunkedHeaderReceivedOwn UnchunkedCt1SentOwn ChunkedEkSentCt1ReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn OptEpochSecretOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvPhysNeed statesRecvSlotsNeed
  pack_tagged_statesOwn pack_optEpochSecret_none
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound ptsToUninit_split2
  relocatable_spqrByteVecOwn relocatable_polyDecoderOwn
  relocatable_polyEncoderOwn relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  StatesRecvAbOk statesRecvEnvCtx statesRecv_lift_abi hab_4096_bnd
  regsOfGprList mkV4AbiVoid mkV4Abi1 mkV4AbiCt2Next withTailAlloca
  EpilogueOut epilogueStateBytes epilogueStateBytes_length epilogueOut_to_raw
  ptsTo_discarded_elim slice_append_contig ptsTo_join_u64 ptsTo_join_u128
  spqrByteVecOwn_unpack byteVecTail_zero byteVecTail_reclaim cap_eq_zero_of_bv
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
)

/-! ## 1. Pure Comparison, ADRP+ADD, & Byte-Slice Helpers -/

theorem rustOrd64_v5_eval (a b : BitVec 64) :
    ((if decide (a ≥ b) then if decide (a ≤ b) then 0#32 else 1#32 else 0xffffffff#32) &&& 0xff#32) =
    (if a.toNat < b.toNat then 0xff#32 else if a = b then 0#32 else 1#32) := by
  by_cases hlt : a.toNat < b.toNat
  · have hge : ¬(a ≥ b) := by simp [BitVec.le_def]; omega
    simp [hlt, hge]
  · have hge : a ≥ b := by simp [BitVec.le_def]; omega
    by_cases heq : a = b
    · subst heq; simp
    · have hle : ¬(a ≤ b) := fun h => heq (BitVec.eq_of_toNat_eq (by
        simp [BitVec.le_def] at h; omega))
      simp [hlt, hge, heq, hle]

theorem adrp_add_eq (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := by
    rw [BitVec.toNat_and]
    change a.toNat &&& (2 ^ 12 - 1) = a.toNat % 2 ^ 12
    exact Nat.and_two_pow_sub_one_eq_mod a.toNat 12
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = a.toNat - a.toNat % 4096 := by
    have hdisj : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0xfff#64) = a := by
      rw [← BitVec.and_or_distrib_left]; simp
    have hand : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
      have : (0xfffffffffffff000#64 &&& 0xfff#64) = 0#64 := by decide
      rw [BitVec.and_assoc, ← BitVec.and_assoc 0xfffffffffffff000#64 a,
          BitVec.and_comm 0xfffffffffffff000#64 a, BitVec.and_assoc,
          ← BitVec.and_assoc a a, BitVec.and_self, this, BitVec.and_zero]
    have hsum := BitVec.add_eq_or_of_and_eq_zero _ _ hand
    have htn := congrArg BitVec.toNat (hsum.trans hdisj)
    rw [BitVec.toNat_add, hlo] at htn
    have hle1 : (a &&& 0xfffffffffffff000#64).toNat ≤ a.toNat := by
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    have hlt2 : (a &&& 0xfffffffffffff000#64).toNat + a.toNat % 4096 < 2 ^ 64 := by
      have := a.isLt; have := Nat.mod_lt a.toNat (by omega : 0 < 4096)
      have hdiv : (a &&& 0xfffffffffffff000#64).toNat % 4096 = 0 := by
        rw [BitVec.toNat_and]
        have : (a.toNat &&& (0xfffffffffffff000#64).toNat) &&& 4095 = 0 := by
          rw [Nat.and_assoc]; change a.toNat &&& 0 = 0; simp
        rwa [← Nat.and_two_pow_sub_one_eq_mod _ 12]
      omega
    rw [Nat.mod_eq_of_lt hlt2] at htn
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have := a.isLt
  have := Nat.mod_le a.toNat 4096
  omega

theorem take_append_left {α : Type*} (a b : List α) {n m k : Nat}
    (ha : a.length = n) (h : n + m = k) : (a ++ b).take k = a ++ b.take m := by
  rw [List.take_append, ha, List.take_of_length_le (by omega), show k - n = m by omega]

theorem slice_cons_right (bs : List (BitVec 8)) {o1 n1 o2 n2 : Nat} {tl : List (BitVec 8)}
    (heq : o1 + n1 = o2) (hle : o1 + n1 + n2 ≤ bs.length) :
    (bs.drop o1).take n1 ++ ((bs.drop o2).take n2 ++ tl) =
      (bs.drop o1).take (n1 + n2) ++ tl := by
  rw [← List.append_assoc, slice_append_contig bs heq (by omega)]

theorem join_b496_528 (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem352 : List (BitVec 8)) (hrem : rem352.length = 352) :
    (ptsTo (base + 496#64) .full (leBytes128 w128) ∗
      ptsToU64 (base + 512#64) .full w64 ∗
      ptsTo (base + 520#64) .full rem352) ⊢
    ptsTo (base + 496#64) .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem352)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

theorem join_b528_560 (base : BitVec 64) (w128 : BitVec 128) (w64 : BitVec 64)
    (rem352 : List (BitVec 8)) (hrem : rem352.length = 352) :
    (ptsTo (base + 528#64) .full (leBytes128 w128) ∗
      ptsToU64 (base + 544#64) .full w64 ∗
      ptsTo (base + 552#64) .full rem352) ⊢
    ptsTo (base + 528#64) .full (leBytes128 w128 ++ (leBytes64 w64 ++ rem352)) := by
  rw [ptsTo_append (by simp [hrem]), ptsTo_append (by simp [hrem])]
  have h16 : BitVec.ofNat 64 (leBytes128 w128).length = 16#64 := by simp
  have h8 : BitVec.ofNat 64 (leBytes64 w64).length = 8#64 := by simp
  rw [h16, h8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.rfl

/-! ## 2. Slice Word-Extraction Lemmas -/

theorem word64OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 8) 0 = word64OfBytesLE bs off := by
  have hget : ∀ k, k < 8 → (AtomSep.Pure.readSlice bs off 8).getD k 0#8 = bs.getD (off + k) 0#8 :=
    fun k hk => by
      simp [List.getD_eq_getElem?_getD, AtomSep.Pure.readSlice,
        List.getElem?_take_of_lt hk, List.getElem?_drop]
  simp only [word64OfBytesLE, Arm64.word64OfBytesLE, AsmCore.word64OfBytesLE,
    AsmCore.word32OfBytesLE, Nat.zero_add,
    hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    Nat.add_zero]

theorem word128OfBytesLE_readSlice (bs : List (BitVec 8)) (off : Nat)
    (_h : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have hlo : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 0 8 =
        AtomSep.Pure.readSlice bs off 8 := by simp [AtomSep.Pure.readSlice, List.take_take]
    rw [← word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 0,
        h8, word64OfBytesLE_readSlice bs off]
  have hhi : word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 =
      word64OfBytesLE bs (off + 8) := by
    have h8 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 16) 8 8 =
        AtomSep.Pure.readSlice bs (off + 8) 8 := by
      simp [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
    rw [← word64OfBytesLE_readSlice (AtomSep.Pure.readSlice bs off 16) 8,
        h8, word64OfBytesLE_readSlice bs (off + 8)]
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word64_take_drop (bs : List (BitVec 8)) (o n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n (List.drop o bs)) k = word64OfBytesLE bs (o + k) := by
  rw [← word64OfBytesLE_readSlice (List.take n (List.drop o bs)) k,
      ← word64OfBytesLE_readSlice bs (o + k)]
  congr 1
  simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem word64_take0 (bs : List (BitVec 8)) (n k : Nat) (h : k + 8 ≤ n) :
    word64OfBytesLE (List.take n bs) k = word64OfBytesLE bs k := by
  simpa using word64_take_drop bs 0 n k h

theorem word64_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word64OfBytesLE (List.drop o bs) k = word64OfBytesLE bs (o + k) := by
  rw [← word64OfBytesLE_readSlice (List.drop o bs) k,
      ← word64OfBytesLE_readSlice bs (o + k)]
  simp [AtomSep.Pure.readSlice, List.drop_drop]

theorem word128_take_drop_k (bs : List (BitVec 8)) (o n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n (List.drop o bs)) k = word128OfBytesLE bs (o + k) := by
  have hlo := word64_take_drop bs o n k (by omega)
  have hhi := word64_take_drop bs o n (k + 8) (by omega)
  rw [← Nat.add_assoc] at hhi
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take_k (bs : List (BitVec 8)) (n k : Nat) (h : k + 16 ≤ n) :
    word128OfBytesLE (List.take n bs) k = word128OfBytesLE bs k := by
  simpa using word128_take_drop_k bs 0 n k h

theorem word128_drop_k (bs : List (BitVec 8)) (o k : Nat) :
    word128OfBytesLE (List.drop o bs) k = word128OfBytesLE bs (o + k) := by
  have hlo := word64_drop_k bs o k
  have hhi := word64_drop_k bs o (k + 8)
  rw [← Nat.add_assoc] at hhi
  simp only [word128OfBytesLE, Arm64.word128OfBytesLE, word64OfBytesLE] at hlo hhi ⊢
  rw [hlo, hhi]

theorem word128_take16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.take 16 (List.take 32 (List.drop o bs))) 0 = word128OfBytesLE bs o := by
  rw [List.take_take]; simpa using word128_take_drop_k bs o 16 0 (by omega)

theorem word128_drop16_take32_drop (bs : List (BitVec 8)) (o : Nat) :
    word128OfBytesLE (List.drop 16 (List.take 32 (List.drop o bs))) 0 =
      word128OfBytesLE bs (o + 16) := by
  rw [List.drop_take, List.drop_drop]
  simpa using word128_take_drop_k bs (o + 16) 16 0 (by omega)

theorem word128_take16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.take 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 0 := by
  simpa using word128_take16_take32_drop bs 0

theorem word128_drop16_take32 (bs : List (BitVec 8)) :
    word128OfBytesLE (List.drop 16 (List.take 32 bs)) 0 = word128OfBytesLE bs 16 := by
  simpa using word128_drop16_take32_drop bs 0

/-- Normalize slice-load expressions into `word{64,128}OfBytesLE bs off`. -/
macro "norm_slice_words" : tactic =>
  `(tactic| (
    try simp (discharger := omega) only [
      word128_take16_take32_drop, word128_drop16_take32_drop,
      word128_take16_take32, word128_drop16_take32,
      word128_take_drop_k, word128_take_k, word128_drop_k,
      word64_take_drop, word64_take0, word64_drop_k,
      word64OfBytesLE_readSlice, word128OfBytesLE_readSlice,
      Nat.add_zero, Nat.reduceAdd]))

theorem ptsToUninit_reclaim_self928 (selfPtr : BitVec 64) {sz tail : Nat}
    (hsum : sz + tail = 920) :
    (ptsToUninit selfPtr 8 ∗ ptsToUninit (selfPtr + 8#64) sz ∗
      ptsToUninit (selfPtr + BitVec.ofNat 64 (8 + sz)) tail) ⊢
    ptsToUninit selfPtr 928 := by
  have h1 := ptsToUninit_add (addr := selfPtr + 8#64) (m := sz) (n := tail) (by omega)
  have h2 := ptsToUninit_add (addr := selfPtr) (m := 8) (n := 920) (by decide)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
  rw [hsum] at h1
  exact Entails.trans (by sep_perm : _ ⊢ ptsToUninit selfPtr 8 ∗
      (ptsToUninit (selfPtr + 8#64) sz ∗ ptsToUninit (selfPtr + BitVec.ofNat 64 (8 + sz)) tail))
    (Entails.trans (sepConj_mono_right _ (Entails.of_eq h1.symm)) (Entails.of_eq h2.symm))

/-! ## 3. Shared V5 Postconditions, Call/Tail-Call Rules, & Epilogue Pack Combinators -/

/-- Shared tail-call postcondition for `States::recv` V5 arm sub-theorems (includes `|==>`). -/
abbrev statesRecvTailPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun _ =>
    |==> (∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter ∧
        slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter⌝ ∗
      StatesRecvResultOwn (F := F) m.Block outPtr .full res ∗
      ptsToUninit selfPtr 928 ∗ msgOwn ∗ m.Heap physAfter slotsAfter ∗ extraPost)

/-- Shared normal-return postcondition (`|==> (ptsToUninit (ab 0) 4096 ∗ ...)`). -/
abbrev statesRecvIrPost {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat) : List Val → SepProp :=
  fun _ =>
    |==> (ptsToUninit (ab 0) 4096 ∗
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter ∧
          slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter⌝ ∗
        StatesRecvResultOwn (F := F) m.Block outPtr .full res ∗
        ptsToUninit selfPtr 928 ∗ msgOwn ∗ m.Heap physAfter slotsAfter ∗ extraPost)

/-- Shared `wpBlockTerm` shorthand targeting `statesRecvIrPost` / `statesRecvTailPost`. -/
abbrev StatesRecvReaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (fn : V4Fn) (ccTable : CallConvTable Arm64Loc)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (outPtr selfPtr : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgOwn extraPost : SepProp) (physAvail slotsAvail : Nat)
    (blk : BlockId) (args : List Val) (pre : SepProp) : Prop :=
  pre ⊢ wpBlockTerm arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
    { tlsBase := 0#64 } fn ab
    (statesRecvIrPost deps contracts ab outPtr selfPtr st res msgOwn extraPost physAvail slotsAvail)
    (statesRecvTailPost deps contracts outPtr selfPtr st res msgOwn extraPost physAvail slotsAvail)
    (fun o _ => onExit o) blk args

theorem logFilterOff_ule2 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal ≤ 2#64) = true := by
  simp [BitVec.le_def]; omega

theorem logFilterOff_ult3 {logVal : BitVec 64} (h : logVal.toNat ≤ 1) :
    decide (logVal < 3#64) = true := by
  simp [BitVec.lt_def]; omega

theorem logFilterOff_open (pl : LinkPlacement) (dqLog : Dfrac) (logVal : BitVec 64) :
    LogFilterOff pl dqLog logVal ⊢
      ⌜logVal.toNat ≤ 1⌝ ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal :=
  Entails.rfl

theorem logFilterOff_repack (pl : LinkPlacement) (dqLog : Dfrac) (logVal : BitVec 64)
    (h : logVal.toNat ≤ 1) :
    ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal ⊢ LogFilterOff pl dqLog logVal :=
  pure_sepConj_intro_left h Entails.rfl

private theorem matchGprList_elim {n : Nat} {vs : List Val} {f : List (BitVec 64) → SepProp}
    {Q : SepProp} (h : ∀ xs : List (BitVec 64), xs.length = n → vs = xs.map (.int .w64) → f xs ⊢ Q) :
    ProofLib.Arm64.V4.Bridges.matchGprList n vs f ⊢ Q := by
  induction n generalizing vs f with
  | zero =>
    cases vs with
    | nil => exact h [] rfl rfl
    | cons _ _ => exact AtomSep.pure_elim False.elim
  | succ n ih =>
    cases vs with
    | nil => exact AtomSep.pure_elim False.elim
    | cons v vs =>
      cases v with
      | int w x =>
        cases w with
        | w64 =>
          exact ih (fun xs hlen hvs => h (x :: xs) (by simp [hlen]) (by simp [hvs]))
        | w8 | w16 | w32 => exact AtomSep.pure_elim False.elim
      | v128 _ | bool _ => exact AtomSep.pure_elim False.elim

private theorem matchGprList_elim_sep {n : Nat} {vs : List Val} {f : List (BitVec 64) → SepProp}
    {F Q : SepProp}
    (h : ∀ xs : List (BitVec 64), xs.length = n → vs = xs.map (.int .w64) → (f xs ∗ F) ⊢ Q) :
    (ProofLib.Arm64.V4.Bridges.matchGprList n vs f ∗ F) ⊢ Q := by
  induction n generalizing vs f with
  | zero =>
    cases vs with
    | nil => exact h [] rfl rfl
    | cons _ _ => exact pure_sepConj_elim_left False.elim
  | succ n ih =>
    cases vs with
    | nil => exact pure_sepConj_elim_left False.elim
    | cons v vs =>
      cases v with
      | int w x =>
        cases w with
        | w64 =>
          exact ih (fun xs hlen hvs => h (x :: xs) (by simp [hlen]) (by simp [hvs]))
        | w8 | w16 | w32 => exact pure_sepConj_elim_left False.elim
      | v128 _ | bool _ => exact pure_sepConj_elim_left False.elim

/-- Direct V5 call rule for `mkV4AbiVoid ccId nArgs abi` (automatically discharges `rets = []`). -/
theorem wpOps_call_v5_void
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {abi : AbiSpec}
    (hCall : envCtx.calls sym ccId (mkV4AbiVoid ccId nArgs abi))
    (hPre : P ⊢ (mkV4AbiVoid ccId nArgs abi).pre (envGetList env argVars) ∗ F)
    (hCont : (abi.post {} {} ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  refine Entails.trans hPre ?_
  refine wpOps_cons_call_erased hCall fun rets => ?_
  dsimp only [mkV4AbiVoid, mkV4GprSpec]
  rw [sepConj_comm F]
  refine matchGprList_elim_sep fun _ _ _ => ?_
  refine matchGprList_elim_sep fun ys hys hrets => ?_
  cases ys with
  | nil => simp only [List.map_nil] at hrets; subst hrets; simpa using hCont
  | cons _ _ => simp at hys

/-- Direct V5 call rule for `mkV4Abi1 ccId nArgs abi` (automatically extracts the `w64` return). -/
theorem wpOps_call_v5_1
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {abi : AbiSpec}
    (hCall : envCtx.calls sym ccId (mkV4Abi1 ccId nArgs abi))
    (hPre : P ⊢ (mkV4Abi1 ccId nArgs abi).pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rv : BitVec 64,
      (abi.post (regsOfGprList
          ((envGetList env argVars).map ProofLib.V4.Val.as64)) { x0 := rv } ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  refine Entails.trans hPre ?_
  refine wpOps_cons_call_erased hCall fun rets => ?_
  dsimp only [mkV4Abi1, mkV4GprSpec]
  rw [sepConj_comm F]
  refine matchGprList_elim_sep fun xs _ hargs => ?_
  refine matchGprList_elim_sep fun ys hys hrets => ?_
  match ys with
  | [rv] =>
    simp only [List.map_cons, List.map_nil] at hrets
    subst hrets
    have hxs : (envGetList env argVars).map ProofLib.V4.Val.as64 = xs := by
      rw [hargs, List.map_map]
      have : (ProofLib.V4.Val.as64 ∘ Val.int .w64) = id := funext fun _ => rfl
      simp [this]
    simpa [hxs, regsOfGprList] using hCont rv
  | [] | _ :: _ :: _ => simp at hys

/-- Direct V5 call rule for `mkV4AbiCt2Next abi` (`[x0,x1,x2] -> [v0,v1,v2,v3]`). -/
theorem wpOps_call_v5_ct2next
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {abi : AbiSpec}
    (hCall : envCtx.calls sym 5 (mkV4AbiCt2Next abi))
    (hPre : P ⊢ (mkV4AbiCt2Next abi).pre (envGetList env argVars) ∗ F)
    (hCont : ∀ v0 v1 v2 v3 : BitVec 128,
      (abi.post {} {} ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          ([.v128 v3, .v128 v2, .v128 v1, .v128 v0] ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym 5 argVars :: rest) env k := by
  refine Entails.trans hPre ?_
  refine wpOps_cons_call_erased hCall fun rets => ?_
  dsimp only [mkV4AbiCt2Next]
  rw [sepConj_comm F]
  split
  · exact hCont _ _ _ _
  · exact pure_sepConj_elim_left False.elim

/-- Direct V5 tail-call rule for `withTailAlloca ab (mkV4AbiVoid ccId nArgs abi)`. -/
theorem wpTerm_tailCall_v5_void
    {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64} {sym : SymId} {ccId nArgs : Nat}
    {argVars : List ProofLib.V4.VarId} {env : List Val}
    {P F : SepProp} {abi : AbiSpec}
    (hab : StatesRecvAbOk ab)
    (hCall : envCtx.calls sym ccId (withTailAlloca ab (mkV4AbiVoid ccId nArgs abi)))
    (hPre : P ⊢ ptsToUninit (ab 0) 4096 ∗ (mkV4AbiVoid ccId nArgs abi).pre (envGetList env argVars) ∗ F)
    (hTail : (abi.post {} {} ∗ F) ⊢ tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.tailCall sym ccId argVars) env := by
  refine Entails.trans hPre ?_
  refine Entails.trans (by
    dsimp only [withTailAlloca]
    refine Entails.trans ?_ (sepConj_mono_left F (pure_sepConj_intro_left hab.2 Entails.rfl))
    sep_perm : _ ⊢ (withTailAlloca ab (mkV4AbiVoid ccId nArgs abi)).pre (envGetList env argVars) ∗ F) ?_
  refine wpTerm_tailCall_erased hCall fun rets => ?_
  dsimp only [withTailAlloca, mkV4AbiVoid, mkV4GprSpec]
  rw [sepConj_comm F]
  refine matchGprList_elim_sep fun _ _ _ => ?_
  refine matchGprList_elim_sep fun ys hys hrets => ?_
  cases ys with
  | nil => simp only [List.map_nil] at hrets; subst hrets; exact hTail
  | cons _ _ => simp at hys

/-- Direct V5 switch-arm rule (re-exported cleanly without `Arm64WpSteps` in callers). -/
theorem wpTerm_switch_v5
    {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {scrut : ProofLib.V4.VarId} {arms : List (BlockId × List ProofLib.V4.VarId)}
    {defTgt : Option (BlockId × List ProofLib.V4.VarId)} {env : List Val}
    {tgt : BlockId} {armArgs : List ProofLib.V4.VarId} {P : SepProp}
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : P ⊢ jump tgt (envGetList env armArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.switch scrut arms defTgt) env :=
  wpTerm_switch_arm_erased hArm h

/-- Direct V5 return rule (re-exported cleanly without `Arm64WpSteps` in callers). -/
theorem wpTerm_ret_v5
    {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {retVars : List ProofLib.V4.VarId} {env : List Val} {P : SepProp}
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.ret retVars) env :=
  wpTerm_ret_erased h

/-- Eliminate `|==>` before an erased `Op.store`. -/
theorem bupd_wpOps_store_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} :
    (|==> wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  (ProofLib.Arm64.V4.Bridges.instElimBupd_wpOps_store_erased
    envCtx cfg ab onExit w addrVar valVar rest env k).elim_bupd

/-- Eliminate `|==>` on a separation conjunct before an erased `Op.store`. -/
theorem bupd_apply_before_store
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {A B R : SepProp}
    (h : A ⊢ |==> B)
    (hcont : (B ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :
    (A ∗ R) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans (sepConj_mono_left R h)
    (Entails.trans (AtomSep.bupd_frame_r B R)
      (Entails.trans (bupd_mono hcont) bupd_wpOps_store_erased))

private theorem matchGprList_intro_eq {n : Nat} {xs : List (BitVec 64)}
    {f : List (BitVec 64) → SepProp} (hlen : xs.length = n) :
    ProofLib.Arm64.V4.Bridges.matchGprList n (xs.map (.int .w64)) f = f xs := by
  induction n generalizing xs f with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ n ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.map_cons, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact ih (by simp at hlen; exact hlen)

/-- Clean `sep_frame`-compatible V5 void call rule with explicit `xs` argument list. -/
theorem wpOps_call_v5_void_args
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q F : SepProp} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hCall : envCtx.calls sym ccId (mkV4AbiVoid ccId nArgs abi))
    (hArgs : envGetList env argVars = xs.map (.int .w64))
    (hLen : xs.length = nArgs)
    (hAbiPre : Q ⊢ abi.pre (regsOfGprList xs))
    (hFrame : P ⊢ Q ∗ F)
    (hCont : (abi.post {} {} ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  refine wpOps_call_v5_void (F := F) hCall ?_ hCont
  rw [hArgs]
  dsimp only [mkV4AbiVoid, mkV4GprSpec]
  rw [matchGprList_intro_eq hLen]
  exact Entails.trans hFrame (sepConj_mono_left F hAbiPre)

/-- Clean `sep_frame`-compatible V5 1-return call rule with explicit `xs` argument list. -/
theorem wpOps_call_v5_1_args
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q F : SepProp} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hCall : envCtx.calls sym ccId (mkV4Abi1 ccId nArgs abi))
    (hArgs : envGetList env argVars = xs.map (.int .w64))
    (hLen : xs.length = nArgs)
    (hAbiPre : Q ⊢ abi.pre (regsOfGprList xs))
    (hFrame : P ⊢ Q ∗ F)
    (hCont : ∀ rv : BitVec 64,
      (abi.post (regsOfGprList xs) { x0 := rv } ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym ccId argVars :: rest) env k := by
  refine wpOps_call_v5_1 (F := F) hCall ?_ ?_
  · rw [hArgs]
    dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [matchGprList_intro_eq hLen]
    exact Entails.trans hFrame (sepConj_mono_left F hAbiPre)
  · intro rv
    rw [hArgs, List.map_map]
    have hid : (ProofLib.V4.Val.as64 ∘ Val.int .w64) = id := funext fun _ => rfl
    simpa only [hid, List.map_id] using hCont rv

/-- Clean `sep_frame`-compatible V5 `ct2SampledRecvNextEpoch` call rule (`ccId = 5`). -/
theorem wpOps_call_v5_ct2next_args
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q F : SepProp} {abi : AbiSpec} {x0 x1 x2 : BitVec 64}
    (hCall : envCtx.calls sym 5 (mkV4AbiCt2Next abi))
    (hArgs : envGetList env argVars = [.int .w64 x0, .int .w64 x1, .int .w64 x2])
    (hAbiPre : Q ⊢ abi.pre { x0 := x0, x1 := x1, x2 := x2 })
    (hFrame : P ⊢ Q ∗ F)
    (hCont : ∀ v0 v1 v2 v3 : BitVec 128,
      (abi.post {} {} ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          ([.v128 v3, .v128 v2, .v128 v1, .v128 v0] ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym 5 argVars :: rest) env k := by
  refine wpOps_call_v5_ct2next (F := F) hCall ?_ hCont
  rw [hArgs]
  dsimp only [mkV4AbiCt2Next]
  exact Entails.trans hFrame (sepConj_mono_left F hAbiPre)

/-- Clean `sep_frame`-compatible V5 tail-call rule (requires `ptsToUninit (ab 0) 4096` reclaimed). -/
theorem wpTerm_tailCall_v5_void_args
    {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64} {sym : SymId} {ccId nArgs : Nat}
    {argVars : List ProofLib.V4.VarId} {env : List Val}
    {P Q F : SepProp} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hab : StatesRecvAbOk ab)
    (hCall : envCtx.calls sym ccId (withTailAlloca ab (mkV4AbiVoid ccId nArgs abi)))
    (hArgs : envGetList env argVars = xs.map (.int .w64))
    (hLen : xs.length = nArgs)
    (hAbiPre : Q ⊢ abi.pre (regsOfGprList xs))
    (hFrame : P ⊢ (ptsToUninit (ab 0) 4096 ∗ Q) ∗ F)
    (hTail : (abi.post {} {} ∗ F) ⊢ tailPost []) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.tailCall sym ccId argVars) env := by
  refine wpTerm_tailCall_v5_void (F := F) hab hCall ?_ hTail
  rw [hArgs]
  dsimp only [mkV4AbiVoid, mkV4GprSpec]
  rw [matchGprList_intro_eq hLen]
  exact Entails.trans hFrame
    (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left F hAbiPre)))

/-- Exact 37-element argument list of V5 epilogue block `blk 174`, parameterized in the
same slot order as `EpilogueOut` / `epilogueStateBytes`. -/
abbrev epilogue174Args
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128) : List Val :=
  [.int .w64 p1, .v128 p31, .v128 p33, .int .w64 (outPtr + 0x108#64), .int .w64 outPtr,
   .int .w64 p35, .int .w64 p12, .int .w64 p34, .int .w64 p36, .int .w64 p3, .int .w64 p4,
   .int .w64 p7, .int .w64 p5, .int .w64 p2, .int .w64 p10, .v128 p16, .v128 p6, .v128 p8,
   .v128 p9, .v128 p11, .v128 p13, .v128 p14, .v128 p15, .v128 p23, .v128 p25, .v128 p27,
   .v128 p29, .v128 p17, .v128 p18, .v128 p19, .v128 p20, .v128 p22, .v128 p24, .v128 p26,
   .v128 p28, .v128 p30, .v128 p32]

/-- Flexible V5 `+32` stack-slot precondition for epilogue block `blk 174`, allowing arbitrary
`ab 0..432` and `ab 928..4096` pieces that `prog_alloca_reclaim` merges at `Term.ret`. -/
abbrev epilogue174PreFlex (ab : AllocaId → BitVec 64) (outPtr : BitVec 64)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8)) (abLo abHi frame : SepProp) : SepProp :=
  ptsToUninit outPtr 0x3c0 ∗
    abLo ∗
    ptsToU64 (ab 0 + 432#64) .full w400 ∗ ptsToU64 (ab 0 + 440#64) .full w408 ∗
    ptsToU64 (ab 0 + 448#64) .full w416 ∗ ptsToU64 (ab 0 + 456#64) .full w424 ∗
    ptsTo (ab 0 + 464#64) .full b432 ∗ ptsTo (ab 0 + 480#64) .full b448 ∗
    ptsToU64 (ab 0 + 512#64) .full w480 ∗ ptsToUninit (ab 0 + 520#64) 8 ∗
    ptsTo (ab 0 + 528#64) .full b496 ∗ ptsToUninit (ab 0 + 904#64) 8 ∗
    ptsTo (ab 0 + 912#64) .full b880 ∗ abHi ∗
    frame

/-- Standard V5 `+32` stack-slot precondition for epilogue block `blk 174`. -/
abbrev epilogue174Pre (ab : AllocaId → BitVec 64) (outPtr : BitVec 64)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8)) (frame : SepProp) : SepProp :=
  epilogue174PreFlex ab outPtr w400 w408 w416 w424 w480 b432 b448 b496 b880
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424)
    (ptsToUninit (ab 0 + 928#64) 3168) frame

/-- Pack `StatesRecvResultOwn (.ok { key := none, state := stOut })` from epilogue
output bytes + payload heap `Hpay`. -/
theorem pack_epilogue_result_none {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (tag : BitVec 64) (payLen : Nat) (stOut : States spqrPolyApi (spqrAuthApi F))
    (stBytes payBs b432 : List (BitVec 8)) (Hpay : SepProp) (p35 : BitVec 64)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hst_len : stBytes.length = 928) (hpay_bnd : 8 + payLen ≤ 928)
    (hpay_len : payBs.length = payLen) (hb432 : b432.length = 16)
    (hpref : stBytes.take (8 + payLen) = leBytes64 tag ++ payBs)
    (hbuild : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + payLen) →
      (ptsToU64 outPtr .full tag ∗ (ptsTo (outPtr + 8#64) .full payBs ∗ Hpay) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + payLen)) .full tail) ⊢
      StatesOwn block outPtr .full stOut) :
    (ptsTo outPtr .full stBytes ∗
      ptsTo (outPtr + 0x3a0#64) .full (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗
      Hpay) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.ok { key := none, state := stOut }) := by
  have hst := pack_tagged_statesOwn block outPtr tag payLen stOut stBytes payBs Hpay
    hst_len hpay_bnd hpay_len hpref (hbuild _ (by simp [hst_len]))
  have hopt := pack_optEpochSecret_none block (outPtr + 0x3a0#64) p35 b432
    (add_ofNat_bound (ptr := outPtr) (n1 := 0x3a0) (n2 := 0x20) (by omega)) hb432
  dsimp only [StatesRecvResultOwn]
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo outPtr .full stBytes ∗ Hpay) ∗
    ptsTo (outPtr + 0x3a0#64) .full (leBytes64 vecNoneNicheWord ++ (leBytes64 p35 ++ b432))) ?_
  exact sepConj_mono hst hopt

/-- Finish an epilogue `blk 174` postcondition obligation once `hpack` packs `StatesRecvResultOwn`. -/
theorem finish_epilogue_ok {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (heap : Nat → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (stBytes optBytes : List (BitVec 8))
    (Hpay msgFull extraPost abUninit : SepProp)
    (physAvail slotsAvail physNeed slotsNeed physAfter slotsAfter : Nat)
    (hpa : physAvail - physNeed ≤ physAfter) (hsa : slotsAvail - slotsNeed ≤ slotsAfter)
    (hpack : (ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ Hpay) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full res) :
    (ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗
      abUninit ∗ ptsToUninit selfPtr 928 ∗ Hpay ∗ msgFull ∗
      heap physAfter slotsAfter ∗ extraPost) ⊢
      |==> (abUninit ∗
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          StatesRecvResultOwn (F := F) block outPtr .full res ∗
          ptsToUninit selfPtr 928 ∗ msgFull ∗ heap pa sa ∗ extraPost) := by
  refine Entails.trans ?_ (AtomSep.bupd_intro _)
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ physAfter))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ slotsAfter))
  refine Entails.trans ?_
    (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hpa, hsa⟩ Entails.rfl))
  refine Entails.trans (by sep_perm :
    (ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ abUninit ∗
      ptsToUninit selfPtr 928 ∗ Hpay ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost) ⊢
    abUninit ∗ ((ptsTo outPtr .full stBytes ∗ ptsTo (outPtr + 0x3a0#64) .full optBytes ∗ Hpay) ∗
      ptsToUninit selfPtr 928 ∗ msgFull ∗ heap physAfter slotsAfter ∗ extraPost)) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepConj_mono_left _ hpack) ?_
  sep_cancel

/-! ## 4. Cap-Bound & Niche-Word Openers, Prefix Relocatability, & Pure Flag Helpers -/

theorem addPState_eq_false_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .EQ (AtomSep.addPState w k) = false := by
  simp only [Arm64.ConditionHolds, AtomSep.addPState, AtomSep.AddWithCarry, beq_eq_false_iff_ne]
  intro h; have h1 := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at h1; omega

theorem addPState_ne_true_of_lt63 (w : BitVec 64) (hw : w.toNat < 2 ^ 63)
    (k : BitVec 64) (hk1 : 0 < k.toNat) (hk2 : k.toNat ≤ 2) :
    Arm64.ConditionHolds .NE (AtomSep.addPState w k) = true := by
  have h := addPState_eq_false_of_lt63 w hw k hk1 hk2
  simp only [Arm64.ConditionHolds, Bool.not_eq_true'] at h ⊢
  exact h

/-- Open `SpqrErrorOwn` (`24` B) into 3 `u64` words + frame `Rerr` with a relocatable re-packer. -/
theorem open_spqrErrorOwn (ptr : BitVec 64) (err : Error) :
    SpqrErrorOwn ptr .full err ⊢
      ∃ₛ (w0 w1 w2 : BitVec 64) (Rerr : SepProp),
        ⌜∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
          (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
            ptsToU64 (dst + 16#64) .full w2 ∗ Rerr ⊢ SpqrErrorOwn dst .full err)⌝ ∗
        ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
        ptsToU64 (ptr + 16#64) .full w2 ∗ Rerr := by
  dsimp only [SpqrErrorOwn]
  refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨hbnd, hmatch⟩ => ?_
  have hlen : bs.length = 24 := hmatch.1
  have hbs : bs = leBytes64 (word64OfBytesLE bs 0) ++
      (leBytes64 (word64OfBytesLE bs 8) ++ leBytes64 (word64OfBytesLE bs 16)) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega),
        AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)]
    simp only [AtomSep.Pure.readSlice]
    rw [slice_append_contig bs (by omega) (by omega), slice_append_contig bs (by omega) (by omega)]
    simpa using (List.take_of_length_le (by omega : bs.length ≤ 24)).symm
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
        ptsToU64 (p + 8#64) .full (word64OfBytesLE bs 8) ∗
        ptsToU64 (p + 16#64) .full (word64OfBytesLE bs 16)) := by
    intro p; conv_lhs => rw [hbs]
    rw [ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  rw [hsplit_any ptr]
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 0))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 8))
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs 16))
  let Rerr : SepProp := match err with
    | .invalidParams msg =>
      ∃ₛ sPtr : BitVec 64,
        ⌜bs.extract 8 16 = leBytes64 sPtr ∧
          bs.extract 16 24 =
            leBytes64 (BitVec.ofNat 64 (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length) ∧
          sPtr.toNat + (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat).length ≤ 2 ^ 64⌝ ∗
        ptsTo sPtr .discarded (msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat)
    | _ => emp
  refine Entails.trans ?_ (sepExists_intro _ Rerr)
  cases err <;> (
    dsimp only [Rerr] at hmatch ⊢
    refine pure_sepConj_intro_left ?_ (by rw [sepConj_assoc, sepConj_assoc]; exact Entails.rfl)
    intro dst hdst
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine pure_sepConj_intro_left ⟨hdst, hmatch⟩ ?_
    rw [hsplit_any dst, sepConj_assoc, sepConj_assoc]; exact Entails.rfl)

/-- Open `AuthenticatorOwn` (`48` B) exposing `(word64OfBytesLE bs 0).toNat < 2 ^ 63`. -/
theorem open_authenticator_cap_lt (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (ptr : BitVec 64) :
    AuthenticatorOwn block ptr .full auth ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ AuthenticatorOwn block dst .full auth)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  dsimp only [AuthenticatorOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen24 := relocatable_spqrByteVecOwn block auth.macKey (ptr + 24#64)
    (add_ofNat_bound (ptr := ptr) (n1 := 24) (n2 := 24) (by omega))
  dsimp only at hopen24
  have hopen_root : SpqrByteVecOwn block ptr .full auth.rootKey ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64) (Hroot : SepProp),
        ⌜cap < 2 ^ 63 ∧
          ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
            (ptsToU64 dst .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (dst + 8#64) .full bufPtr ∗
              ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot ⊢
              SpqrByteVecOwn block dst .full auth.rootKey)⌝ ∗
        ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗
        ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗ Hroot := by
    dsimp only [SpqrByteVecOwn]
    refine sepExists_elim fun cap => sepExists_elim fun bufPtr =>
      pure_sepConj_elim_left fun ⟨_, hle, hcap, hbuf_nn, hbuf_bnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    refine Entails.trans ?_ (sepExists_intro _ (if cap = 0 then emp else
      ptsTo bufPtr .full auth.rootKey ∗
        (if Dfrac.full = Dfrac.full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 auth.rootKey.length) (cap - auth.rootKey.length) ∗
          block bufPtr cap
        else emp)))
    refine pure_sepConj_intro_left ⟨hcap, fun dst hdst => ?_⟩ Entails.rfl
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    exact pure_sepConj_intro_left ⟨hdst, hle, hcap, hbuf_nn, hbuf_bnd⟩ Entails.rfl
  refine Entails.trans (sepConj_mono_left _ hopen_root) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun cap => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bufPtr => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hroot => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hcap, hrec_root⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ SpqrByteVecOwn block (ptr + 24#64) .full auth.macKey ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun H24 => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  let bs48 := leBytes64 (BitVec.ofNat 64 cap) ++
    (leBytes64 bufPtr ++ (leBytes64 (BitVec.ofNat 64 auth.rootKey.length) ++ bs24))
  refine Entails.trans ?_ (sepExists_intro _ bs48)
  refine Entails.trans ?_ (sepExists_intro _ (Hroot ∗ H24))
  have hw0 : word64OfBytesLE bs48 0 = BitVec.ofNat 64 cap := by
    rw [← word64OfBytesLE_readSlice bs48 0]
    have htk : AtomSep.Pure.readSlice bs48 0 8 = leBytes64 (BitVec.ofNat 64 cap) := by
      dsimp only [bs48, AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hcap_lt : (word64OfBytesLE bs48 0).toNat < 2 ^ 63 := by
    rw [hw0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hcap
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bs48 =
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (p + 8#64) .full bufPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 auth.rootKey.length) ∗
        ptsTo (p + 24#64) .full bs24) := fun p => by
    dsimp only [bs48]
    rw [ptsTo_append (by simp [hbs24]), ptsTo_append (by simp [hbs24]),
        ptsTo_append (by simp [hbs24])]
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]; rfl
  refine pure_sepConj_intro_left ⟨by simp [bs48, hbs24], hcap_lt, fun dst hdst => ?_⟩ ?_
  · rw [hsplit_any dst]
    refine pure_sepConj_intro_left hdst ?_
    have hr1 := hrec_root dst (by omega)
    have hr2 := hrec24 (dst + 24#64) (add_ofNat_bound (ptr := dst) (n1 := 24) (n2 := 24) (by omega))
    sep_rw [hr1, hr2]; sep_perm
  · rw [hsplit_any ptr]; sep_perm

private theorem polyDecoderOwn_bound (block : BitVec 64 → Nat → SepProp)
    (dec : PolyDecoder) (ptr : BitVec 64) :
    PolyDecoderOwn block ptr .full dec ⊢
      ⌜ptr.toNat + 400 ≤ 2 ^ 64⌝ ∗ PolyDecoderOwn block ptr .full dec := by
  dsimp only [PolyDecoderOwn]
  refine sepExists_elim fun pad => pure_sepConj_elim_left fun h => ?_
  refine pure_sepConj_intro_left h.1 (Entails.trans ?_ (sepExists_intro _ pad))
  exact pure_sepConj_intro_left h Entails.rfl

/-- Generic opener for `AuthenticatorOwn (48 B) + Pmid (midSz B) + epoch (8 B) + PolyDecoderOwn (400 B)`. -/
theorem open_authMidEpochDec (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    (midSz : Nat) (Pmid : BitVec 64 → SepProp) (hrelMid : Relocatable midSz Pmid)
    (ep : Epoch) (dec : PolyDecoder) (ptr : BitVec 64)
    (hbnd_pre : ptr.toNat + (48 + midSz + 8) ≤ 2 ^ 64)
    (hmid_bnd : 48 + midSz + 8 + 400 ≤ 2 ^ 64 := by omega) :
    (AuthenticatorOwn block ptr .full auth ∗
      Pmid (ptr + 48#64) ∗
      ptsToU64 (ptr + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 + midSz + 8 + 400 ∧
          (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs (48 + midSz) = ep ∧
          ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              AuthenticatorOwn block dst .full auth ∗
              Pmid (dst + 48#64) ∗
              ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
              PolyDecoderOwn block (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full dec)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  have hmid := hrelMid (ptr + 48#64) (add_ofNat_bound (ptr := ptr) (n1 := 48) (n2 := midSz) (by omega))
  refine Entails.trans (sepConj_mono_left _ (open_authenticator_cap_lt block auth ptr)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs48 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Ha => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs48, hcap, hreca⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ Pmid (ptr + 48#64) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hmid) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bsMid => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hm => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbsMid, hrecm⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
    PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ (polyDecoderOwn_bound block dec _)) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hdbnd => ?_
  refine Entails.trans (sepConj_mono_left _ (relocatable_polyDecoderOwn block dec _ hdbnd)) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs400 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hd => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs400, hrecd⟩ => ?_
  let bsAll := bs48 ++ (bsMid ++ (leBytes64 ep ++ bs400))
  refine Entails.trans ?_ (sepExists_intro _ bsAll)
  refine Entails.trans ?_ (sepExists_intro _ (Ha ∗ Hm ∗ Hd))
  have hlen : bsAll.length = 48 + midSz + 8 + 400 := by simp [bsAll, hbs48, hbsMid, hbs400]; omega
  have hw0 : word64OfBytesLE bsAll 0 = word64OfBytesLE bs48 0 := by
    rw [← word64OfBytesLE_readSlice bsAll 0, ← word64OfBytesLE_readSlice bs48 0]
    congr 1; simp [bsAll, AtomSep.Pure.readSlice, List.take_append_of_le_length (by omega : 8 ≤ bs48.length)]
  have hwEp : word64OfBytesLE bsAll (48 + midSz) = ep := by
    rw [← word64OfBytesLE_readSlice bsAll (48 + midSz)]
    have htk : AtomSep.Pure.readSlice bsAll (48 + midSz) 8 = leBytes64 ep := by
      dsimp only [bsAll, AtomSep.Pure.readSlice]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show 48 + midSz - bs48.length = midSz by omega,
          List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
          show midSz - bsMid.length = 0 by omega, List.drop_zero]
      exact List.take_left' (by simp)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full bsAll =
      (ptsTo p .full bs48 ∗ ptsTo (p + 48#64) .full bsMid ∗
        ptsToU64 (p + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
        ptsTo (p + BitVec.ofNat 64 (48 + midSz + 8)) .full bs400) := fun p => by
    dsimp only [bsAll]
    have h1 : bs48.length + (bsMid ++ (leBytes64 ep ++ bs400)).length ≤ 2 ^ 64 := by
      simp only [List.length_append, AtomSep.Pure.leBytes64_length, hbs48, hbsMid, hbs400]
      exact (Nat.add_assoc _ _ _ ▸ Nat.add_assoc _ _ _ ▸ hmid_bnd)
    have h2 : bsMid.length + (leBytes64 ep ++ bs400).length ≤ 2 ^ 64 := by
      simp only [List.length_append, AtomSep.Pure.leBytes64_length, hbsMid, hbs400]
      exact Nat.le_trans (Nat.le_add_left _ 48)
        (Nat.add_assoc _ _ _ ▸ Nat.add_assoc _ _ _ ▸ hmid_bnd)
    have h3 : (leBytes64 ep).length + bs400.length ≤ 2 ^ 64 := by
      simp only [AtomSep.Pure.leBytes64_length, hbs400]; decide
    rw [ptsTo_append h1, ptsTo_append h2, ptsTo_append h3]
    have h48 : BitVec.ofNat 64 bs48.length = 48#64 := by rw [hbs48]
    have hm : BitVec.ofNat 64 bsMid.length = BitVec.ofNat 64 midSz := by rw [hbsMid]
    have h8 : BitVec.ofNat 64 (leBytes64 ep).length = 8#64 := by simp
    rw [h48, hm, h8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  refine pure_sepConj_intro_left ⟨hlen, by rw [hw0]; exact hcap, hwEp, ?_⟩ ?_
  · intro dst hdst
    rw [hsplit_any dst]
    have hra := hreca dst (by omega)
    have hrm := hrecm (dst + 48#64) (add_ofNat_bound (ptr := dst) (n1 := 48) (n2 := midSz) (by omega))
    have hrd := hrecd (dst + BitVec.ofNat 64 (48 + midSz + 8))
      (add_ofNat_bound (ptr := dst) (n1 := 48 + midSz + 8) (n2 := 400) (by omega))
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo dst .full bs48 ∗ Ha) ∗ (ptsTo (dst + 48#64) .full bsMid ∗ Hm) ∗
      ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      (ptsTo (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full bs400 ∗ Hd)) ?_
    exact sepConj_mono hra (sepConj_mono hrm (sepConj_mono_right _ hrd))
  · rw [hsplit_any ptr]; sep_perm

private theorem open_authMidEpochDec_wrap
    (block : BitVec 64 → Nat → SepProp)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator)
    {midSz : Nat} {Pmid : BitVec 64 → SepProp} (hrelMid : Relocatable midSz Pmid)
    (ep : Epoch) (dec : PolyDecoder) (ptr : BitVec 64) (Pfull : BitVec 64 → SepProp)
    (hfrom : Pfull ptr ⊢
      ⌜ptr.toNat + (48 + midSz + 8) ≤ 2 ^ 64⌝ ∗
      AuthenticatorOwn block ptr .full auth ∗ Pmid (ptr + 48#64) ∗
      ptsToU64 (ptr + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
      PolyDecoderOwn block (ptr + BitVec.ofNat 64 (48 + midSz + 8)) .full dec)
    (hto : ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
      (AuthenticatorOwn block dst .full auth ∗ Pmid (dst + 48#64) ∗
        ptsToU64 (dst + BitVec.ofNat 64 (48 + midSz)) .full ep ∗
        PolyDecoderOwn block (dst + BitVec.ofNat 64 (48 + midSz + 8)) .full dec) ⊢ Pfull dst)
    (hmid_bnd : 48 + midSz + 8 + 400 ≤ 2 ^ 64 := by omega) :
    Pfull ptr ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 48 + midSz + 8 + 400 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs (48 + midSz) = ep ∧
          ∀ dst : BitVec 64, dst.toNat + (48 + midSz + 8 + 400) ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ Pfull dst)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  refine Entails.trans hfrom (pure_sepConj_elim_left fun hbnd_pre => ?_)
  refine Entails.trans (open_authMidEpochDec block auth midSz Pmid hrelMid ep dec ptr hbnd_pre hmid_bnd) ?_
  refine sepExists_elim fun bs => sepExists_elim fun H =>
    pure_sepConj_elim_left fun ⟨hl, hc, he, hr⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine Entails.trans ?_ (sepExists_intro _ H)
  exact pure_sepConj_intro_left ⟨hl, hc, he, fun dst hdst => Entails.trans (hr dst hdst) (hto dst hdst)⟩
    Entails.rfl

theorem open_chunkedEkSentCt1ReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    ChunkedEkSentCt1ReceivedOwn block ptr .full s ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 504 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 96 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 504 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢ ChunkedEkSentCt1ReceivedOwn block dst .full s)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth
    (Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.dk)
      (relocatable_spqrByteVecOwn block s.uc.ct1))
    s.uc.epoch s.receiving_ct2 ptr (fun p => ChunkedEkSentCt1ReceivedOwn block p .full s)
    (by
      dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (by sep_perm : _ ⊢ ⌜ptr.toNat + 0x68 ≤ 2 ^ 64⌝ ∗ _)
        (pure_sepConj_elim_left fun hbnd =>
          pure_sepConj_intro_left (by omega)
            (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)))
    (fun dst hdst => by
      dsimp only [ChunkedEkSentCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
      refine pure_sepConj_intro_left hdst ?_
      refine Entails.trans (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 48#64) .full s.uc.dk ∗
          SpqrByteVecOwn block (dst + 72#64) .full s.uc.ct1 ∗
          ptsToU64 (dst + 96#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 104#64) .full s.receiving_ct2) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_noHeaderReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedNoHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x38#64) .full s.receiving_hdr) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 456 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 48 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedNoHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr)⌝ ∗
        ptsTo ptr .full bs ∗ H := by
  have hrel0 : Relocatable 0 (fun _ => emp) := fun _ _ => by
    refine Entails.trans ?_ (sepExists_intro _ [])
    refine Entails.trans ?_ (sepExists_intro _ emp)
    refine pure_sepConj_intro_left
      ⟨rfl, fun _ _ => by rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl⟩ ?_
    rw [AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
  exact open_authMidEpochDec_wrap block s.uc.auth hrel0 s.uc.epoch s.receiving_hdr ptr
    (fun p => UnchunkedNoHeaderReceivedOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x38#64) .full s.receiving_hdr)
    (by
      dsimp only [UnchunkedNoHeaderReceivedOwn]; rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hbnd56 =>
        pure_sepConj_intro_left (by omega) ?_
      rw [← AtomSep.sepConj_emp (AuthenticatorOwn block ptr .full s.uc.auth)]
      simp only [Nat.reduceAdd]; sep_perm)
    (fun dst hdst => by
      dsimp only [UnchunkedNoHeaderReceivedOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗ ptsToU64 (dst + 0x30#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s.receiving_hdr ∗ emp) ?_
      rw [AtomSep.sepConj_emp]
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_headerReceivedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedHeaderReceivedOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x50#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 480 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 72 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 480 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedHeaderReceivedOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth (relocatable_spqrByteVecOwn block s.uc.hdr)
    s.uc.epoch s.receiving_ek ptr
    (fun p => UnchunkedHeaderReceivedOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x50#64) .full s.receiving_ek)
    (by
      dsimp only [UnchunkedHeaderReceivedOwn]; rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hbnd80 =>
        pure_sepConj_intro_left (by omega) (by simp only [Nat.reduceAdd]; sep_perm))
    (fun dst hdst => by
      dsimp only [UnchunkedHeaderReceivedOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
          ptsToU64 (dst + 0x48#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x50#64) .full s.receiving_ek) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

theorem open_ct1AcknowledgedOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F)) (ptr : BitVec 64) :
    (UnchunkedCt1SentOwn block ptr .full s.uc ∗
      PolyDecoderOwn block (ptr + 0x80#64) .full s.receiving_ek) ⊢
      ∃ₛ (bs : List (BitVec 8)) (H : SepProp),
        ⌜bs.length = 528 ∧ (word64OfBytesLE bs 0).toNat < 2 ^ 63 ∧
          word64OfBytesLE bs 120 = s.uc.epoch ∧
          ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
            (ptsTo dst .full bs ∗ H ⊢
              UnchunkedCt1SentOwn block dst .full s.uc ∗
              PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek)⌝ ∗
        ptsTo ptr .full bs ∗ H :=
  open_authMidEpochDec_wrap block s.uc.auth
    (Relocatable.seq (Relocatable.seq (relocatable_spqrByteVecOwn block s.uc.hdr)
      (relocatable_spqrByteVecOwn block s.uc.es)) (relocatable_spqrByteVecOwn block s.uc.ct1))
    s.uc.epoch s.receiving_ek ptr
    (fun p => UnchunkedCt1SentOwn block p .full s.uc ∗
      PolyDecoderOwn block (p + 0x80#64) .full s.receiving_ek)
    (by
      dsimp only [UnchunkedCt1SentOwn]; rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun hbnd128 =>
        pure_sepConj_intro_left (by omega)
          (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm))
    (fun dst hdst => by
      dsimp only [UnchunkedCt1SentOwn]
      refine Entails.trans (by simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm : _ ⊢
        (AuthenticatorOwn block dst .full s.uc.auth ∗
          SpqrByteVecOwn block (dst + 0x30#64) .full s.uc.hdr ∗
          SpqrByteVecOwn block (dst + 0x48#64) .full s.uc.es ∗
          SpqrByteVecOwn block (dst + 0x60#64) .full s.uc.ct1 ∗
          ptsToU64 (dst + 0x78#64) .full s.uc.epoch) ∗
        PolyDecoderOwn block (dst + 0x80#64) .full s.receiving_ek) ?_
      exact sepConj_mono_left _ (pure_sepConj_intro_left (by omega) Entails.rfl))

/-- Open `EpochSecretOwn` (`32` B) into `bs32` + `Hsec` with a relocatable re-packer. -/
theorem open_epochSecretOwn (block : BitVec 64 → Nat → SepProp)
    (es : EpochSecret) (ptr : BitVec 64) :
    EpochSecretOwn block ptr .full es ⊢
      ∃ₛ (bs32 : List (BitVec 8)) (Hsec : SepProp),
        ⌜bs32.length = 32 ∧
          ∀ dst : BitVec 64, dst.toNat + 32 ≤ 2 ^ 64 →
            (ptsTo dst .full bs32 ∗ Hsec ⊢ OptEpochSecretOwn block dst .full (some es))⌝ ∗
        ptsTo ptr .full bs32 ∗ Hsec := by
  dsimp only [EpochSecretOwn, OptEpochSecretOwn]
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hopen24 := relocatable_spqrByteVecOwn block es.secret ptr (by omega)
  dsimp only at hopen24
  refine Entails.trans (sepConj_mono_left _ hopen24) ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun bs24 => ?_
  rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun Hsec => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hbs24, hrec24⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ (bs24 ++ leBytes64 es.epoch))
  refine Entails.trans ?_ (sepExists_intro _ Hsec)
  have hsplit_any : ∀ p : BitVec 64, ptsTo p .full (bs24 ++ leBytes64 es.epoch) =
      (ptsTo p .full bs24 ∗ ptsToU64 (p + 0x18#64) .full es.epoch) := fun p => by
    rw [ptsTo_append (by simp [hbs24]), hbs24]; rfl
  refine pure_sepConj_intro_left ⟨by simp [hbs24], fun dst hdst => ?_⟩ ?_
  · rw [hsplit_any dst]
    refine pure_sepConj_intro_left hdst ?_
    have hr := hrec24 dst (by omega)
    sep_rw [hr]; sep_perm
  · rw [hsplit_any ptr]; sep_perm

/-- Open `MessageOwn` when `msg.payload` satisfies predicate `P` on its discriminant byte. -/
theorem messageOwn_open_tag_ne (msgPtr : BitVec 64) (dqMsg : Dfrac) (msg : Message spqrPolyApi)
    (P : BitVec 8 → Prop)
    (hP : match msg.payload with
      | .none => P 0#8
      | .hdr _ => P 1#8
      | .ek _ => P 2#8
      | .ekCt1Ack _ => P 3#8
      | .ct1Ack _ => P 4#8
      | .ct1 _ => P 5#8
      | .ct2 _ => P 6#8) :
    MessageOwn msgPtr dqMsg msg ⊢
      ∃ₛ (tag : BitVec 8) (R : SepProp),
        ⌜P tag ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
          MessageOwn msgPtr dqMsg msg)⌝ ∗
        ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R := by
  let Goal := ∃ₛ (tag : BitVec 8) (R : SepProp),
    ⌜P tag ∧ (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢
      MessageOwn msgPtr dqMsg msg)⌝ ∗
    ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R
  change MessageOwn msgPtr dqMsg msg ⊢ Goal
  unfold MessageOwn
  refine pure_sepConj_elim_left fun hbnd => ?_
  have hTail : ∀ (t : BitVec 8), P t →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ pad : List (BitVec 8), ⌜pad.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ pad : List (BitVec 8), ⌜pad.length = 39⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg pad) ⊢ Goal := by
    intro t ht hrec
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun pad => ?_
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun hpad => ?_; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _ (ptsTo (msgPtr + 9#64) dqMsg pad))
    refine pure_sepConj_intro_left ⟨ht, ?_⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ pad)
    exact pure_sepConj_intro_left hpad Entails.rfl
  have hChunk : ∀ (t : BitVec 8) (c : CryptoVerification.LibsignalSpqrV1.Chunk), P t →
      ((ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        MessageOwn msgPtr dqMsg msg) →
      (ptsToU64 msgPtr dqMsg msg.epoch ∗
        ∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ Goal := by
    intro t c ht hrec
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p0 => ?_
    rw [AtomSep.sepExists_sepConj_right]; refine sepExists_elim fun p1 => ?_
    rw [← sepConj_assoc, sepConj_comm (ptsToU64 _ _ _), sepConj_assoc]
    refine pure_sepConj_elim_left fun hp => ?_; dsimp only [Goal]
    refine Entails.trans ?_ (sepExists_intro _ t)
    refine Entails.trans ?_ (sepExists_intro _
      (ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
        ptsTo (msgPtr + 0x2c#64) dqMsg p1))
    refine pure_sepConj_intro_left ⟨ht, ?_⟩ (by sep_perm)
    refine Entails.trans (sepConj_mono_right _ ?_) hrec
    refine Entails.trans ?_ (sepExists_intro _ p0)
    refine Entails.trans ?_ (sepExists_intro _ p1)
    exact pure_sepConj_intro_left hp Entails.rfl
  have hmk : ∀ (P : SepProp),
      (MessageOwn msgPtr dqMsg msg = (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ P)) →
      P ⊢ MessageOwn msgPtr dqMsg msg := fun _ h => h ▸ pure_sepConj_intro_left hbnd Entails.rfl
  rcases msg with ⟨ep, pay⟩
  cases pay with
  | none => exact hTail 0#8 hP (hmk _ rfl)
  | ct1Ack _ => exact hTail 4#8 hP (hmk _ rfl)
  | hdr c => exact hChunk 1#8 c hP (hmk _ rfl)
  | ek c => exact hChunk 2#8 c hP (hmk _ rfl)
  | ekCt1Ack c => exact hChunk 3#8 c hP (hmk _ rfl)
  | ct1 c => exact hChunk 5#8 c hP (hmk _ rfl)
  | ct2 c => exact hChunk 6#8 c hP (hmk _ rfl)

/-! ## 5. Split Prefix `Relocatable` Lemmas (Keeping `epoch` Explicit) -/

theorem relocatable_chunkedCt2Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 448 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct2 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth) :=
  ((relocatable_polyEncoderOwn block s.sending_ct2).seq
    (relocatable_authenticatorOwn block s.uc.auth)).congr (fun _ _ => ⟨Entails.rfl, Entails.rfl⟩)

theorem relocatable_chunkedEkRecvCt1Sampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F)) :
    Relocatable 520 (fun p =>
      PolyEncoderOwn block p .full s.sending_ct1 ∗
      AuthenticatorOwn block (p + 0x190#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 0x1c0#64) .full s.uc.es ∗
      SpqrByteVecOwn block (p + 0x1d8#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 0x1f0#64) .full s.uc.ct1) := by
  have h := ((((relocatable_polyEncoderOwn block s.sending_ct1).seq
    (relocatable_authenticatorOwn block s.uc.auth)).seq
    (relocatable_spqrByteVecOwn block s.uc.es)).seq
    (relocatable_spqrByteVecOwn block s.uc.ek)).seq
    (relocatable_spqrByteVecOwn block s.uc.ct1)
  exact h.congr fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
    by simp only [sepConj_assoc]; exact Entails.rfl⟩

private theorem relocatable_encAuthVec2 (block : BitVec 64 → Nat → SepProp)
    (enc : CryptoVerification.LibsignalSpqrV1.PolyEncoder)
    (auth : CryptoVerification.LibsignalSpqrV1.Authenticator) (v1 v2 : List (BitVec 8)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full enc ∗
      AuthenticatorOwn block (p + 400#64) .full auth ∗
      SpqrByteVecOwn block (p + 448#64) .full v1 ∗
      SpqrByteVecOwn block (p + 472#64) .full v2) := by
  have h := (((relocatable_polyEncoderOwn block enc).seq
    (relocatable_authenticatorOwn block auth)).seq
    (relocatable_spqrByteVecOwn block v1)).seq
    (relocatable_spqrByteVecOwn block v2)
  exact h.congr fun _ _ => ⟨by simp only [sepConj_assoc]; exact Entails.rfl,
    by simp only [sepConj_assoc]; exact Entails.rfl⟩

theorem relocatable_chunkedKeysSampled_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_hdr ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.ek ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.dk) :=
  relocatable_encAuthVec2 block s.sending_hdr s.uc.auth s.uc.ek s.uc.dk

theorem relocatable_chunkedCt1Received_prefix {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F)) :
    Relocatable 496 (fun p =>
      PolyEncoderOwn block p .full s.sending_ek ∗
      AuthenticatorOwn block (p + 400#64) .full s.uc.auth ∗
      SpqrByteVecOwn block (p + 448#64) .full s.uc.dk ∗
      SpqrByteVecOwn block (p + 472#64) .full s.uc.ct1) :=
  relocatable_encAuthVec2 block s.sending_ek s.uc.auth s.uc.dk s.uc.ct1

/-! ## 6. Offset-Parameterized `epilogueStateBytes` Slice Collapses -/

theorem leBytes128_word128OfBytesLE_eq_readSlice (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = List.take 16 (List.drop off bs) :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) h

theorem leBytes64_word64OfBytesLE_eq_take_drop (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = List.take 8 (List.drop off bs) :=
  AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h

/-- Reducible shorthand for `epilogueStateBytes` whose first 448 B of payload words are loaded
from `bs` starting at `off0`, with `w416` (offset `+448`) parameterized separately. -/
abbrev epilogueSliceBytes (p1 tag p34 p35 w400 w416 w480 : BitVec 64)
    (bs b448 b496 b880 : List (BitVec 8)) (off0 : Nat) : List (BitVec 8) :=
  epilogueStateBytes p1
    (word64OfBytesLE bs (off0 + 16)) tag
    (word64OfBytesLE bs (off0 + 0)) (word64OfBytesLE bs (off0 + 24))
    (word64OfBytesLE bs (off0 + 48)) (word64OfBytesLE bs (off0 + 96))
    (word64OfBytesLE bs (off0 + 120)) p34 p35
    (word128OfBytesLE bs (off0 + 32)) (word128OfBytesLE bs (off0 + 56))
    (word128OfBytesLE bs (off0 + 80)) (word128OfBytesLE bs (off0 + 104))
    (word128OfBytesLE bs (off0 + 128)) (word128OfBytesLE bs (off0 + 144))
    (word128OfBytesLE bs (off0 + 160)) (word128OfBytesLE bs (off0 + 176))
    (word128OfBytesLE bs (off0 + 192)) (word128OfBytesLE bs (off0 + 208))
    (word128OfBytesLE bs (off0 + 224)) (word128OfBytesLE bs (off0 + 240))
    (word128OfBytesLE bs (off0 + 256)) (word128OfBytesLE bs (off0 + 272))
    (word128OfBytesLE bs (off0 + 288)) (word128OfBytesLE bs (off0 + 304))
    (word128OfBytesLE bs (off0 + 320)) (word128OfBytesLE bs (off0 + 336))
    (word128OfBytesLE bs (off0 + 352)) (word128OfBytesLE bs (off0 + 368))
    (word128OfBytesLE bs (off0 + 384)) (word128OfBytesLE bs (off0 + 400))
    (word128OfBytesLE bs (off0 + 416)) (word128OfBytesLE bs (off0 + 432))
    w400 (word64OfBytesLE bs (off0 + 72)) w416
    (word64OfBytesLE bs (off0 + 8)) w480 b448 b496 b880

local macro "epilogue_take_core " tag:term "," bs:term "," payLen:num "," totalLen:num : tactic =>
  `(tactic| (
    unfold epilogueSliceBytes epilogueStateBytes
    simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop $bs,
      leBytes128_word128OfBytesLE_eq_readSlice $bs, List.append_assoc]
    rw [take_append_left (leBytes64 $tag) _ (by simp) (by rfl : 8 + $payLen = $totalLen)]
    congr 1
    repeat rw [slice_cons_right $bs (by omega) (by omega)]
    simp only [Nat.add_zero]))

theorem epilogueStateBytes_take64_direct
    {p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64}
    {b448 b496 b880 : List (BitVec 8)} :
    (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b448 b496 b880).take 64 =
    leBytes64 p3 ++ (leBytes64 p4 ++ leBytes64 w424 ++ leBytes64 p2 ++
      leBytes64 p5 ++ leBytes128 p6 ++ leBytes64 p7) := by
  unfold epilogueStateBytes
  have htake64 : ∀ (w : BitVec 64) {n : Nat}, 8 ≤ n → (leBytes64 w).take n = leBytes64 w :=
    fun _ _ hn => List.take_of_length_le (by rw [AtomSep.Pure.leBytes64_length]; exact hn)
  have htake128 : ∀ (w : BitVec 128) {n : Nat}, 16 ≤ n → (leBytes128 w).take n = leBytes128 w :=
    fun _ _ hn => List.take_of_length_le (by rw [AtomSep.Pure.leBytes128_length]; exact hn)
  simp only [List.take_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes128_length,
    List.take_zero, Nat.reduceSub, Nat.zero_sub]
  simp (discharger := omega) only [htake64, htake128, List.append_nil, List.append_assoc]

theorem epilogueStateBytes_take464_split
    (tag p1 p34 p35 w400 w448 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 448 ≤ bs.length) :
    (epilogueSliceBytes p1 tag p34 p35 w400 w448 w480 bs b448 b496 b880 off0).take 464 =
      leBytes64 tag ++ (List.take 448 (List.drop off0 bs) ++ leBytes64 w448) := by
  epilogue_take_core tag, bs, 456, 464
  rw [take_append_left _ _ (by simp; omega) (by rfl : 448 + 8 = 456),
      take_append_left (leBytes64 w448) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take464_off
    (tag p1 p34 p35 w400 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 456 ≤ bs.length) :
    (epilogueSliceBytes p1 tag p34 p35 w400 (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 b880 off0).take 464 =
      leBytes64 tag ++ List.take 456 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take464_split tag p1 p34 p35 w400 _ w480 bs b448 b496 b880 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 448) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take488_off
    (tag p1 w480 : BitVec 64) (bs b448 b496 b880 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 480 ≤ bs.length) :
    (epilogueSliceBytes p1 tag (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 b880 off0).take 488 =
      leBytes64 tag ++ List.take 480 (List.drop off0 bs) := by
  epilogue_take_core tag, bs, 480, 488
  exact List.take_left' (by simp; omega)

theorem epilogueStateBytes_take512_split
    (tag w496 w480 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 496 ≤ bs.length) :
    (epilogueSliceBytes w496 tag (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 512 =
      leBytes64 tag ++ (List.take 496 (List.drop off0 bs) ++ leBytes64 w496) := by
  epilogue_take_core tag, bs, 504, 512
  rw [take_append_left _ _ (by simp; omega) (by rfl : 496 + 8 = 504),
      take_append_left (leBytes64 w496) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take512_off
    (tag w480 : BitVec 64) (bs b448 b496 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 504 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 b496 (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 512 =
      leBytes64 tag ++ List.take 504 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take512_split tag _ w480 bs b448 b496 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 496) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take536_split
    (tag w520 w480 : BitVec 64) (bs b448 rem352 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 520 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448
      (leBytes128 (word128OfBytesLE bs (off0 + 504)) ++ (leBytes64 w520 ++ rem352))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 536 =
      leBytes64 tag ++ (List.take 520 (List.drop off0 bs) ++ leBytes64 w520) := by
  epilogue_take_core tag, bs, 528, 536
  rw [take_append_left _ _ (by simp; omega) (by rfl : 520 + 8 = 528),
      take_append_left (leBytes64 w520) _ (by simp) (by rfl : 8 + 0 = 8),
      List.take_zero, List.append_nil]

theorem epilogueStateBytes_take536_off
    (tag w480 : BitVec 64) (bs b448 rem352 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 528 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448
      (leBytes128 (word128OfBytesLE bs (off0 + 504)) ++
        (leBytes64 (word64OfBytesLE bs (off0 + 520)) ++ rem352))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 536 =
      leBytes64 tag ++ List.take 528 (List.drop off0 bs) := by
  rw [epilogueStateBytes_take536_split tag _ w480 bs b448 rem352 off0 (by omega),
      leBytes64_word64OfBytesLE_eq_take_drop bs (off0 + 520) (by omega),
      slice_append_contig bs rfl (by omega)]

theorem epilogueStateBytes_take888_off
    (tag w480 : BitVec 64) (bs b448 : List (BitVec 8))
    (off0 : Nat) (hbs : off0 + 880 ≤ bs.length) :
    (epilogueSliceBytes (word64OfBytesLE bs (off0 + 496)) tag
      (word64OfBytesLE bs (off0 + 464)) (word64OfBytesLE bs (off0 + 472))
      (word64OfBytesLE bs (off0 + 456)) (word64OfBytesLE bs (off0 + 448)) w480
      bs b448 (List.take 376 (List.drop (off0 + 504) bs))
      (leBytes128 (word128OfBytesLE bs (off0 + 480))) off0).take 888 =
      leBytes64 tag ++ List.take 880 (List.drop off0 bs) := by
  epilogue_take_core tag, bs, 880, 888
  exact List.take_left' (by simp; omega)

theorem epilogueStateBytes_eq_928 (bs : List (BitVec 8)) (hbs : bs.length = 928) :
    epilogueSliceBytes (word64OfBytesLE bs 504) (word64OfBytesLE bs 0)
      (word64OfBytesLE bs 472) (word64OfBytesLE bs 480)
      (word64OfBytesLE bs 464) (word64OfBytesLE bs 456) (word64OfBytesLE bs 920)
      bs (leBytes128 (word128OfBytesLE bs 888) ++ leBytes128 (word128OfBytesLE bs 904))
      (List.take 376 (List.drop 512 bs))
      (leBytes128 (word128OfBytesLE bs 488)) 8 = bs := by
  unfold epilogueSliceBytes epilogueStateBytes
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs, List.append_assoc]
  rw [slice_append_contig bs rfl (by omega)]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs rfl (by omega)]
  simp only [List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 928)]

/-! ## 7. Direct-Offset SSA-Store Cell Rejoiners & Optional-Free Drop Macros -/

theorem ptsTo_join_take_drop (base : BitVec 64) (bs : List (BitVec 8)) {n m : Nat}
    (h : n + m ≤ bs.length) (h64 : n + m ≤ 2 ^ 64 := by omega) :
    (ptsTo base .full (bs.take n) ∗
      ptsTo (base + BitVec.ofNat 64 n) .full ((bs.drop n).take m)) =
      ptsTo base .full (bs.take (n + m)) := by
  have h1 := ptsTo_append (addr := base) (dq := .full)
    (bs1 := bs.take n) (bs2 := (bs.drop n).take m) (by simp; omega)
  have hlen : (bs.take n).length = n := by simp; omega
  have h0 : bs.take n = (bs.drop 0).take n := rfl
  rw [hlen, h0, slice_append_contig bs (by omega) (by omega), List.drop_zero] at h1
  exact h1.symm

theorem ptsTo_join_cells448_lo (base : BitVec 64) (bs : List (BitVec 8)) (h : 192 ≤ bs.length) :
    (ptsToU64 base .full (word64OfBytesLE bs 0) ∗
      ptsToU64 (base + 8#64) .full (word64OfBytesLE bs 8) ∗
      ptsToU64 (base + 16#64) .full (word64OfBytesLE bs 16) ∗
      ptsToU64 (base + 24#64) .full (word64OfBytesLE bs 24) ∗
      ptsTo (base + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
      ptsToU64 (base + 48#64) .full (word64OfBytesLE bs 48) ∗
      ptsTo (base + 56#64) .full (leBytes128 (word128OfBytesLE bs 56)) ∗
      ptsToU64 (base + 72#64) .full (word64OfBytesLE bs 72) ∗
      ptsTo (base + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
      ptsToU64 (base + 96#64) .full (word64OfBytesLE bs 96) ∗
      ptsTo (base + 104#64) .full (leBytes128 (word128OfBytesLE bs 104)) ∗
      ptsToU64 (base + 120#64) .full (word64OfBytesLE bs 120) ∗
      ptsTo (base + 128#64) .full (leBytes128 (word128OfBytesLE bs 128)) ∗
      ptsTo (base + 144#64) .full (leBytes128 (word128OfBytesLE bs 144)) ∗
      ptsTo (base + 160#64) .full (leBytes128 (word128OfBytesLE bs 160)) ∗
      ptsTo (base + 176#64) .full (leBytes128 (word128OfBytesLE bs 176))) =
      ptsTo base .full (bs.take 192) := by
  rw [ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u64 base _ (by decide) (by simp)]
  have h0 : ∀ (w : BitVec 64) (tl : List (BitVec 8)), tl.length = 184 →
      (ptsToU64 base .full w ∗ ptsTo (base + 8#64) .full tl) =
        ptsTo base .full (leBytes64 w ++ tl) := fun w tl htl => by
    simpa only [BitVec.add_zero] using
      ptsTo_join_u64 base (o1 := 0#64) (o2 := 8#64) (bs := tl) w (by decide) (by omega)
  rw [h0 _ _ (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega), List.drop_zero]

theorem ptsTo_join_cells448_hi (base : BitVec 64) (bs : List (BitVec 8)) (h : 448 ≤ bs.length) :
    (ptsTo (base + 192#64) .full (leBytes128 (word128OfBytesLE bs 192)) ∗
      ptsTo (base + 208#64) .full (leBytes128 (word128OfBytesLE bs 208)) ∗
      ptsTo (base + 224#64) .full (leBytes128 (word128OfBytesLE bs 224)) ∗
      ptsTo (base + 240#64) .full (leBytes128 (word128OfBytesLE bs 240)) ∗
      ptsTo (base + 256#64) .full (leBytes128 (word128OfBytesLE bs 256)) ∗
      ptsTo (base + 272#64) .full (leBytes128 (word128OfBytesLE bs 272)) ∗
      ptsTo (base + 288#64) .full (leBytes128 (word128OfBytesLE bs 288)) ∗
      ptsTo (base + 304#64) .full (leBytes128 (word128OfBytesLE bs 304)) ∗
      ptsTo (base + 320#64) .full (leBytes128 (word128OfBytesLE bs 320)) ∗
      ptsTo (base + 336#64) .full (leBytes128 (word128OfBytesLE bs 336)) ∗
      ptsTo (base + 352#64) .full (leBytes128 (word128OfBytesLE bs 352)) ∗
      ptsTo (base + 368#64) .full (leBytes128 (word128OfBytesLE bs 368)) ∗
      ptsTo (base + 384#64) .full (leBytes128 (word128OfBytesLE bs 384)) ∗
      ptsTo (base + 400#64) .full (leBytes128 (word128OfBytesLE bs 400)) ∗
      ptsTo (base + 416#64) .full (leBytes128 (word128OfBytesLE bs 416)) ∗
      ptsTo (base + 432#64) .full (leBytes128 (word128OfBytesLE bs 432))) =
      ptsTo (base + 192#64) .full ((bs.drop 192).take 256) := by
  repeat rw [ptsTo_join_u128 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

theorem ptsTo_join_cells48_tail (base : BitVec 64) (bs : List (BitVec 8)) (h : 496 ≤ bs.length) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE bs 448) ∗
      ptsToU64 (base + 456#64) .full (word64OfBytesLE bs 456) ∗
      ptsToU64 (base + 464#64) .full (word64OfBytesLE bs 464) ∗
      ptsToU64 (base + 472#64) .full (word64OfBytesLE bs 472) ∗
      ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE bs 480))) =
      ptsTo (base + 448#64) .full ((bs.drop 448).take 48) := by
  repeat rw [ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

theorem ptsTo_join_cells72_tail (base : BitVec 64) (bs : List (BitVec 8)) (h : 520 ≤ bs.length) :
    (ptsToU64 (base + 448#64) .full (word64OfBytesLE bs 448) ∗
      ptsToU64 (base + 456#64) .full (word64OfBytesLE bs 456) ∗
      ptsToU64 (base + 464#64) .full (word64OfBytesLE bs 464) ∗
      ptsToU64 (base + 472#64) .full (word64OfBytesLE bs 472) ∗
      ptsTo (base + 480#64) .full (leBytes128 (word128OfBytesLE bs 480)) ∗
      ptsToU64 (base + 496#64) .full (word64OfBytesLE bs 496) ∗
      ptsTo (base + 504#64) .full (leBytes128 (word128OfBytesLE bs 504))) =
      ptsTo (base + 448#64) .full ((bs.drop 448).take 72) := by
  rw [ptsTo_join_u64 base _ (by decide) (by simp),
      ptsTo_join_u128 base _ (by decide) (by simp)]
  repeat rw [ptsTo_join_u64 base _ (by decide) (by simp)]
  simp (discharger := omega) only [leBytes64_word64OfBytesLE_eq_take_drop bs,
    leBytes128_word128OfBytesLE_eq_readSlice bs]
  repeat rw [slice_cons_right bs (by omega) (by omega)]
  rw [slice_append_contig bs (by omega) (by omega)]

/-! ## 8. V5 Tactic Macros for `States::recv` Arms -/

theorem ptsTo_leBytes64_eq_u64 (a : BitVec 64) (dq : Dfrac) (w : BitVec 64) :
    ptsTo a dq (AsmCore.leBytes64 w) = ptsToU64 a dq w := rfl

theorem ptsTo_bupd_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen
  exact AtomSep.IPM.ptsTo_to_uninit addr bs

theorem ptsToU64_bupd_uninit (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  ptsTo_bupd_uninit_len (by simp)

theorem bupd_elim_3_left {A1 A2 A3 B1 B2 B3 R Q : SepProp}
    (h1 : A1 ⊢ |==> B1) (h2 : A2 ⊢ |==> B2) (h3 : A3 ⊢ |==> B3)
    (h : (B1 ∗ B2 ∗ B3 ∗ R) ⊢ |==> Q) :
    (A1 ∗ A2 ∗ A3 ∗ R) ⊢ |==> Q := by
  have h123 : (A1 ∗ A2 ∗ A3) ⊢ |==> (B1 ∗ B2 ∗ B3) :=
    Entails.trans (sepConj_mono h1 (Entails.trans (sepConj_mono h2 h3) (AtomSep.bupd_sepConj B2 B3)))
      (AtomSep.bupd_sepConj B1 (B2 ∗ B3))
  have h0 : ((A1 ∗ A2 ∗ A3) ∗ R) ⊢ |==> Q :=
    Entails.trans (sepConj_mono_left R h123)
      (Entails.trans (AtomSep.bupd_frame_r (B1 ∗ B2 ∗ B3) R)
        (Entails.trans (bupd_mono (Entails.trans (by sep_perm) h))
          (Entails.of_eq (AtomSep.bupd_trans Q))))
  exact Entails.trans (by sep_perm) h0

/-- Lift a V5 `wpFnTerm` proof on `l2 := L2.raiseFn .erased (statesRecvPatchFn l1) {}`
to `AbiCallOk` on `statesRecvAtom`. -/
macro "v5_statesRecv_lift " deps:term "," contracts:term "," hctx:term "," hpl:term ","
    ccTable:term "," hints:term "," l1:term "," l2:term "," atomOk:term : tactic =>
  `(tactic|
    refine LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecv_lift_abi
      $deps $contracts $ccTable $hints $l1 $l2 $hctx $hpl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
      $atomOk
      (by decide +kernel)
      rfl rfl
      (ProofLib.V4.L2.raiseFn_meta .erased
        (LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvPatchFn $l1) {}).2.2
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel)
      _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_)

/-- Step entry `blk 0` (stack probe + jump-table `w16` load + target-PC assert + `Term.switch`),
leaving `ab 0` split into `ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088` on LHS
while preserving `ptsToUninit (ab 0) 4096` untouched in the postcondition. -/
macro "v5_statesRecv_dispatch " ab:term : tactic =>
  `(tactic| (
    have _hjt_len := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.statesRecvJtAtom_bytes_len
    sep_rw [LibsignalBinary.Proofs.Spqr.RelocOwn.ptsToUninit_split2 ($ab 0) 8 4088 rfl (by omega)]
    prog_enter
    prog_steps
    refine LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.wpTerm_switch_v5 rfl ?_
    simp only [ProofLib.V4.Tactics.val_encodeLE_w64,
      LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]))

/-- Open `LogFilterOff pl dqLog logVal` and introduce `hlog_le : logVal.toNat ≤ 1`. -/
macro "v5_open_log_filter " pl:term "," dqLog:term "," logVal:term "," hlog_le:ident : tactic =>
  `(tactic| (
    sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.logFilterOff_open $pl $dqLog $logVal]
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜($logVal).toNat ≤ 1⌝ ∗ _)
      (AtomSep.pure_sepConj_elim_left fun $hlog_le => ?_)))

/-- Split `ab 0 + 464` (464 B) and materialize the 5 epilogue scratch slots
(`464, 480, 512, 528, 912` in V5 `+32` layout). -/
macro "v5_prep_epilogue464 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident "," b880:ident "," hb880:ident : tactic =>
  `(tactic| (
    prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8, 16]
    prog_materialize ($ab 0 + 464#64)
    intro $b432 $hb432
    prog_materialize ($ab 0 + 480#64)
    intro $b448 $hb448
    prog_materialize ($ab 0 + 512#64)
    intro $b480 $hb480
    prog_materialize ($ab 0 + 528#64)
    intro $b496 $hb496
    prog_materialize ($ab 0 + 912#64)
    intro $b880 $hb880
    sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) $b480 $hb480]))

/-- Split `ab 0 + 464` (448 B) and materialize 4 scratch slots (`464, 480, 512, 528`; `912` live). -/
macro "v5_prep_epilogue448 " ab:term "," b432:ident "," hb432:ident ","
    b448:ident "," hb448:ident "," b480:ident "," hb480:ident ","
    b496:ident "," hb496:ident : tactic =>
  `(tactic| (
    prog_alloca_split ($ab 0 + 464#64) into [16, 32, 8, 8, 376, 8]
    prog_materialize ($ab 0 + 464#64)
    intro $b432 $hb432
    prog_materialize ($ab 0 + 480#64)
    intro $b448 $hb448
    prog_materialize ($ab 0 + 512#64)
    intro $b480 $hb480
    prog_materialize ($ab 0 + 528#64)
    intro $b496 $hb496
    sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_bytes8_eq_u64 ($ab 0 + 512#64) $b480 $hb480]))

/-- Shared V5 proof body for epilogue `blk 174 → blk 175 → Term.ret []`.
Expects a goal of the form `StatesRecvReaches fn ccTable deps contracts ab outPtr selfPtr st res
msgFull extraPost physAvail slotsAvail 174 (epilogue174Args ...) (epilogue174PreFlex ab outPtr ...)`
with `hab`, `hout_bnd`, `hb432`, `hb448`, `hb496`, `hb880`, `hpa`, `hsa`, `hpack`, `habLo`, `habHi`,
`hself` in context (where `habLo : abLo ⊢ |==> ptsToUninit (ab 0) 432`,
`habHi : abHi ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168`,
`hself : selfFrame ⊢ |==> ptsToUninit selfPtr 928`). -/
macro "v5_prove_epilogue_174 " hab:term "," outPtr:term "," ab:term "," b432:term "," b448:term ","
    b496:term "," b880:term "," hb432:term "," hb448:term "," hb496:term ","
    hb880:term "," physAfter:term "," slotsAfter:term "," hpa:term "," hsa:term "," hpack:term ","
    habLo:term "," habHi:term "," hself:term : tactic =>
  `(tactic| (
    dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.StatesRecvReaches,
      LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.epilogue174Pre,
      LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.epilogue174PreFlex,
      LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.epilogue174Args]
    prog_alloca_split $outPtr into
      [8, 8, 8, 8, 8,
       16, 8, 16, 8, 16, 8, 16, 8,
       16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
       8, 8, 8, 8, 16, 8,
       376, 16, 16, 8, 8, 8, 16]
    prog_enter
    prog_steps
    apply LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.wpOps_call_v5_1_args
      (nArgs := 3) (abi := VerifiedLibraries.MuslRust.memcpyUninitSpec .full $b496)
      (xs := [$outPtr + 0x200#64, $ab 0 + 528#64, 376#64])
      (Q := AtomSep.ptsToUninit ($outPtr + 0x200#64) 376 ∗ AtomSep.ptsTo ($ab 0 + 528#64) .full $b496)
    · exact ⟨.full, $b496, rfl⟩
    · rfl
    · rfl
    · dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec,
        LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
        List.getD_cons_zero, List.getD_cons_succ]
      exact AtomSep.pure_sepConj_intro_left
        ⟨$hb496,
         LibsignalBinary.Proofs.Spqr.RelocOwn.add_ofNat_bound (ptr := $outPtr) (n1 := 0x200) (n2 := 376) (by omega),
         LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.hab_ab_bnd $hab 528 376 (by omega)⟩
        AtomSep.Entails.rfl
    · sep_frame; exact AtomSep.Entails.rfl
    · intro _rv
      dsimp only [VerifiedLibraries.MuslRust.memcpyUninitSpec,
        LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.regsOfGprList,
        List.getD_cons_zero, List.getD_cons_succ]
      sep_rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
        ($ab 0 + 480#64) .full $b448 16 (by omega) (by omega)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have _hb448_lo_len : (($b448).take 16).length = 16 := by simp [$hb448:term]
      have _hb448_hi_len : (($b448).drop 16).length = 16 := by simp [$hb448:term]
      prog_steps
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.statesRecvIrPost,
        ProofLib.V4.envGetList, ProofLib.V4.envGet]
      have _h448_0 :
          ProofLib.V4.Val.encodeLE .w128
            (ProofLib.V4.Val.decodeLE .w128 (List.take 16 (List.drop 0 (($b448).take 16)))) =
          ($b448).take 16 := by
        rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [$hb448:term]), List.drop_zero,
          List.take_of_length_le (by simp [$hb448:term])]
      have _h448_16 :
          ProofLib.V4.Val.encodeLE .w128
            (ProofLib.V4.Val.decodeLE .w128 (List.take 16 (List.drop 0 (($b448).drop 16)))) =
          ($b448).drop 16 := by
        rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [$hb448:term]), List.drop_zero,
          List.take_of_length_le (by simp [$hb448:term])]
      have _h880_0 :
          ProofLib.V4.Val.encodeLE .w128
            (ProofLib.V4.Val.decodeLE .w128 (List.take 16 (List.drop 0 $b880))) = $b880 := by
        rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [$hb880:term]), List.drop_zero,
          List.take_of_length_le (by omega)]
      have _h432_0 :
          ProofLib.V4.Val.encodeLE .w128
            (ProofLib.V4.Val.decodeLE .w128 (List.take 16 (List.drop 0 $b432))) = $b432 := by
        rw [ProofLib.V4.Val.encodeLE_decodeLE .w128 (by simp [$hb432:term]), List.drop_zero,
          List.take_of_length_le (by omega)]
      have _h448_join :
          (AtomSep.ptsTo ($outPtr + 0x378#64) .full (($b448).take 16) ∗
           AtomSep.ptsTo ($outPtr + 0x388#64) .full (($b448).drop 16)) =
          AtomSep.ptsTo ($outPtr + 0x378#64) .full $b448 := by
        have _h := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
          ($outPtr + 0x378#64) .full $b448 16 (by omega) (by omega)
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at _h
        exact _h.symm
      simp only [ProofLib.V4.MemW.bytes, _h448_0, _h448_16, _h880_0, _h432_0,
        ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128,
        LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.ptsTo_leBytes64_eq_u64]
      sep_rw [_h448_join]
      have _hep := LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.epilogueOut_to_raw $outPtr
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ $b432 $b448 $b496 $b880 $hb432 $hb448 $hb496 $hb880
      dsimp only [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.EpilogueOut] at _hep
      sep_rw [_hep]
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜_rv = $outPtr + 512#64⌝ ∗ _)
        (AtomSep.pure_sepConj_elim_left fun _ => ?_)
      refine AtomSep.Entails.trans (by sep_perm : _ ⊢ (_ ∗ _ ∗ _ ∗ _))
        (LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3.bupd_elim_3_left $habLo $habHi $hself ?_)
      prog_alloca_reclaim
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ $physAfter)
      refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ $slotsAfter)
      refine AtomSep.pure_sepConj_intro_left ⟨$hpa, $hsa⟩ ?_
      sep_rw [$hpack:term]
      sep_cancel))

/-- Extract a discarded subslice from a larger discarded byte array (for jump-table loads). -/
theorem ptsTo_discarded_subslice (p : BitVec 64) (bs : List (BitVec 8)) (off n : Nat)
    (hle : off + n ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    ptsTo p .discarded bs ⊢
      ptsTo (p + BitVec.ofNat 64 off) .discarded ((bs.drop off).take n) := by
  rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq p .discarded bs off
    (by omega) h64]
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  rw [LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase.ptsTo_take_drop_eq
    (p + BitVec.ofNat 64 off) .discarded (bs.drop off) n (by simp; omega) (by simp; omega)]
  exact AtomSep.sepConj_elim_left _ _

/-- Normalize V4 `Val.decodeLE .w64` of an 8-byte slice to `word64OfBytesLE`. -/
theorem val_decodeLE_w64_slice (bs : List (BitVec 8)) (k : Nat) :
    Val.decodeLE .w64 (List.take 8 (List.drop k bs)) = .int .w64 (word64OfBytesLE bs k) :=
  congrArg (Val.int .w64) (word64OfBytesLE_readSlice bs k)

/-- Normalize V4 `Val.decodeLE .w128` of a 16-byte slice to `word128OfBytesLE`. -/
theorem val_decodeLE_w128_slice (bs : List (BitVec 8)) (k : Nat) (h : k + 16 ≤ bs.length) :
    Val.decodeLE .w128 (List.take 16 (List.drop k bs)) = .v128 (word128OfBytesLE bs k) :=
  congrArg Val.v128 (word128OfBytesLE_readSlice bs k h)

/-- Peel leading 8-byte tag from a unified `leBytes64 tag ++ (bs ++ tail)` slice. -/
theorem take_drop_selfPrefix (tag : BitVec 64) (bs tail : List (BitVec 8)) (k n : Nat)
    (hk : 8 ≤ k) (hle : k - 8 + n ≤ bs.length) :
    List.take n (List.drop k (leBytes64 tag ++ (bs ++ tail))) = List.take n (List.drop (k - 8) bs) := by
  rw [List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]

/-- Extract the trailing 8-byte epoch from `leBytes64 tag ++ (bs ++ leBytes64 ep)`. -/
theorem take_drop_selfEpoch (tag ep : BitVec 64) (bs : List (BitVec 8)) (k : Nat)
    (hk : k = 8 + bs.length) :
    List.take 8 (List.drop k (leBytes64 tag ++ (bs ++ leBytes64 ep))) = leBytes64 ep := by
  subst hk
  rw [List.drop_append, AtomSep.Pure.leBytes64_length,
      List.drop_eq_nil_of_le (by simp), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append,
      List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append,
      Nat.sub_self, List.drop_zero,
      List.take_of_length_le (by simp)]

/-- Destructure an `Op.undef` value of type `.int .w64`. -/
theorem val_eq_64 {v : Val} (hv : v.ty = .int .w64) : ∃ x : BitVec 64, v = .int .w64 x := by
  cases v with
  | int w x => cases w <;> first | exact ⟨x, rfl⟩ | cases hv
  | v128 _ | bool _ => cases hv

/-- Destructure an `Op.undef` value of type `.v128`. -/
theorem val_eq_128 {v : Val} (hv : v.ty = .v128) : ∃ x : BitVec 128, v = .v128 x := by
  cases v with
  | v128 x => exact ⟨x, rfl⟩
  | int _ _ | bool _ => cases hv

/-- Reclaim stack-probe slot `ab 0..8` + `ab 0+8..432` back to `ptsToUninit (ab 0) 432`. -/
theorem reclaim_ab_probe_432 (ab : AllocaId → BitVec 64) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 424) ⊢
      |==> ptsToUninit (ab 0) 432 :=
  Entails.trans (sepConj_mono_left _ (ptsToU64_bupd_uninit (ab 0) 0#64))
    (Entails.trans (AtomSep.bupd_frame_r _ _)
      (bupd_mono (Entails.of_eq (ptsToUninit_split2 (ab 0) 8 424 (by omega)).symm)))

/-- Reclaim unified `ptsTo selfPtr .full selfBs ∗ ptsTo (selfPtr + off) .full tail` to `928`. -/
theorem reclaim_self_unified (selfPtr : BitVec 64) (selfBs tail : List (BitVec 8)) (n m : Nat)
    (h1 : selfBs.length = n) (h2 : tail.length = m) (hsum : n + m = 928) :
    (ptsTo selfPtr .full selfBs ∗ ptsTo (selfPtr + BitVec.ofNat 64 n) .full tail) ⊢
      |==> ptsToUninit selfPtr 928 := by
  refine Entails.trans (sepConj_mono (ptsTo_bupd_uninit_len h1) (ptsTo_bupd_uninit_len h2))
    (Entails.trans (AtomSep.bupd_sepConj _ _) (bupd_mono ?_))
  have h := ptsToUninit_split2 selfPtr n m (by omega)
  rw [hsum] at h
  exact Entails.of_eq h.symm

/-- Reclaim `ptsToU64 selfPtr .full tag ∗ ptsToUninit (selfPtr + 8) sz ∗ ptsTo (selfPtr + (8+sz)) .full tail` to `928`. -/
theorem reclaim_self_after_drop (selfPtr tag : BitVec 64) (sz tailLen : Nat) (tail : List (BitVec 8))
    (htail : tail.length = tailLen) (hsum : 8 + sz + tailLen = 928) :
    (ptsToU64 selfPtr .full tag ∗ ptsToUninit (selfPtr + 8#64) sz ∗
      ptsTo (selfPtr + BitVec.ofNat 64 (8 + sz)) .full tail) ⊢
      |==> ptsToUninit selfPtr 928 := by
  have h1 := ptsToU64_bupd_uninit selfPtr tag
  have h2 := ptsTo_bupd_uninit_len (addr := selfPtr + BitVec.ofNat 64 (8 + sz)) htail
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 selfPtr .full tag ∗ ptsTo (selfPtr + BitVec.ofNat 64 (8 + sz)) .full tail) ∗
      ptsToUninit (selfPtr + 8#64) sz) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono h1 h2)
    (AtomSep.bupd_sepConj _ _))) (Entails.trans (AtomSep.bupd_frame_r _ _) (bupd_mono ?_))
  have h3 := ptsToUninit_split2 (selfPtr + 8#64) sz tailLen (by omega)
  have h4 := ptsToUninit_split2 selfPtr 8 (sz + tailLen) (by omega)
  have hsum2 : 8 + (sz + tailLen) = 928 := by omega
  rw [hsum2] at h4
  have hadd : selfPtr + 8#64 + BitVec.ofNat 64 sz = selfPtr + BitVec.ofNat 64 (8 + sz) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hadd] at h3
  exact Entails.trans (by sep_perm : _ ⊢
    ptsToUninit selfPtr 8 ∗
      (ptsToUninit (selfPtr + 8#64) sz ∗ ptsToUninit (selfPtr + BitVec.ofNat 64 (8 + sz)) tailLen))
    (Entails.trans (sepConj_mono_right _ (Entails.of_eq h3.symm)) (Entails.of_eq h4.symm))

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
