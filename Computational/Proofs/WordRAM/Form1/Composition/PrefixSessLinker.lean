/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import PrefixSessMPrimLinker, CompiledHaltedPrefixForNative, SessLeafMPrimBoundB, SessionPrefixChainInLeafClasses appear in public theorems
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.NativePhaseReloc

/-!
# Bank-`3` Native Two-Stage `prefixRed` Linker (`PrefixSessLinker`, SC6)

Untrusted, proofs only (`Computational/Proofs/`). Proves `prefixSessMPrimLinker_holds :
PrefixSessMPrimLinker D_comp S ℓ` unconditionally (with zero `Cli` imports, shared 1:1 between
Lemma 3 `ModelSecureAbstract` and the Main CLI `CliPqxdhElfSecureAbstract`), and assembles
`sessLeafMPrimBoundB_holds` directly from `CompiledHaltedPrefixForNative` and `hSessFam`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRangeCodec RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum
  decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase instBitCodecAddOracleSigma
  instBitCodecBitVec instBitCodecIdentityKey instBitCodecList instBitCodecOption instBitCodecProd
  instBitCodecPublicKey instBitCodecSingleOracleSigma instBitCodecSum instBitCodecVector natToBits
  ramCanonQueriesWhere ramInstrPreCost ramLinkFactor ramLoad ramProgramBits ramQueryPreOK
  ramRunHaltsAt ramRunPhase ramRunWithin ramStep ramStepWithin restrictAnsAt specAnsAt supportAnsAt
  unpackWords wordsFor)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery KeyIndResponse Primitives
  QueryBudget Setup primImpl)
open _root_.SignalPqxdh.NativeCodecs (enc instBitCodecKeyIndQuery instBitCodecKeyIndResponse)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (BHDRCtlQuery Bytes SessAdv bhClassifyTarget bhE2ECostBudget
  bhE2ECostBudgetMin
  bhE2ECostBudgetByKindN bhIdKeyOf bhKindCounts bhQueryKind configRefuseEarlyBobCorr
  paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG SessionRAMFamily
  lawful_sessG_domain modelRAMTime modelRAMTimeByKind modelWireMin prefixStage1 prefixStage2
  prefixWire sessionWireMin)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA SessionGroupAndKemOK
  modelAddrBudget modelAdvKMPrimCap modelTimeKi mprimAnsBudget sessionAnsSlack sessionGameAnsBound
  sessionIOBound simMPrimAdv)
open _root_.SessionPrim (sessPrimImpl)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.MainSecurity.BitCodecProofs (drop_append_of_eq_length
  take_append_of_eq_length)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (AnswersFitAt mprim_shortAnsAt
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  BhMPrimOrGameRAMWithin bhAnsBudgetBit0 bhAnsBudgetBit0_le_sessionGameAnsBound
  bhAnsBudgetTight bhAnsBudgetTight_le_bit0 deqOnAnsPred eqOnAnsPred
  modelRAMWidthOK_comp_nIO_of_addrBudget restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  isQueryBoundP_eval2_reSampR2_iff support_stageOne_reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest PrefixSessMPrimLinker PrefixSessMPrimRAMWithin RAMPhaseHaltsStepAtTimed
  RAMStage1ChainHaltsOrAbortByKind RAMStage1ChainHonestRespPred SessHonestAns SessLeafMPrimBoundB
  SessionPrefixChainInLeafClasses deq_bind_of_joint modelSessChalPreds ramRunHaltsStepAtTimed
  sessLeafMPrimBoundB_of_components)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHaltedHonestAns_holds gameRTrackHalted_deq_of_honestBound
   prefixStage_runTrack_deq_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded isGameKind
  isQueryBoundP_add_of_or isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (unpackWords_getElem unpackWords_length)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes WFits advCoin)

/-! ## §1. `PrefixCtx` & `BhG` Codecs, Bit-Masks, `isQueryBoundP_of_deqS_advCoin`, and `B_cap` -/

section CodecsMasksAndCapping

private theorem encode_publicKey_length (pk : PublicKey) : (BitCodec.encode pk).length = 256 := by
  rcases pk with ⟨⟨l, hl⟩⟩; change (l.flatMap BitCodec.encode).length = 256
  have hAux : ∀ xs : List (BitVec 8), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons _ _ ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
        change (List.ofFn _).length + _ = _; rw [List.length_ofFn]; omega
  rw [hAux l, hl]

public theorem encode_prefixCtx_length (ctx : PrefixCtx) : (BitCodec.encode ctx).length = 768 := by
  rcases ctx with ⟨idA, idB, s⟩
  change (BitCodec.encode idA.publicKey ++ (BitCodec.encode idB.publicKey ++ BitCodec.encode s)).length = 768
  simp only [List.length_append, encode_publicKey_length]
  change 256 + (256 + (List.ofFn _).length) = 768; rw [List.length_ofFn]

private abbrev FixedDecode {α : Type} [BitCodec α] (n : ℕ) : Prop :=
  ∀ {bs rem : List Bool} {a : α}, BitCodec.decode bs = some (a, rem) →
    n ≤ bs.length ∧ rem = bs.drop n ∧ ∀ tail, BitCodec.decode (bs.take n ++ tail) = some (a, tail)

private theorem decodeBitVec_take (w : ℕ) : FixedDecode (α := BitVec w) w := by
  intro bs rem v h
  unfold BitCodec.decode instBitCodecBitVec at h ⊢; dsimp only at h ⊢
  split at h
  · simp at h
  · rename_i hlt; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨hv, rfl⟩
    have hle : w ≤ bs.length := Nat.le_of_not_lt hlt
    refine ⟨hle, rfl, fun tail => ?_⟩
    have hlenTake : (bs.take w).length = w := List.length_take_of_le hle
    have hNotLt : ¬ (bs.take w ++ tail).length < w := by rw [List.length_append, hlenTake]; omega
    simp only [hNotLt, ↓reduceIte, take_append_of_eq_length hlenTake, drop_append_of_eq_length hlenTake, hv]

private theorem decodeVector_bitVec8_take :
    ∀ (m : ℕ) {bs rem : List Bool} {v : List.Vector (BitVec 8) m},
      instBitCodecVector.decodeVector (α := BitVec 8) m bs = some (v, rem) →
      8 * m ≤ bs.length ∧ rem = bs.drop (8 * m) ∧
      ∀ tail : List Bool, instBitCodecVector.decodeVector (α := BitVec 8) m (bs.take (8 * m) ++ tail) = some (v, tail)
  | 0, _, _, _, h => by
      simp only [instBitCodecVector.decodeVector, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by omega, by simp, fun _ => by simp [instBitCodecVector.decodeVector]⟩
  | m + 1, bs, _, _, h => by
      simp only [instBitCodecVector.decodeVector] at h
      rcases hx : BitCodec.decode (α := BitVec 8) bs with _ | ⟨x, r1⟩
      · simp [hx] at h
      rw [hx] at h; dsimp only [Bind.bind, Option.bind] at h
      rcases hxs : instBitCodecVector.decodeVector (α := BitVec 8) m r1 with _ | ⟨xs, r2⟩
      · simp [hxs] at h
      rw [hxs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      obtain ⟨hlx, rfl, hTx⟩ := decodeBitVec_take 8 hx
      obtain ⟨hlxs, rfl, hTxs⟩ := decodeVector_bitVec8_take m hxs
      have hMul : 8 * (m + 1) = 8 + 8 * m := by omega
      refine ⟨by simp only [List.length_drop] at hlxs; omega, by rw [List.drop_drop, hMul, Nat.add_comm 8], fun tail => ?_⟩
      rw [show bs.take (8 * (m + 1)) ++ tail = bs.take 8 ++ ((bs.drop 8).take (8 * m) ++ tail) by rw [hMul, List.take_add, List.append_assoc]]
      simp only [instBitCodecVector.decodeVector, hTx _, Bind.bind, Option.bind, hTxs tail]

private theorem decode_publicKey_take : FixedDecode (α := PublicKey) 256 := by
  intro bs rem pk h
  change ((instBitCodecVector.decodeVector (α := BitVec 8) 32 bs).map fun (a, rest) => (PublicKey.mk a, rest)) = some (pk, rem) at h
  obtain ⟨⟨vec, r1⟩, hv, heq⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hle, hdrop, hT⟩ := decodeVector_bitVec8_take 32 hv
  refine ⟨hle, hdrop, fun tail => ?_⟩
  change ((instBitCodecVector.decodeVector (α := BitVec 8) 32 (bs.take (8 * 32) ++ tail)).map _) = _
  rw [hT tail]; rfl

private theorem decode_identityKey_take : FixedDecode (α := IdentityKey) 256 := by
  intro bs rem ik h
  unfold BitCodec.decode instBitCodecIdentityKey MainSecurity.BitCodec.via at h ⊢; dsimp only at h ⊢
  obtain ⟨⟨pk, r1⟩, hpk, heq⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
  obtain ⟨hle, hdrop, hT⟩ := decode_publicKey_take hpk
  exact ⟨hle, hdrop, fun tail => by rw [hT tail]; rfl⟩

private theorem decode_prod_take {α β : Type} [BitCodec α] [BitCodec β] {n m : ℕ}
    (hα : FixedDecode (α := α) n) (hβ : FixedDecode (α := β) m) : FixedDecode (α := α × β) (n + m) := by
  intro bs rem p h
  unfold BitCodec.decode instBitCodecProd at h ⊢; dsimp only at h ⊢
  rcases h1 : BitCodec.decode (α := α) bs with _ | ⟨a, r1⟩
  · simp [h1] at h
  rw [h1] at h; dsimp only [Bind.bind, Option.bind] at h
  rcases h2 : BitCodec.decode (α := β) r1 with _ | ⟨b, r2⟩
  · simp [h2] at h
  rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
  obtain ⟨hl1, rfl, hT1⟩ := hα h1; obtain ⟨hl2, rfl, hT2⟩ := hβ h2
  refine ⟨by simp only [List.length_drop] at hl2; omega, by rw [List.drop_drop], fun tail => ?_⟩
  rw [List.take_add, List.append_assoc, hT1]
  change (BitCodec.decode (α := β) (List.take m (List.drop n bs) ++ tail)).bind _ = _
  rw [hT2 tail]; rfl

public theorem decode_prefixCtx_take_768 {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    768 ≤ bs.length ∧ BitCodec.decode (α := PrefixCtx) (bs.take 768) = some (ctx, []) := by
  obtain ⟨hlen, _, hT⟩ := decode_prod_take decode_identityKey_take (decode_prod_take decode_identityKey_take (decodeBitVec_take 256)) h
  exact ⟨hlen, by simpa using hT []⟩

public theorem decodeOrDefault_prefixCtx_take_768 (ctx₀ : PrefixCtx) {bs rem : List Bool} {ctx : PrefixCtx}
    (h : BitCodec.decode (α := PrefixCtx) bs = some (ctx, rem)) :
    decodeOrDefault ctx₀ (bs.take 768) = ctx ∧ decodeOrDefault ctx₀ bs = ctx :=
  let ⟨_, hTake⟩ := decode_prefixCtx_take_768 h
  ⟨by simp [decodeOrDefault, hTake], by simp [decodeOrDefault, h]⟩

public theorem encode_bhSigma_eq (S : Setup) (ℓ : ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    BitCodec.encode (⟨gq, a⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) =
      BitCodec.encode gq ++ BitCodec.encode (α := (BhG S ℓ).Range gq) a := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rcases gq with (_ | _) | ⟨i, (((_ | _) | _) | _) | _⟩
  · rfl
  · rfl
  all_goals (simp only [BitCodec.encode, List.cons_append, List.append_assoc]; try rfl)

public theorem shortAnsAt_bh_iff (S : Setup) (ℓ : ℕ) (B : (BhG S ℓ).Domain → ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    ShortAnsAt (BhG S ℓ) B gq a ↔ (BitCodec.encode (α := (BhG S ℓ).Range gq) a).length ≤ B gq := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  unfold ShortAnsAt; rw [encode_bhSigma_eq S ℓ gq a, List.length_append]; omega

private theorem encode_option_pos {β : Type} [BitCodec β] (o : Option β) : 1 ≤ (BitCodec.encode o).length := by
  cases o <;> simp only [BitCodec.encode, List.length_cons] <;> omega

public theorem encode_bhRange_pos (S : Setup) (ℓ : ℕ)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    1 ≤ (BitCodec.encode (α := (BhG S ℓ).Range gq) a).length := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  · change 1 ≤ (instBitCodecKeyIndResponse.encode a).length
    have hNatPos : ∀ n : ℕ, 1 ≤ (enc n).length := fun n => by
      change 1 ≤ ((natToBits n).flatMap (fun b => [true, b]) ++ [false, false]).length
      rw [List.length_append]; simp
    have hApp : ∀ (n : ℕ) (xs : List Bool), 1 ≤ (enc n ++ xs).length := fun n xs => by
      rw [List.length_append]; have := hNatPos n; omega
    cases a <;> (unfold instBitCodecKeyIndResponse; dsimp only; (try simp only [List.append_assoc]); first | exact hNatPos _ | exact hApp _ _)
  all_goals exact encode_option_pos a

/-- Canonical `none` default on `SessG ℓ` satisfying `SessHonestAns ℓ`. -/
@[expose] public def sessNoneDflt (ℓ : ℕ) : (smq : (SessG ℓ).Domain) → (SessG ℓ).Range smq
  | .inl (.inl (.inl (.inl _))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

public theorem sessNoneDflt_honest (ℓ : ℕ) (smq : (SessG ℓ).Domain) :
    SessHonestAns ℓ smq (sessNoneDflt ℓ smq) := by
  rcases smq with (((_ | _) | _) | _) | _ <;> refine ⟨?_, ?_⟩
  any_goals (unfold ShortAnsAt sessNoneDflt; dsimp only [ModelSessLeafLink.sessHonestAnsBudget, BitCodec.encode, instBitCodecAddOracleSigma, instBitCodecSingleOracleSigma, instBitCodecProd, instBitCodecSum, instBitCodecOption]; simp only [List.length_cons, List.length_append, List.length_nil]; omega)
  · trivial
  · trivial
  · intro _ _ _ h; cases h
  · intro _ _ _ h; cases h
  · intro _ h; cases h

/-- Canonical short, word-well-formed default response on `BhG S ℓ`. -/
@[expose] public def bhDfltWF (S : Setup) (ℓ : ℕ) : (gq : (BhG S ℓ).Domain) → (BhG S ℓ).Range gq
  | .inl (.inl _) => KeyIndResponse.noneResp
  | .inl (.inr _) => none
  | .inr ⟨_, smq⟩ => sessNoneDflt ℓ smq

public theorem bhDfltWF_short_and_wf (w : ℕ) (S : Setup) (ℓ : ℕ) (gq : (BhG S ℓ).Domain) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) gq (bhDfltWF S ℓ gq) ∧ BhAnsWordWFSat w S ℓ gq (bhDfltWF S ℓ gq) := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  rw [shortAnsAt_bh_iff]
  rcases gq with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact ⟨by change (enc (0 : Nat)).length ≤ 2 ^ 17; simp [enc, BitCodec.encode, natToBits], trivial⟩
  · exact ⟨by change 1 ≤ 2 ^ 17; decide, fun _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, trivial⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, trivial⟩
  · exact ⟨by change 1 ≤ 8 * ℓ + 1024; omega, fun _ _ _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 8 * ℓ + 1024; omega, fun _ _ _ h => by cases h⟩
  · exact ⟨by change 1 ≤ 18 * ℓ + 2 ^ 26; omega, fun _ h => by cases h⟩

private theorem and_eq_iff_testBit_lt {w0 M V K : ℕ} (hM : M < 2 ^ K) (hV : V < 2 ^ K) :
    w0 &&& M = V ↔ ∀ i : Fin K, (w0.testBit i.val && M.testBit i.val) = V.testBit i.val := by
  refine ⟨by rintro rfl i; exact (Nat.testBit_and w0 M i.val).symm, fun h => Nat.eq_of_testBit_eq fun j => ?_⟩
  by_cases hj : j < K
  · rw [Nat.testBit_and]; exact h ⟨j, hj⟩
  · have hpow : 2 ^ K ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hM hpow), Nat.testBit_lt_two_pow (lt_of_lt_of_le hV hpow), Bool.and_false]

private theorem testBit_mem_of_unpackWords_eq {w : ℕ} {mem : ℕ → ℕ} {addr len i : ℕ}
    {bs : List Bool} (hbs : unpackWords w mem addr len = bs) (hiw : i < w) (hil : i < bs.length) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hlen : (unpackWords w mem addr len).length = len := unpackWords_length hw0 mem addr len
  have hil' : i < len := by rw [← hlen, hbs]; exact hil
  have hget : (unpackWords w mem addr len)[i]'(by rw [hlen]; exact hil') = bs[i] := by simp [hbs]
  rw [unpackWords_getElem hw0 mem addr len i hil', Nat.div_eq_of_lt hiw, Nat.add_zero, Nat.mod_eq_of_lt hiw] at hget
  exact hget

private theorem mask_iff_of_prefix_ne {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) {gq : (BhG S ℓ).Domain} (hbs : unpackWords w mem addr len = BitCodec.encode gq)
    (hne : bhQueryKind gq ≠ 1) {p rest : List Bool} (hEq : BitCodec.encode gq = p ++ rest)
    (idx : ℕ) (hidx : idx < 12) (hp : idx < p.length)
    (hdiff : (p[idx] && (4095 : ℕ).testBit idx) ≠ (860 : ℕ).testBit idx) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  refine ⟨fun h => False.elim ?_, fun h => absurd h hne⟩
  have ht := (and_eq_iff_testBit_lt (K := 12) (by decide) (by decide)).1 h ⟨idx, hidx⟩
  have hb : (mem addr).testBit idx = p[idx] := by
    have h1 := testBit_mem_of_unpackWords_eq (hbs.trans hEq) (i := idx) (by omega) (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hp] at h1
  rw [hb] at ht; exact hdiff ht

private theorem mask_iff_ki_tag_ne {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) {kq : KeyIndQuery S}
    (hbs : unpackWords w mem addr len = BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain))
    (hne : bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) ≠ 1)
    (tagBits rest : List Bool) (hEq : BitCodec.encode kq = tagBits ++ rest)
    (idx : ℕ) (hidx : idx < 12) (hp : idx < (false :: false :: tagBits).length)
    (hdiff : ((false :: false :: tagBits)[idx] && (4095 : ℕ).testBit idx) ≠ (860 : ℕ).testBit idx) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain) = 1 :=
  mask_iff_of_prefix_ne hw hbs hne (p := false :: false :: tagBits) (rest := rest)
    (by change false :: false :: BitCodec.encode kq = _; rw [hEq]; rfl) idx hidx hp hdiff

private theorem enc_nat_eq (n : ℕ) (bs : List Bool) (h : enc n = bs) :
    ∀ rest : List Bool, enc n ++ rest = bs ++ rest := fun _ => by rw [h]

/-- Exact `w ≥ 12` bit-mask classification of `bhQueryKind gq = 1` (`.inl (.inl (.roQuery _))`)
on any canonical `BhG S ℓ` query `BitCodec.encode gq` unpacked from `(addr, len)`. -/
public theorem bhQueryKind_mask_iff {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 12 ≤ w) (gq : (BhG S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    mem addr &&& 4095 = 860 ↔ bhQueryKind gq = 1 := by
  have h0 : enc (0 : Nat) = [false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h1 : enc (1 : Nat) = [true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h2 : enc (2 : Nat) = [true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h3 : enc (3 : Nat) = [true, true, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h4 : enc (4 : Nat) = [true, false, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h5 : enc (5 : Nat) = [true, true, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h6 : enc (6 : Nat) = [true, false, true, true, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h7 : enc (7 : Nat) = [true, true, true, true, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h8 : enc (8 : Nat) = [true, false, true, false, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h9 : enc (9 : Nat) = [true, true, true, false, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h10 : enc (10 : Nat) = [true, false, true, true, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h11 : enc (11 : Nat) = [true, true, true, true, true, false, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h12 : enc (12 : Nat) = [true, false, true, false, true, true, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  have h13 : enc (13 : Nat) = [true, true, true, false, true, true, true, true, false, false] := by simp [enc, BitCodec.encode, natToBits]
  rcases gq with (kq | ctl) | smq
  · cases kq with
    | initPrin _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ _ (enc_nat_eq 0 _ h0 _) 2 (by decide) (by decide) (by decide)
    | corruptIK _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ _ (enc_nat_eq 1 _ h1 _) 4 (by decide) (by decide) (by decide)
    | genSPK _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, false, true, true, false, false] _ (by change (enc 2 ++ _) ++ _ = _; rw [List.append_assoc, h2]) 6 (by decide) (by decide) (by decide)
    | genOPK _ _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, true, true, true, false, false] _ (by change ((enc 3 ++ _) ++ _) ++ _ = _; rw [List.append_assoc, List.append_assoc, h3]) 6 (by decide) (by decide) (by decide)
    | initiateOPK _ _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, false, true, false, true, true, false, false] _ (by change ((enc 4 ++ _) ++ _) ++ _ = _; rw [List.append_assoc, List.append_assoc, h4]) 8 (by decide) (by decide) (by decide)
    | initiateNoOPK _ _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, true, true, false, true, true, false, false] _ (by change ((enc 5 ++ _) ++ _) ++ _ = _; rw [List.append_assoc, List.append_assoc, h5]) 8 (by decide) (by decide) (by decide)
    | acceptOPK _ _ _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, false, true, true, true, true, false, false] _ (by change (((enc 6 ++ _) ++ _) ++ _) ++ _ = _; rw [List.append_assoc, List.append_assoc, List.append_assoc, h6]) 8 (by decide) (by decide) (by decide)
    | acceptNoOPK _ _ _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, true, true, true, true, true, false, false] _ (by change (((enc 7 ++ _) ++ _) ++ _) ++ _ = _; rw [List.append_assoc, List.append_assoc, List.append_assoc, h7]) 8 (by decide) (by decide) (by decide)
    | testSession _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ _ (enc_nat_eq 8 _ h8 _) 3 (by decide) (by decide) (by decide)
    | roQuery s =>
        refine ⟨fun _ => rfl, fun _ => (and_eq_iff_testBit_lt (K := 12) (by decide) (by decide)).2 fun ⟨idx, hidx⟩ => ?_⟩
        let p9 : List Bool := [false, false, true, true, true, false, true, false, true, true, false, false]
        have hEq : BitCodec.encode (Sum.inl (Sum.inl (KeyIndQuery.roQuery s)) : (BhG S ℓ).Domain) = p9 ++ enc s := by
          change false :: false :: (enc (9 : Nat) ++ enc s) = _; rw [h9]; rfl
        have hb : (mem addr).testBit idx = p9[idx] := by
          have h1 := testBit_mem_of_unpackWords_eq (hbs.trans hEq) (i := idx) (by omega) (by rw [List.length_append]; change idx < 12 + _; omega)
          rwa [List.getElem_append_left (by exact hidx)] at h1
        rw [hb]; clear hb hEq hbs; revert idx hidx; decide
    | revealDhSecrets => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ [] (by change enc (10 : Nat) = _; rw [h10, List.append_nil]) 3 (by decide) (by decide) (by decide)
    | revealSessionKey _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ _ (enc_nat_eq 11 _ h11 _) 5 (by decide) (by decide) (by decide)
    | registerKey _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) _ _ (enc_nat_eq 12 _ h12 _) 3 (by decide) (by decide) (by decide)
    | revealSpkSk _ _ => exact mask_iff_ki_tag_ne hw hbs (by simp [bhQueryKind]) [true, true, true, false, true, true, true, true, false, false] _ (by change (enc 13 ++ _) ++ _ = _; rw [List.append_assoc, h13]) 7 (by decide) (by decide) (by decide)
  · exact mask_iff_of_prefix_ne hw hbs (by simp [bhQueryKind]) (p := [false, true]) (rest := BitCodec.encode ctl) rfl 1 (by decide) (by decide) (by decide)
  · exact mask_iff_of_prefix_ne hw hbs (by simp [bhQueryKind]) (p := [true]) (rest := BitCodec.encode smq) rfl 0 (by decide) (by decide) (by decide)

/-- Exact bit-0 classification of `bhAnsBudgetBit0 S ℓ gq`:
`(mem addr &&& 1 = 0) ↔ gq matches .inl _`, so `bhAnsBudgetBit0 S ℓ gq` is
`if mem addr &&& 1 = 0 then 2 ^ 17 else 18 * ℓ + 2 ^ 26`. -/
public theorem bhAnsBudgetBit0_eq_of_unpack {S : Setup} {ℓ w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 1 ≤ w) (gq : (BhG S ℓ).Domain)
    (hbs : unpackWords w mem addr len = BitCodec.encode gq) :
    bhAnsBudgetBit0 S ℓ gq = if mem addr &&& 1 = 0 then 2 ^ 17 else 18 * ℓ + 2 ^ 26 := by
  have bit0_and : ∀ b : Bool, (mem addr).testBit 0 = b → (mem addr &&& 1 = 0 ↔ b = false) := fun b hb => by
    rw [Nat.and_one_is_mod, Nat.testBit_zero] at *; cases b <;> simp at hb ⊢ <;> omega
  rcases gq with (kq | ctl) | smq
  · have h0 := (bit0_and false (testBit_mem_of_unpackWords_eq (hbs.trans rfl) hw (by change 0 < (false :: false :: BitCodec.encode kq).length; simp))).2 rfl
    simp only [h0, ↓reduceIte]; rfl
  · have h0 := (bit0_and false (testBit_mem_of_unpackWords_eq (hbs.trans rfl) hw (by change 0 < (false :: true :: BitCodec.encode ctl).length; simp))).2 rfl
    simp only [h0, ↓reduceIte]; rfl
  · have h1 : mem addr &&& 1 ≠ 0 := by
      have := (bit0_and true (testBit_mem_of_unpackWords_eq (hbs.trans rfl) hw (by change 0 < (true :: BitCodec.encode smq).length; simp))).1
      exact fun h => Bool.noConfusion (this h)
    simp only [h1, ↓reduceIte]; rfl

/-! ### 1C. `isQueryBoundP_of_deqS_advCoin` & `isQueryBoundP_restrictAnsPred_of_deqOnAnsPred` -/

private noncomputable def scriptedImpl {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q))
    (p : (unifSpec + W').Domain → Prop) [DecidablePred p] :
    QueryImpl (unifSpec + W') (StateT (List (Σ q : W'.Domain, W'.Range q) × ℕ) ProbComp)
  | .inl u => liftM (query (spec := unifSpec) u : ProbComp (Fin (u + 1)))
  | .inr q => fun ⟨scr, cnt⟩ =>
      let cnt' := cnt + if p (.inr q) then 1 else 0
      letI := Classical.decEq W'.Domain
      match scr with
      | [] => pure (Classical.choice (hNE q), ([], cnt'))
      | ⟨q', a'⟩ :: rest =>
          if h : q' = q then pure (h ▸ a', (rest, cnt'))
          else pure (Classical.choice (hNE q), (rest, cnt'))

@[expose] public def liftPred {ι : Type} {spec : OracleSpec ι} (pred : spec.Domain → Bool) :
    (unifSpec + spec).Domain → Bool
  | .inl _ => false
  | .inr q => pred q

@[simp] public theorem liftPred_inl {ι : Type} {spec : OracleSpec ι} (pred : spec.Domain → Bool) (u : ℕ) :
    liftPred pred (.inl u) = false := rfl

@[simp] public theorem liftPred_inr {ι : Type} {spec : OracleSpec ι} (pred : spec.Domain → Bool) (q : spec.Domain) :
    liftPred pred (.inr q) = pred q := rfl

private theorem simulateQ_run_bind_support {ι σ α β : Type} {T : OracleSpec ι}
    (impl : QueryImpl T (StateT σ ProbComp)) (m : OracleComp T α) (f : α → OracleComp T β) (s : σ) (z : β × σ) :
    z ∈ support ((simulateQ impl (m >>= f)).run s) ↔
      ∃ p ∈ support ((simulateQ impl m).run s), z ∈ support ((simulateQ impl (f p.1)).run p.2) := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]

private theorem scriptedImpl_step_support {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q)) (p : (unifSpec + W').Domain → Prop) [DecidablePred p]
    (i : (unifSpec + W').Domain) (scr : List (Σ q : W'.Domain, W'.Range q)) (cnt : ℕ)
    (r : (unifSpec + W').Range i) (scr1 : List (Σ q : W'.Domain, W'.Range q)) (cnt1 : ℕ) :
    (r, (scr1, cnt1)) ∈ support ((simulateQ (scriptedImpl hNE p) (liftM ((unifSpec + W').query i))).run (scr, cnt)) ↔
      match i with
      | .inl _ => scr1 = scr ∧ cnt1 = cnt
      | .inr q => cnt1 = cnt + (if p (.inr q) then 1 else 0) ∧
          match scr with
          | [] => r = Classical.choice (hNE q) ∧ scr1 = []
          | ⟨q', a'⟩ :: rest => scr1 = rest ∧ ((∃ h : q' = q, r = h ▸ a') ∨ (q' ≠ q ∧ r = Classical.choice (hNE q))) := by
  rw [simulateQ_spec_query]; rcases i with u | q
  · dsimp only [scriptedImpl]; rw [StateT.run_liftM, mem_support_bind_iff]
    exact ⟨by rintro ⟨_, -, h⟩; rw [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at h; exact h.2,
           by rintro ⟨rfl, rfl⟩; exact ⟨r, by simp, by simp⟩⟩
  · dsimp only [scriptedImpl, StateT.run]; rcases scr with _ | ⟨⟨q', a'⟩, rest⟩
    · rw [support_pure, Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq]; tauto
    · dsimp only; by_cases hEq : q' = q
      · subst hEq; simp only [↓reduceDIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨by rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2, Or.inl ⟨trivial, h1⟩⟩,
               by rintro ⟨h3, h2, ⟨_, h1⟩ | ⟨hne, _⟩⟩; exact ⟨h1, h2, h3⟩; exact absurd rfl hne⟩
      · simp only [hEq, ↓reduceDIte, support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨by rintro ⟨h1, h2, h3⟩; exact ⟨h3, h2, Or.inr ⟨hEq, h1⟩⟩,
               by rintro ⟨h3, h2, ⟨h, _⟩ | ⟨_, h1⟩⟩; exact h.elim; exact ⟨h1, h2, h3⟩⟩

private theorem probComp_support_nonempty {α : Type} (oa : ProbComp α) : (support oa).Nonempty := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind u _ ih =>
      obtain ⟨z, hz⟩ := ih (0 : Fin (u + 1))
      exact ⟨z, (mem_support_bind_iff _ _ _).2 ⟨0, mem_support_query u 0, hz⟩⟩

private theorem scriptedImpl_cnt_le_of_isQueryBoundP {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q)) {p : (unifSpec + W').Domain → Prop} [DecidablePred p]
    (hp0 : ∀ u, ¬ p (.inl u)) {α : Type} :
    ∀ (Y : OracleComp (unifSpec + W') α) {m : ℕ}, IsQueryBoundP Y p m →
      ∀ scr cnt z, z ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, cnt)) → z.2.2 ≤ cnt + m := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ => intro m _ _ cnt z hz; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; dsimp only; omega
  | query_bind i mx ih =>
      intro m hB scr cnt z hz
      rw [isQueryBoundP_query_bind_iff] at hB; rw [simulateQ_run_bind_support] at hz
      obtain ⟨⟨r, scr1, cnt1⟩, hStep, hz'⟩ := hz; rw [scriptedImpl_step_support] at hStep
      rcases i with u | q
      · rcases hStep with ⟨rfl, rfl⟩; exact ih r (by simpa [hp0 u] using hB.2 r) scr1 cnt1 z hz'
      · rcases hStep with ⟨hCnt1, _⟩; by_cases hpq : p (.inr q)
        · have := hB.1.resolve_left (not_not.mpr hpq); have := ih r (by simpa [hpq] using hB.2 r) scr1 cnt1 z hz'; simp only [hpq, ↓reduceIte] at hCnt1; omega
        · have := ih r (by simpa [hpq] using hB.2 r) scr1 cnt1 z hz'; simp only [hpq, ↓reduceIte, Nat.add_zero] at hCnt1; omega

private theorem scriptedImpl_cnt_mono_and_shift {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q)) (p : (unifSpec + W').Domain → Prop) [DecidablePred p] {α : Type} :
    ∀ (Y : OracleComp (unifSpec + W') α) scr cnt d z,
      z ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, cnt)) →
      cnt ≤ z.2.2 ∧ (z.1, (z.2.1, z.2.2 + d)) ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, cnt + d)) := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ =>
      intro _ cnt d z hz; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz ⊢; subst hz; exact ⟨le_rfl, rfl⟩
  | query_bind i mx ih =>
      intro scr cnt d z hz; rw [simulateQ_run_bind_support] at hz
      obtain ⟨⟨r, scr1, cnt1⟩, hStep, hz'⟩ := hz; rw [scriptedImpl_step_support] at hStep
      obtain ⟨hMono, hShift⟩ := ih r scr1 cnt1 d z hz'
      rcases i with u | q
      · rcases hStep with ⟨rfl, rfl⟩
        exact ⟨hMono, (simulateQ_run_bind_support ..).2 ⟨(r, (scr1, cnt1 + d)), (scriptedImpl_step_support ..).2 ⟨rfl, rfl⟩, hShift⟩⟩
      · rcases hStep with ⟨hCnt1, hRest⟩
        exact ⟨by omega, (simulateQ_run_bind_support ..).2 ⟨(r, (scr1, cnt1 + d)), (scriptedImpl_step_support ..).2 ⟨by omega, hRest⟩, hShift⟩⟩

private theorem exists_script_of_not_isQueryBoundP {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q)) {p : (unifSpec + W').Domain → Prop} [DecidablePred p]
    (hp0 : ∀ u, ¬ p (.inl u)) {α : Type} :
    ∀ (Y : OracleComp (unifSpec + W') α) {m : ℕ}, ¬ IsQueryBoundP Y p m →
      ∃ scr z, z ∈ support ((simulateQ (scriptedImpl hNE p) Y).run (scr, 0)) ∧ m + 1 ≤ z.2.2 := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ => intro _ h; exact absurd (isQueryBoundP_pure _ _ _) h
  | query_bind i mx ih =>
      intro m hNot; rw [isQueryBoundP_query_bind_iff] at hNot
      rcases i with u | q
      · have hEx : ∃ v : Fin (u + 1), ¬ IsQueryBoundP (mx v) p m := by
          by_contra hAll; push Not at hAll; exact hNot ⟨Or.inl (hp0 u), fun v => by simpa [hp0 u] using hAll v⟩
        obtain ⟨v, hv⟩ := hEx; obtain ⟨scr, z, hz, hm⟩ := ih v hv
        exact ⟨scr, z, (simulateQ_run_bind_support ..).2 ⟨(v, (scr, 0)), (scriptedImpl_step_support ..).2 ⟨rfl, rfl⟩, hz⟩, hm⟩
      · by_cases hZero : p (.inr q) ∧ m = 0
        · rcases hZero with ⟨hpq, rfl⟩; let a₀ := Classical.choice (hNE q)
          obtain ⟨z, hz⟩ := probComp_support_nonempty ((simulateQ (scriptedImpl hNE p) (mx a₀)).run ([], 1))
          exact ⟨[], z, (simulateQ_run_bind_support ..).2 ⟨(a₀, ([], 1)), (scriptedImpl_step_support ..).2 (by simp [hpq, a₀]), hz⟩,
            (scriptedImpl_cnt_mono_and_shift hNE p (mx a₀) [] 1 0 z hz).1⟩
        · have hHead : ¬ p (.inr q) ∨ 0 < m := by by_cases hpq : p (.inr q); exact Or.inr (Nat.pos_of_ne_zero fun h => hZero ⟨hpq, h⟩); exact Or.inl hpq
          have hEx : ∃ a : W'.Range q, ¬ IsQueryBoundP (mx a) p (if p (.inr q) then m - 1 else m) := by
            by_contra hAll; push Not at hAll; exact hNot ⟨hHead, hAll⟩
          obtain ⟨a, ha⟩ := hEx; obtain ⟨scr', z', hz', hm'⟩ := ih a ha
          let d : ℕ := if p (.inr q) then 1 else 0
          have hzShift := (scriptedImpl_cnt_mono_and_shift hNE p (mx a) scr' 0 d z' hz').2
          rw [Nat.zero_add] at hzShift
          refine ⟨⟨q, a⟩ :: scr', (z'.1, (z'.2.1, z'.2.2 + d)),
            (simulateQ_run_bind_support ..).2 ⟨(a, (scr', d)), (scriptedImpl_step_support ..).2 ⟨by simp [d], rfl, Or.inl ⟨rfl, rfl⟩⟩, hzShift⟩, ?_⟩
          dsimp only [d]; by_cases hpq : p (.inr q)
          · have := hHead.resolve_left (not_not.mpr hpq); simp only [hpq, ↓reduceIte] at hm' ⊢; omega
          · simp only [hpq, ↓reduceIte] at hm' ⊢; omega

private theorem isQueryBoundP_of_deqS_advCoin {ι : Type} {W' : OracleSpec ι}
    (hNE : ∀ q : W'.Domain, Nonempty (W'.Range q)) {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + W') α}
    {p : (unifSpec + W').Domain → Prop} [DecidablePred p] (hp0 : ∀ u, ¬ p (.inl u)) {m : ℕ}
    (hDeq : DEqS (advCoin W') Y₁ Y₂) (hB₁ : IsQueryBoundP Y₁ p m) : IsQueryBoundP Y₂ p m := by
  by_contra hNot
  obtain ⟨scr, z, hz₂, hm⟩ := exists_script_of_not_isQueryBoundP hNE hp0 Y₂ hNot
  have hz₁ : z ∈ support ((simulateQ (scriptedImpl hNE p) Y₁).run (scr, 0)) := by
    rwa [OracleComp.support_eq_of_evalDistEq (hDeq _ (scriptedImpl hNE p) (fun _ _ => EvalDistEq.refl _) (scr, 0))]
  have := scriptedImpl_cnt_le_of_isQueryBoundP hNE hp0 Y₁ hB₁ scr 0 z hz₁; omega

private theorem sim_restrict_inl {ι α : Type} {G : OracleSpec ι} (P : (q : G.Domain) → G.Range q → Prop)
    (u : unifSpec.Domain) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inl u)) >>= mx) =
      liftM ((unifSpec + specAnsPred G P).query (.inl u)) >>= fun v => simulateQ (restrictAnsPred (spec := G) P) (mx v) := by
  rw [simulateQ_bind, simulateQ_spec_query]; rfl

private theorem sim_restrict_inr {ι α : Type} {G : OracleSpec ι} (P : (q : G.Domain) → G.Range q → Prop)
    (t : G.Domain) (mx : G.Range t → OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= mx) =
      liftM ((unifSpec + specAnsPred G P).query (.inr t)) >>= fun u : (specAnsPred G P).Range t =>
        simulateQ (restrictAnsPred (spec := G) P) (mx u.1) := by
  rw [simulateQ_bind, simulateQ_spec_query]
  change (Subtype.val <$> (OracleSpec.query (spec := unifSpec + specAnsPred G P) (.inr t) : OracleComp (unifSpec + specAnsPred G P) _)) >>= _ = _
  rw [map_eq_bind_pure_comp, bind_assoc]; simp only [Function.comp, pure_bind]

/-- Predicate-guarded `IsQueryBoundP` transfer across `deqOnAnsPred P`. -/
public theorem isQueryBoundP_restrictAnsPred_of_deqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    {P : (q : spec.Domain) → spec.Range q → Prop} (hNE : ∀ q : spec.Domain, ∃ a : spec.Range q, P q a)
    {α : Type} {X₁ X₂ : OracleComp (unifSpec + spec) α} {pred : spec.Domain → Bool} {m : ℕ}
    (hDeq : deqOnAnsPred P X₁ X₂) (hB₁ : IsQueryBoundP X₁ (fun q => liftPred pred q = true) m) :
    IsQueryBoundP (simulateQ (restrictAnsPred (spec := spec) P) X₂) (fun q => liftPred pred q = true) m := by
  have hB₁_rest : IsQueryBoundP (simulateQ (restrictAnsPred (spec := spec) P) X₁) (fun q => liftPred pred q = true) m := by
    clear hDeq; induction X₁ using OracleComp.inductionOn generalizing m with
    | pure _ => simp
    | query_bind i mx ih =>
        rw [isQueryBoundP_query_bind_iff] at hB₁; rcases i with u | q
        · rw [sim_restrict_inl, isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl (by simp), fun v => ih v (by simpa using hB₁.2 v)⟩
        · rw [sim_restrict_inr, isQueryBoundP_query_bind_iff]
          exact ⟨hB₁.1, fun a => ih a.1 (hB₁.2 a.1)⟩
  exact isQueryBoundP_of_deqS_advCoin (W' := specAnsPred spec P)
    (fun q => let ⟨a, ha⟩ := hNE q; ⟨⟨a, ha⟩⟩) (fun _ h => by simp at h) hDeq hB₁_rest

/-! ### 1D. Monotone `abortLongQueries` and `abortOnCap` wrappers -/

/-- Abort (`pure dOut`) immediately if a game query `.inr t` exceeds `n` encoded bits. -/
@[expose] public def abortLongQueries {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  OracleComp.construct
    (C := fun _ => OracleComp (unifSpec + G) α)
    (fun x => pure x)
    (fun q _ rec =>
      match q with
      | .inl u => do
          let v ← (query (spec := unifSpec + G) (.inl u) :
            OracleComp (unifSpec + G) (unifSpec.Range u))
          rec v
      | .inr t =>
          if (BitCodec.encode t).length ≤ n then do
            let a ← (query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) (G.Range t))
            rec a
          else pure dOut)
    oa

public theorem allGameQueriesFit_abortLongQueries {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit n (abortLongQueries n dOut oa) := by
  unfold abortLongQueries; induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind i _ ih =>
      simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · exact fun v => ih v
      · dsimp only; split_ifs with hle; exact ⟨hle, fun a => ih a⟩; trivial

private theorem allGameQueriesFit_iff_noLong {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (n : ℕ) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    AllGameQueriesFit n oa ↔
      IsQueryBoundP oa (fun q => liftPred (spec := G) (fun t : G.Domain => decide (n < (BitCodec.encode t).length)) q = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueriesFit]
  | query_bind i mx ih =>
      rcases i with u | t
      · change (∀ v, AllGameQueriesFit n (mx v)) ↔ IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx) _ 0
        rw [isQueryBoundP_query_bind_iff]; simp [ih]
      · change ((BitCodec.encode t).length ≤ n ∧ ∀ a, AllGameQueriesFit n (mx a)) ↔ IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= mx) _ 0
        rw [isQueryBoundP_query_bind_iff]
        by_cases hle : (BitCodec.encode t).length ≤ n <;> simp [hle, not_lt.mpr, Nat.lt_of_not_ge, ih]

public theorem eqOnAnsPred_abortLongQueries_of_noLong {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (P : (q : G.Domain) → G.Range q → Prop) (n : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α)
    (hFit : IsQueryBoundP (simulateQ (restrictAnsPred (spec := G) P) oa)
      (fun q => liftPred (spec := G) (fun t : G.Domain => decide (n < (BitCodec.encode t).length)) q = true) 0) :
    eqOnAnsPred P (abortLongQueries n dOut oa) oa := by
  unfold eqOnAnsPred abortLongQueries; induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind i mx ih =>
      simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · dsimp only; rw [sim_restrict_inl, isQueryBoundP_query_bind_iff] at hFit
        change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inl u)) >>= _) = _
        rw [sim_restrict_inl, sim_restrict_inl]; exact congrArg _ (funext fun v => ih v (by simpa using hFit.2 v))
      · dsimp only; rw [sim_restrict_inr, isQueryBoundP_query_bind_iff] at hFit
        have hle : (BitCodec.encode t).length ≤ n := by rcases hFit.1 with hnp | hpos; simpa [not_lt] using hnp; omega
        simp only [hle, ↓reduceIte]
        change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= _) = _
        rw [sim_restrict_inr, sim_restrict_inr]; exact congrArg _ (funext fun u => ih u.1 (by simpa using hFit.2 u))

/-- Abort (`pure dOut`) immediately if `oa` attempts a `(m + 1)`-th game query matching `pred`.
Establishes `IsQueryBoundP ... m` while preserving **every** existing `IsQueryBoundP` and
`AllGameQueriesFit` bound! -/
@[expose] public def abortOnCap {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    OracleComp (unifSpec + G) α :=
  OracleComp.construct
    (C := fun _ => ℕ → OracleComp (unifSpec + G) α)
    (fun x _ => pure x)
    (fun q _ rec rem =>
      match q with
      | .inl u => do
          let v ← (query (spec := unifSpec + G) (.inl u) :
            OracleComp (unifSpec + G) (unifSpec.Range u))
          rec v rem
      | .inr t =>
          if pred t then
            match rem with
            | 0 => pure dOut
            | rem' + 1 => do
                let a ← (query (spec := unifSpec + G) (.inr t) :
                  OracleComp (unifSpec + G) (G.Range t))
                rec a rem'
          else do
            let a ← (query (spec := unifSpec + G) (.inr t) :
              OracleComp (unifSpec + G) (G.Range t))
            rec a rem)
    oa m

public theorem isQueryBoundP_abortOnCap_self {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) (oa : OracleComp (unifSpec + G) α) :
    IsQueryBoundP (abortOnCap pred m dOut oa) (fun q => liftPred pred q = true) m := by
  unfold abortOnCap; induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => simp
  | query_bind i _ ih =>
      simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= _) _ m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v m⟩
      · dsimp only; cases hpt : pred t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) _ m
          rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [hpt]), fun a => by simpa [hpt] using ih a m⟩
        · simp only [↓reduceIte]; cases m with
          | zero => simp
          | succ m' =>
              change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) _ (m' + 1)
              rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (Nat.succ_pos m'), fun a => by simpa [hpt] using ih a m'⟩

private theorem isQueryBoundP_abortOnCap_pres {ι : Type} {G : OracleSpec ι} (pred : G.Domain → Bool)
    (m : ℕ) {α : Type} (dOut : α) {oa : OracleComp (unifSpec + G) α}
    {P' : (unifSpec + G).Domain → Prop} [DecidablePred P'] {m' : ℕ} (h : IsQueryBoundP oa P' m') :
    IsQueryBoundP (abortOnCap pred m dOut oa) P' m' := by
  unfold abortOnCap; induction oa using OracleComp.inductionOn generalizing m m' with
  | pure _ => simp
  | query_bind i _ ih =>
      rw [isQueryBoundP_query_bind_iff] at h; simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= _) P' m'
        rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun v => ih v m (h.2 v)⟩
      · dsimp only; split_ifs
        · cases m with
          | zero => simp
          | succ rem' => change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) P' m'; rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun a => ih a rem' (h.2 a)⟩
        · change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) P' m'; rw [isQueryBoundP_query_bind_iff]; exact ⟨h.1, fun a => ih a m (h.2 a)⟩

public theorem allGameQueriesFit_abortOnCap {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    (pred : G.Domain → Bool) (m : ℕ) {n : ℕ} {α : Type} (dOut : α)
    {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesFit n oa) :
    AllGameQueriesFit n (abortOnCap pred m dOut oa) := by
  unfold abortOnCap; induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => trivial
  | query_bind i _ ih =>
      simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · exact fun v => ih v m (h v)
      · obtain ⟨hlen, hSub⟩ := h; dsimp only; split_ifs
        · cases m with | zero => trivial | succ rem' => exact ⟨hlen, fun a => ih a rem' (hSub a)⟩
        · exact ⟨hlen, fun a => ih a m (hSub a)⟩

public theorem eqOnAnsPred_abortOnCap_of_isQueryBoundP {ι : Type} {G : OracleSpec ι}
    (P : (q : G.Domain) → G.Range q → Prop) (pred : G.Domain → Bool) (m : ℕ) {α : Type} (dOut : α)
    (oa : OracleComp (unifSpec + G) α)
    (hB : IsQueryBoundP (simulateQ (restrictAnsPred (spec := G) P) oa) (fun q => liftPred pred q = true) m) :
    eqOnAnsPred P (abortOnCap pred m dOut oa) oa := by
  unfold eqOnAnsPred abortOnCap; induction oa using OracleComp.inductionOn generalizing m with
  | pure _ => rfl
  | query_bind i mx ih =>
      simp only [OracleComp.construct_query_bind]; rcases i with u | t
      · dsimp only; rw [sim_restrict_inl, isQueryBoundP_query_bind_iff] at hB
        change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inl u)) >>= _) = _
        rw [sim_restrict_inl, sim_restrict_inl]; exact congrArg _ (funext fun v => ih v m (by simpa using hB.2 v))
      · dsimp only; rw [sim_restrict_inr, isQueryBoundP_query_bind_iff] at hB
        cases hpt : pred t
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= _) = _
          rw [sim_restrict_inr, sim_restrict_inr]; exact congrArg _ (funext fun u => ih u.1 m (by simpa [hpt] using hB.2 u))
        · simp only [↓reduceIte]
          have hmPos : 0 < m := hB.1.resolve_left (by simp [hpt])
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          change simulateQ (restrictAnsPred (spec := G) P) (liftM ((unifSpec + G).query (.inr t)) >>= _) = _
          rw [sim_restrict_inr, sim_restrict_inr]; exact congrArg _ (funext fun u => ih u.1 m' (by simpa [hpt] using hB.2 u))

/-! ### 1E. `AdvGameBounded` from `BhTargetAdvPerInstanceBounded` & `B_cap` construction -/

@[expose] public def bhPredOnly {S : Setup} {ℓ : ℕ}
    (fKi : KeyIndQuery S → Bool) (fCtl : BHDRCtlQuery S → Bool) (fSm : ℕ → Bool) :
    (BhG S ℓ).Domain → Bool
  | .inl (.inl kq) => fKi kq
  | .inl (.inr ctl) => fCtl ctl
  | .inr ⟨i, _⟩ => fSm i

private theorem liftPred_bhPredOnly_eq {S : Setup} {ℓ : ℕ}
    (fKi : KeyIndQuery S → Bool) (fCtl : BHDRCtlQuery S → Bool) (fSm : ℕ → Bool)
    (q : (unifSpec + BhG S ℓ).Domain) :
    liftPred (bhPredOnly fKi fCtl fSm) q = bhClassifyTarget fKi fCtl fSm q := by
  rcases q with _ | ((_ | _) | ⟨_, _⟩) <;> rfl

public theorem advGameBounded_of_bhTargetAdvPerInstanceBounded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    {X : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBh : BhTargetAdvPerInstanceBounded S X b qStart qs) (hFit : AllGameQueriesFit nIO X) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO X := by
  intro qDR qTot counts
  have hKiMin : ∀ (f : KeyIndQuery S → Bool) (m : ℕ),
      IsQueryBoundP X (fun q => bhClassifyTarget f (fun _ => false) (fun _ => false) q = true) m →
      IsQueryBoundP X (fun q => bhClassifyTarget f (fun _ => false) (fun _ => false) q = true) (min m b.q_total) := fun f m hM => by
    by_cases hle : m ≤ b.q_total
    · rw [Nat.min_eq_left hle]; exact hM
    · rw [Nat.min_eq_right (by omega)]
      exact isQueryBoundP_mono_pred X (fun q hq => by rcases q with _ | ((kq | _) | _) <;> simp [bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢) hBh.tot
  refine ⟨isQueryBoundP_mono_pred X (fun q hq => by cases q; simp at hq; trivial) hBh.isGameQuery_bound, fun k => ?_, hFit⟩
  fin_cases k
  · have h012 := isQueryBoundP_add_of_or X (fun _ h => h)
      (isQueryBoundP_add_of_or X (fun _ h => h) (hKiMin _ _ hBh.on) hBh.start) hBh.dr
    refine isQueryBoundP_mono_pred X (fun q hq => ?_) h012
    rcases q with _ | ((kq | _) | ⟨_, _⟩)
    · simp [isGameKind] at hq
    · cases kq <;> simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind, bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  · refine isQueryBoundP_mono_pred X (fun q hq => ?_) (hKiMin _ _ hBh.ro)
    rcases q with _ | ((kq | _) | ⟨_, _⟩)
    · simp [isGameKind] at hq
    · cases kq <;> simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind, bhClassifyTarget, CryptoVerification.E2E.bhClassifyTargetOnly] at hq ⊢
    · simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind] at hq
    · simp [isGameKind, prefixWire, CryptoVerification.E2E.RAM.bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec, bhQueryKind] at hq

@[expose] public def abortInstCaps {S : Setup} {ℓ : ℕ} (qs : ℕ → ℕ) :
    ℕ → OracleComp (unifSpec + BhG S ℓ) Bool → OracleComp (unifSpec + BhG S ℓ) Bool
  | 0, oa => oa
  | j + 1, oa =>
      abortOnCap (bhPredOnly (fun _ => false) (fun _ => false) (fun i => i == j)) (qs j) false
        (abortInstCaps qs j oa)

private theorem abortInstCaps_props {S : Setup} {ℓ : ℕ}
    (P_bh : (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop) (qs : ℕ → ℕ) {nIO : ℕ} :
    ∀ (m : ℕ) (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      AllGameQueriesFit nIO oa →
      (∀ k < m, IsQueryBoundP (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa)
        (fun q => liftPred (bhPredOnly (fun _ => false) (fun _ => false) (fun i => i == k)) q = true) (qs k)) →
      AllGameQueriesFit nIO (abortInstCaps qs m oa) ∧
      (∀ k < m, IsQueryBoundP (abortInstCaps qs m oa)
        (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun i => i == k) q = true) (qs k)) ∧
      eqOnAnsPred P_bh (abortInstCaps qs m oa) oa
  | 0, _, hFit, _ => ⟨hFit, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | j + 1, oa, hFit, hCaps => by
      obtain ⟨hFitJ, hInstJ, hEqJ⟩ := abortInstCaps_props P_bh qs j oa hFit (fun k hk => hCaps k (Nat.lt_succ_of_lt hk))
      have hCapTop : IsQueryBoundP (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (abortInstCaps qs j oa))
          (fun q => liftPred (bhPredOnly (fun _ => false) (fun _ => false) (fun i => i == j)) q = true) (qs j) := by
        unfold eqOnAnsPred at hEqJ; rw [hEqJ]; exact hCaps j (Nat.lt_succ_self j)
      refine ⟨allGameQueriesFit_abortOnCap _ _ false hFitJ, fun k hk => ?_,
        (eqOnAnsPred_abortOnCap_of_isQueryBoundP P_bh _ (qs j) false _ hCapTop).trans hEqJ⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact isQueryBoundP_abortOnCap_pres _ _ false (hInstJ k hlt)
      · exact isQueryBoundP_mono_pred _ (fun q hq => by rwa [liftPred_bhPredOnly_eq]) (isQueryBoundP_abortOnCap_self _ (qs k) false _)

/-- Wrap any `B_raw : OracleComp (unifSpec + BhG S ℓ) Bool` agreeing with `B_A` under
`deqOnAnsPred P_bh` into `B_cap` satisfying `BhTargetAdvPerInstanceBounded`, `AdvGameBounded`,
exact `eqOnAnsPred P_bh B_cap B_raw`, and `deqOnAnsPred P_bh B_A B_cap`! -/
@[expose] public def mkBCap {S : Setup} {ℓ : ℕ} (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    (B_raw : OracleComp (unifSpec + BhG S ℓ) Bool) :
    OracleComp (unifSpec + BhG S ℓ) Bool :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let X0 := abortLongQueries nIO false B_raw
  let X1 := abortInstCaps qs qStart X0
  let X2 := abortOnCap (bhPredOnly (fun kq => kq matches .roQuery _) (fun _ => false) (fun _ => false))
    b.q_ro false X1
  let X3 := abortOnCap
    (bhPredOnly (fun kq => kq matches .initiateOPK .. || kq matches .initiateNoOPK ..)
      (fun _ => false) (fun _ => false))
    S.N_send_tot false X2
  let X4 := abortOnCap
    (bhPredOnly (fun kq => kq matches .acceptOPK .. || kq matches .acceptNoOPK ..)
      (fun _ => false) (fun _ => false))
    S.N_recv_tot false X3
  let X5 := abortOnCap (bhPredOnly (fun _ => true) (fun _ => false) (fun _ => false))
    b.q_total false X4
  let X6 := abortOnCap (bhPredOnly (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false))
    b.q_on false X5
  let X7 := abortOnCap (bhPredOnly (fun _ => false) (fun _ => true) (fun _ => false))
    S.N_send_tot false X6
  let X8 := abortOnCap (bhPredOnly (fun _ => false) (fun _ => true) (fun _ => false))
    qStart false X7
  abortOnCap (bhPredOnly (fun _ => false) (fun _ => false) (fun _ => true))
    qDR false X8

public theorem mkBCap_spec {Pt : Type} [BitCodec Pt]
    (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ)
    {B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) (hFitA : AllGameQueriesFit nIO B_A)
    (hDeq :
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
      deqOnAnsPred (spec := BhG S ℓ) (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a) B_A B_raw) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let B_cap := mkBCap b qStart qs nIO B_raw
    BhTargetAdvPerInstanceBounded S B_cap b qStart qs ∧
    AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_cap ∧
    eqOnAnsPred P_bh B_cap B_raw ∧ deqOnAnsPred P_bh B_A B_cap := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
    fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  have liftCap := fun (pred : (BhG S ℓ).Domain → Bool) m hB =>
    isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (fun q => ⟨bhDfltWF S ℓ q, bhDfltWF_short_and_wf w S ℓ q⟩) hDeq (pred := pred) (m := m) hB
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let X0 := abortLongQueries nIO false B_raw
  have hEq0 : eqOnAnsPred P_bh X0 B_raw :=
    eqOnAnsPred_abortLongQueries_of_noLong P_bh nIO false B_raw (liftCap _ 0 ((allGameQueriesFit_iff_noLong nIO B_A).mp hFitA))
  have liftToX : ∀ {Y}, eqOnAnsPred P_bh Y B_raw → ∀ fKi fCtl fSm m,
      IsQueryBoundP B_A (fun q => bhClassifyTarget fKi fCtl fSm q = true) m →
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) Y) (fun q => liftPred (bhPredOnly fKi fCtl fSm) q = true) m := by
    intro Y hEqY fKi fCtl fSm m hBA; unfold eqOnAnsPred at hEqY; rw [hEqY]
    exact liftCap _ m (isQueryBoundP_mono_pred B_A (fun q hq => by rwa [liftPred_bhPredOnly_eq] at hq) hBA)
  obtain ⟨hFit1, hInst1, hEq10⟩ := abortInstCaps_props P_bh qs qStart X0 (allGameQueriesFit_abortLongQueries nIO false B_raw)
    (fun k hk => liftToX hEq0 _ _ _ (qs k) (hBh.inst k hk))
  have stepEq := fun {Y} (hY : eqOnAnsPred P_bh Y B_raw) fKi fCtl fSm m hBA =>
    (eqOnAnsPred_abortOnCap_of_isQueryBoundP P_bh (bhPredOnly fKi fCtl fSm) m false Y (liftToX hY fKi fCtl fSm m hBA)).trans hY
  have hEq9 : eqOnAnsPred P_bh (mkBCap b qStart qs nIO B_raw) B_raw :=
    stepEq (stepEq (stepEq (stepEq (stepEq (stepEq (stepEq (stepEq (hEq10.trans hEq0)
      _ _ _ _ hBh.ro) _ _ _ _ hBh.send) _ _ _ _ hBh.recv) _ _ _ _ hBh.tot)
      _ _ _ _ hBh.on) _ _ _ _ hBh.ctl) _ _ _ _ hBh.start) _ _ _ _ hBh.dr
  have hFit9 : AllGameQueriesFit nIO (mkBCap b qStart qs nIO B_raw) := by
    dsimp only [mkBCap]; repeat first | exact hFit1 | apply allGameQueriesFit_abortOnCap
  have toClas : ∀ {Y : OracleComp (unifSpec + BhG S ℓ) Bool} {m} fKi fCtl fSm, IsQueryBoundP Y (fun q => liftPred (bhPredOnly fKi fCtl fSm) q = true) m →
      IsQueryBoundP Y (fun q => bhClassifyTarget fKi fCtl fSm q = true) m :=
    fun _ _ _ h => isQueryBoundP_mono_pred _ (fun q hq => by rwa [liftPred_bhPredOnly_eq]) h
  have p := isQueryBoundP_abortOnCap_pres (G := BhG S ℓ) (α := Bool)
  have hBhCap : BhTargetAdvPerInstanceBounded S (mkBCap b qStart qs nIO B_raw) b qStart qs :=
    { ro := p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _))))))))
      send := p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _)))))))
      recv := p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _))))))
      tot := p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _)))))
      on := p _ _ _ (p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _))))
      ctl := p _ _ _ (p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _)))
      start := p _ _ _ (toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _))
      dr := toClas _ _ _ (isQueryBoundP_abortOnCap_self _ _ _ _)
      inst := fun k hk => p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (p _ _ _ (hInst1 k hk)))))))) }
  exact ⟨hBhCap, advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBhCap hFit9,
    hEq9, hDeq.trans (deqOnAnsPred.of_eqOnAnsPred hEq9.symm)⟩

end CodecsMasksAndCapping

/-! ## §2. `BhMPrimOrGameRAMWithin` Unpacker & `simMPrimAdv` Answer-Restriction Factorization -/

section MachineAndDescBounds

private noncomputable def liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) : ProbComp { a : α // P a } :=
  letI := Classical.decPred P
  have hne : (support c).Nonempty := probComp_support_nonempty c
  let dflt : { a : α // P a } := ⟨Classical.choose hne, h _ (Classical.choose_spec hne)⟩
  (fun a => if ha : P a then ⟨a, ha⟩ else dflt) <$> c

private theorem map_val_liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) : Subtype.val <$> liftProbSub c P h = c := by
  unfold liftProbSub; rw [Functor.map_map, map_eq_bind_pure_comp]; conv_rhs => rw [← bind_pure c]
  exact OracleComp.bind_congr_of_forall_mem_support c fun a ha => by simp only [Function.comp, h a ha, ↓reduceDIte]

public noncomputable def simMPrimSubAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam)) :
    QueryImpl
      (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
      (OracleComp (unifSpec + MainSecurity.specAnsAt W ansB))
  | .inl u => (query (spec := unifSpec + MainSecurity.specAnsAt W ansB) (.inl u) :
      OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) (unifSpec.Range u))
  | .inr (.inl (.inl p)) => do
      let u ← liftM (liftProbSub (primImpl MP.P p)
        (fun a => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (.inl p) a)
        (fun a ha => hMp (.inl p) a ha))
      pure ⟨u.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansB (.inl p) u.1).2 u.2⟩
  | .inr (.inl (.inr p)) => do
      let u ← liftM (liftProbSub
        (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)
        (fun a => ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) (.inr p) a)
        (fun a ha => hMp (.inr p) a ha))
      pure ⟨u.1, (shortAnsAt_sum_inl_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansB (.inr p) u.1).2 u.2⟩
  | .inr (.inr wq) => do
      let u ← (query (spec := unifSpec + MainSecurity.specAnsAt W ansB) (.inr wq) :
        OracleComp (unifSpec + MainSecurity.specAnsAt W ansB)
          ((MainSecurity.specAnsAt W ansB).Range wq))
      pure ⟨u.1, (shortAnsAt_sum_inr_iff (MPrimGA ℓ Pt) W (mprimAnsBudget ℓ) ansB wq u.1).2 u.2⟩

public theorem simulateQ_restrictAnsAt_simMPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam))
    {α : Type} (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (simulateQ (simMPrimAdv ℓ Pt MP W) X) =
      simulateQ (simMPrimSubAt ℓ MP W ansB hMp)
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB)) X) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine congrArg (fun impl => simulateQ impl X) (funext fun q => ?_)
  have liftR : ∀ {β} (c : ProbComp β),
      simulateQ (restrictAnsAt (spec := W) ansB) (liftM c : OracleComp (unifSpec + W) β) = liftM c := by
    intro β c; induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change simulateQ (restrictAnsAt (spec := W) ansB)
            ((liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _) >>=
              fun v => (liftM (mx v) : OracleComp (unifSpec + W) β)) =
          (liftM ((unifSpec + MainSecurity.specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) β)
        rw [simulateQ_bind, simulateQ_spec_query]; exact congrArg _ (funext ih)
  have liftMap : ∀ {α' β'} (f : α' → β') (d : ProbComp α'),
      f <$> (liftM d : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) α') = liftM (f <$> d) := by
    intro α' β' f d; induction d using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change f <$> ((liftM ((unifSpec + MainSecurity.specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) α')) =
          (liftM ((unifSpec + MainSecurity.specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>=
            fun v => (liftM (f <$> mx v) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) β')
        rw [map_bind]; exact congrArg _ (funext ih)
  let SAt := MainSecurity.specAnsAt (MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB)
  rcases q with u | ((p | p) | wq)
  · rfl
  · dsimp only [QueryImpl.compose, restrictAnsAt, simMPrimAdv, simMPrimSubAt]
    rw [liftR (primImpl MP.P p), simulateQ_map]
    change _ = Subtype.val <$> simulateQ (simMPrimSubAt ℓ MP W ansB hMp) (liftM ((unifSpec + SAt).query (.inr (.inl (.inl p)))))
    rw [simulateQ_spec_query]; dsimp only [simMPrimSubAt]; rw [map_bind]; simp only [map_pure]
    change _ = (liftM (liftProbSub (primImpl MP.P p) _ _) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>= pure ∘ Subtype.val
    rw [← map_eq_bind_pure_comp, liftMap, map_val_liftProbSub]
  · dsimp only [QueryImpl.compose, restrictAnsAt, simMPrimAdv, simMPrimSubAt]
    rw [liftR (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p), simulateQ_map]
    change _ = Subtype.val <$> simulateQ (simMPrimSubAt ℓ MP W ansB hMp) (liftM ((unifSpec + SAt).query (.inr (.inl (.inr p)))))
    rw [simulateQ_spec_query]; dsimp only [simMPrimSubAt]; rw [map_bind]; simp only [map_pure]
    change _ = (liftM (liftProbSub (sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) _ _) : OracleComp (unifSpec + MainSecurity.specAnsAt W ansB) _) >>= pure ∘ Subtype.val
    rw [← map_eq_bind_pure_comp, liftMap, map_val_liftProbSub]
  · dsimp only [QueryImpl.compose, restrictAnsAt, simMPrimAdv, simMPrimSubAt]
    change simulateQ (restrictAnsAt (spec := W) ansB) (liftM ((unifSpec + W).query (.inr wq))) =
      simulateQ (simMPrimSubAt ℓ MP W ansB hMp) (Subtype.val <$> liftM ((unifSpec + SAt).query (.inr (.inr wq))))
    rw [simulateQ_spec_query, simulateQ_map, simulateQ_spec_query]; dsimp only [restrictAnsAt, simMPrimSubAt]
    rw [map_bind, map_eq_bind_pure_comp]; simp only [map_pure]; rfl

public theorem eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (ansB : W.Domain → ℕ)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam))
    {α : Type} {X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAnsBudget ℓ) ansB) X Y) :
    eqOnAnsAt (spec := W) ansB (simulateQ (simMPrimAdv ℓ Pt MP W) X) (simulateQ (simMPrimAdv ℓ Pt MP W) Y) := by
  unfold eqOnAnsAt at hEq ⊢
  rw [simulateQ_restrictAnsAt_simMPrimAdv ℓ MP W ansB hMp X, simulateQ_restrictAnsAt_simMPrimAdv ℓ MP W ansB hMp Y, hEq]

private def liftAnsPredImpl {ι : Type} {G : OracleSpec ι}
    {P₁ P₂ : (q : G.Domain) → G.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) :
    QueryImpl (unifSpec + specAnsPred G P₂) (OracleComp (unifSpec + specAnsPred G P₁))
  | .inl u => (query (spec := unifSpec + specAnsPred G P₁) (.inl u) : OracleComp (unifSpec + specAnsPred G P₁) (unifSpec.Range u))
  | .inr q => (fun u : (specAnsPred G P₁).Range q => (⟨u.1, hImp q u.1 u.2⟩ : (specAnsPred G P₂).Range q)) <$>
      (query (spec := unifSpec + specAnsPred G P₁) (.inr q) : OracleComp (unifSpec + specAnsPred G P₁) ((specAnsPred G P₁).Range q))

private theorem restrictAnsPred_factor {ι α : Type} {G : OracleSpec ι}
    {P₁ P₂ : (q : G.Domain) → G.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a) (Z : OracleComp (unifSpec + G) α) :
    simulateQ (restrictAnsPred (spec := G) P₁) Z = simulateQ (liftAnsPredImpl hImp) (simulateQ (restrictAnsPred (spec := G) P₂) Z) := by
  rw [← QueryImpl.simulateQ_compose]; refine congrArg (fun k => simulateQ k Z) (funext fun i => ?_)
  rcases i with u | q
  · rfl
  · dsimp only [QueryImpl.compose, restrictAnsPred, liftAnsPredImpl]
    rw [simulateQ_map]; change _ = Subtype.val <$> simulateQ (liftAnsPredImpl hImp) (liftM ((unifSpec + specAnsPred G P₂).query (.inr q)))
    rw [simulateQ_spec_query]; dsimp only [liftAnsPredImpl]; rw [Functor.map_map]

public theorem eqOnAnsPred_of_eqOnAnsAt_imp {ι : Type} {G : OracleSpec ι}
    [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
    {P : (q : G.Domain) → G.Range q → Prop} {ansB : G.Domain → ℕ}
    (hImp : ∀ q a, P q a → ShortAnsAt G ansB q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + G) α} (hEq : eqOnAnsAt (spec := G) ansB oa₁ oa₂) :
    eqOnAnsPred P oa₁ oa₂ := by
  unfold eqOnAnsPred; unfold eqOnAnsAt at hEq
  rw [restrictAnsPred_factor hImp oa₁, restrictAnsPred_factor hImp oa₂]
  have hAt : restrictAnsPred (spec := G) (ShortAnsAt G ansB) = restrictAnsAt (spec := G) ansB := by
    funext i; rcases i with _ | _ <;> rfl
  rw [hAt, hEq]

public theorem deqOnAnsPred_mono {ι : Type} {G : OracleSpec ι}
    {P₁ P₂ : (q : G.Domain) → G.Range q → Prop} (hImp : ∀ q a, P₁ q a → P₂ q a)
    {α : Type} {oa₁ oa₂ : OracleComp (unifSpec + G) α} (hDeq : deqOnAnsPred P₂ oa₁ oa₂) :
    deqOnAnsPred P₁ oa₁ oa₂ := fun σ impl hc s => by
  rw [restrictAnsPred_factor hImp oa₁, restrictAnsPred_factor hImp oa₂,
    ← QueryImpl.simulateQ_compose impl _, ← QueryImpl.simulateQ_compose impl _]
  exact hDeq σ (impl ∘ₛ liftAnsPredImpl hImp) (fun n st => by simpa [advCoin, liftAnsPredImpl, QueryImpl.compose] using hc n st) s

public theorem bhAnsBudgetTight_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ) (gq : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ gq ≤ sessionGameAnsBound ℓ qep n :=
  (bhAnsBudgetTight_le_bit0 S ℓ gq).trans (bhAnsBudgetBit0_le_sessionGameAnsBound S ℓ qep n gq)

public theorem shortAnsAt_bh_mono {S : Setup} {ℓ : ℕ} {B₁ B₂ : (BhG S ℓ).Domain → ℕ}
    (hLe : ∀ q, B₁ q ≤ B₂ q) (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) :
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    ShortAnsAt (BhG S ℓ) B₁ gq a → ShortAnsAt (BhG S ℓ) B₂ gq a := by
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  unfold ShortAnsAt; have := hLe gq; omega

private theorem extractBRaw {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ qep w n T_B D_B_in qTot c_B : ℕ}
    {MP : ModelPrimBundle ℓ Pt} (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hBhRAM : BhMPrimOrGameRAMWithin S ℓ MP w (sessionIOBound ℓ qep n) (sessionGameAnsBound ℓ qep n) T_B D_B_in qTot c_B B_A) :
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
    let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    ∃ (hasMPrimTag : Bool) (r_B : ℕ) (p_B : RAMProgram r_B) (dOut_B : Bool)
      (T_B_exec c_B_exec Sp_B : ℕ) (ansB : (BhGA S ℓ).Domain → ℕ) (B_raw : OracleComp (unifSpec + BhG S ℓ) Bool),
      ramProgramBits p_B + 1 ≤ D_B_in ∧ T_B_exec + 80 * c_B_exec ≤ T_B ∧ c_B_exec ≤ c_B ∧
      (∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) ∧ (∀ q, ansB q ≤ nAns) ∧ deqOnAnsPred P_bh B_A B_raw ∧
      (if hasMPrimTag then
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec (qTot + c_B_exec) Sp_B (ansBudgetSum (mprimAnsBudget ℓ) ansB)
          (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4)) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
          (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
          p_B T_B_exec (ansBudgetSum (mprimAnsBudget ℓ) ansB) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
            (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())) (fun q => q matches .inr (.inl _)) c_B_exec ∧
        B_raw = simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())
       else
        c_B = 0 ∧ c_B_exec = 0 ∧
        RAMPhaseHaltsStepAt (BhGA S ℓ) w p_B T_B_exec qTot Sp_B (fun _ => nAns)
          (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4)) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        RAMPhaseCanonQueriesWhere (BhGA S ℓ) w (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q)
          p_B T_B_exec (fun _ => nAns) (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
        B_raw = evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()) := by
  let nIO := sessionIOBound ℓ qep n; let nAns := sessionGameAnsBound ℓ qep n
  let _ : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec
  let P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop := fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
  cases hBhRAM with
  | @pureGame addrBound n_q hC0 hAddr hnq hGame =>
    rcases hGame with ⟨⟨Sp_B, r_B, p_B, dOut_B, hDB, hRun⟩, _⟩
    obtain ⟨⟨c₀, hLoad, hRH⟩, hCanon0, hEqA⟩ := hRun () (by simp [BitCodec.encode])
    have hBoolLen : (BitCodec.encode dOut_B).length = 1 := by cases dOut_B <;> rfl
    rw [hBoolLen] at hDB
    have monoH : ∀ fuel (c : RAMCfg r_B),
        ramRunHaltsAt (BhGA S ℓ) w p_B T_B qTot Sp_B (fun _ => nAns) (fun t => ∀ a ∈ t, a < addrBound) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
        ramRunHaltsAt (BhGA S ℓ) w p_B T_B qTot Sp_B (fun _ => nAns) (fun t => ∀ a ∈ t, a < 3 * 2 ^ (w - 4)) (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c := by
      intro fuel; induction fuel with
      | zero => intro _ h; exact False.elim h
      | succ _ ih =>
          rintro c ⟨ht, hq, hs, hm, hqp, hst⟩
          refine ⟨ht, hq, hs, fun a ha => lt_of_lt_of_le (hm a ha) hAddr, ?_, fun st hsupp => ?_⟩
          · unfold ramQueryPreOK at hqp ⊢; rcases hp : p_B[c.pc]? with _ | ins; trivial
            simp only [hp] at hqp ⊢; cases ins with | query _ _ _ _ => exact ⟨hqp.1, hqp.2.1, fun a ha => lt_of_lt_of_le (hqp.2.2 a ha) hAddr⟩ | _ => trivial
          · have hs' := hst st hsupp; cases st with
            | fault => exact hs' | next c' => exact ih c' hs'
            | halt _ _ => exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, fun a ha => lt_of_lt_of_le (hs'.2.2.2.1 a ha) hAddr, hs'.2.2.2.2⟩
    have monoC : ∀ fuel (c : RAMCfg r_B),
        ramCanonQueriesWhere (BhGA S ℓ) w (fun l bs => l ≤ n_q ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q) p_B T_B (fun _ => nAns) fuel c →
        ramCanonQueriesWhere (BhGA S ℓ) w (fun l bs => l ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q) p_B T_B (fun _ => nAns) fuel c := by
      intro fuel; induction fuel with
      | zero => intro _ _; trivial
      | succ _ ih =>
          rintro c ⟨h1, h2⟩; refine ⟨?_, fun st hst => ?_⟩
          · rcases hp : p_B[c.pc]? with _ | ins; trivial
            simp only [hp] at h1 ⊢; cases ins with | query _ _ _ _ => exact fun hT => ⟨le_trans (h1 hT).1 hnq, (h1 hT).2⟩ | _ => trivial
          · cases st with | next c' => exact ih c' (h2 (.next c') hst) | _ => trivial
    exact ⟨false, r_B, p_B, dOut_B, T_B, 0, Sp_B, fun _ => nAns, evalOracleRAM w RAMMacros.none p_B dOut_B T_B (),
      hDB, by omega, Nat.zero_le _, bhAnsBudgetBit0_le_sessionGameAnsBound S ℓ qep n, fun _ => le_rfl,
      deqOnAnsPred.of_eqOnAnsPred (eqOnAnsPred_of_eqOnAnsAt_imp (fun q a h => shortAnsAt_bh_mono (bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n) q a h.1) hEqA).symm,
      hC0, rfl, ⟨c₀, hLoad, monoH T_B c₀ hRH⟩, fun c₀ hL => monoC T_B c₀ (hCanon0 c₀ hL), rfl⟩
  | @withMPrim ansB T_B_exec c_B_exec W_B_exec hAns_lo hAns_hi hT_slack hc_slack g _ hQ_mp hSp hEqOn =>
    rcases hSp with ⟨Sp_B, r_B, p_B, dOut_B, hDB, hRun⟩
    obtain ⟨hHalts, hCanon, _, hEqG⟩ := hRun () (by simp [BitCodec.encode])
    have hBoolLen : (BitCodec.encode dOut_B).length = 1 := by cases dOut_B <;> rfl
    rw [hBoolLen] at hDB
    have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
    let SAt := MainSecurity.specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB)
    have hPres : ∀ (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) {m : ℕ},
        IsQueryBoundP X (fun q => q matches .inr (.inl _)) m →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB)) X)
          (fun q => q matches .inr (.inl _)) m := by
      intro X; induction X using OracleComp.inductionOn with
      | pure _ => intro _ _; simp
      | query_bind i _ ih =>
          intro m hB; rw [isQueryBoundP_query_bind_iff] at hB; rw [simulateQ_bind, simulateQ_spec_query]
          rcases i with u | (mpq | bhq)
          · change IsQueryBoundP (liftM ((unifSpec + SAt).query (.inl u)) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v (by simpa using hB.2 v)⟩
          · dsimp only [restrictAnsAt]; rw [bind_map_left]
            change IsQueryBoundP (liftM ((unifSpec + SAt).query (.inr (.inl mpq))) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (hB.1.resolve_left (by simp)), fun a => ih a.1 (by simpa using hB.2 a.1)⟩
          · dsimp only [restrictAnsAt]; rw [bind_map_left]
            change IsQueryBoundP (liftM ((unifSpec + SAt).query (.inr (.inr bhq))) >>= _) _ m
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun a => ih a.1 (by simpa using hB.2 a.1)⟩
    have hQ_mp_eval : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) (ansBudgetSum (mprimAnsBudget ℓ) ansB))
        (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())) (fun q => q matches .inr (.inl _)) c_B_exec := by
      unfold eqOnAnsAt at hEqG; rw [hEqG]; exact hPres (g ()) hQ_mp
    have hAns_loT : ∀ q, bhAnsBudgetTight S ℓ q ≤ ansB q := fun q => (bhAnsBudgetTight_le_bit0 S ℓ q).trans (hAns_lo q)
    have hEqPredRaw : eqOnAnsPred P_bh (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()))
        (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (g ())) :=
      eqOnAnsPred_of_eqOnAnsAt_imp (fun q a (h : P_bh q a) => shortAnsAt_bh_mono hAns_loT q a h.1)
        (eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (BhGA S ℓ) ansB hMp hEqG)
    have hDeqA := deqOnAnsPred_mono (fun q a (h : P_bh q a) => ⟨shortAnsAt_bh_mono hAns_loT q a h.1, h.2⟩) hEqOn
    exact ⟨true, r_B, p_B, dOut_B, T_B_exec, c_B_exec, Sp_B, ansB,
      simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()),
      hDB, by omega, hc_slack, hAns_lo, hAns_hi, hDeqA.trans (deqOnAnsPred.of_eqOnAnsPred hEqPredRaw.symm),
      hHalts, hCanon, hQ_mp_eval, rfl⟩

end MachineAndDescBounds

/-! ## §3. Atomic 2-Stage Machine-Execution Contract (`PrefLink2ExecSound`) & Master `PrefixSessMPrimLinker` / `SessLeafMPrimBoundB` Theorems -/

public section

/-- **Atomic `w = 64`-satisfiable 2-stage machine-execution correspondence (`PrefLink2ExecSound`).** -/
structure PrefLink2ExecSound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp : ℕ) (S : Setup) (ℓ : ℕ) : Prop where
  exec_link :
    LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    SetupFits32 S →
    ∀ (P_prim : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
      (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞),
      CryptoWellFormedPrimitivesδ P_prim →
      SpqrOutBounded P_prim →
      SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
    ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
    ∀ (w n T_B D_B_in c_B : ℕ),
      RAMWordWindow w →
      let nAns := sessionGameAnsBound ℓ qep n
      let nIO := sessionIOBound ℓ qep n
      let D_B := ramLinkFactor * D_B_in + D_comp
      modelWireMin ≤ n →
      RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) nIO →
      Fits w D_B →
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let counts := bhKindCounts b qStart qDR
      let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
      let MP : ModelPrimBundle ℓ Pt := ⟨P_prim, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let MP_args : ModelPrimArgs ℓ Pt := ⟨P_prim, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
      let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n
      let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
      let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ)
        (mprimAnsBudget ℓ) (fun _ => nAns)
      letI : ∀ t : (BhG S ℓ).Domain, BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec;
      ∀ (k : ℕ), k < qStart → ∀ (flip hasMPrimTag dOut_B : Bool)
        (R : TwoStageRAMTransducer) (S_R : ℕ)
        (r_B : ℕ) (p_B : RAMProgram r_B) (T_B_exec c_B_exec Sp_B : ℕ)
        (ansB : (BhGA S ℓ).Domain → ℕ)
        (B_cap B_raw : OracleComp (unifSpec + BhG S ℓ) Bool),
        R.descBits ≤ 2 ^ 50 →
        250 * R.descBits + 2 ^ 21 ≤ D_comp →
        R.r ≤ 256 →
        (∃ (T_unif T_split qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ),
          S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
          2 * T_unif +
            16 * (qInit + qTot * max (qPreK 0) (qPreK 1) + qCD +
              qRes + qTot * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
            3 * modelRAMTime S ℓ qep b qStart qs nIO + 2 ^ 17 * c ∧
          2 * T_split +
            16 * (qInit + counts 0 * max (qPreK 0) (qPostK 0) +
              counts 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
            3 * modelRAMTimeByKind S ℓ qep b qStart qs nIO +
              2 ^ 17 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ ∧
          R.tPre ≤ T_unif ∧ R.tPost ≤ T_unif ∧
          RAMTwoStageTotalTime R qTot T_unif ∧
          RAMKindBudget2 R w nIO 2 counts T_split ∧
          RAMStage1ChainHaltsOrAbortByKind (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts
            qInit qCD qRes qFin qPreK qPostK nIO nIO S_R ansChal ansChal (fun _ => True)
            (fun _ bs => bs.head? = some false)
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq)) →
        RAMStage1ChainHonestRespPred (prefixWire S ℓ Pt) R w RAMMacros.none 2 qTot qTot counts nIO
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          (fun _ => True) (fun _ _ => True)
          (MPrimSessHonest ℓ) (MPrimSessHonest ℓ) (fun _ => True) →
        ((∀ j : Fin 2,
            IsQueryBoundP
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot))
              (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
              (![0, c] j)) ∧
          (∀ p ∈ support
              (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                (R.eval1Kernel w RAMMacros.none (prefixWire S ℓ Pt) (fun _ => B_cap) () qTot)),
            ∀ j : Fin 2,
              IsQueryBoundP
                (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
                  (R.eval2Kernel w RAMMacros.none (prefixWire S ℓ Pt) p.2 flip qTot))
                (fun q => (match q with | .inl _ => false | .inr t => modelSessChalPreds ℓ Pt j t) = true)
                (![qs k, c] j))) →
        ramProgramBits p_B + 1 ≤ D_B_in →
        T_B_exec + 80 * c_B_exec ≤ T_B →
        c_B_exec ≤ c_B →
        (∀ q, bhAnsBudgetBit0 S ℓ q ≤ ansB q) →
        (∀ q, ansB q ≤ nAns) →
        BhTargetAdvPerInstanceBounded S B_cap b qStart qs →
        AdvGameBounded (prefixWire S ℓ Pt).game qTot counts nIO B_cap →
        eqOnAnsPred
          (fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a)
          B_cap B_raw →
        (if hasMPrimTag then
          RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + BhGA S ℓ) w p_B T_B_exec (qTot + c_B_exec) Sp_B
            (ansBudgetSum (mprimAnsBudget ℓ) ansB)
            (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
            (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + BhGA S ℓ) w
            (fun rawLen bs =>
              match bs with
              | false :: _ => True
              | _ => rawLen ≤ nIO + 1 ∧ ∃ q : (BhGA S ℓ).Domain, bs = true :: BitCodec.encode q)
            p_B T_B_exec (ansBudgetSum (mprimAnsBudget ℓ) ansB)
            (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
              (ansBudgetSum (mprimAnsBudget ℓ) ansB))
              (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()))
            (fun q => q matches .inr (.inl _)) c_B_exec ∧
          B_raw = simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ))
            (evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ())
         else
          c_B = 0 ∧ c_B_exec = 0 ∧
          RAMPhaseHaltsStepAt (BhGA S ℓ) w p_B T_B_exec qTot Sp_B (fun _ => nAns)
            (fun touched => ∀ a ∈ touched, a < 3 * 2 ^ (w - 4))
            (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
            (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
          RAMPhaseCanonQueriesWhere (BhGA S ℓ) w
            (fun rawLen bs => rawLen ≤ nIO ∧ ∃ q : (BhGA S ℓ).Domain, bs = BitCodec.encode q)
            p_B T_B_exec (fun _ => nAns)
            (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
          B_raw = evalOracleRAM w RAMMacros.none p_B dOut_B T_B_exec ()) →
        let ctx₀ : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
        ∃ (r : ℕ) (p₁ p₂ : RAMProgram r) (Sp : ℕ),
          ramProgramBits p₁ + ramProgramBits p₂ + 769 ≤ D_B ∧
          RAMPhaseHaltsStepAtTimed (MPrimGA ℓ Pt + SessGA ℓ) w p₁ T_ki c_pref Sp ansChal
            (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
            (fun out snap₁ t₁ q₁ =>
              (∃ (ctx : PrefixCtx) (rem : List Bool), BitCodec.decode out = some (ctx, rem)) ∧
              ∃ T₂ c₂ : ℕ,
                t₁ + T₂ ≤ T_ki ∧
                q₁ + c₂ ≤ c_pref ∧
                RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + SessGA ℓ) w p₂ T₂ (qs k + c₂) Sp ansChal
                  (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
                  (fun out₂ _ => ∃ (bOut : Bool) (rem : List Bool), BitCodec.decode out₂ = some (bOut, rem))
                  snap₁ [] ∧
                RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
                  (fun rawLen bs =>
                    match bs with
                    | false :: _ => True
                    | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
                  p₂ T₂ ansChal snap₁ [])
            (RAMSnapshot.empty r) [] ∧
          RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
            (fun _ bs => bs.head? = some false)
            p₁ T_ki ansChal (RAMSnapshot.empty r) [] ∧
          (∀ maxTime₁ maxTime₂ : ℕ,
            IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
              (RAMSnapshot.empty r) []) (fun q => q matches .inr (.inr _)) 0 ∧
            IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
              (RAMSnapshot.empty r) [] >>= fun res =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
              (fun q => q matches .inr (.inr _)) (qs k) ∧
            IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ maxTime₁
              (RAMSnapshot.empty r) [] >>= fun res =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ maxTime₂ res.2 [])
              (fun q => q matches .inr (.inl _)) c_pref) ∧
          (let g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × RAMSnapshot r) :=
             (fun p => (decodeOrDefault ctx₀ p.1, p.2)) <$>
               evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_ki
                 (RAMSnapshot.empty r) []
           let g₂ (o : PrefixCtx × RAMSnapshot r) :
               OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
             (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_ki
               o.2 []) >>= fun out => pure (decodeOrDefault false out)
           let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁)
           let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
           ∃ J_lk : ProbComp ((PrefixCtx × _) × (PrefixCtx × RAMSnapshot r)),
             Prod.fst <$> J_lk =ᵈ oa_cap ∧
             Prod.snd <$> J_lk =ᵈ oa_ram ∧
             ∀ z ∈ support J_lk,
               z.1.1 = z.2.1 ∧
               deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ)
                 (prefixStage2 (S := S) MP_args w qTot c R z.1.2 flip)
                 (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ z.2)))

private theorem isQueryBoundP_of_bind_right_mem_support2 {ι : Type} {T : OracleSpec ι} {α β : Type}
    (M : OracleComp T α) (N : α → OracleComp T β) (p : ι → Prop) [DecidablePred p] :
    ∀ {b : ℕ} {o : α}, o ∈ support M → IsQueryBoundP (M >>= N) p b → IsQueryBoundP (N o) p b := by
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _ ho h; simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; simpa using h
  | query_bind _ _ ih =>
      intro _ _ ho h; rw [bind_assoc, isQueryBoundP_query_bind_iff] at h
      rcases (mem_support_bind_iff _ _ _).1 ho with ⟨u, _, hou⟩
      exact isQueryBoundP_mono_nat (ih u hou (h.2 u)) (by split_ifs <;> omega)

private theorem isQueryBoundP_map_iff2 {ι : Type} {T : OracleSpec ι} {α β : Type}
    (f : α → β) (M : OracleComp T α) (p : ι → Prop) [DecidablePred p] (b : ℕ) :
    IsQueryBoundP (f <$> M) p b ↔ IsQueryBoundP M p b := by
  induction M using OracleComp.inductionOn generalizing b with
  | pure _ => simp
  | query_bind i mx ih =>
      change IsQueryBoundP (liftM (T.query i) >>= fun u => f <$> mx u) p b ↔ IsQueryBoundP (liftM (T.query i) >>= mx) p b
      rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
      exact and_congr_right fun _ => forall_congr' fun u => ih u _

private theorem liftProb_isQueryBoundP_zero {ι β : Type} {W : OracleSpec ι}
    {p : (unifSpec + W).Domain → Prop} [DecidablePred p] (hp0 : ∀ u, ¬ p (.inl u)) (d : ProbComp β) :
    IsQueryBoundP (liftM d : OracleComp (unifSpec + W) β) p 0 := by
  induction d using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u' mx' ih' =>
      change IsQueryBoundP ((liftM ((unifSpec + W).query (.inl u')) : OracleComp (unifSpec + W) _) >>=
        fun v => (liftM (mx' v) : OracleComp (unifSpec + W) β)) p 0
      rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (hp0 u'), fun v => by simpa [hp0 u'] using ih' v⟩

theorem isQueryBoundP_simMPrimAdv_inr {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ιW α : Type}
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (W : OracleSpec ιW) :
    ∀ (X : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α) {m : ℕ},
      IsQueryBoundP X (fun q => q matches .inr (.inr _)) m →
      IsQueryBoundP (simulateQ (simMPrimAdv ℓ Pt MP W) X) (fun q => q matches .inr _) m := by
  intro X; induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i _ ih =>
      intro m hB; rw [isQueryBoundP_query_bind_iff] at hB; rw [simulateQ_bind, simulateQ_spec_query]
      rcases i with u | ((p | p) | wq)
      · change IsQueryBoundP (liftM ((unifSpec + W).query (.inl u)) >>= _) _ m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v (by simpa using hB.2 v)⟩
      · exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := m) (liftProb_isQueryBoundP_zero (fun _ => by simp) _) fun a _ => ih a (by simpa using hB.2 a)) (by omega)
      · exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := m) (liftProb_isQueryBoundP_zero (fun _ => by simp) _) fun a _ => ih a (by simpa using hB.2 a)) (by omega)
      · change IsQueryBoundP (liftM ((unifSpec + W).query (.inr wq)) >>= _) _ m
        rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inr (hB.1.resolve_left (by simp)), fun a => ih a (m := m - 1) (by simpa using hB.2 a)⟩

theorem support_simulateQ_subset {ιS ιT α : Type} {S : OracleSpec ιS} {T : OracleSpec ιT}
    (impl : QueryImpl S (OracleComp T)) :
    ∀ (X : OracleComp S α) {y : α}, y ∈ support (simulateQ impl X) → y ∈ support X := by
  intro X; induction X using OracleComp.inductionOn with
  | pure _ => intro _ hy; simpa using hy
  | query_bind i _ ih =>
      intro _ hy; rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hy
      obtain ⟨u, _, hy'⟩ := hy; exact (mem_support_bind_iff _ _ _).2 ⟨u, mem_support_query (spec := S) i u, ih u hy'⟩

theorem support_stageOneAsProbComp_subset_restrictAnsAt {ℓ : ℕ} {α : Type} (ansB : (SessGA ℓ).Domain → ℕ) :
    ∀ (Y : OracleComp (unifSpec + SessGA ℓ) α), IsQueryBoundP Y (fun q => q matches .inr _) 0 →
      ∀ {o : α}, o ∈ support (stageOneAsProbComp Y) → o ∈ support (simulateQ (restrictAnsAt (spec := SessGA ℓ) ansB) Y) := by
  intro Y; induction Y using OracleComp.inductionOn with
  | pure _ => intro _ _ ho; unfold stageOneAsProbComp at ho; simpa using ho
  | query_bind i _ ih =>
      intro hB o ho; rw [isQueryBoundP_query_bind_iff] at hB; rcases i with u | _
      · unfold stageOneAsProbComp at ho; rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at ho
        obtain ⟨v, _, ho'⟩ := ho; rw [simulateQ_bind, simulateQ_spec_query]
        change o ∈ support (liftM ((unifSpec + specAnsAt (SessGA ℓ) ansB).query (.inl u)) >>= _)
        exact (mem_support_bind_iff _ _ _).2 ⟨v, mem_support_query (spec := unifSpec + specAnsAt (SessGA ℓ) ansB) (.inl u) v, ih v (by simpa using hB.2 v) ho'⟩
      · have := hB.1.resolve_left (by simp); omega

private theorem ramRunHaltsStepAtTimed_supportAnsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w maxT Q Sp : ℕ} {p : RAMProgram r}
    {ansBudget : W.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → Prop} :
    ∀ (fuel : ℕ) (c : RAMCfg r), ramRunHaltsStepAtTimed W w p maxT Q Sp ansBudget memOK post fuel c →
      ∀ res ∈ supportAnsAt (spec := W) ansBudget (ramRunWithin w RAMMacros.none p maxT fuel c),
        ∃ out c', res = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ c'.time c'.queries
  | 0, _, h => False.elim h
  | fuel + 1, _, ⟨_, _, _, _, _, hStep⟩ => fun res hres => by
      unfold ramRunWithin at hres; dsimp only [supportAnsAt] at hres hStep ⊢; rw [simulateQ_bind] at hres
      rcases (mem_support_bind_iff _ _ _).1 hres with ⟨st, hst, hcont⟩
      have hst' := hStep st hst; cases st with
      | fault => exact False.elim hst'
      | halt out c' => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; exact ⟨out, c', hcont, hst'.2.2.2.2⟩
      | next c' => exact ramRunHaltsStepAtTimed_supportAnsAt fuel c' hst' res hcont

private theorem evalRAMPhase_supportAnsAt_of_haltsTimed {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {r w T Q Sp : ℕ} {p : RAMProgram r}
    {ansBudget : W.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (h : RAMPhaseHaltsStepAtTimed W w p T Q Sp ansBudget memOK post snap bs) :
    ∀ o ∈ supportAnsAt (spec := W) ansBudget (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs),
      ∃ t₁ q₁, post o.1 o.2 t₁ q₁ := by
  obtain ⟨c₀, hLoad, hRun⟩ := h; intro o ho
  dsimp only [supportAnsAt, evalRAMPhase, ramRunPhase] at ho; rw [hLoad, simulateQ_bind] at ho
  rcases (mem_support_bind_iff _ _ _).1 ho with ⟨res, hres, hcont⟩
  obtain ⟨out, c', rfl, hPost⟩ := ramRunHaltsStepAtTimed_supportAnsAt T c₀ hRun res hres
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hcont; subst hcont; exact ⟨c'.time, c'.queries, hPost⟩

theorem ramStepWithin_eqOnAnsAt_of_noFault_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ} {c : RAMCfg r} (hLe : T₁ ≤ T₂)
    (hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansBudget (ramStepWithin (spec := W) w RAMMacros.none T₁ p c)) :
    simulateQ (restrictAnsAt (spec := W) ansBudget) (ramStepWithin (spec := W) w RAMMacros.none T₁ p c) =
      simulateQ (restrictAnsAt (spec := W) ansBudget) (ramStepWithin (spec := W) w RAMMacros.none T₂ p c) := by
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | instr
  · exact absurd (by unfold supportAnsAt ramStepWithin; simp [hp]) hNoFault
  · dsimp only; by_cases hPre₁ : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T₁
    · simp only [hPre₁, le_trans hPre₁ hLe, ↓reduceIte, simulateQ_bind]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hF : ∀ st', st' ∈ supportAnsAt (spec := W) ansBudget (ramStep w RAMMacros.none p c) →
          (match st' with | .fault => True | .next c' => ¬ c'.time ≤ T₁ | .halt _ c' => ¬ c'.time ≤ T₁) → False := fun st' hst' hBad => by
        apply hNoFault; dsimp only [supportAnsAt]; unfold ramStepWithin
        simp only [hp, hPre₁, ↓reduceIte, simulateQ_bind, mem_support_bind_iff]
        exact ⟨st', hst', by cases st' with | fault => simp | next _ | halt _ _ => simp only [show ¬ _ ≤ T₁ by omega, ↓reduceIte]; simp⟩
      cases st with
      | fault => exact False.elim (hF .fault hst trivial)
      | next c' => by_cases ht : c'.time ≤ T₁; simp [ht, le_trans ht hLe]; exact False.elim (hF (.next c') hst ht)
      | halt out c' => by_cases ht : c'.time ≤ T₁; simp [ht, le_trans ht hLe]; exact False.elim (hF (.halt out c') hst ht)
    · exact absurd (by unfold supportAnsAt ramStepWithin; simp [hp, hPre₁]) hNoFault

theorem ramRunWithin_eqOnAnsAt_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} (hLe : T₁ ≤ T₂) :
    ∀ {fuel₁ fuel₂ : ℕ} {c : RAMCfg r}, fuel₁ ≤ fuel₂ →
      ramRunHaltsAt W w p T₁ Q Sp ansBudget memOK post fuel₁ c →
      simulateQ (restrictAnsAt (spec := W) ansBudget) (ramRunWithin (spec := W) w RAMMacros.none p T₁ fuel₁ c) =
        simulateQ (restrictAnsAt (spec := W) ansBudget) (ramRunWithin (spec := W) w RAMMacros.none p T₂ fuel₂ c)
  | 0, _, _, _, h => False.elim h
  | _ + 1, 0, _, _, _ => by omega
  | fuel₁ + 1, fuel₂ + 1, c, _, ⟨_, _, _, _, _, hStep⟩ => by
      have hNoFault : RAMStep.fault ∉ supportAnsAt (spec := W) ansBudget (ramStepWithin (spec := W) w RAMMacros.none T₁ p c) := fun hF => hStep .fault hF
      simp only [ramRunWithin, simulateQ_bind, ← ramStepWithin_eqOnAnsAt_of_noFault_le hLe hNoFault]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun st hst => ?_
      cases st with
      | fault => exact False.elim (hNoFault hst)
      | halt _ _ => rfl
      | next c' => exact ramRunWithin_eqOnAnsAt_of_halts_le hLe (by omega) (hStep (.next c') hst)

theorem evalRAMPhase_eqOnAnsAt_of_halts_le {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T₁ T₂ Q Sp : ℕ} {p : RAMProgram r} {ansBudget : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hLe : T₁ ≤ T₂) (hHalts : RAMPhaseHaltsStepAt W w p T₁ Q Sp ansBudget memOK post snap bs) :
    eqOnAnsAt (spec := W) ansBudget (evalRAMPhase (spec := W) w RAMMacros.none p T₁ snap bs)
      (evalRAMPhase (spec := W) w RAMMacros.none p T₂ snap bs) := by
  obtain ⟨c₀, hLoad, hRun⟩ := hHalts; unfold eqOnAnsAt evalRAMPhase ramRunPhase
  rw [hLoad, simulateQ_bind, simulateQ_bind, ramRunWithin_eqOnAnsAt_of_halts_le hLe hLe hRun]

theorem isQueryBoundP_restrictAnsPred_pres {ι : Type} {W : OracleSpec ι}
    (P : (q : W.Domain) → W.Range q → Prop) (pred : W.Domain → Bool) {α : Type} :
    ∀ (X : OracleComp (unifSpec + W) α) {m : ℕ}, IsQueryBoundP X (fun q => liftPred pred q = true) m →
      IsQueryBoundP (simulateQ (restrictAnsPred (spec := W) P) X) (fun q => liftPred pred q = true) m := by
  intro X; induction X using OracleComp.inductionOn with
  | pure _ => intro _ _; simp
  | query_bind i _ ih =>
      intro m hB; rw [isQueryBoundP_query_bind_iff] at hB; rcases i with u | wq
      · rw [sim_restrict_inl, isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v (by simpa using hB.2 v)⟩
      · rw [sim_restrict_inr, isQueryBoundP_query_bind_iff]; exact ⟨hB.1, fun a => ih a.1 (hB.2 a.1)⟩

theorem ramCanonQueriesWhere_sess_noLong {Pt : Type} [BitCodec Pt]
    {ℓ w r nIO nAns maxT : ℕ} (hw0 : 0 < w) {p₂ : RAMProgram r} :
    let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
    let badChal : (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal).Domain → Prop :=
      fun q => (match q with | .inr (.inr sq) => decide (nIO < (BitCodec.encode sq).length) | _ => false) = true
    ∀ (fuel : ℕ) (c : RAMCfg r),
      ramCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
        p₂ maxT ansChal fuel c →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal) (ramRunWithin w RAMMacros.none p₂ maxT fuel c)) badChal 0 := by
  intro ansChal badChal
  have hStep0 : ∀ (c : RAMCfg r),
      (match p₂[c.pc]? with
       | some (.query ptr len _ _) => c.time + 1 + wordsFor w (c.data.regs len) ≤ maxT →
           (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
             (c.data.regs len) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len))
       | _ => True) →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal) (ramStepWithin w RAMMacros.none maxT p₂ c)) badChal 0 := by
    intro c hQ; unfold ramStepWithin; rcases hp : p₂[c.pc]? with _ | instr
    · simp
    · simp only [hp] at hQ; dsimp only; split_ifs with hPre
      · rw [simulateQ_bind]
        refine isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) ?_ fun st _ => by cases st <;> (dsimp only; try split_ifs) <;> simp) (Nat.add_zero _).le
        unfold ramStep; rw [hp]; cases instr with
        | copy _ _ | load _ _ | store _ _ | jump _ | branch _ _ => dsimp only; simp
        | const _ _ | bin _ _ _ _ | halt _ _ => dsimp only; split_ifs <;> simp
        | «macro» _ _ _ _ _ => dsimp only [RAMMacros.none]; split_ifs <;> simp
        | rand _ _ =>
            dsimp only; rw [simulateQ_bind]
            change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal) (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inl _))) >>= _) badChal 0
            rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal).query (.inl _)) >>= _) badChal 0
            rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [badChal]), fun _ => by split_ifs <;> simp⟩
        | query ptr len _ _ =>
            dsimp only at hQ ⊢; simp only [ramInstrPreCost] at hPre; have hQ' := hQ (by omega); split_ifs
            · rcases hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + SessGA ℓ).Domain) (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨qr, rem⟩
              · simp
              · dsimp only; rw [simulateQ_bind]
                change IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal) (liftM ((unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).query (.inr qr))) >>= _) badChal 0
                rw [simulateQ_spec_query]; dsimp only [restrictAnsAt]; rw [bind_map_left]
                change IsQueryBoundP (liftM ((unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal).query (.inr qr)) >>= _) badChal 0
                rw [isQueryBoundP_query_bind_iff]
                have hNotBad : ¬ badChal (.inr qr) := by
                  rcases qr with _ | sq; simp [badChal]
                  rcases hBs : unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len) with _ | ⟨hd, tl⟩
                  · rw [hBs] at hDec; simp [BitCodec.decode] at hDec
                  · cases hd
                    · rw [hBs] at hDec; obtain ⟨⟨_, _⟩, _, hEq⟩ := Option.map_eq_some_iff.1 hDec; simp at hEq
                    · rw [hBs] at hQ' hDec; obtain ⟨hRawLe, sq', hBsEq⟩ := hQ'
                      rw [(List.cons.inj hBsEq).2] at hDec
                      have hLawSq := (lawful_sessG_domain ℓ) sq' []; rw [List.append_nil] at hLawSq
                      change (BitCodec.decode (α := (SessGA ℓ).Domain) (BitCodec.encode sq')).map _ = _ at hDec
                      rw [hLawSq] at hDec; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec; rcases hDec with ⟨rfl, _⟩
                      have hUnpLen := unpackWords_length hw0 c.data.mem (c.data.regs ptr) (c.data.regs len)
                      rw [hBs, hBsEq, List.length_cons] at hUnpLen; simp only [badChal, decide_eq_true_eq]; omega
                exact ⟨Or.inl hNotBad, fun _ => by simp only [hNotBad, ↓reduceIte]; split_ifs <;> simp⟩
            · simp
      · simp
  intro fuel; induction fuel with
  | zero => intro _; simp [ramRunWithin]
  | succ _ ih =>
      rintro c ⟨hQ, hNext⟩; simp only [ramRunWithin, simulateQ_bind]
      refine isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (hStep0 c hQ) fun st hst => ?_) (Nat.add_zero _).le
      cases st with | next c' => exact ih c' (hNext (.next c') hst) | _ => simp

theorem allQueriesFit_of_canonQueriesWhere_sess {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w r nIO nAns T₂ : ℕ} (hw0 : 0 < w)
    (MP : ModelPrimBundle ℓ Pt)
    (hMp : AnswersFitAt (mprimAnsBudget ℓ)
      (primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam))
    {p₂ : RAMProgram r} {snap : RAMSnapshot r}
    (hCan : RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
      (fun rawLen bs => match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessGA ℓ).Domain, bs = true :: BitCodec.encode sq)
      p₂ T₂ (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) snap []) :
    let g₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
      (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ snap []) >>= fun out => pure (decodeOrDefault false out)
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns)) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₂))
      (fun q => liftPred (spec := SessGA ℓ) (fun t : (SessGA ℓ).Domain => decide (nIO < (BitCodec.encode t).length)) q = true) 0 := by
  intro g₂
  let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let badChal : (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal).Domain → Prop :=
    fun q => (match q with | .inr (.inr sq) => decide (nIO < (BitCodec.encode sq).length) | _ => false) = true
  have hg2_0 : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal) g₂) badChal 0 := by
    dsimp only [g₂]; rw [simulateQ_bind, simulateQ_map, bind_map_left]
    refine isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) ?_ fun _ _ => by simp) (Nat.add_zero _).le
    unfold evalRAMPhase ramRunPhase; cases hLoad : ramLoad w snap [] with
    | none => simp
    | some c₀ =>
        rw [simulateQ_bind]
        exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (ramCanonQueriesWhere_sess_noLong hw0 T₂ c₀ (hCan c₀ hLoad)) fun res _ => by cases res <;> simp) (Nat.add_zero _).le
  rw [simulateQ_restrictAnsAt_simMPrimAdv ℓ MP (SessGA ℓ) (fun _ => nAns) hMp g₂]
  have go : ∀ {β : Type} (Z : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal) β),
      IsQueryBoundP Z badChal 0 →
      IsQueryBoundP (simulateQ (simMPrimSubAt ℓ MP (SessGA ℓ) (fun _ => nAns) hMp) Z)
        (fun q => liftPred (spec := SessGA ℓ) (fun t : (SessGA ℓ).Domain => decide (nIO < (BitCodec.encode t).length)) q = true) 0 := by
    intro β Z; induction Z using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind i _ ih =>
        intro hBZ; rw [isQueryBoundP_query_bind_iff] at hBZ; rw [simulateQ_bind, simulateQ_spec_query]
        rcases i with u | ((_ | _) | sq)
        · change IsQueryBoundP (liftM ((unifSpec + specAnsAt (SessGA ℓ) (fun _ => nAns)).query (.inl u)) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp), fun v => ih v (by simpa [badChal] using hBZ.2 v)⟩
        · dsimp only [simMPrimSubAt]; rw [bind_assoc]
          exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (liftProb_isQueryBoundP_zero (fun _ => by simp) _) fun _ _ => by simp only [pure_bind]; exact ih _ (by simpa [badChal] using hBZ.2 _)) (Nat.add_zero _).le
        · dsimp only [simMPrimSubAt]; rw [bind_assoc]
          exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (n := 0) (m := 0) (liftProb_isQueryBoundP_zero (fun _ => by simp) _) fun _ _ => by simp only [pure_bind]; exact ih _ (by simpa [badChal] using hBZ.2 _)) (Nat.add_zero _).le
        · have hNotLong : ¬ decide (nIO < (BitCodec.encode sq).length) = true := by rcases hBZ.1 with hF | _; simpa [badChal] using hF; omega
          dsimp only [simMPrimSubAt]; rw [bind_assoc]
          change IsQueryBoundP (liftM ((unifSpec + specAnsAt (SessGA ℓ) (fun _ => nAns)).query (.inr sq)) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simpa using hNotLong), fun _ => by simp only [pure_bind, liftPred_inr, hNotLong]; exact ih _ (by simpa [badChal, hNotLong] using hBZ.2 _)⟩
  exact go _ hg2_0

/-- **Complete proof of `PrefixSessMPrimLinker D_comp S ℓ` from `PrefLink2ExecSound`.** -/
theorem prefixSessMPrimLinker_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {D_comp : ℕ} {S : Setup} {ℓ : ℕ}
    (hExec : PrefLink2ExecSound (Pt := Pt) D_comp S ℓ) :
    PrefixSessMPrimLinker (Pt := Pt) D_comp S ℓ := by
  intro hComp hLaw hPtFixed hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
    b qStart qs hq32 w n T_B D_B_in c_B hWin _nAns _nIO _D_B hnMin hW hFitsDB
    _qDR _qInst _qTot _MP _T_ki _c_pref _Re B_A hBh hFitIO hBhRAM k hk flip
  let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR; let counts := bhKindCounts b qStart qDR
  let c := bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let MP_args : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  let T_ki := modelTimeKi S ℓ qep b qStart qs T_B n; let c_pref := c_B + 2 * modelAdvKMPrimCap S ℓ qep b qStart qs
  let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := SessGA ℓ) (mprimAnsBudget ℓ) (fun _ => nAns)
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨kPt, hkPt512, hkPtEq⟩ := hPtFixed
  have hPt512 : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => by rw [hkPtEq p]; exact hkPt512
  have hMp := mprim_shortAnsAt ℓ Pt hPt512 MP hP hSpqr
  obtain ⟨R, hRDesc50, hRDComp, hRr, ⟨S_R, T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK,
      hSR, hTUnif, hTSplit, htPre, htPost, hTotTime, hKindB, hChainHalt⟩, hHonestR, hQueryCapsR, hReSampCoup⟩ :=
    hComp hLaw ⟨kPt, hkPt512, hkPtEq⟩ hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n hWin hnMin (modelRAMWidthOK_comp_nIO_of_addrBudget hW) k hk
  obtain ⟨hasMPrimTag, r_B, p_B, dOut_B, T_B_exec, c_B_exec, Sp_B, ansB, B_raw,
      hPB_bits, hTB_slack, hcB_le, hAns_lo, hAns_hi, hDeqARaw, hBranchB⟩ :=
    extractBRaw (qep := qep) (n := n) hPt512 hP hSpqr hBhRAM
  obtain ⟨hBhCap, hAdvCap, hEqCapRaw, hDeqACap⟩ := mkBCap_spec (Pt := Pt) w S ℓ b qStart qs nIO hBh hFitIO hDeqARaw
  let B_cap := mkBCap b qStart qs nIO B_raw
  have hAdvA := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  have hCapsA := hQueryCapsR B_A hBh hAdvA; have hCapsCap := hQueryCapsR B_cap hBhCap hAdvCap
  obtain ⟨r, p₁, p₂, Sp, hDescP, hHaltsP1, hCanonP1, hSyntQ, ⟨J_lk, hJ_lk1, hJ_lk2, hJ_lk_supp⟩⟩ :=
    hExec.exec_link hLaw ⟨kPt, hkPt512, hkPtEq⟩ hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG
      b qStart qs hq32 w n T_B D_B_in c_B hWin hnMin hW hFitsDB k hk flip hasMPrimTag dOut_B
      R S_R r_B p_B T_B_exec c_B_exec Sp_B ansB B_cap B_raw hRDesc50 hRDComp hRr
      ⟨T_unif, T_split, qInit, qCD, qRes, qFin, qPreK, qPostK, hSR, hTUnif, hTSplit, htPre, htPost, hTotTime, hKindB, hChainHalt⟩
      hHonestR ⟨hCapsCap.1, fun p hp j => hCapsCap.2 p hp flip j⟩
      hPB_bits hTB_slack hcB_le hAns_lo hAns_hi hBhCap hAdvCap hEqCapRaw hBranchB
  let ctx₀ : PrefixCtx := (bhIdKeyOf [], bhIdKeyOf [], 0)
  let g₁ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) (PrefixCtx × RAMSnapshot r) :=
    (fun p => (decodeOrDefault ctx₀ p.1, p.2)) <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_ki (RAMSnapshot.empty r) []
  let g₂ (o : PrefixCtx × RAMSnapshot r) : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
    (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_ki o.2 []) >>= fun out => pure (decodeOrDefault false out)
  let oa_ram := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₁)
  let A_sm_raw (o : PrefixCtx × RAMSnapshot r) : SessAdv ℓ := simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) (g₂ o)
  let A_sm_ram (o : PrefixCtx × RAMSnapshot r) : SessAdv ℓ := abortOnCap (fun _ => true) (qs k) false (abortLongQueries nIO false (A_sm_raw o))
  have hg1_inr : IsQueryBoundP g₁ (fun q => q matches .inr (.inr _)) 0 := (isQueryBoundP_map_iff2 ..).2 (hSyntQ T_ki T_ki).1
  have hg12_bind_eq : (g₁ >>= g₂) = ((evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₁ T_ki (RAMSnapshot.empty r) [] >>= fun res =>
      evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T_ki res.2 []) >>= fun res2 => pure (decodeOrDefault false res2.1)) := by
    dsimp only [g₁, g₂]; rw [bind_map_left]; simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
  have hg12_inr : IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inr _)) (qs k) := by
    rw [hg12_bind_eq]; exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (m := 0) (hSyntQ T_ki T_ki).2.1 fun _ _ => by simp) (Nat.add_zero _).le
  have hg12_inl : IsQueryBoundP (g₁ >>= g₂) (fun q => q matches .inr (.inl _)) c_pref := by
    rw [hg12_bind_eq]; exact isQueryBoundP_mono_nat (OracleComp.isQueryBoundP_bind (m := 0) (hSyntQ T_ki T_ki).2.2 fun _ _ => by simp) (Nat.add_zero _).le
  have hg2_inr : ∀ o ∈ support g₁, IsQueryBoundP (g₂ o) (fun q => q matches .inr (.inr _)) (qs k) :=
    fun o ho => isQueryBoundP_of_bind_right_mem_support2 g₁ g₂ _ ho hg12_inr
  have hMQ_ram : ∀ o ∈ support oa_ram, MakesAtMostQueries (A_sm_ram o) (qs k) := fun _ _ =>
    isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢) (isQueryBoundP_abortOnCap_self (fun _ => true) (qs k) false _)
  have hFit_ram : ∀ o ∈ support oa_ram, AllGameQueriesFit nIO (A_sm_ram o) := fun _ _ =>
    allGameQueriesFit_abortOnCap _ _ false (allGameQueriesFit_abortLongQueries nIO false _)
  have hEqAt_ram : ∀ o ∈ support oa_ram, eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) (A_sm_ram o) (A_sm_raw o) := by
    intro o ho_ram
    have hSim1 := isQueryBoundP_simMPrimAdv_inr ℓ MP (SessGA ℓ) g₁ (m := 0)
      (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | (_ | _) <;> simp at h ⊢) hg1_inr)
    have ho_sim1 := support_stageOneAsProbComp_subset_restrictAnsAt (fun _ => nAns) _
      (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | _ <;> simp at h ⊢) hSim1) ho_ram
    rw [simulateQ_restrictAnsAt_simMPrimAdv ℓ MP (SessGA ℓ) (fun _ => nAns) hMp g₁] at ho_sim1
    have ho_ans1 : o ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal g₁ := support_simulateQ_subset _ _ ho_sim1
    have ho_g1 : o ∈ support g₁ := support_simulateQ_subset _ _ ho_ans1
    dsimp only [g₁, supportAnsAt] at ho_ans1; rw [simulateQ_map, support_map, Set.mem_image] at ho_ans1
    obtain ⟨res₁, hres₁, hresEq⟩ := ho_ans1
    obtain ⟨t₁, _, -, T₂, _, hT2_le, -, hHaltsP2, hCanonP2⟩ := evalRAMPhase_supportAnsAt_of_haltsTimed hHaltsP1 res₁ hres₁
    have ho2_eq : o.2 = res₁.2 := by rw [← hresEq]
    rw [← ho2_eq] at hHaltsP2 hCanonP2
    have hPhaseEq := evalRAMPhase_eqOnAnsAt_of_halts_le (by omega : T₂ ≤ T_ki) hHaltsP2
    let g₂_T₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) Bool :=
      (Prod.fst <$> evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p₂ T₂ o.2 []) >>= fun out => pure (decodeOrDefault false out)
    have hRaw_eqAt : eqOnAnsAt (spec := SessGA ℓ) (fun _ => nAns) (simulateQ (simMPrimAdv ℓ Pt MP (SessGA ℓ)) g₂_T₂) (A_sm_raw o) :=
      eqOnAnsAt_simMPrimAdv_of_eqOnAnsAt ℓ MP (SessGA ℓ) (fun _ => nAns) hMp (by
        unfold eqOnAnsAt at hPhaseEq ⊢; dsimp only [g₂_T₂, g₂]; rw [simulateQ_bind, simulateQ_bind, simulateQ_map, simulateQ_map, hPhaseEq])
    have hEqLong := eqOnAnsPred_abortLongQueries_of_noLong (ShortAnsAt (SessGA ℓ) (fun _ => nAns)) nIO false (A_sm_raw o) (by
      change IsQueryBoundP (simulateQ (restrictAnsAt (spec := SessGA ℓ) (fun _ => nAns)) (A_sm_raw o)) _ 0
      unfold eqOnAnsAt at hRaw_eqAt; rw [← hRaw_eqAt]; exact allQueriesFit_of_canonQueriesWhere_sess hw0 MP hMp hCanonP2)
    have hRawQ : IsQueryBoundP (A_sm_raw o) (fun q => liftPred (spec := SessGA ℓ) (fun _ => true) q = true) (qs k) :=
      isQueryBoundP_mono_pred _ (fun q h => by cases q <;> simp at h ⊢)
        (isQueryBoundP_simMPrimAdv_inr ℓ MP (SessGA ℓ) (g₂ o) (m := qs k)
          (isQueryBoundP_mono_pred _ (fun q h => by rcases q with _ | (_ | _) <;> simp at h ⊢) (hg2_inr o ho_g1)))
    exact (eqOnAnsPred_abortOnCap_of_isQueryBoundP _ (fun _ => true) (qs k) false _ (by
      unfold eqOnAnsPred at hEqLong; rw [hEqLong]; exact isQueryBoundP_restrictAnsPred_pres _ (fun _ => true) (A_sm_raw o) hRawQ)).trans hEqLong
  refine ⟨RAMSnapshot r, oa_ram, A_sm_ram,
    ⟨hMQ_ram, hFit_ram, r, p₁, p₂, id, Sp, hDescP, hHaltsP1, hCanonP1, hSyntQ, ctx₀, g₁, g₂, hg1_inr, hg2_inr, hg12_inl,
      by unfold eqOnAnsAt; rw [Prod.map_id, id_map], EvalDistEq.refl _, fun _ _ => rfl, hEqAt_ram⟩, ?_⟩
  let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
    Prod.fst <$> gameRTrackHalted sampledSessionPqrOf C.F K
      (sessionSchemeFixedSpk (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
      3 qep (configRefuseEarlyBobCorr decT encT) X
  let oa_rs := stageOneAsProbComp ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval1 (fun _ => B_A) () qTot false)
  let oa_raw := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_A)
  let oa_cap := stageOneAsProbComp (prefixStage1 MP_args w qTot c R B_cap)
  have hNE_sess : ∀ q : (SessG ℓ).Domain, ∃ a, SessHonestAns ℓ q a := fun q => ⟨sessNoneDflt ℓ q, sessNoneDflt_honest ℓ q⟩
  have hMQ_dsl := (Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.sessionTracked_bias_le_redsHalted
    (Pt := Pt) S ℓ P C K qep decT encT hP.toWellFormedPrimitivesδ b qStart qs B_A
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound.targetAdvPerInstanceBounded_of_bh hBh)).2.1
  have hMQ_rs : ∀ o₂ ∈ support oa_rs, MakesAtMostQueries ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o₂.2 flip qTot false) (qs k) := fun o₂ ho₂ =>
    (isQueryBoundP_eval2_reSampR2_iff (e2eSessionReSampFn ℓ Pt w hw0) (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampR_deq w hw0)
      (fun _ _ => by dsimp only [CryptoVerification.E2E.Costed.e2eSessionTargetIface]; simp)
      (fun u => by change (liftM ((unifSpec + SessG ℓ).query (.inl u)) : OracleComp (unifSpec + SessG ℓ) _).IsQueryBoundP (· matches Sum.inr _) 0; rw [isQueryBoundP_query_iff]; intro h; simp at h)
      (Re.prefixRed k) o₂.2 flip qTot false (qs k)).mpr
      (hMQ_dsl k hk o₂ (by change o₂ ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)); rwa [← support_stageOne_reSampR2 w hw0 (Re.prefixRed k) (fun _ => B_A) () qTot false]) flip)
  have hRunTrackCongr : ∀ {idA idB s} {X₁ X₂ : SessAdv ℓ},
      MakesAtMostQueries X₁ (qs k) → deqOnAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) X₁ X₂ →
      runTrack idA idB s X₁ =ᵈ runTrack idA idB s X₂ := by
    intro idA idB s X₁ X₂ hMQ1 hD
    exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ C K idA idB qep (qs k) (hq32 k hk) s decT encT _ _ hMQ1
      (isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢)
        (isQueryBoundP_restrictAnsPred_of_deqOnAnsPred hNE_sess hD (pred := fun _ => true)
          (isQueryBoundP_mono_pred _ (fun q hq => by cases q <;> simp at hq ⊢) hMQ1))) hD).map Prod.fst
  obtain ⟨J_comp, hJ_comp1, hJ_comp2, hJ_comp_supp⟩ := hReSampCoup B_A hBh hFitIO flip
  have hDeq1 := deq_bind_of_joint J_comp hJ_comp1 hJ_comp2
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 ((reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) (Re.prefixRed k)).eval2 o.2 flip qTot false))
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip)) fun p hp => by
      obtain ⟨hCtx, hDeqP⟩ := hJ_comp_supp p hp; rcases p with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hp1 : ((idA₁, idB₁, s₁), st₁) ∈ support oa_rs := by
        dsimp only [oa_rs, Re, qTot, qDR, qInst]; rw [← support_eq_of_evalDistEq hJ_comp1, support_map]; exact ⟨_, hp, rfl⟩
      exact hRunTrackCongr (hMQ_rs _ hp1) hDeqP
  have hqk_le_qDR : qs k ≤ qDR := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  have hDeq2 := prefixStage_runTrack_deq_of_deqOnAnsPred S ℓ MP_args qep w qTot (qs k) c nIO counts R flip
    hPt512 hP hSpqr (hq32 k hk) (by dsimp only [qTot]; omega) hHonestR hAdvA hAdvCap
    ⟨hCapsA.1, fun p hp j => hCapsA.2 p hp flip j⟩ ⟨hCapsCap.1, fun p hp j => hCapsCap.2 p hp flip j⟩ hDeqACap
  have hHonImp : ∀ (smq : (SessG ℓ).Domain) (a : (SessG ℓ).Range smq), SessHonestAns ℓ smq a → ShortAnsAt (SessG ℓ) (fun _ => nAns) smq a := fun smq a ⟨hSh, _⟩ => by
    have hTightLe : bhAnsBudgetTight S ℓ (.inr ⟨0, smq⟩) ≤ nAns := bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n (.inr ⟨0, smq⟩)
    have hEq := ModelSessLeafLink.sessHonestAnsBudget_eq_bhAnsBudgetTight S ℓ 0 smq
    unfold ShortAnsAt at hSh ⊢; dsimp only [nAns] at hSh hTightLe ⊢; omega
  have hDeq3 := deq_bind_of_joint J_lk hJ_lk1 hJ_lk2
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (prefixStage2 (S := S) MP_args w qTot c R o.2 flip))
    (fun o => runTrack o.1.1 o.1.2.1 o.1.2.2 (A_sm_ram o)) fun z hz => by
      obtain ⟨hCtx, hDeqZ⟩ := hJ_lk_supp z hz; rcases z with ⟨⟨⟨idA₁, idB₁, s₁⟩, st₁⟩, ⟨⟨idA₂, idB₂, s₂⟩, st₂⟩⟩
      rcases Prod.mk.inj hCtx with ⟨rfl, hCtx'⟩; rcases Prod.mk.inj hCtx' with ⟨rfl, rfl⟩
      have hz2 : ((idA₁, idB₁, s₁), st₂) ∈ support oa_ram := by
        rw [← support_eq_of_evalDistEq hJ_lk2, support_map, Set.mem_image]; exact ⟨_, hz, rfl⟩
      exact (hRunTrackCongr (hMQ_ram _ hz2) ((deqOnAnsPred.of_eqOnAnsPred (eqOnAnsPred_of_eqOnAnsAt_imp hHonImp (hEqAt_ram _ hz2))).trans hDeqZ.symm)).symm
  exact hDeq1.trans (hDeq2.trans hDeq3)

/-- **Master `SessLeafMPrimBoundB` theorem from `CompiledHaltedPrefixForNative` +
`PrefLink2ExecSound` + `hSessFam`** (shared 1:1 between Lemma 3 and Main CLI, zero `Cli` imports). -/
theorem sessLeafMPrimBoundB_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp D_sess : ℕ) (S : Setup) (ℓ : ℕ)
    (hComp : CompiledHaltedPrefixForNative (Pt := Pt) D_comp S ℓ)
    (hExec : PrefLink2ExecSound (Pt := Pt) D_comp S ℓ)
    (hSessFam :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ) (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
        (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
        (∀ (w n : ℕ) (hWin : RAMWordWindow w), sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
        SessionPrefixChainInLeafClasses D_sess ℓ D) :
    SessLeafMPrimBoundB (Pt := Pt) D_comp D_sess S ℓ :=
  sessLeafMPrimBoundB_of_components D_comp D_sess S ℓ hComp (prefixSessMPrimLinker_of_exec hExec)
    (gameRTrackHaltedHonestAns_holds (Pt := Pt) ℓ) hSessFam

end

end Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
