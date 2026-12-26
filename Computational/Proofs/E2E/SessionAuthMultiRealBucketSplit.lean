/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucketInactive
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.TopAssembly
import VCVio.OracleComp.EvalDist.Measure

/-!
# R64/R69 Split for `SessionAuthMultiRealBucket` (`W7`)

Splits `localAuthDFPaperBucketRaw_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
and `localAuthDFPaperBucketMode_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
into unified `mode : Option Bool` (`none` = `Raw`, `some true` = `Main`, `some false` = `ForgedHdr`)
lazy-to-eager seed alignment, off-range query bounds, and per-`(ks, bs)` `LeAdd` simulation
couplings, packaged into the two `0`-sorry public glue theorems
`localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split` and
`localAuthDFPaperBucketMode_le_multiSessRealWinProb_split`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit

public section

open scoped ENNReal MeasureTheory
open OracleComp (isQueryBoundP_pure isQueryBoundP_query_bind_iff)
open _root_.CryptoGames (CKAScheme FSAEADScheme PRFPRNG Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.CKA.DDH (State)
open _root_.CryptoGames.FSAEAD (spec)
open _root_.CryptoGames.FSAEAD.Thm5 (hInit hp)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult authLosingConditionsAvoided
  healedBy lastLeakGuessAdmissible ltOpt)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiDFBucketState FSMultiSpec Header
  PartyState healEpoch hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  inStage2BucketGen initFSMultiDFBucketPaper isHonestHdrFSMultiDFBucket liftFSMultiDFBucket
  lookupMultiDFBucketF mkParties postLeakDFBucket realParty redFSAuthDFPaperMultiBucket
  redFSAuthDFPaperMultiBucketMode regSessMultiDFBucket regSessOptMultiDFBucket
  rootFSMultiDFBucketPaper sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF LocalBucketState
  MakesAtMostQueriesDF SchemeAdversaryDF authOutBucket authOutBucketPaper bucketAuthCfg
  challEBucket corrEPaperBucket deliverForgeE dfQueryTargetEpoch engRunDFPaperBucket
  engRunDFPaperBucketMode hooksLocalBucket hooksLocalBucketForgedHdr hooksLocalBucketMain
  implEDFPaperBucket implEDFPaperBucketMode implEDFPaperBucketRaw inStage2Bucket initLocalBucket
  isHonestHdrLocalBucket localAuthDFPaperBucketForgedHdr localAuthDFPaperBucketMain
  localAuthDFPaperBucketMode localAuthDFPaperBucketSplit lookupLocalBucketF partyPar postLeak
  rootLocalBucket specDF transmitEBucket withWinEpDF withWinEpDFMode)
open _root_.CryptoGames.SM.Engine (Ctx EState HM Hooks TComp VP abortE authOut coinsE commitE
  deliverE injectE vRecv vSend)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec sessOffRange)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti (
  BucketSlotAt bucketZeroPost_gen)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthMultiReal (le_multiSessRealWinProb_of_perKey
  localAuthDFPaperBucketRaw)
open Computational.Proofs.E2E.SessionAuthMultiRealCore hiding CompUnhealed
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (SessHSt corrs_sub_epMgmt)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd healedBy_imp_healEpoch_le healedBy_of_not_postLeak keySlotSpec keySlot_lazy_eq_eager
  leAdd_bind leAdd_bind_dummy_loc ltOpt_of_healedBy_le pubFsMultiImpl sampleVec
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)

private def bucketRawOut {VP M C HS : Type} (Δ : ℕ) (tL : Option ℕ) :
    Option (Bool × (EState VP M C HS × Option ℕ)) → Bool
  | none => false
  | some (_, st) =>
    match st.2 with
    | none => false
    | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided Δ tL tWin st.1.g

section BucketPureHelpers

private theorem healedBy_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) : healedBy tL 3 t0 = true := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, Bool.and_eq_true] at hbk
  cases tL with
  | none => rfl
  | some l =>
    simp only [healedBy, decide_eq_true_eq] at hbk ⊢
    omega

private theorem healEpoch_le_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) : healEpoch tL ≤ t0 :=
  healedBy_imp_healEpoch_le tL t0 (healedBy_of_gen4 hbk)

private theorem tH_check_false_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) :
    (tL.isSome && (t0 == healEpoch tL)) = false := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  cases tL with
  | none => simp
  | some l =>
    simp only [decide_eq_true_eq] at hbk
    simp only [Option.isSome_some, Bool.true_and, beq_eq_false_iff_ne, healEpoch]
    omega

private theorem bucketSlot_inj {q : ℕ} {tL : Option ℕ} {t1 t2 i1 i2 : ℕ}
    (ht1 : healEpoch tL ≤ t1) (ht2 : healEpoch tL ≤ t2)
    (hi1 : i1 < q) (hi2 : i2 < q)
    (heq : q * (t1 - healEpoch tL) + i1 = q * (t2 - healEpoch tL) + i2) :
    t1 = t2 ∧ i1 = i2 := by
  have hq : 0 < q := by omega
  have hdiv : (q * (t1 - healEpoch tL) + i1) / q = (q * (t2 - healEpoch tL) + i2) / q :=
    congrArg (· / q) heq
  rw [Nat.mul_add_div hq, Nat.mul_add_div hq,
    Nat.div_eq_zero_iff.mpr (Or.inr hi1), Nat.div_eq_zero_iff.mpr (Or.inr hi2)] at hdiv
  simp only [add_zero] at hdiv
  have ht1' := Nat.sub_add_cancel ht1
  have ht2' := Nat.sub_add_cancel ht2
  have ht12 : t1 = t2 := by rw [← ht1', ← ht2', hdiv]
  subst ht12
  exact ⟨rfl, Nat.add_left_cancel heq⟩

end BucketPureHelpers

section ModeDispatchedDefs

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}

private def localAuthDFPaperBucketOpt
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool :=
  match mode with
  | none => localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A
  | some gMain => localAuthDFPaperBucketMode cka prng fs lam Δcka qep gMain tL par A

private def hooksLocalBucketOpt
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) :
    Hooks nilSpec (LocalBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS :=
  match mode with
  | none => hooksLocalBucket cka prng fs Δcka qep tL par
  | some true => hooksLocalBucketMain cka prng fs Δcka qep tL par
  | some false => hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par

private def hooksFSMultiDFBucketOpt
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool) :
    Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T Sig K I E)
      Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ) :=
  match mode with
  | none => hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la
  | some gMain => hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la

private def redFSAuthDFPaperMultiBucketOpt
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka Δbucket qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp (FSMultiSpec SS RS T M E) Bool :=
  match mode with
  | none => redFSAuthDFPaperMultiBucket L cka prng fs lam Δcka Δbucket qep la tL par A
  | some gMain => redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A

private theorem makesAtMost_isRight {q : ℕ}
    {A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E} (hq : MakesAtMostQueriesDF A q) :
    A.IsQueryBoundP (fun x => x.isRight = true) q := by
  unfold MakesAtMostQueriesDF at hq
  convert hq using 1
  funext x
  rcases x with _ | _
  · rfl
  · rfl

section ModeSchemeTheorems

variable [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
variable [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
variable [SampleableType I] [SampleableType K]

private theorem localAuthDFPaperBucketOpt_eq_map (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFPaperBucketOpt mode cka prng fs lam Δcka qep tL par A =
      bucketRawOut (2 + Δcka) tL <$>
        simulateQ lImpl
          (engRunDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs Δcka qep tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) (mode != some false)
            isHonestHdrLocalBucket
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) := by
  have hout : ∀ (r : Option (Bool × (EState (VP Γ T Sig SS RS) M (Header T × E)
      (LocalBucketState T Sig K I) × Option ℕ))),
      (match r with
        | none => false
        | some (_, st) => authOutBucketPaper (2 + Δcka) tL st) =
        bucketRawOut (2 + Δcka) tL r := fun r => by
    rcases r with _ | ⟨_, _, _ | _⟩
    all_goals rfl
  cases mode with
  | none =>
    simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketRaw, hooksLocalBucketOpt,
      engRunDFPaperBucket, engRunDFPaperBucketMode, implEDFPaperBucket, implEDFPaperBucketMode,
      withWinEpDFMode, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    rw [map_eq_bind_pure_comp]
    exact bind_congr fun r => by
      rcases r with _ | ⟨_, _⟩
      all_goals rfl
  | some gMain =>
    cases gMain
    all_goals
      simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode, localAuthDFPaperBucketSplit,
        localAuthDFPaperBucketForgedHdr, localAuthDFPaperBucketMain, hooksLocalBucketOpt,
        Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
      rw [map_eq_bind_pure_comp]
      exact bind_congr fun r => congrArg Pure.pure (hout r)

private theorem redFSAuthDFPaperMultiBucketOpt_eq (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    redFSAuthDFPaperMultiBucketOpt mode L cka prng fs lam 1 4 qep la tL par A = (do
        let r ← engRunDFPaperBucketMode
          (hooksFSMultiDFBucketOpt mode L cka prng fs 1 4 qep tL par la)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrFSMultiDFBucket
          (initFSMultiDFBucketPaper L cka prng fs lam 4 qep tL par) {} false A
        return match r with
          | none => false
          | some (_, st) => if la then st.1.h.lfWin else authOutBucket 3 tL st) := by
  rcases mode with _ | (_ | _)
  all_goals rfl

end ModeSchemeTheorems

private theorem implEDFPaperBucketMode_inl_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (n : unifSpec.Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inl n)).run (es, we) =
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl n)) :
          OracleComp (unifSpec + tspec) (Fin (n + 1))) >>=
        fun u => pure (u, (es, we))) := by
  cases gMain
  all_goals
    simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, implEDFPaperBucketRaw, coinsE,
      QueryImpl.add_apply_inl, StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind,
      Bool.false_eq_true, ↓reduceIte, Bool.not_and_self]
    rfl

end ModeDispatchedDefs

section ZeroQueriesBase

variable {KC Γ CCoins T I KR Sig K SS RS M E HS : Type}
variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]

private theorem localAuthDFPaperBucketOpt_eq_zero_of_q_zero
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq0 : MakesAtMostQueriesDF A 0) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam Δcka qep tL par A] {true} = 0 := by
  have hzero : ∀ {α : Type} (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α),
      oa.IsQueryBoundP (fun x => x.isRight = true) 0 →
      ∀ (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalBucketState T Sig K I)) z,
        z ∈ support (simulateQ lImpl
          ((simulateQ (implEDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs Δcka qep tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par) (mode != some false)
            isHonestHdrLocalBucket) oa).run (es, none))) →
        z.2.2 = none := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      exact congrArg (fun p => p.2.2) hz
    | query_bind t r ih =>
      intro h0 es z hz
      rw [isQueryBoundP_query_bind_iff] at h0
      rcases t with n | _
      · rw [simulateQ_query_bind] at hz
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hz
        rw [StateT.run_bind, implEDFPaperBucketMode_inl_run, bind_assoc, simulateQ_bind,
          mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        exact ih u (by simpa using h0.2 u) es z (by simpa only [pure_bind] using hzu)
      · exact False.elim (Nat.not_lt_zero _ (h0.1.resolve_left (by simp)))
  rw [localAuthDFPaperBucketOpt_eq_map, map_eq_bind_pure_comp]
  apply evalDist_singleton_true_eq_zero_of_support
  intro b hb
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Function.comp_apply,
    engRunDFPaperBucketMode, simulateQ_bind] at hb
  obtain ⟨r, ⟨⟨vs, h0⟩, _, hr2⟩, hbr⟩ := hb
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2
    subst hr2
    simpa [bucketRawOut] using hbr
  · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hr2
    obtain ⟨⟨_, _, we⟩, hz, rfl⟩ := hr2
    have hwe : we = none := hzero A (makesAtMost_isRight hq0) _ _ hz
    rw [hwe] at hbr
    simpa [bucketRawOut] using hbr

end ZeroQueriesBase

section OffRangeBound

/-- Sub-lemma 2 (Off-range `0`-query bound): for any `mode : Option Bool` (`Raw` or `Mode`),
`redFSAuthDFPaperMultiBucketOpt` makes `0` queries outside `[0, ((qep + 2) - healEpoch tL) * q)`. -/
private theorem redFSAuthDFPaperMultiBucketOpt_offRange
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) {q : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketOpt mode (q + 1) cka prng fs lam 1 4 qep la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 := by
  have hSlot : ∀ {t0 sIdx}, BucketSlotAt q 4 qep tL par t0 sIdx →
      ∀ q₀ : (spec SS RS (Header T) M E).Domain,
        ¬ sessOffRange (((qep + 2) - healEpoch tL) * q) (.inr ⟨sIdx, q₀⟩) = true := by
    intro t0 sIdx hS q₀ h
    simp only [sessOffRange, decide_eq_true_eq] at h
    exact Nat.not_le.mpr hS.1 h
  have hFalse : A.IsQueryBoundP (fun _ => false = true) 0 := by
    clear hq
    induction A using OracleComp.inductionOn with
    | pure _ => exact isQueryBoundP_pure _ _ 0
    | query_bind _ _ ih =>
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl Bool.false_ne_true, fun y => by simpa only [Bool.false_eq_true, ↓reduceIte] using ih y⟩
  exact bucketZeroPost_gen mode cka prng fs lam
    (okM := fun _ => true) (Bad := fun _ => false) (fun _ _ _ _ => rfl)
    { inl_ok := fun _ h => Bool.false_ne_true h
      corrupt_ok := fun _ _ hS => hSlot hS _
      transmit_ok := fun _ _ _ hS _ => hSlot hS _
      transmit_resp := fun _ _ _ _ _ => trivial
      challenge_ok := fun _ _ _ _ _ hS _ => hSlot hS _
      challenge_resp := fun _ _ _ _ _ _ => trivial
      deliver_ok := fun _ _ _ hS _ => hSlot hS _
      inject_ok := fun _ _ _ hS _ => hSlot hS _ }
    (by omega) A hq hFalse

end OffRangeBound

section SeedAlignment

private structure LocalSlotBucketState (T Sig K I : Type) where
  cache : ℕ → Option (T × Sig × K) := fun _ => none
  fTable : ℕ → List (I × K) := fun _ => []
  sessions : ℕ → List I := fun _ => []
  lc : Option ℕ := none

private def toLocalBucketState {T Sig K I : Type}
    (s : LocalSlotBucketState T Sig K I) : LocalBucketState T Sig K I :=
  { cache := s.cache, fTable := s.fTable, lc := s.lc }

private def isHonestHdrSlotBucket {T Sig K I : Type} [DecidableEq T]
    (h : LocalSlotBucketState T Sig K I) (hdr : Header T) : Bool :=
  isHonestHdrLocalBucket (toLocalBucketState h) hdr

private def lookupSlotBucketLazy {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : I) :
    HM (multiSessSpec (keySlotSpec K)) (LocalSlotBucketState T Sig K I) K := do
  let st ← get
  match (st.fTable t0).lookup ik with
  | some k => return k
  | none =>
    let sIdx := q * (t0 - healEpoch tL) + (st.sessions t0).length
    let kUse ← if sIdx < m then
        StateT.lift (liftM (OracleSpec.query
          (spec := unifSpec + multiSessSpec (keySlotSpec K)) (.inr ⟨sIdx, ()⟩)) :
          OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) K)
      else StateT.lift (sampleT K)
    modify fun s =>
      { s with
        fTable := Function.update s.fTable t0 ((ik, kUse) :: s.fTable t0)
        sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }
    return kUse

private def rootSlotBucketLazy {KR Sig I K T : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K] (q m : ℕ)
    (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) :
    HM (multiSessSpec (keySlotSpec K)) (LocalSlotBucketState T Sig K I) (Sig × K) := do
  let tH := healEpoch tL
  let pIk := prng.up σ0 ik0
  if pl || qep + 1 < t0 then return (pIk.1, pIk.2)
  else if tL.isSome && t0 = tH then
    let ir ← StateT.lift (sampleT I)
    let kSample ← StateT.lift (sampleT K)
    return ((prng.up σ0 ir).1, kSample)
  else if inStage2BucketGen 4 tL par t0 then
    let kLookup ← lookupSlotBucketLazy q m tL t0 ik0
    return (pIk.1, kLookup)
  else return (pIk.1, pIk.2)

private def hooksSlotBucketOptLazy {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    Hooks (multiSessSpec (keySlotSpec K)) (LocalSlotBucketState T Sig K I)
      Γ T Sig SS RS M E CCoins Γ Sig SS RS where
  startSend ctx _ t0 γ0 σ0 r0 := do
    let tH := healEpoch tL
    let pl := postLeak tL ctx
    let h0 ← get
    if pl && h0.lc.isNone && tH < t0 then modify fun s => { s with lc := some (t0 - 1) }
    let coins ← match r0 with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ0 coins
    let (σ', kVal) ← rootSlotBucketLazy q m prng qep tL par t0 pl c.2.2 σ0
    modify fun s => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
    return some (c.1, c.2.1, σ', fs.initSender kVal)
  startRecv ctx _ t0 γ0 σ0 tn0 := do
    let tH := healEpoch tL
    let pl := postLeak tL ctx
    let honest := match (← get).cache t0 with
      | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
      | none => none
    match honest with
    | some (σc, kVal) => return some (some ((cka.receive γ0 tn0).1, σc, fs.initReceiver kVal))
    | none =>
      if mode == some true then
        if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 &&
            (tL.isSome && decide (t0 = tH)) then return none
        else return some none
      else if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
        if tL.isSome && t0 = tH then return none
        else if pl then
          let kk := cka.receive γ0 tn0
          let p := prng.up σ0 kk.2
          return some (some (kk.1, p.1, fs.initReceiver p.2))
        else
          let kk := cka.receive γ0 tn0
          let k' ← lookupSlotBucketLazy q m tL t0 kk.2
          return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
      else return some none
  fsSend _ _ _ ss h m_msg _ := pure (some (fs.send ss h m_msg))
  fsRecv _ _ _ rs h e _ := pure (some (fs.receive rs h e))
  commit _ _ _ new := pure (some new)
  reveal ctx _ vp := do
    if mode == some false &&
        (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) then
      return none
    else
      let tH := healEpoch tL
      let e := vp.tcur
      let pl := postLeak tL ctx
      let h0 ← get
      if !pl && h0.lc.isNone && !(e < tH) then modify fun s => { s with lc := some e }
      return some (realParty vp vp.γ vp.root vp.vS vp.vR)

private def initSlotBucketLazy {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (q m : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    HM (multiSessSpec (keySlotSpec K))
      (LocalSlotBucketState T Sig K I) (Option (VP Γ T Sig SS RS × VP Γ T Sig SS RS)) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, kVal) ← rootSlotBucketLazy q m prng qep tL par 0 false lam (prng.init kr)
  return some (mkParties (cka.initA kc) (cka.initB kc) σ (fs.initSender kVal) (fs.initReceiver kVal))

private def localSlotBucketOptProg {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) Bool :=
  bucketRawOut 3 tL <$>
    engRunDFPaperBucketMode (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par)
      3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket
      (initSlotBucketLazy q m cka prng fs lam qep tL par) {} false A

private theorem localSlotBucketOptProg_offRange {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A).IsQueryBoundP
      (fun u => sessOffRange m u = true) 0 := by
  have hInl : ∀ u : unifSpec.Domain,
      sessOffRange m (.inl u : (unifSpec + multiSessSpec (keySlotSpec K)).Domain) = false :=
    fun _ => rfl
  have hLookup : ∀ t0 ik (h : LocalSlotBucketState T Sig K I),
      OffZeroBound (fun u => sessOffRange m u) (fun _ => True)
        ((lookupSlotBucketLazy q m tL t0 ik).run h) := fun t0 ik h => by
    unfold lookupSlotBucketLazy
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases (h.fTable t0).lookup ik with
    | some _ => exact OffZeroBound.pure trivial
    | none =>
      dsimp only
      by_cases hs : q * (t0 - healEpoch tL) + (h.sessions t0).length < m
      · simp only [hs, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
          StateT.run_pure, bind_assoc, pure_bind]
        exact (OffZeroBound.query_false (by simp [sessOffRange, Nat.not_le.mpr hs])).bind
          fun _ _ => OffZeroBound.pure trivial
      · simp only [hs, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
          StateT.run_pure, bind_assoc, pure_bind]
        exact (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure trivial
  have hRoot : ∀ t0 pl ik0 σ0 (h : LocalSlotBucketState T Sig K I),
      OffZeroBound (fun u => sessOffRange m u) (fun _ => True)
        ((rootSlotBucketLazy q m prng qep tL par t0 pl ik0 σ0).run h) := fun t0 pl ik0 σ0 h => by
    unfold rootSlotBucketLazy
    dsimp only
    split_ifs
    · exact OffZeroBound.pure trivial
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
      exact (off_sampleT hInl I).bind fun _ _ =>
        (off_sampleT hInl K).bind fun _ _ => OffZeroBound.pure (post := fun _ => True) trivial
    · simp only [StateT.run_bind, StateT.run_pure]
      exact (hLookup t0 ik0 h).bind fun _ _ => OffZeroBound.pure trivial
    · exact OffZeroBound.pure trivial
  have hH : HooksInRange (fun u => sessOffRange m u)
      (fun _ (_ : LocalSlotBucketState T Sig K I) => True)
      (fun (_ : SS) => True) (fun (_ : RS) => True)
      (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) := by
    refine ⟨hInl, fun _ _ => trivial, ?_, ?_,
      fun _ _ _ _ _ _ _ _ _ _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ => trivial⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩,
      fun _ _ _ _ _ _ _ _ _ => OffZeroBound.pure ⟨trivial, fun _ _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩⟩,
      ?_⟩
    · intro _ ctx _ t0 γ0 σ0 r0 h _ _
      simp only [hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      all_goals
        try simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        rcases r0 with _ | c
        · simp only [StateT.run_bind]
          refine (off_lift_sampleT _ hInl CCoins (fun _ => True) _ trivial).bind fun ⟨c, h3⟩ _ => ?_
          simp only [StateT.run_modify, StateT.run_pure, pure_bind]
          exact (hRoot t0 _ (cka.send γ0 c).2.2 σ0 h3).bind fun _ _ =>
            OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact (hRoot t0 _ (cka.send γ0 c).2.2 σ0 _).bind fun _ _ =>
            OffZeroBound.pure ⟨trivial, fun _ _ _ _ _ => trivial⟩
    · intro _ ctx _ t0 γ0 σ0 tn0 h _ _
      simp only [hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get, pure_bind]
      cases (match h.cache t0 with
        | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
        | none => none) with
      | some _ => exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
      | none =>
        dsimp only
        split_ifs
        all_goals
          first
          | exact OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩
          | (simp only [StateT.run_bind, StateT.run_pure]
             exact (hLookup t0 _ h).bind fun _ _ => OffZeroBound.pure ⟨trivial, fun _ _ _ _ => trivial⟩)
    · intro _ _ _ _ _ _ _ _
      simp only [hooksSlotBucketOptLazy]
      split_ifs
      · exact OffZeroBound.pure trivial
      · simp only [StateT.run_bind, StateT.run_get, pure_bind]
        split_ifs
        all_goals exact OffZeroBound.pure trivial
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  unfold localSlotBucketOptProg engRunDFPaperBucketMode initSlotBucketLazy
  rw [map_eq_bind_pure_comp]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind]
  refine (off_sampleT hInl KR).bind fun kr _ => (off_sampleT hInl KC).bind fun kc _ => ?_
  refine (hRoot 0 false lam (prng.init kr) {}).bind fun _ _ => ?_
  exact (hH.implEDFPaperBucketMode_ok 3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false)
    isHonestHdrSlotBucket q A (makesAtMost_isRight hq) _ none
    ⟨fun _ => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩, trivial⟩).bind
    fun _ _ => OffZeroBound.pure trivial

private structure LazySlotRel {T Sig K I : Type} (q : ℕ) (tL : Option ℕ) (rem : ℕ)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K) : Prop where
  to_eq : h₁ = toLocalBucketState h₂
  zero_le : (h₂.sessions 0).length ≤ q
  pos_bound : ∀ t0, 1 ≤ t0 → (h₂.sessions t0).length + rem ≤ q
  tbl_dom : ∀ sIdx, tbl sIdx ≠ none →
    ∃ t0 j, healEpoch tL ≤ t0 ∧ j < (h₂.sessions t0).length ∧ sIdx = q * (t0 - healEpoch tL) + j

private theorem LazySlotRel.mono {T Sig K I : Type} {q rem₁ rem₂ : ℕ} {tL : Option ℕ}
    {h₁ : LocalBucketState T Sig K I} {h₂ : LocalSlotBucketState T Sig K I} {tbl : ℕ → Option K}
    (hle : rem₁ ≤ rem₂) (hR : LazySlotRel q tL rem₂ h₁ h₂ tbl) : LazySlotRel q tL rem₁ h₁ h₂ tbl :=
  ⟨hR.to_eq, hR.zero_le, fun t0 ht0 => le_trans (Nat.add_le_add_left hle _) (hR.pos_bound t0 ht0), hR.tbl_dom⟩

private theorem lazySlotRel_step {T Sig K I : Type} {q m rem_in rem_out : ℕ} {tL : Option ℕ}
    {h₁ : LocalBucketState T Sig K I} {h₂ : LocalSlotBucketState T Sig K I} {tbl : ℕ → Option K}
    (hR : LazySlotRel q tL rem_in h₁ h₂ tbl) {t0 : ℕ}
    (hstep : (t0 = 0 ∧ (h₂.sessions 0).length < q ∧ rem_out ≤ rem_in) ∨ (1 ≤ t0 ∧ rem_out + 1 ≤ rem_in))
    (htH : healEpoch tL ≤ t0) (ik : I) (kUse : K) :
    LazySlotRel q tL rem_out
      { h₁ with fTable := Function.update h₁.fTable t0 ((ik, kUse) :: h₁.fTable t0) }
      { h₂ with fTable := Function.update h₂.fTable t0 ((ik, kUse) :: h₂.fTable t0),
                sessions := Function.update h₂.sessions t0 (h₂.sessions t0 ++ [ik]) }
      (if q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m then
         Function.update tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) (some kUse)
       else tbl) := by
  have hold : ∀ sIdx, tbl sIdx ≠ none →
      ∃ t1 j1, healEpoch tL ≤ t1 ∧
        j1 < (Function.update h₂.sessions t0 (h₂.sessions t0 ++ [ik]) t1).length ∧
        sIdx = q * (t1 - healEpoch tL) + j1 := fun sIdx hs => by
    obtain ⟨t1, j1, ht1, hj1, hs1⟩ := hR.tbl_dom sIdx hs
    refine ⟨t1, j1, ht1, ?_, hs1⟩
    rcases eq_or_ne t1 t0 with rfl | ht10
    · simp only [Function.update_self, List.length_append, List.length_singleton]
      omega
    · simpa only [Function.update_of_ne ht10] using hj1
  refine ⟨hR.to_eq ▸ rfl, ?_, ?_, fun sIdx hs => by
      split_ifs at hs with hlt
      · rcases eq_or_ne sIdx (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) with heq | heq
        · exact ⟨t0, (h₂.sessions t0).length, htH, by simp, heq⟩
        · exact hold sIdx (by simpa only [Function.update_of_ne heq] using hs)
      · exact hold sIdx hs⟩
  · rcases hstep with ⟨rfl, hlt, _⟩ | ⟨ht0, _⟩
    · simp only [Function.update_self, List.length_append, List.length_singleton]
      omega
    · simpa only [Function.update_of_ne (show (0 : ℕ) ≠ t0 by omega)] using hR.zero_le
  · intro τ hτ
    have := hR.pos_bound τ hτ
    rcases hstep with ⟨rfl, _, hle⟩ | ⟨_, hle⟩
    · simp only [Function.update_of_ne (show τ ≠ 0 by omega)]
      omega
    · rcases eq_or_ne τ t0 with rfl | hτ0
      · simp only [Function.update_self, List.length_append, List.length_singleton]
        omega
      · simp only [Function.update_of_ne hτ0]
        omega

private theorem lookupSlotBucketLazy_eqDist {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m rem_in rem_out : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (htH : healEpoch tL ≤ t0)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K)
    (hR : LazySlotRel q tL rem_in h₁ h₂ tbl)
    (hstep : (t0 = 0 ∧ (h₂.sessions 0).length < q ∧ rem_out ≤ rem_in) ∨ (1 ≤ t0 ∧ rem_out + 1 ≤ rem_in)) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem_out z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((lookupLocalBucketF t0 ik).run h₁))
      ((simulateQ (lazyKeyImpl K) ((lookupSlotBucketLazy q m tL t0 ik).run h₂)).run tbl) := by
  have hle : rem_out ≤ rem_in := hstep.elim (fun h => h.2.2) (fun h => by omega)
  have hlen : (h₂.sessions t0).length < q := hstep.elim (fun ⟨ht0, hlt, _⟩ => ht0 ▸ hlt)
    (fun ⟨ht0, hle'⟩ => by
      have := hR.pos_bound t0 ht0
      omega)
  unfold lookupLocalBucketF lookupSlotBucketLazy
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  have hf_eq : h₁.fTable t0 = h₂.fTable t0 := congrArg (fun x => x.fTable t0) hR.to_eq
  cases hlk : (h₂.fTable t0).lookup ik with
  | some k =>
    simp only [hf_eq, hlk, StateT.run_pure, simulateQ_pure]
    exact EqDistRel.pure ⟨rfl, hR.mono hle⟩
  | none =>
    have hlk1 : (h₁.fTable t0).lookup ik = none := hf_eq.symm ▸ hlk
    simp only [hlk1]
    by_cases hs : q * (t0 - healEpoch tL) + (h₂.sessions t0).length < m
    · have hfresh : tbl (q * (t0 - healEpoch tL) + (h₂.sessions t0).length) = none := by
        by_contra hne
        obtain ⟨t1, j1, ht1, hj1, heq⟩ := hR.tbl_dom _ hne
        have hj1_q : j1 < q := by
          rcases Nat.eq_zero_or_pos t1 with rfl | hpos
          · exact lt_of_lt_of_le hj1 hR.zero_le
          · have := hR.pos_bound t1 hpos
            omega
        obtain ⟨hteq, _⟩ := bucketSlot_inj htH ht1 hlen hj1_q heq
        subst hteq
        omega
      simp only [hs, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
        StateT.run_pure, bind_assoc, pure_bind]
      rw [simulateQ_bind, sim_sampleT_lImpl]
      simp only [simulateQ_pure]
      exact eqDist_keySlot_fresh hfresh fun k => by
        simpa [hs] using lazySlotRel_step (m := m) hR hstep htH ik k
    · simp only [hs, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
        simulateQ_bind, simulateQ_pure]
      refine (eqDist_sampleT_lazyKey (R := fun a b c => a = h₁ ∧ b = h₂ ∧ c = tbl) ⟨rfl, rfl, rfl⟩).bind ?_
      rintro ⟨k, _⟩ ⟨⟨k', _⟩, _⟩ ⟨rfl, rfl, rfl, rfl⟩
      exact EqDistRel.pure ⟨rfl, by simpa [hs] using lazySlotRel_step (m := m) hR hstep htH ik k⟩

private theorem rootSlotBucketLazy_eqDist {KR Sig I K T : Type} [DecidableEq I]
    [SampleableType I] [SampleableType K]
    (q m rem_in rem_out : ℕ) (prng : PRFPRNG KR Sig I K) (qep : ℕ)
    (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig)
    (h₁ : LocalBucketState T Sig K I) (h₂ : LocalSlotBucketState T Sig K I) (tbl : ℕ → Option K)
    (hR : LazySlotRel q tL rem_in h₁ h₂ tbl)
    (hstep : (t0 = 0 ∧ (h₂.sessions 0).length < q ∧ rem_out ≤ rem_in) ∨ (1 ≤ t0 ∧ rem_out + 1 ≤ rem_in)) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ LazySlotRel q tL rem_out z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((rootLocalBucket prng 4 qep tL par t0 pl ik0 σ0).run h₁))
      ((simulateQ (lazyKeyImpl K)
        ((rootSlotBucketLazy q m prng qep tL par t0 pl ik0 σ0).run h₂)).run tbl) := by
  have hle : rem_out ≤ rem_in := hstep.elim (fun h => h.2.2) (fun h => by omega)
  unfold rootLocalBucket rootSlotBucketLazy
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact EqDistRel.pure ⟨rfl, hR.mono hle⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
      refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL rem_in) hR).bind ?_
      rintro ⟨ir, h₁'⟩ ⟨⟨ir', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩
      refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL rem_in) hR').bind ?_
      rintro ⟨k, h₁''⟩ ⟨⟨k', h₂''⟩, tbl''⟩ ⟨rfl, hR''⟩
      exact EqDistRel.pure ⟨rfl, hR''.mono hle⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · have h3' : _root_.CryptoGames.SM.Construction.DeliverForge.inStage2BucketGen 4 tL par t0 = true := h3
        simp only [h3, h3', ↓reduceIte, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
        refine (lookupSlotBucketLazy_eqDist q m rem_in rem_out tL t0 ik0 (healEpoch_le_of_gen4 h3)
          h₁ h₂ tbl hR hstep).bind ?_
        rintro ⟨k, h₁'⟩ ⟨⟨k', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩
        exact EqDistRel.pure ⟨rfl, hR'⟩
      · have h3' : _root_.CryptoGames.SM.Construction.DeliverForge.inStage2BucketGen 4 tL par t0 = false :=
          Bool.eq_false_iff.mpr h3
        simp only [h3, h3', Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono hle⟩

private theorem hooksSlotBucketOptLazy_eqDist {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksEqDist (LazySlotRel q tL) (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
      (hooksSlotBucketOptLazy mode q m cka prng fs qep tL par) := by
  let base := hooksLocalBucket cka prng fs 1 qep tL par
  have hf : (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).startSend = base.startSend ∧
      (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).fsSend = base.fsSend ∧
      (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).fsRecv = base.fsRecv ∧
      (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).commit = base.commit ∧
      (∀ ctx Q t0 γ0 σ0 tn0,
        (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).startRecv ctx Q t0 γ0 σ0 tn0 =
          if mode == some true then
            (hooksLocalBucketMain cka prng fs 1 qep tL par).startRecv ctx Q t0 γ0 σ0 tn0
          else base.startRecv ctx Q t0 γ0 σ0 tn0) ∧
      (∀ ctx Q vp,
        (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).reveal ctx Q vp =
          if mode == some false then
            (hooksLocalBucketForgedHdr cka prng fs 1 qep tL par).reveal ctx Q vp
          else base.reveal ctx Q vp) := by
    rcases mode with _ | (_ | _)
    all_goals exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨fun hle hR => hR.mono hle, ?_, ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ hR => by
      rw [hf.2.1]
      exact EqDistRel.pure ⟨rfl, hR⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ hR => by
      rw [hf.2.2.1]
      exact EqDistRel.pure ⟨rfl, hR⟩,
    fun _ _ _ _ => by
      rw [hf.2.2.2.1]
      exact ⟨_, rfl, rfl⟩,
    ?_⟩
  · intro rem ctx Q t0 γ0 σ0 r0 h₁ h₂ tbl ht0 hR
    have hlc : h₁.lc = h₂.lc := congrArg (·.lc) hR.to_eq
    rw [hf.1]
    simp only [base, hooksLocalBucket, hooksSlotBucketOptLazy, StateT.run_bind, StateT.run_get,
      pure_bind, hlc]
    cases hcond : (postLeak tL ctx && h₂.lc.isNone && decide (healEpoch tL < t0))
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind]
      rcases r0 with _ | c
      · simp only [StateT.run_bind, simulateQ_bind]
        refine (eqDist_sampleT_lazyKey (R := LazySlotRel q tL (rem + 1)) ?_).bind ?_
        · exact ⟨hR.to_eq ▸ rfl, hR.zero_le, hR.pos_bound, hR.tbl_dom⟩
        rintro ⟨c, h₁a⟩ ⟨⟨c', h₂a⟩, tbla⟩ ⟨rfl, hRa'⟩
        simp only [StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
        refine (rootSlotBucketLazy_eqDist q m (rem + 1) rem prng qep tL par t0
          (postLeak tL ctx) (cka.send γ0 c).2.2 σ0 h₁a h₂a tbla hRa' (Or.inr ⟨ht0, le_rfl⟩)).bind ?_
        rintro ⟨⟨σ', kVal⟩, h₁b⟩ ⟨⟨⟨σ'', kVal'⟩, h₂b⟩, tblb⟩ ⟨heq, hRb⟩
        cases heq
        exact EqDistRel.pure ⟨rfl, ⟨hRb.to_eq ▸ rfl, hRb.zero_le, hRb.pos_bound, hRb.tbl_dom⟩⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_bind, simulateQ_pure]
        refine (rootSlotBucketLazy_eqDist q m (rem + 1) rem prng qep tL par t0
          (postLeak tL ctx) (cka.send γ0 c).2.2 σ0 _ _ tbl ?_ (Or.inr ⟨ht0, le_rfl⟩)).bind ?_
        · exact ⟨hR.to_eq ▸ rfl, hR.zero_le, hR.pos_bound, hR.tbl_dom⟩
        rintro ⟨⟨σ', kVal⟩, h₁b⟩ ⟨⟨⟨σ'', kVal'⟩, h₂b⟩, tblb⟩ ⟨heq, hRb⟩
        cases heq
        exact EqDistRel.pure ⟨rfl, ⟨hRb.to_eq ▸ rfl, hRb.zero_le, hRb.pos_bound, hRb.tbl_dom⟩⟩
  · intro rem ctx Q t0 γ0 σ0 tn0 h₁ h₂ tbl ht0 hR
    have hcache : h₁.cache t0 = h₂.cache t0 := congrArg (fun x => x.cache t0) hR.to_eq
    rw [hf.2.2.2.2.1]
    by_cases hhit : ∃ σc kVal, h₂.cache t0 = some (tn0, σc, kVal)
    · obtain ⟨σc, kVal, hc⟩ := hhit
      cases hm : (mode == some true)
      all_goals
        simp only [base, hooksLocalBucket, hooksLocalBucketMain, hooksSlotBucketOptLazy, hm,
          Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hcache, hc,
          StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
    · have hne : ∀ tCached σc kVal, h₂.cache t0 = some (tCached, σc, kVal) → tCached ≠ tn0 :=
        fun _ σc kVal hc h => hhit ⟨σc, kVal, h ▸ hc⟩
      have hst : inStage2Bucket 1 tL par t0 = inStage2BucketGen 4 tL par t0 := rfl
      cases hm : (mode == some true) with
      | true =>
        simp only [hooksLocalBucketMain, hooksSlotBucketOptLazy, hm, hst,
          StateT.run_bind, StateT.run_get, pure_bind, hcache, ↓reduceIte]
        rcases hc : h₂.cache t0 with _ | ⟨tCached, σc, kVal⟩
        all_goals
          try simp only [hne _ _ _ hc, ↓reduceIte]
          split_ifs
          all_goals exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
      | false =>
        simp only [base, hooksLocalBucket, hooksSlotBucketOptLazy, hm, hst, Bool.false_eq_true,
          ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hcache]
        rcases hc : h₂.cache t0 with _ | ⟨tCached, σc, kVal⟩
        all_goals
          try simp only [hne _ _ _ hc, ↓reduceIte]
          by_cases hbg : (!(qep + 1 < t0) && inStage2BucketGen 4 tL par t0) = true
          · have hbk : inStage2BucketGen 4 tL par t0 = true := (Bool.and_eq_true_iff.mp hbg).2
            have htH : (tL.isSome && decide (t0 = healEpoch tL)) = false := by
              simpa [beq_iff_eq] using tH_check_false_of_gen4 hbk
            simp only [hbg, htH, Bool.false_eq_true, ↓reduceIte]
            cases postLeak tL ctx with
            | true =>
              simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
              exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                simulateQ_bind, simulateQ_pure]
              refine (lookupSlotBucketLazy_eqDist q m (rem + 1) rem tL t0
                (cka.receive γ0 tn0).2 (healEpoch_le_of_gen4 hbk) h₁ h₂ tbl hR
                (Or.inr ⟨ht0, le_rfl⟩)).bind ?_
              rintro ⟨k, h₁'⟩ ⟨⟨k', h₂'⟩, tbl'⟩ ⟨rfl, hR'⟩
              exact EqDistRel.pure ⟨rfl, hR'⟩
          · simp only [hbg, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
            exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
  · intro rem ctx Q vp h₁ h₂ tbl hR
    have hlc : h₁.lc = h₂.lc := congrArg (·.lc) hR.to_eq
    rw [hf.2.2.2.2.2]
    cases hm : (mode == some false) with
    | true =>
      simp only [hooksLocalBucketForgedHdr, hooksSlotBucketOptLazy, hm, Bool.true_and, ↓reduceIte]
      cases hfg : (!(decide (vp.tcur < healEpoch tL)) ||
          !(decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL))) with
      | true =>
        simp only [↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
          (Bool.or_eq_false_iff.mp hfg).1, Bool.and_false, StateT.run_pure, pure_bind, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩
    | false =>
      simp only [base, hooksLocalBucket, hooksSlotBucketOptLazy, hm, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hlc]
      by_cases hc : (!postLeak tL ctx && h₂.lc.isNone && !decide (vp.tcur < healEpoch tL)) = true
      · simp only [hc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl,
          ⟨hR.to_eq ▸ rfl, hR.zero_le, (hR.mono (Nat.le_succ rem)).pos_bound, hR.tbl_dom⟩⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, hR.mono (Nat.le_succ rem)⟩

private theorem localAuthDFPaperBucketOpt_evalDist_eq_lazy
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hq0 : 0 < q) (mode : Option Bool) (m : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] =
      𝒟[Prod.fst <$> (simulateQ (lazyKeyImpl K)
        (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A)).run (fun _ => none)] := by
  rw [localAuthDFPaperBucketOpt_eq_map]
  have hrel : EqDistRel (fun b₁ b₂ => b₁ = b₂.1) (bucketRawOut 3 tL <$> simulateQ lImpl
        (engRunDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket
          (initLocalBucket cka prng fs lam 4 qep tL par) {} false A))
      ((simulateQ (lazyKeyImpl K)
        (localSlotBucketOptProg mode q m cka prng fs lam qep tL par A)).run (fun _ => none)) := by
    unfold localSlotBucketOptProg engRunDFPaperBucketMode initLocalBucket initSlotBucketLazy
    simp only [map_eq_bind_pure_comp, StateT.run_bind, StateT.run_lift, StateT.run_pure,
      simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, sim_sampleT_lImpl]
    rw [sim_sampleT_lazyKey]
    simp only [bind_assoc, pure_bind]
    have hEq := hooksSlotBucketOptLazy_eqDist (M := M) (E := E) mode q m cka prng fs qep tL par
    have hR0 : LazySlotRel q tL q ({} : LocalBucketState T Sig K I)
        ({} : LocalSlotBucketState T Sig K I) (fun _ => none) :=
      ⟨rfl, by simp, fun _ _ => by simp, fun _ h => (h rfl).elim⟩
    refine EqDistRel.bind (R := Eq) (fun _ _ hg => evalDist_bind_congr _ _ _ fun x => hg x x rfl)
      fun kr kr' hkr => ?_
    subst hkr
    rw [sim_sampleT_lazyKey]
    simp only [bind_assoc, pure_bind]
    refine EqDistRel.bind (R := Eq) (fun _ _ hg => evalDist_bind_congr _ _ _ fun x => hg x x rfl)
      fun kc kc' hkc => ?_
    subst hkc
    refine (rootSlotBucketLazy_eqDist q m q q prng qep tL par 0 false lam (prng.init kr)
        {} {} (fun _ => none) hR0 (Or.inl ⟨rfl, by simpa using hq0, le_rfl⟩)).bind ?_
    rintro ⟨⟨σ, kVal⟩, h₁⟩ ⟨⟨⟨σ', kVal'⟩, h₂⟩, tbl'⟩ ⟨heq, hR1⟩
    cases heq
    refine (hEq.implEDFPaperBucketMode_eqDist 3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
      (mode != some false) isHonestHdrLocalBucket isHonestHdrSlotBucket
      (fun _ _ _ _ hdr hR' => hR'.to_eq ▸ rfl) q A (makesAtMost_isRight hq) _ false none
      h₁ h₂ tbl' hR1).bind ?_
    rintro ⟨u₁, es₁, we₁⟩ ⟨⟨u₂, es₂, we₂⟩, tbl''⟩ ⟨hu, hg, hab, hwe⟩
    subst hu
    subst hwe
    refine EqDistRel.pure ?_
    cases we₁ with
    | none => rfl
    | some w =>
      simp only [bucketRawOut]
      rw [hg, hab]
  simpa [id_map] using hrel.evalDist_eq id Prod.fst (fun _ _ h => h)

private theorem simulateQ_eq_fst_stateT_lift {ι : Type} {tspec : OracleSpec.{0, 0} ι} {β : Type}
    (impl : QueryImpl (unifSpec + tspec) ProbComp) (c : OracleComp (unifSpec + tspec) β) :
    simulateQ impl c = Prod.fst <$> (simulateQ (QueryImpl.mk fun q => StateT.lift (impl q)) c).run () := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    simp only [StateT.run_bind, StateT.run_lift, map_bind, bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

private theorem sim_fixed_sampleT {K α : Type} [SampleableType α] (ks : ℕ → K) :
    simulateQ (keySlotFixedImpl ks) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α) =
      ($ᵗ α : ProbComp α) := by
  rw [simulateQ_eq_fst_stateT_lift,
    sim_sampleT_state_of_inl (QueryImpl.mk fun q => StateT.lift (keySlotFixedImpl ks q))
      (fun n _ => by
        simp only [StateT.run_lift]
        rfl) ()]
  simp

end SeedAlignment

section W7PerKeyCoupling

open _root_.CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState injectQuery withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (DG SpecialOps deliverH injectH transmitHWith)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (CompUnhealed
  compUnhealed_afterCorr compUnhealed_init trivial_eq_false_of_healed)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (ActiveSessInv
  activeSessInv_corruptSender activeSessInv_deliver activeSessInv_init activeSessInv_inject_phase1
  activeSessInv_inject_phase2 activeSessInv_to_phase2 activeSessInv_transmit
  authLosingConditionsAvoided_congr)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeOne lFS_receive_eq
  leAdd_of_la_one leOne_bind leOne_of_lhs_zero pubFsMultiImpl_inl_run)

section EngineGenericLemmas

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
variable {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}

private def dfHaltedRet : (qr : (specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) →
    (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range (.inr qr)
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem implEDFPaperBucketRaw_halted_inr_run
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg) (.inr qr)).run es =
      pure (dfHaltedRet qr, es) := by
  rcases qr with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩
  all_goals simp only [implEDFPaperBucketRaw, transmitEBucket, challEBucket, deliverE, injectE,
    corrEPaperBucket, deliverForgeE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind, hhalt, Bool.true_or, ↓reduceIte,
    StateT.run_pure]

private theorem implEDFPaperBucketMode_halted_inr_run
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, we) =
      pure (dfHaltedRet qr, (es, we)) := by
  have hraw := implEDFPaperBucketRaw_halted_inr_run hk Δ qep maxSkip cfg qr es hhalt
  cases gMain
  all_goals
    simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, StateT.run_mk, hraw,
      pure_bind, Bool.false_eq_true, ↓reduceIte, Bool.not_and_self]

private theorem evalDist_halted_stateT {σ : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (impl : QueryImpl (unifSpec + tspec) (StateT σ ProbComp))
    (hInl : ∀ (n : ℕ) (s : σ), (impl (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
        fun u => pure (u, s)))
    (out : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ) (s : σ)
    (hhalt : (es.abort || es.g.win) = true) :
    𝒟[Prod.fst <$> (simulateQ impl do
        let (_, es', we') ← (simulateQ (implEDFPaperBucketMode
          hk Δ qep maxSkip cfg gMain isHonest) oa).run (es, we)
        return out (es', we')).run s] {true} =
      if out (es, we) then 1 else 0 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure]
    cases out (es, we)
    all_goals simp
  | query_bind q k ih =>
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hk Δ qep maxSkip cfg gMain isHonest n es we,
        simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, hInl, bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (if out (es, we) then (1 : ℝ≥0∞) else 0)
        ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u s
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    · rw [implEDFPaperBucketMode_halted_inr_run hk Δ qep maxSkip cfg gMain isHonest qr es we hhalt]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (dfHaltedRet qr) s

private theorem evalDist_halted_direct
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hInl : ∀ n : ℕ, impl (.inl n) = liftM (OracleSpec.query (spec := unifSpec) n))
    (out : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS × Option ℕ → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ)
    (hhalt : (es.abort || es.g.win) = true) :
    𝒟[simulateQ impl do
        let (_, es', we') ← (simulateQ (implEDFPaperBucketMode
          hk Δ qep maxSkip cfg gMain isHonest) oa).run (es, we)
        return out (es', we')] {true} =
      if out (es, we) then 1 else 0 := by
  rw [simulateQ_eq_fst_stateT_lift]
  exact evalDist_halted_stateT hk Δ qep maxSkip cfg gMain isHonest
    (QueryImpl.mk fun q => StateT.lift (impl q))
    (fun n _ => by simp [StateT.run_lift, hInl n]) out oa es we () hhalt

private def vRecvTail
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (s₁ : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) :
    HM tspec HS (Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M))) :=
  match s₁.vR c.1.1 with
  | none => pure (some none)
  | some v => do
    match ← hk.fsRecv ctx P c.1.1 v c.1 c.2 rec with
    | none => pure none
    | some none => pure (some none)
    | some (some (v', i, m)) =>
      pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))

private theorem vRecv_newEp_eq
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (st : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (Tn : T)
    (hns : st.id.sendsIn c.1.1 = false) (hnew : c.1.1 = st.tcur + 1) (hc2 : c.1.2 = some Tn) :
    vRecv hk ctx P st c rec = (do
      match ← hk.startRecv ctx P c.1.1 st.γ st.root Tn with
      | none => pure none
      | some none => pure (some none)
      | some (some (γ', σ', v0)) =>
        vRecvTail hk ctx P
          { st with
            tcur := c.1.1, γ := γ', root := σ'
            vR := Function.update st.vR c.1.1 (some v0) } c rec) := by
  unfold vRecv vRecvTail
  have hngt : ¬ (st.tcur + 1 < c.1.1) := by omega
  simp only [hns, hngt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  simp only [hnew, ↓reduceIte, hc2, pure_bind]
  refine bind_congr fun o => ?_
  rcases o with _ | (_ | ⟨γ', σ', v0⟩)
  · simp
  · simp
  · rfl

private theorem vRecv_oldEp_eq
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (st : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E)))
    (hns : st.id.sendsIn c.1.1 = false) (hngt : ¬ (st.tcur + 1 < c.1.1))
    (hne : c.1.1 ≠ st.tcur + 1) :
    vRecv hk ctx P st c rec = vRecvTail hk ctx P st c rec := by
  unfold vRecv vRecvTail
  simp only [hns, hngt, decide_false, Bool.false_or, Bool.false_eq_true, hne, ↓reduceIte, pure_bind]
  rfl

/-- Pure post-processing applied to the output of `vRecv` by both `injectE` and `deliverForgeE`. -/
private def injPostVRecv [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (badCond : ℕ → Bool) (cfg : Config M) (P : Party)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (p : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M)) × HS) :
    Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
  match p.1 with
  | none => (none, { es with h := p.2, abort := true })
  | some none => (some .rejected, { es with h := p.2 })
  | some (some (st', t', i', m')) =>
    if badCond t' then (some .rejected, { es with h := p.2 })
    else
      let pos : Pos := ⟨P.other, t', i'⟩
      if es.g.trivial 3 pos then
        (some (.accepted t' i' (some m')), { es with g := es.g.accept P st' pos, h := p.2 })
      else if cfg.injectFull t' then
        (some .rejected, { es with g := { es.g with win := true }, h := p.2 })
      else (some .rejected, { es with h := p.2 })

private theorem injPostVRecv_h [DecidableEq T] [DecidableEq M] [DecidableEq E]
    (badCond : ℕ → Bool) (cfg : Config M) (P : Party)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (h' : HS) (p) :
    injPostVRecv badCond cfg P { es with h := h' } p = injPostVRecv badCond cfg P es p := by
  rcases p with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩
  all_goals rfl

section InjPostSimps

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]

private theorem injectE_raw_after_guards
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (habort : es.abort = false)
    (hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 3)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run es =
      ((vRecv hk es.g P (es.g.st P) c none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t')) cfg P es p)) := by
  change (injectE hk 3 qep cfg ⟨P, c⟩).run es = _
  unfold injectE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard, Bool.false_eq_true, ↓reduceIte,
    liftH_run_eq, bind_assoc]
  congr 1
  funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases hgt : qep + 1 < t'
    · simp [hgt, StateT.run_pure, habort]
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      all_goals simp [commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]

private theorem deliverForgeE_raw_after_guards
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c c' : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (r_rec : Record M (Header T × E)) (habort : es.abort = false) (hwin : es.g.win = false)
    (hinT : es.g.inTransit P.other c = some r_rec)
    (hg2 : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_rec.pos || (c.1 != c'.1)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inr ⟨P, c, c'⟩))).run es =
      ((vRecv hk es.g P (es.g.st P) c' none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) cfg P es p)) := by
  change (deliverForgeE hk 3 qep cfg ⟨P, c, c'⟩).run es = _
  unfold deliverForgeE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, hg2, liftH_run_eq, bind_assoc]
  congr 1
  funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases h1 : qep + 1 < t'
    · simp [h1, StateT.run_pure, habort]
    · by_cases h2 : t' = r_rec.pos.epoch
      · subst h2
        simp only [h1, decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        all_goals simp [commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]
      · simp [h2, StateT.run_pure, habort]

private theorem deliverE_raw_after_guards
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (hflag : cfg.deliverWin = false)
    (P : Party) (c : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (r0 : Record M (Header T × E)) (habort : es.abort = false) (hwin : es.g.win = false)
    (hinT : es.g.inTransit P.other c = some r0) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inl (.inl (.inl (.inr ⟨P, c⟩)))))).run es =
      ((vRecv hk es.g P (es.g.st P) c (some r0)).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some none => pure (some .rejected, { es with h := p.2 })
        | some (some (st', t', i', m')) =>
          pure (some (.accepted t' i' (if es.g.chall.contains r0.pos then none else some m')),
            { es with g := es.g.accept P st' r0.pos, h := p.2 })) := by
  simp only [implEDFPaperBucketRaw, deliverE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, hflag, Bool.false_and, liftH_run_eq, bind_assoc]
  refine bind_congr fun ⟨o, h'⟩ => ?_
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [abortE, StateT.run_modify]
  · simp [StateT.run_pure]
  · simp [commitE, hcommit, StateT.run_pure, StateT.run_modify]

private theorem corrE_raw_after_guards
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (P : Party)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (habort : es.abort = false) (hwin : es.g.win = false) (hallow : es.g.corrAllowedPaper P = true) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inl (.inr P)))).run es =
      ((hk.reveal es.g P (es.g.st P)).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some st => pure (some st, { es with g := es.g.afterCorr P, h := p.2 })) := by
  change (corrEPaperBucket hk P).run es = _
  unfold corrEPaperBucket
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, hallow, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, liftH_run_eq, bind_assoc]
  refine bind_congr fun ⟨o, h'⟩ => ?_
  cases o
  · simp [abortE, StateT.run_modify]
  · simp [StateT.run_modify]

private theorem transmitE_raw_after_guards
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (P : Party) (m : M) (r₀ : Option CCoins)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (s1 : GameState (VP Γv T Sv SSv RSv) M (Header T × E))
    (habort : es.abort = false) (hwin : es.g.win = false)
    (hep : es.g.epMgmt 3 qep P r₀.isSome = some s1) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg)
        (.inr (.inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))))).run es =
      ((vSend hk s1 P (s1.st P) m none r₀).run es.h >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2, abort := true })
        | some (st', c) =>
          pure (some c, { es with
            g := s1.record 3 P st' ⟨⟨P, s1.epoch P, s1.idx P + 1⟩, m, c⟩ false, h := p.2 })) := by
  simp only [implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hep, liftH_run_eq, bind_assoc]
  refine bind_congr fun ⟨o, h'⟩ => ?_
  rcases o with _ | ⟨st', c⟩
  · simp [abortE, StateT.run_modify]
  · simp [StateT.run_modify]

private theorem implEDFPaperBucketRaw_step_corrs_and_win
    (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hkLoc : Hooks tspec HS Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : hkLoc.commit = fun _ _ _ new => pure (some new))
    (qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool)
    (q : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esLoc es1 : EState (VP Γ T Sig SS RS) M (Header T × E) HS)
    (out : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range q)
    (hraw : (out, es1) ∈ support (simulateQ impl
        ((implEDFPaperBucketRaw hkLoc 3 qep maxSkip (bucketAuthCfg 1 tL par) q).run esLoc))) :
    (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
    (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
        (fun c : Header T × E => c.1.1) q = some tNew ∧
        inStage2Bucket 1 tL par tNew = true) := by
  let Goal : Prop := (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
    (es1.g.win = true → esLoc.g.win = true ∨ ∃ tNew, dfQueryTargetEpoch
        (fun c : Header T × E => c.1.1) q = some tNew ∧ inStage2Bucket 1 tL par tNew = true)
  have hNoop : es1.g = esLoc.g → Goal := fun h => ⟨fun _ hm => h.symm ▸ hm, fun hw => Or.inl (h ▸ hw)⟩
  have hPureNoop : ∀ {β} (a b : β),
      (a, es1) ∈ support (simulateQ impl ((pure b : StateT _ (TComp _) _).run esLoc)) → Goal :=
    fun _ _ h => by
      simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
      exact hNoop (congrArg EState.g h.2)
  have hInjPost : ∀ (P : Party) (c : Header T × E) (badCond : ℕ → Bool)
      (hEp : dfQueryTargetEpoch (fun c : Header T × E => c.1.1) q = some c.1.1)
      (a : Option (RecvResult M)),
      (a, es1) ∈ support (simulateQ impl
        ((vRecv hkLoc esLoc.g P (esLoc.g.st P) c none).run esLoc.h >>= fun p =>
          pure (injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p))) → Goal := by
    intro P c badCond hEp a hsup
    simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hsup
    rcases hsup with ⟨⟨rv, h'⟩, hv, heq⟩
    have hes1 := (Prod.mk.inj heq).2
    rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
    · exact hNoop (by rw [hes1])
    · exact hNoop (by rw [hes1])
    · have ht' : t' = c.1.1 := by
        have hTail (s₁ : VP Γ T Sig SS RS) (hm : HS)
            (hstep : (some (some (st', t', i', m')), h') ∈ support (simulateQ impl
              ((vRecvTail hkLoc esLoc.g P s₁ c none).run hm))) : t' = c.1.1 := by
          unfold vRecvTail at hstep
          cases hvr : s₁.vR c.1.1 with
          | none => simp [hvr] at hstep
          | some _ =>
            simp only [hvr, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hstep
            rcases hstep with ⟨⟨_ | (_ | ⟨_, _, _⟩), _⟩, _, h3⟩
            · simp at h3
            · simp at h3
            · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq, Option.some.injEq] at h3
              exact h3.1.2.1
        cases hcond : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) with
        | true => simp [vRecv, hcond] at hv
        | false =>
          obtain ⟨hns, hngt_b⟩ := Bool.or_eq_false_iff.mp hcond
          have hngt : ¬ ((esLoc.g.st P).tcur + 1 < c.1.1) := decide_eq_false_iff_not.mp hngt_b
          by_cases hc1 : c.1.1 = (esLoc.g.st P).tcur + 1
          · cases htn : c.1.2 with
            | none => simp [vRecv, hc1, htn] at hv
            | some Tn =>
              rw [vRecv_newEp_eq hkLoc esLoc.g P (esLoc.g.st P) c none Tn hns hc1 htn] at hv
              simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hv
              rcases hv with ⟨⟨_ | (_ | ⟨_, _, _⟩), hm⟩, _, hz1⟩
              · simp at hz1
              · simp at hz1
              · exact hTail _ hm hz1
          · exact hTail (esLoc.g.st P) esLoc.h
              ((vRecv_oldEp_eq hkLoc esLoc.g P (esLoc.g.st P) c none hns hngt hc1) ▸ hv)
      subst ht'
      dsimp only [injPostVRecv] at hes1
      split_ifs at hes1 with h1 h2 h3
      · exact hNoop (by rw [hes1])
      · exact ⟨fun _ hm => by simpa [hes1, GameState.accept, GameState.delete] using hm,
          fun hw => Or.inl (by simpa [hes1, GameState.accept, GameState.delete] using hw)⟩
      · exact ⟨fun _ hm => by simpa [hes1, GameState.accept, GameState.delete] using hm,
          fun _ => Or.inr ⟨c.1.1, hEp, by simpa [bucketAuthCfg] using h3⟩⟩
      · exact hNoop (by rw [hes1])
  rcases q with n | qr
  · simp only [implEDFPaperBucketRaw, coinsE, QueryImpl.add_apply_inl, StateT.run_lift,
      simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hraw
    rcases hraw with ⟨_, _, _, hEs⟩
    exact hNoop (congrArg EState.g hEs)
  · cases hhw : (esLoc.abort || esLoc.g.win) with
    | true =>
      rw [implEDFPaperBucketRaw_halted_inr_run hkLoc 3 qep maxSkip _ qr esLoc hhw] at hraw
      exact hPureNoop _ _ hraw
    | false =>
      obtain ⟨hab, hwin⟩ := Bool.or_eq_false_iff.mp hhw
      rcases qr with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
      · cases hep : esLoc.g.epMgmt 3 qep P r.isSome with
        | none => exact hPureNoop _ _ (by simpa [implEDFPaperBucketRaw, transmitEBucket, hhw, hep] using hraw)
        | some s1 =>
          rw [transmitE_raw_after_guards hkLoc qep maxSkip _ P m r esLoc s1 hab hwin hep,
            simulateQ_bind, mem_support_bind_iff] at hraw
          rcases hraw with ⟨⟨res, _⟩, _, hraw2⟩
          rcases res with _ | ⟨st', c'⟩
          all_goals simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          · exact hNoop (by rw [hraw2.2])
          · have hwin_s1 : s1.win = esLoc.g.win := by
              unfold GameState.epMgmt at hep
              split_ifs at hep
              all_goals simp only [Option.some.injEq] at hep
              all_goals subst hep
              all_goals simp [GameState.leak]
            exact ⟨fun pe h => by
                simpa [hraw2.2, GameState.record] using corrs_sub_epMgmt esLoc.g s1 3 qep P r.isSome hep pe h,
              fun hw => Or.inl (by simpa [hraw2.2, GameState.record, hwin_s1] using hw)⟩
      · exact hPureNoop _ _ hraw
      · cases hin : esLoc.g.inTransit P.other c with
        | none => exact hPureNoop _ _ (by simpa [implEDFPaperBucketRaw, deliverE, hhw, hin] using hraw)
        | some r0 =>
          rw [deliverE_raw_after_guards hkLoc qep maxSkip _ hcommit rfl P c esLoc r0 hab hwin hin,
            simulateQ_bind, mem_support_bind_iff] at hraw
          rcases hraw with ⟨⟨rv, _⟩, _, hraw2⟩
          rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
          all_goals simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          · exact hNoop (by rw [hraw2.2])
          · exact hNoop (by rw [hraw2.2])
          · exact ⟨fun _ h => by simpa [hraw2.2, GameState.accept, GameState.delete] using h,
              fun hw => Or.inl (by simpa [hraw2.2, GameState.accept, GameState.delete] using hw)⟩
      · cases hg : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) with
        | true =>
          exact hPureNoop _ _ (by simpa only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr,
            QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte] using hraw)
        | false =>
          rw [injectE_raw_after_guards hkLoc qep maxSkip _ hcommit P c esLoc hab hg] at hraw
          exact hInjPost P c _ rfl out hraw
      · cases ha : esLoc.g.corrAllowedPaper P with
        | false => exact hPureNoop _ _ (by simpa [implEDFPaperBucketRaw, corrEPaperBucket, hhw, ha] using hraw)
        | true =>
          rw [corrE_raw_after_guards hkLoc qep maxSkip _ P esLoc hab hwin ha,
            simulateQ_bind, mem_support_bind_iff] at hraw
          rcases hraw with ⟨⟨rv, _⟩, _, hraw2⟩
          cases rv
          all_goals simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hraw2
          · exact hNoop (by rw [hraw2.2])
          · exact ⟨fun _ h => by simpa [hraw2.2, GameState.afterCorr, GameState.leak] using List.mem_cons_of_mem _ h,
              fun hw => Or.inl (by simpa [hraw2.2, GameState.afterCorr, GameState.leak] using hw)⟩
      · cases hin : esLoc.g.inTransit P.other c with
        | none => exact hPureNoop _ _ (by simpa [implEDFPaperBucketRaw, deliverForgeE, hhw, hin] using hraw)
        | some r_rec =>
          cases hg2 : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) with
          | true =>
            exact hPureNoop _ _ (by simpa only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr,
              StateT.run_bind, StateT.run_get, pure_bind, hhw, Bool.false_eq_true, ↓reduceIte, hin, hg2] using hraw)
          | false =>
            rw [deliverForgeE_raw_after_guards hkLoc qep maxSkip _ hcommit P c c' esLoc r_rec hab hwin hin hg2] at hraw
            exact hInjPost P c' _ rfl out hraw

private def calcWinEp {St Msg Coins T' E' : Type}
    (gMain : Bool) (isHonest : Header T' → Bool) (epOf : Party → ℕ)
    (qr : (specDF St Msg Coins (Header T' × E')).Domain)
    (nowWin : Bool) : Option ℕ :=
  if nowWin then
    if gMain then
      @dfQueryTargetEpoch St Msg Coins (Header T' × E') (fun c => c.1.1) (.inr qr)
    else
      match qr with
      | .inl (.inl (.inr (P, c))) =>
        if decide (c.1.1 = epOf P + 1) && !isHonest c.1 then some c.1.1 else none
      | _ => none
  else none

private theorem implEDFPaperBucketMode_inr_run_of_not_win
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (hwin : es.g.win = false) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, none) =
      (((implEDFPaperBucketRaw hk Δ qep maxSkip cfg) (.inr qr)).run es >>= fun p =>
        pure (p.1, (p.2, calcWinEp gMain (isHonest es.h) (fun P => (es.g.st P).tcur) qr p.2.g.win))) := by
  cases gMain with
  | false =>
    rcases qr with ((((q1 | q2) | q3) | q4) | q5) | q6
    all_goals simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, hwin, StateT.run_mk]
  | true =>
    simp [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, calcWinEp, hwin, StateT.run_mk]

private theorem df_cLoc_zero_of_receiver_corr
    (impl : QueryImpl (unifSpec + tspec) ProbComp)
    (hkLoc : Hooks tspec HS Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : hkLoc.commit = fun _ _ _ new => pure (some new))
    (qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (isHonestLoc : HS → Header T → Bool)
    {t0 ep_bad : ℕ} (ht0 : inStage2BucketGen 4 tL par t0 = true) (hlt : ltOpt tL ep_bad = true)
    {α : Type}
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HS) (winEp : Option ℕ)
    (hmem : (Party.receiverOf t0, ep_bad) ∈ esLoc.g.corrs)
    (hwe : (winEp = none ∧ esLoc.g.win = false) ∨
      (esLoc.g.win = true ∧ ∀ tWin, winEp = some tWin → inStage2Bucket 1 tL par tWin = true)) :
    𝒟[simulateQ impl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc 3 qep maxSkip (bucketAuthCfg 1 tL par) gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket 3 tL (es, we)] {true} = 0 := by
  apply evalDist_bool_eq_zero_of_true_not_mem
  induction oa using OracleComp.inductionOn generalizing esLoc winEp with
  | pure _ =>
    intro hsup
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hsup
    cases winEp with
    | none => simp [authOutBucket] at hsup
    | some tWin =>
      rcases hwe with ⟨hnone, _⟩ | ⟨_, hwe_ok⟩
      · cases hnone
      · have hw := hwe_ok tWin rfl
        simp only [inStage2BucketGen, inStage2Bucket, Bool.and_eq_true] at ht0 hw
        have hpar : ∀ P Q : Party, (partyPar P == par) = true → (partyPar Q == par) = true →
            P.other = Q.other := fun P Q hP hQ => by
          cases P
          all_goals cases Q
          all_goals cases par
          all_goals simp [partyPar] at hP hQ ⊢
        have hrec : Party.receiverOf tWin = Party.receiverOf t0 := hpar _ _ hw.2 ht0.2
        have hall_false :
            esLoc.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false := by
          rw [List.all_eq_false]
          exact ⟨(Party.receiverOf t0, ep_bad), hmem, by simp [hrec, hlt]⟩
        simp only [authOutBucket, authOut,
          authLosingConditionsAvoided, hall_false, Bool.and_false] at hsup
        exact Bool.false_ne_true hsup.symm
  | query_bind q k ih =>
    intro hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hsup
    rcases hsup with ⟨⟨out, es1, we1⟩, hstep, hu⟩
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run] at hstep
      simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hstep
      rcases hstep with ⟨u, _, rfl, rfl, rfl⟩
      exact ih out es1 we1 hmem hwe hu
    · rcases hwe with ⟨rfl, hwin_f⟩ | ⟨hwin_t, hwe_ok⟩
      · rw [implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr esLoc hwin_f] at hstep
        simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨⟨out', es'⟩, hraw, rfl, rfl, rfl⟩
        obtain ⟨hcorrs_sub, hwin_step⟩ :=
          implEDFPaperBucketRaw_step_corrs_and_win impl hkLoc hcommit qep maxSkip tL par (.inr qr)
            esLoc es1 out hraw
        refine ih out es1 _ (hcorrs_sub _ hmem) ?_ hu
        cases hw1 : es1.g.win with
        | false => exact Or.inl ⟨by simp [calcWinEp], rfl⟩
        | true =>
          refine Or.inr ⟨rfl, fun tWin ht => ?_⟩
          obtain ⟨tNew, htNew, hbkNew⟩ := (hwin_step hw1).resolve_left (by simp [hwin_f])
          cases gMain with
          | true =>
            simp only [calcWinEp, ↓reduceIte, htNew, Option.some.injEq] at ht
            exact ht ▸ hbkNew
          | false =>
            dsimp only [calcWinEp] at ht
            simp only [Bool.false_eq_true, ↓reduceIte] at ht
            rcases qr with ((((q1 | q2) | q3) | ⟨P, c⟩) | q5) | q6
            all_goals try cases ht
            dsimp only at ht
            split_ifs at ht
            simp only [dfQueryTargetEpoch, Option.some.injEq] at htNew ht
            exact (ht.symm.trans htNew) ▸ hbkNew
      · rw [implEDFPaperBucketMode_halted_inr_run _ _ _ _ _ _ _ qr esLoc winEp (by simp [hwin_t])] at hstep
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, rfl, rfl⟩
        exact ih (dfHaltedRet qr) es1 we1 hmem (Or.inr ⟨hwin_t, hwe_ok⟩) hu

end InjPostSimps

end EngineGenericLemmas

section PerKeyCoupling

section PerKeyBody

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

local notation "DDHSt" => State (BitVec 256) Pt
local notation "LocHS" => LocalSlotBucketState Pt (BitVec 256) (BitVec 256) Pt
local notation "MultiHS" =>
  FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)
local notation "BSS" => RatchetSenderState (BitVec 256)
local notation "BRS" => RatchetReceiverState (BitVec 256) (BitVec 256)
local notation "BMsg" => LibsignalMsgPublicPart × Plain ℓ
local notation "BCt" => ℕ × LibsignalCiphertextWithSalt32
local notation "LocES" => EState (LocVP Pt) BMsg (Header Pt × BCt) LocHS
local notation "MultiES" => EState (MultiVP Pt) BMsg (Header Pt × BCt) MultiHS
local notation "FSpec" => specDF (Fig8St Pt) BMsg (BitVec 256) (Fig8C Pt)
local notation "bDH" => dhScheme Dh
local notation "bPRNG" => rootPRNG C.F encPt
local notation "bFS" => lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
local notation "pImpl" => pubFsImplOpt C ℓ encT idOf
local notation "baseHkM" =>
  hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) bFS 1 4 qep tL par
local notation "rawE" => fun hk =>
  implEDFPaperBucketRaw hk 3 qep maxForwardJumps (bucketAuthCfg 1 tL par)

local notation "BkOk" => (fun t0 => !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true)
local notation "CPin" => (fun (hM : MultiHS) t0 sIdx =>
  (t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
  (1 ≤ t0 ∧ ∃ Tc σc kMulti, FSMultiDFBucketState.cache hM t0 = some (Tc, σc, kMulti, some sIdx)))
local notation "LocHFix" => (fun (h1 h2 : LocHS) =>
  LocalSlotBucketState.cache h1 = LocalSlotBucketState.cache h2 ∧
  LocalSlotBucketState.fTable h1 = LocalSlotBucketState.fTable h2 ∧
  LocalSlotBucketState.sessions h1 = LocalSlotBucketState.sessions h2)
local notation "bookPush" => (fun (bk : FSMultiBook Pt BCt) sc' hdr e =>
  FSMultiBook.mk sc' (FSMultiBook.fsCount bk + 1)
    ((FSMultiBook.fsCount bk + 1, hdr, e) :: FSMultiBook.fsTrans bk))
local notation "ASInv" => ActiveSessInv C ℓ encT idOf
local notation:max "slotIdx(" t0 ", " j ")" => q * (t0 - healEpoch tL) + j
local notation:max "simL(" m ", " h ")" => simulateQ (keySlotFixedImpl ks) (StateT.run m h)
local notation:max "simM(" la ", " m ", " h ", " tbl ")" =>
  StateT.run (simulateQ (pubFsImplOpt C ℓ encT idOf la) (StateT.run m h)) (fun _ => false, tbl)

private structure HookSync (rem : ℕ) (hLoc : LocHS) (hM : MultiHS) : Prop where
  sess_eq : hLoc.sessions = hM.sessions
  sess_zero_le : (hM.sessions 0).length ≤ q
  sess_pos_bound : ∀ t0, 1 ≤ t0 → (hM.sessions t0).length + rem ≤ q
  fTable_M_iff : ∀ t0 ik, ((hM.fTable t0).lookup ik).isSome = decide (ik ∈ hM.sessions t0)
  fTable_loc_eq : ∀ t0 ik, (hLoc.fTable t0).lookup ik =
    if ik ∈ hM.sessions t0 then some (ks (slotIdx(t0, (hM.sessions t0).idxOf ik))) else none
  cache_sync : ∀ t0, (hLoc.cache t0 = none ∧ hM.cache t0 = none) ∨
    (∃ Tc σc kVal, 1 ≤ t0 ∧ hLoc.cache t0 = some (Tc, σc, kVal) ∧
      hM.cache t0 = some (Tc, σc, kVal, none)) ∨
    (∃ Tc σc kMulti j, 1 ≤ t0 ∧ j < (hM.sessions t0).length ∧ BkOk t0 ∧
      let sIdx := slotIdx(t0, j)
      hLoc.cache t0 = some (Tc, σc, ks sIdx) ∧ hM.cache t0 = some (Tc, σc, kMulti, some sIdx))

local notation "HSync" => HookSync (Pt := Pt) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)

private structure VPSync (gLoc : GameState (LocVP Pt) BMsg (Fig8C Pt))
    (gM : GameState (MultiVP Pt) BMsg (Fig8C Pt)) : Prop where
  id : ∀ P, (gLoc.st P).id = P ∧ (gM.st P).id = P
  tcur : ∀ P, (gLoc.st P).tcur = gLoc.epoch P ∧ (gM.st P).tcur = gLoc.epoch P
  γ : ∀ P, (gLoc.st P).γ = (gM.st P).γ
  root : ∀ P, (gLoc.st P).root = (gM.st P).root
  cka : ∀ P, (gLoc.st P).curCkaMsg = (gM.st P).curCkaMsg

private structure VPAtRecv (P : Party) (ep t0 : ℕ) (oldL : LocVP Pt) (oldM : MultiVP Pt)
    (stL : LocVP Pt) (stM : MultiVP Pt) : Prop where
  idL : stL.id = P
  idM : stM.id = P
  tcurL : stL.tcur = max ep t0
  tcurM : stM.tcur = max ep t0
  γ : stL.γ = stM.γ
  root : stL.root = stM.root
  ckaL : stL.curCkaMsg = oldL.curCkaMsg
  ckaM : stM.curCkaMsg = oldM.curCkaMsg
  vSL : stL.vS = oldL.vS
  vSM : stM.vS = oldM.vS

private structure BucketSimInv (phase1 : Bool) (rem : ℕ) (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS)
    (esLoc : LocES) (esM : MultiES) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  gsync : GSync esLoc.g esM.g
  abort_loc : esLoc.abort = false
  abort_M : esM.abort = false
  win_false : esLoc.g.win = false
  lfWin_M : esM.h.lfWin = false
  comp_unhealed : CompUnhealed esLoc.g
  tL_mem_leaks : ∀ cur, esLoc.g.tL = some cur → cur ∈ esLoc.g.leaks
  phase1_props : phase1 = true → postLeak tL esLoc.g = false ∧
    ∀ sIdx, ((esM.h.book sIdx).getD {}).sCorr = false
  phase2_props : phase1 = false → postLeak tL esLoc.g = true
  -- Hook state sync
  hs : HSync rem esLoc.h esM.h
  -- Party state sync
  vp : VPSync esLoc.g esM.g
  vp_cka_cache : ∀ P, P.sendsIn (esLoc.g.epoch P) = true →
    ((esLoc.g.epoch P = 0 ∧
      ((inStage2BucketGen 4 tL par 0 = false ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
       (inStage2BucketGen 4 tL par 0 = true ∧ (esM.g.st P).vS = some (.inr 0)))) ∨
     (1 ≤ esLoc.g.epoch P ∧ ∃ Tc σc kMulti optIdx, (esLoc.g.st P).curCkaMsg = some Tc ∧
       esM.h.cache (esLoc.g.epoch P) = some (Tc, σc, kMulti, optIdx) ∧
       ((optIdx = none ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
        (∃ sIdx, optIdx = some sIdx ∧ (esM.g.st P).vS = some (.inr sIdx)))))
  epoch_bound : ∀ P, esLoc.g.epoch P + rem ≤ q
  vS_sync : ∀ P, ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
    (∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss)) ∨
    (∃ t0 j, t0 ≤ esLoc.g.epoch P ∧ (P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P) ∧
      P = Party.senderOf t0 ∧ BkOk t0 ∧ j < (esM.h.sessions t0).length ∧
      let sIdx := slotIdx(t0, j)
      (esLoc.g.st P).vS = some (ssLoc sIdx) ∧ (esM.g.st P).vS = some (.inr sIdx))
  vR_dom : ∀ P t0, ((esM.g.st P).vR t0).isSome = true → t0 ≤ esLoc.g.epoch P
  vR_sync : ∀ P t0, ((esLoc.g.st P).vR t0 = none ∧ (esM.g.st P).vR t0 = none) ∨
    (∃ rs, (esLoc.g.st P).vR t0 = some rs ∧ (esM.g.st P).vR t0 = some (.inl rs)) ∨
    (∃ j, P = Party.receiverOf t0 ∧ BkOk t0 ∧ j < (esM.h.sessions t0).length ∧
      let sIdx := slotIdx(t0, j)
      (esLoc.g.st P).vR t0 = some (rsLoc sIdx) ∧ (esM.g.st P).vR t0 = some (.inr sIdx))
  -- Per-session FS-AEAD invariant & freshness
  sess_inv : ∀ sIdx, ASInv (!((esM.h.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((esM.h.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)
  ss_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 →
    ssLoc (slotIdx(t0, j)) = (bFS).initSender (ks (slotIdx(t0, j)))
  rs_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.receiverOf t0) < t0 →
    rsLoc (slotIdx(t0, j)) = (bFS).initReceiver (ks (slotIdx(t0, j)))
  book_fresh_before_send : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 → healedBy esLoc.g.tL 3 t0 = true →
    esM.h.book (slotIdx(t0, j)) = none
  -- Healed in-transit & honest-session pin (for `deliverE` & `deliverForgeE`)
  trans_meta : ∀ r ∈ esLoc.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
    (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx))
  cache_empty_gt : ∀ t0, esLoc.g.epoch (Party.senderOf t0) < t0 → esM.h.cache t0 = none
  healed_sender_idx : ∀ P t0 j, P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P →
    (esM.g.st P).vS = some (.inr (slotIdx(t0, j))) → healedBy esLoc.g.tL 3 t0 = true →
    esLoc.g.idx P = ((esM.h.book (slotIdx(t0, j))).getD {}).fsCount
  healed_vR_pin : ∀ P t0 sIdx,
    (esM.g.st P).vR t0 = some (.inr sIdx) → healedBy esLoc.g.tL 3 t0 = true → CPin esM.h t0 sIdx
  healed_book_trans : ∀ t0 sIdx, healedBy esLoc.g.tL 3 t0 = true →
    (esLoc.g.epoch (Party.receiverOf t0) < t0 ∨
      (esM.g.st (Party.receiverOf t0)).vR t0 = some (.inr sIdx)) →
    CPin esM.h t0 sIdx →
    ((esM.h.book sIdx).getD {}).fsTrans =
      (esLoc.g.trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))

local notation "BSI" =>
  BucketSimInv (Pt := Pt) (C := C) (encT := encT) (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep)
    (tL := tL) (par := par) (ks := ks)

local notation "hkL" =>
  hooksSlotBucketOptLazy mode q (((qep + 2) - healEpoch tL) * q) bDH bPRNG bFS qep tL par
local notation "hkM" =>
  hooksFSMultiDFBucketOpt mode (q + 1) bDH bPRNG bFS 1 4 qep tL par

private def runLocCont {α : Type} (oa : OracleComp (unifSpec + FSpec) α)
    (esLoc : LocES) (winEp : Option ℕ) : ProbComp Bool :=
  simulateQ (keySlotFixedImpl ks) do
    let (_, es, we) ← (simulateQ (implEDFPaperBucketMode hkL 3 qep maxForwardJumps
      (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) oa).run (esLoc, winEp)
    return authOutBucket 3 tL (es, we)

private def runMultiContSt (la : Bool) {α : Type} (oa : OracleComp (unifSpec + FSpec) α)
    (es : MultiES) (we : Option ℕ) (st : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pImpl la) do
    let (_, es', we') ← (simulateQ (implEDFPaperBucketMode (hkM la) 3 qep maxForwardJumps
      (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) oa).run (es, we)
    return if la then es'.h.lfWin else authOutBucket 3 tL (es', we')).run st

local notation "rLoc" =>
  runLocCont (Pt := Pt) (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)
local notation "rMulSt" =>
  runMultiContSt (Pt := Pt) (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par)
local macro "rMul" la:term:max oa:term:max es:term:max we:term:max tbl:term:max : term =>
  `(rMulSt $la $oa $es $we (fun _ => false, $tbl))

local notation "LeStep" => fun phase1 qr r esLoc esM tblM tblL =>
  LePhase phase1
    (rLoc (liftM (OracleSpec.query (spec := unifSpec + FSpec) (Sum.inr qr)) >>= r) esLoc none)
    (rMul false (liftM (OracleSpec.query (spec := unifSpec + FSpec) (Sum.inr qr)) >>= r) esM none tblM)
    (rMul true (liftM (OracleSpec.query (spec := unifSpec + FSpec) (Sum.inr qr)) >>= r) esM none tblL)

private abbrev PhaseIH (ph : Bool) (rem : ℕ) {α β : Type}
    (r : β → OracleComp (unifSpec + FSpec) α) : Prop :=
  ∀ u ssLoc' rsLoc' esLoc' esM' tblM' tblL',
    BSI ph rem ssLoc' rsLoc' esLoc' esM' tblM' tblL' →
    LePhase ph (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM') (rMul true (r u) esM' none tblL')

local notation "SamePhaseIH" =>
  PhaseIH (Pt := Pt) (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)

private theorem tL_none_of_gen4_zero (hbk : inStage2BucketGen 4 tL par 0 = true) : tL = none := by
  cases tL with
  | none => rfl
  | some l =>
    have := healedBy_of_gen4 hbk
    simp only [healedBy, decide_eq_true_eq] at this
    omega

private theorem sim_lookupSlotBucketLazy (M_sess t0 : ℕ) (ik : Pt) (hLoc : LocHS) :
    simulateQ (keySlotFixedImpl ks) ((lookupSlotBucketLazy q M_sess tL t0 ik).run hLoc) =
    match (hLoc.fTable t0).lookup ik with
    | some k => pure (k, hLoc)
    | none =>
      let sIdx := q * (t0 - healEpoch tL) + (hLoc.sessions t0).length
      if sIdx < M_sess then
        pure (ks sIdx, { hLoc with
            fTable := Function.update hLoc.fTable t0 ((ik, ks sIdx) :: hLoc.fTable t0)
            sessions := Function.update hLoc.sessions t0 (hLoc.sessions t0 ++ [ik]) })
      else ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kDrawn =>
          pure (kDrawn, { hLoc with
              fTable := Function.update hLoc.fTable t0 ((ik, kDrawn) :: hLoc.fTable t0)
              sessions := Function.update hLoc.sessions t0 (hLoc.sessions t0 ++ [ik]) }) := by
  unfold lookupSlotBucketLazy
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlk : (hLoc.fTable t0).lookup ik with _ | k
  · split_ifs with hs
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        bind_assoc, pure_bind]
      erw [simulateQ_query_bind]
      rfl
    · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_fixed_sampleT]
  · simp only [StateT.run_pure, simulateQ_pure]

private theorem sim_lookupMultiDFBucketF {σ : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (StateT σ ProbComp))
    (t0 : ℕ) (ik : Pt) (hM : MultiHS) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) ((lookupMultiDFBucketF
        (SS := BSS) (RS := BRS) (M := BMsg) t0 ik).run hM)).run st =
    match (hM.fTable t0).lookup ik with
    | some k => pure ((k, hM), st)
    | none =>
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun k =>
        pure ((k, { hM with fTable := Function.update hM.fTable t0 ((ik, k) :: hM.fTable t0) }), st)) := by
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlk : (hM.fTable t0).lookup ik with _ | k
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure]
    rw [sim_sampleT_pubImpl impl st]
    simp only [bind_assoc, pure_bind]
  · simp only [StateT.run_pure, simulateQ_pure, StateT.run_pure]

private theorem sim_rootSlotBucketLazy {KR : Type}
    (M_sess : ℕ) (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hLoc : LocHS) :
    simulateQ (keySlotFixedImpl ks)
      ((rootSlotBucketLazy q M_sess prng qep tL par t0 pl ik0 σ0).run hLoc) =
    if pl || decide (qep + 1 < t0) then
      pure ((prng.up σ0 ik0), hLoc)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure (((prng.up σ0 ir).1, kSample), hLoc))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ (keySlotFixedImpl ks) ((lookupSlotBucketLazy q M_sess tL t0 ik0).run hLoc)) >>= fun p =>
        pure (((prng.up σ0 ik0).1, p.1), p.2)
    else
      pure ((prng.up σ0 ik0), hLoc) := by
  unfold rootSlotBucketLazy
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_fixed_sampleT]
  · simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
  · simp

private theorem sim_rootFSMultiDFBucketPaper {σ KR : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (StateT σ ProbComp))
    (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hM : MultiHS)
    (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) ((rootFSMultiDFBucketPaper
        (SS := BSS) (RS := BRS) (M := BMsg) prng 4 qep tL par t0 pl ik0 σ0).run hM)).run st =
    if pl || decide (qep + 1 < t0) then
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure ((((prng.up σ0 ir).1, kSample, none), hM), st))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ (pubFsMultiImpl impl) ((lookupMultiDFBucketF
          (SS := BSS) (RS := BRS) (M := BMsg) t0 ik0).run hM)).run st >>= fun p =>
        pure ((((prng.up σ0 ik0).1, p.1.1, some ik0), p.1.2), p.2)
    else
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  have hbeq : (t0 == healEpoch tL) = decide (t0 = healEpoch tL) :=
    Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  rw [hbeq]
  split_ifs with h1 h2 h3
  · simp
  · have hf := tH_check_false_of_gen4 h2
    rw [hbeq] at hf
    rw [hf] at h3
    cases h3
  · simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind,
      simulateQ_bind, simulateQ_pure, sim_sampleT_pubImpl]
  · simp

private theorem HookSync.of_eq {rem rem' : ℕ} {hLoc hLoc' : LocHS} {hM hM' : MultiHS}
    (h : HSync rem hLoc hM) (hL : LocHFix hLoc' hLoc)
    (hMeq : hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions)
    (hle : rem' ≤ rem) :
    HSync rem' hLoc' hM' :=
  { sess_eq := hL.2.2.trans (h.sess_eq.trans hMeq.2.2.symm)
    sess_zero_le := hMeq.2.2.symm ▸ h.sess_zero_le
    sess_pos_bound := fun t0 ht0 =>
      hMeq.2.2.symm ▸ le_trans (Nat.add_le_add_left hle _) (h.sess_pos_bound t0 ht0)
    fTable_M_iff := hMeq.2.1.symm ▸ hMeq.2.2.symm ▸ h.fTable_M_iff
    fTable_loc_eq := hL.2.1.symm ▸ hMeq.2.2.symm ▸ h.fTable_loc_eq
    cache_sync := hL.1.symm ▸ hMeq.1.symm ▸ hMeq.2.2.symm ▸ h.cache_sync }

private theorem HookSync.j_lt_q {rem : ℕ} {hLoc : LocHS} {hM : MultiHS}
    (h : HSync rem hLoc hM) {τ j : ℕ} (hj : j < (hM.sessions τ).length) : j < q := by
  by_cases hτ0 : τ = 0
  · subst hτ0
    exact lt_of_lt_of_le hj h.sess_zero_le
  · have := h.sess_pos_bound τ (by omega)
    omega

private theorem HookSync.slot_ne {rem : ℕ} {hLoc : LocHS} {hM : MultiHS}
    (h : HSync rem hLoc hM) {τ j' t0 j : ℕ} (htH : healEpoch tL ≤ τ) (hj' : j' < q)
    (hok : BkOk t0) (hj : j < (hM.sessions t0).length) (hne : τ ≠ t0) :
    q * (τ - healEpoch tL) + j' ≠ q * (t0 - healEpoch tL) + j :=
  fun heq => hne (bucketSlot_inj htH (healEpoch_le_of_gen4 hok.2) hj' (h.j_lt_q hj) heq).1

private theorem HookSync.pin_slot_ne {rem : ℕ} {hLoc : LocHS} {hM : MultiHS}
    (h : HSync rem hLoc hM) {t0 j τ sIdx' : ℕ} (htH_le : healEpoch tL ≤ t0)
    (hj_q : j < q) (hne : τ ≠ t0) (hp : CPin hM τ sIdx') :
    sIdx' ≠ q * (t0 - healEpoch tL) + j := by
  intro heq
  subst heq
  rcases hp with ⟨rfl, hs0, _, htL_n⟩ | ⟨_, _, _, _, hc⟩
  · subst htL_n
    have hmul : 0 < q * t0 := Nat.mul_pos (by omega) (by omega)
    simp only [healEpoch, Nat.sub_zero] at hs0
    omega
  · rcases h.cache_sync τ with ⟨_, hcn⟩ | ⟨_, _, _, _, _, hcn⟩ |
        ⟨_, _, _, j', _, hj', hok', _, hcs⟩
    · rw [hcn] at hc
      cases hc
    · rw [hcn] at hc
      cases hc
    · rw [hcs] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact hne (bucketSlot_inj (healEpoch_le_of_gen4 hok'.2) htH_le
        (h.j_lt_q hj') hj_q hc.2.2.2).1

private theorem HookSync.sessions_len_le_add (hM : MultiHS) (t0 : ℕ) (ik : Pt) (τ : ℕ) :
    (hM.sessions τ).length ≤ (Function.update hM.sessions t0 (hM.sessions t0 ++ [ik]) τ).length := by
  rcases eq_or_ne τ t0 with rfl | hτ
  · simp only [Function.update_self, List.length_append, List.length_singleton]
    omega
  · simp [Function.update_of_ne hτ]

private theorem HookSync.update_cache {rem : ℕ} {hLoc : LocHS} {hM : MultiHS}
    (h : HSync rem hLoc hM) {t0 : ℕ} (ht1 : 1 ≤ t0)
    (Tc : Pt) (σ' kLoc kM : BitVec 256) (optIdx : Option ℕ)
    (hopt : (optIdx = none ∧ kLoc = kM) ∨
      (∃ j, j < (hM.sessions t0).length ∧ BkOk t0 ∧
        optIdx = some (q * (t0 - healEpoch tL) + j) ∧
        kLoc = ks (q * (t0 - healEpoch tL) + j))) :
    HSync rem { hLoc with cache := Function.update hLoc.cache t0 (some (Tc, σ', kLoc)) }
      { hM with cache := Function.update hM.cache t0 (some (Tc, σ', kM, optIdx)) } :=
  { h with
    cache_sync := fun τ => by
      rcases eq_or_ne τ t0 with rfl | hτ
      · rcases hopt with ⟨rfl, rfl⟩ | ⟨j, hj, hok, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨Tc, σ', kLoc, ht1, by simp, by simp⟩)
        · exact Or.inr (Or.inr ⟨Tc, σ', kM, j, ht1, hj, hok, by simp, by simp⟩)
      · dsimp only
        rw [Function.update_of_ne hτ, Function.update_of_ne hτ]
        exact h.cache_sync τ }

private theorem VPSync.update {gLoc gLoc' : GameState (LocVP Pt) BMsg (Fig8C Pt)}
    {gM gM' : GameState (MultiVP Pt) BMsg (Fig8C Pt)}
    (hvp : VPSync gLoc gM) (P : Party) (stLoc' : LocVP Pt) (stM' : MultiVP Pt)
    (hstLoc : gLoc'.st = Function.update gLoc.st P stLoc')
    (hstM : gM'.st = Function.update gM.st P stM')
    (hep_ne : ∀ Q, Q ≠ P → gLoc'.epoch Q = gLoc.epoch Q)
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = gLoc'.epoch P ∧ stM'.tcur = gLoc'.epoch P)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = stM'.curCkaMsg) :
    VPSync gLoc' gM' := by
  have hupd {α : Type} (fL : LocVP Pt → α) (fM : MultiVP Pt → α)
      (hP : fL stLoc' = fM stM') (hQ : ∀ Q, fL (gLoc.st Q) = fM (gM.st Q)) (Q : Party) :
      fL (gLoc'.st Q) = fM (gM'.st Q) := by
    rw [hstLoc, hstM]
    rcases eq_or_ne Q P with rfl | hne
    · simpa only [Function.update_self] using hP
    · simpa only [Function.update_of_ne hne] using hQ Q
  exact
    { id := fun Q => by
        rw [hstLoc, hstM]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa only [Function.update_self] using hid
        · simpa only [Function.update_of_ne hQ] using hvp.id Q
      tcur := fun Q => by
        rw [hstLoc, hstM]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa only [Function.update_self] using htcur
        · simpa only [Function.update_of_ne hQ, hep_ne Q hQ] using hvp.tcur Q
      γ := hupd (·.γ) (·.γ) hγ hvp.γ
      root := hupd (·.root) (·.root) hroot hvp.root
      cka := hupd (·.curCkaMsg) (·.curCkaMsg) hcka hvp.cka }

private theorem BucketSimInv.win_M {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc esLoc esM tblM tblL}
    (h : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL) : esM.g.win = false :=
  h.gsync.win_eq ▸ h.win_false

private theorem BucketSimInv.healed_of_phase1 {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc esLoc esM tblM tblL}
    (h : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL) {t0 sIdx : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) (hp1 : phase1 = true) :
    healedBy esM.g.tL 3 t0 = true ∧ ((esM.h.book sIdx).getD {}).sCorr = false :=
  ⟨h.gsync.tL_eq ▸ healedBy_of_not_postLeak tL esLoc.g t0 (h.phase1_props hp1).1 (healedBy_of_gen4 hbk),
    (h.phase1_props hp1).2 sIdx⟩

private theorem BucketSimInv.mono_rem {phase1 : Bool} {rem rem' : ℕ} (hle : rem' ≤ rem)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (h : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL) :
    BSI phase1 rem' ssLoc rsLoc esLoc esM tblM tblL :=
  { h with
    hs := h.hs.of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hle
    epoch_bound := fun P => le_trans (Nat.add_le_add_left hle _) (h.epoch_bound P) }

private theorem sCorr_all_false_update {book book' : ℕ → Option (FSMultiBook Pt BCt)} {sIdx : ℕ}
    (hold : ∀ i, ((book i).getD {}).sCorr = false)
    (hnew : ((book' sIdx).getD {}).sCorr = false)
    (hne : ∀ i, i ≠ sIdx → book' i = book i) (i : ℕ) :
    ((book' i).getD {}).sCorr = false := by
  rcases eq_or_ne i sIdx with rfl | hi
  · exact hnew
  · exact (hne i hi).symm ▸ hold i

private theorem lookup_sess_leAdd {rem : ℕ} {hLoc : LocHS} {hM : MultiHS}
    (hs : HSync (rem + 1) hLoc hM) {t0 : ℕ} (ht1 : 1 ≤ t0) (hok : BkOk t0) (ik : Pt)
    {fL_c : BitVec 256 × LocHS → ProbComp Bool}
    {fM_c f1_c : ((BitVec 256 × MultiHS) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) → ProbComp Bool}
    (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hcont : ∀ (j : ℕ) (kMulti : BitVec 256)
      (fL fM : ℕ → List (Pt × BitVec 256)) (sess : ℕ → List Pt),
      let sIdx := slotIdx(t0, j)
      let hLoc1 : LocHS := { hLoc with fTable := fL, sessions := sess }
      let hM_lk : MultiHS := { hM with fTable := fM }
      let hM1 : MultiHS := { hM with fTable := fM, sessions := sess }
      j < (sess t0).length →
      regSessMultiDFBucket (q + 1) tL t0 ik hM_lk = (sIdx, hM1) →
      HSync rem hLoc1 hM1 →
      (∀ τ, (hM.sessions τ).length ≤ (sess τ).length) →
      LeAdd (fL_c (ks sIdx, hLoc1))
        (fM_c ((kMulti, hM_lk), (fun _ => false, tblM)))
        (f1_c ((kMulti, hM_lk), (fun _ => false, tblL)))) :
    LeAdd
      (simL(lookupSlotBucketLazy q (((qep + 2) - healEpoch tL) * q) tL t0 ik, hLoc) >>= fL_c)
      (simM(false, lookupMultiDFBucketF t0 ik, hM, tblM) >>= fM_c)
      (simM(true, lookupMultiDFBucketF t0 ik, hM, tblL) >>= f1_c) := by
  rw [sim_lookupSlotBucketLazy, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
  by_cases hmem : ik ∈ hM.sessions t0
  · have hiff := hs.fTable_M_iff t0 ik
    simp only [hmem, decide_true] at hiff
    obtain ⟨kMulti, hlkM⟩ := Option.isSome_iff_exists.mp hiff
    simp only [hs.fTable_loc_eq t0 ik, hmem, ↓reduceIte, hlkM, pure_bind]
    have hL_eq : ({ hLoc with fTable := hLoc.fTable, sessions := hM.sessions } : LocHS) = hLoc := by
      rw [← hs.sess_eq]
    rw [← hL_eq]
    exact hcont ((hM.sessions t0).idxOf ik) kMulti hLoc.fTable hM.fTable hM.sessions
      (List.idxOf_lt_length_of_mem hmem) (by simp [regSessMultiDFBucket, hmem])
      (hs.of_eq ⟨rfl, rfl, hs.sess_eq.symm⟩ ⟨rfl, rfl, rfl⟩ (Nat.le_succ rem)) (fun _ => le_rfl)
  · have hj_q : (hM.sessions t0).length < q := by
      have := hs.sess_pos_bound t0 ht1
      omega
    have hs_lt : slotIdx(t0, (hM.sessions t0).length) < ((qep + 2) - healEpoch tL) * q := by
      have hcap' : t0 ≤ qep + 1 := by simpa using hok.1
      have htH : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hok.2
      have hmul : q * (t0 - healEpoch tL + 1) ≤ q * ((qep + 2) - healEpoch tL) :=
        Nat.mul_le_mul_left q (by omega)
      rw [Nat.mul_add, mul_one, Nat.mul_comm q ((qep + 2) - healEpoch tL)] at hmul
      omega
    have hiff := hs.fTable_M_iff t0 ik
    simp only [hmem, decide_false] at hiff
    have hlkM : (hM.fTable t0).lookup ik = none :=
      Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hiff)
    simp only [hs.fTable_loc_eq t0 ik, hmem, ↓reduceIte, hlkM, hs.sess_eq, hs_lt, bind_assoc, pure_bind]
    refine leAdd_bind_dummy_loc ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kMulti _ => ?_
    let sIdx := slotIdx(t0, (hM.sessions t0).length)
    let fL' := Function.update hLoc.fTable t0 ((ik, ks sIdx) :: hLoc.fTable t0)
    let fM' := Function.update hM.fTable t0 ((ik, kMulti) :: hM.fTable t0)
    let sess' := Function.update hM.sessions t0 (hM.sessions t0 ++ [ik])
    exact hcont (hM.sessions t0).length kMulti fL' fM' sess' (by simp [sess'])
      (by simp [regSessMultiDFBucket, hmem, sess'])
      { sess_eq := rfl
        sess_zero_le := by
          simpa [sess', Function.update_of_ne (show (0 : ℕ) ≠ t0 by omega)] using hs.sess_zero_le
        sess_pos_bound := fun τ hτ1 => by
          have := hs.sess_pos_bound τ hτ1
          rcases eq_or_ne τ t0 with rfl | hτ
          · simp only [sess', Function.update_self, List.length_append, List.length_singleton]
            omega
          · simp only [sess', Function.update_of_ne hτ]
            omega
        fTable_M_iff := fun τ ik' => by
          rcases eq_or_ne τ t0 with rfl | hτ
          · simp only [fM', sess', Function.update_self]
            rcases eq_or_ne ik' ik with rfl | hik
            · simp [List.lookup]
            · simp [List.lookup, beq_false_of_ne hik, hs.fTable_M_iff τ ik', hik]
          · simp [fM', sess', hτ, hs.fTable_M_iff τ ik']
        fTable_loc_eq := fun τ ik' => by
          rcases eq_or_ne τ t0 with rfl | hτ
          · simp only [fL', sess', Function.update_self]
            rcases eq_or_ne ik' ik with rfl | hik
            · simp [sIdx, idxOf_append_singleton_of_not_mem _ ik' hmem]
            · rw [List.lookup_cons, beq_false_of_ne hik]
              dsimp only [Bool.cond_false]
              rw [hs.fTable_loc_eq τ ik']
              by_cases hm' : ik' ∈ hM.sessions τ
              · simp [hm', List.mem_append_left [ik] hm', idxOf_append_singleton_of_mem _ ik ik' hm']
              · simp [hm', hik]
          · simp [fL', sess', hτ, hs.fTable_loc_eq τ ik']
        cache_sync := fun τ => (hs.cache_sync τ).imp id (Or.imp id fun ⟨Tc, σc, kM0, j, ht, hj, hok', hc1, hc2⟩ =>
          ⟨Tc, σc, kM0, j, ht, lt_of_lt_of_le hj (HookSync.sessions_len_le_add hM t0 ik τ), hok', hc1, hc2⟩) }
      (HookSync.sessions_len_le_add hM t0 ik)

private theorem BucketSimInv.vS_inr_slot_props {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL)
    {Q : Party} {τ j' : ℕ}
    (hsQ : Q.sendsIn (esLoc.g.epoch Q) = true) (hτ : τ = esLoc.g.epoch Q)
    (hvS : (esM.g.st Q).vS = some (.inr (q * (τ - healEpoch tL) + j'))) :
    BkOk τ ∧ j' < q := by
  rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hse', _, hok', hk', _, h0⟩
  · rw [h0] at hvS
    cases hvS
  · rw [h0] at hvS
    cases hvS
  · rw [hvS] at h0
    simp only [Option.some.injEq, Sum.inr.injEq] at h0
    rw [hse' hsQ, ← hτ] at h0 hk' hok'
    have hj_eq : j' = k' := by omega
    subst hj_eq
    exact ⟨hok', hinv.hs.j_lt_q hk'⟩

private theorem bucketSimInv_init (lam : Pt) (b : Bool) (hb_pos : b = true → 0 < q)
    (hbk : inStage2BucketGen 4 tL par 0 = b) (bs : ℕ → Bool) (kr kMulti kc : BitVec 256) :
    let p0 := (bPRNG).up ((bPRNG).init kr) lam
    let vsL := mkParties ((bDH).initA kc) ((bDH).initB kc) p0.1
      ((bFS).initSender (if b then ks 0 else p0.2))
      ((bFS).initReceiver (if b then ks 0 else p0.2))
    let vsM := mkParties ((bDH).initA kc) ((bDH).initB kc) p0.1
      (if b then (.inr 0 : BSS ⊕ ℕ) else .inl ((bFS).initSender p0.2))
      (if b then (.inr 0 : BRS ⊕ ℕ) else .inl ((bFS).initReceiver p0.2))
    let gLoc : Ctx _ _ _ _ _ _ _ :=
      { st := fun P =>
          match P with
          | .A => vsL.1
          | .B => vsL.2, b := false }
    let gM : Ctx _ _ _ _ _ _ _ :=
      { st := fun P =>
          match P with
          | .A => vsM.1
          | .B => vsM.2, b := false }
    let hLoc : LocHS :=
      { fTable := if b then Function.update (fun _ => []) 0 [(lam, ks 0)] else fun _ => []
        sessions := if b then Function.update (fun _ => []) 0 [lam] else fun _ => [] }
    let hM : MultiHS :=
      { fTable := if b then Function.update (fun _ => []) 0 [(lam, kMulti)] else fun _ => []
        sessions := if b then Function.update (fun _ => []) 0 [lam] else fun _ => [] }
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    BSI true q (fun i => (bFS).initSender (ks i)) (fun i => (bFS).initReceiver (ks i))
      { g := gLoc, h := hLoc } { g := gM, h := hM } tbl0 tbl0 := by
  intro p0 vsL vsM gLoc gM hLoc hM tbl0
  dsimp only [gLoc, gM, vsL, vsM, mkParties]
  have hAB : ∀ (Q : Party → Prop), Q .A → Q .B → ∀ P, Q P := fun _ hA hB P => by
    cases P with
    | A => exact hA
    | B => exact hB
  have hhs : HSync q hLoc hM := by
    cases b with
    | false =>
      exact ⟨rfl, Nat.zero_le q, fun _ _ => by simp [hM], fun _ _ => rfl, fun _ _ => rfl,
        fun _ => Or.inl ⟨rfl, rfl⟩⟩
    | true =>
      have htL_none : tL = none := tL_none_of_gen4_zero hbk
      subst htL_none
      have hne_lk (t0 : ℕ) (ik : Pt) :
          (t0 = 0 ∧ ik = lam) ∨ ((hM.fTable t0).lookup ik = none ∧ (hLoc.fTable t0).lookup ik = none ∧
            ik ∉ hM.sessions t0) := by
        rcases eq_or_ne t0 0 with rfl | ht0
        · rcases eq_or_ne ik lam with rfl | hik
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (by simp [hM, hLoc, List.lookup, beq_false_of_ne hik, hik])
        · exact Or.inr (by simp [hM, hLoc, ht0])
      exact
        { sess_eq := rfl
          sess_zero_le := by simpa [hM] using Nat.succ_le_of_lt (hb_pos rfl)
          sess_pos_bound := fun t0 ht0 => by
            simp [hM, Function.update_of_ne (show t0 ≠ 0 by omega)]
          fTable_M_iff := fun t0 ik => by
            rcases hne_lk t0 ik with ⟨rfl, rfl⟩ | ⟨h1, _, h3⟩
            · simp [hM]
            · simp [h1, h3]
          fTable_loc_eq := fun t0 ik => by
            rcases hne_lk t0 ik with ⟨rfl, rfl⟩ | ⟨_, h2, h3⟩
            · simp [hLoc, hM, healEpoch]
            · simp [h2, h3]
          cache_sync := fun _ => Or.inl ⟨rfl, rfl⟩ }
  have htL_n : b = true → tL = none := fun hb => tL_none_of_gen4_zero (hb ▸ hbk)
  exact
    { gsync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      abort_loc := rfl
      abort_M := rfl
      win_false := rfl
      lfWin_M := rfl
      comp_unhealed := compUnhealed_init _ false
      tL_mem_leaks := fun _ h => by cases h
      phase1_props := fun _ => ⟨rfl, fun _ => rfl⟩
      phase2_props := fun hp => Bool.noConfusion hp
      hs := hhs
      vp := ⟨hAB _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, hAB _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩,
        hAB _ rfl rfl, hAB _ rfl rfl, hAB _ rfl rfl⟩
      vp_cka_cache := hAB _ (fun hP => by cases hP) (fun _ => by
        cases b with
        | false => exact Or.inl ⟨rfl, Or.inl ⟨hbk, _, rfl⟩⟩
        | true => exact Or.inl ⟨rfl, Or.inr ⟨hbk, rfl⟩⟩)
      epoch_bound := fun _ => by simp
      vS_sync := hAB _ (Or.inl ⟨rfl, rfl⟩) (by
        cases b with
        | false => exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
        | true =>
          exact Or.inr (Or.inr ⟨0, 0, le_rfl, fun _ => rfl, rfl, ⟨by simp, hbk⟩,
            by simp [hM], by simp⟩))
      vR_dom := hAB _ (fun t0 h => by
        rcases eq_or_ne t0 0 with rfl | ht0
        · exact Nat.zero_le _
        · simp [ht0] at h) (by simp)
      vR_sync := hAB _ (fun t0 => by
        rcases eq_or_ne t0 0 with rfl | ht0
        · cases b with
          | false => simp
          | true => exact Or.inr (Or.inr ⟨0, rfl, ⟨by simp, hbk⟩, by simp [hM], by simp⟩)
        · simp [ht0]) (fun _ => Or.inl ⟨rfl, rfl⟩)
      sess_inv := fun sIdx => activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
      ss_fresh := fun _ _ _ _ _ _ => rfl
      rs_fresh := fun _ _ _ _ _ _ => rfl
      book_fresh_before_send := fun _ _ _ _ _ _ _ => rfl
      trans_meta := fun _ hr => by cases hr
      cache_empty_gt := fun _ _ => rfl
      healed_sender_idx := fun _ _ _ _ _ _ _ => rfl
      healed_vR_pin := hAB _ (fun t0 sIdx hv _ => by
        rcases eq_or_ne t0 0 with rfl | ht0
        · cases b with
          | false => simp at hv
          | true =>
            simp only [↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hv
            exact Or.inl ⟨rfl, hv.symm, hbk, htL_n rfl⟩
        · simp [ht0] at hv) (by simp)
      healed_book_trans := fun _ _ _ _ _ => rfl }

private theorem init_coupled_leAdd (lam : Pt) (hq0 : 0 < q) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) BMsg (BitVec 256) (Fig8C Pt))
    (hPhase1 : ∀ ssLoc rsLoc esLoc esM tblM tblL,
      BSI true q ssLoc rsLoc esLoc esM tblM tblL →
      LeAdd (rLoc A esLoc none) (rMul false A esM none tblM) (rMul true A esM none tblL)) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    LeAdd (simulateQ (keySlotFixedImpl ks)
        (localSlotBucketOptProg mode q M_sess (dhScheme Dh) (rootPRNG C.F encPt) bFS
          lam qep tL par A))
      (Prod.fst <$> (simulateQ (pImpl false)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) bFS
          lam 1 4 qep false tL par A)).run (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pImpl true)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) bFS
          lam 1 4 qep true tL par A)).run (fun _ => false, tbl0)) := by
  intro M_sess tbl0
  have hraw_some : ∀ {VP M C' HS : Type} [DecidableEq M] (Δ : ℕ) (tL' : Option ℕ)
      (a : Bool × EState VP M C' HS × Option ℕ),
      bucketRawOut Δ tL' (some a) = authOutBucket Δ tL' a.2 := fun _ _ a => by
    rcases a with ⟨_, _, _ | _⟩
    all_goals rfl
  rw [redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1),
      redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1)]
  unfold localSlotBucketOptProg engRunDFPaperBucketMode initSlotBucketLazy initFSMultiDFBucketPaper
  rw [map_eq_bind_pure_comp, simulateQ_bind]
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure,
    Function.comp_apply, sim_fixed_sampleT, hraw_some]
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kr _ => ?_
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kc _ => ?_
  rw [sim_rootSlotBucketLazy, sim_rootFSMultiDFBucketPaper, sim_rootFSMultiDFBucketPaper]
  have h1 : (false || decide (qep + 1 < 0)) = false := by simp
  have h2 : (tL.isSome && decide (0 = healEpoch tL)) = false := by
    cases tL
    all_goals simp [healEpoch]
  have hms : (bFS).maxSkip = maxForwardJumps := rfl
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hms]
  have hLift : ∀ {esLoc : LocES} {esM : MultiES},
      BSI true q (fun i => (bFS).initSender (ks i)) (fun i => (bFS).initReceiver (ks i))
        esLoc esM tbl0 tbl0 →
      LeAdd
        (simL(simulateQ (implEDFPaperBucketMode hkL 3 qep maxForwardJumps
          (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) A, (esLoc, none)) >>=
          fun x => pure (authOutBucket 3 tL x.2))
        (simM(false, simulateQ (implEDFPaperBucketMode (hkM false) 3 qep maxForwardJumps
          (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) A, (esM, none),
          tbl0) >>= fun x => pure (authOutBucket 3 tL x.1.2))
        (simM(true, simulateQ (implEDFPaperBucketMode (hkM true) 3 qep maxForwardJumps
          (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) A, (esM, none),
          tbl0) >>= fun x => pure x.1.2.1.h.lfWin) := fun hinv => by
    simpa only [runLocCont, runMultiContSt, map_eq_bind_pure_comp,
      Function.comp_apply, simulateQ_bind, StateT.run_bind, bind_assoc, pure_bind,
      simulateQ_pure, StateT.run_pure, Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] using
      hPhase1 (fun i => (bFS).initSender (ks i)) (fun i => (bFS).initReceiver (ks i)) _ _ _ _ hinv
  cases hbk : inStage2BucketGen 4 tL par 0 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
    exact hLift (bucketSimInv_init (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)
      lam false (fun hp => Bool.noConfusion hp) hbk bs kr 0 kc)
  | true =>
    have htL_none : tL = none := tL_none_of_gen4_zero hbk
    subst htL_none
    have h0_lt : 0 < M_sess := by
      dsimp only [M_sess, healEpoch]
      exact Nat.mul_pos (by omega) hq0
    simp only [↓reduceIte]
    rw [sim_lookupSlotBucketLazy, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
    have hlkL : (({} : LocHS).fTable 0).lookup lam = none := rfl
    have hlenL : (({} : LocHS).sessions 0).length = 0 := rfl
    have hnotmem : lam ∉ (({} : MultiHS).sessions 0) := fun h => by cases h
    simp only [hlkL, hlenL, healEpoch, Nat.sub_zero, mul_zero, zero_add, h0_lt, ↓reduceIte,
      bind_assoc, pure_bind, regSessOptMultiDFBucket, regSessMultiDFBucket,
      hnotmem, List.nil_append]
    exact leAdd_bind_dummy_loc ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ =>
      hLift (bucketSimInv_init (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
        (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := none) (par := par) (ks := ks)
        lam true (fun _ => hq0) hbk bs kr kSample kc)

private theorem phase_opt_lePhase
    (hStep : ∀ (phase1 : Bool) (rem : ℕ) (qr : (FSpec).Domain)
      (_hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : BMsg => atomicShortPubB m.1) (.inr qr) = false)
      {α : Type} (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α)
      (_hIH : ∀ ph', (ph' = true → phase1 = true) → SamePhaseIH ph' rem r)
      (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS)
      (esLoc : LocES) (esM : MultiES) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL),
      LeStep phase1 qr r esLoc esM tblM tblL) :
    ∀ {α : Type} (oa : OracleComp (unifSpec + FSpec) α)
      (phase1 : Bool) (rem : ℕ) (_hq : MakesAtMostQueriesDF oa rem)
      (_hsh : oa.IsQueryBoundP (fun q => badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256)
        (C := Fig8C Pt) (fun m : BMsg => atomicShortPubB m.1) q = true) 0)
      (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS)
      (esLoc : LocES) (esM : MultiES) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL),
      LePhase phase1 (rLoc oa esLoc none) (rMul false oa esM none tblM)
        (rMul true oa esM none tblL) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro phase1 rem _ _ _ _ esLoc esM tblM tblL hinv
    cases phase1 with
    | false => simp [LePhase, runLocCont, runMultiContSt, authOutBucket, LeOne]
    | true => simp [LePhase, runLocCont, runMultiContSt, authOutBucket, hinv.lfWin_M, LeAdd]
  | query_bind t r ih =>
    intro phase1 rem hq hsh ssLoc rsLoc esLoc esM tblM tblL hinv
    dsimp only [MakesAtMostQueriesDF, SendMsgsOkDF] at hq hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    rcases t with n | qr
    · have hLoc : rLoc
          (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inl n)) >>= r) esLoc none =
          (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u =>
            rLoc (r u) esLoc none) := by
        dsimp only [runLocCont]
        rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
        rw [StateT.run_bind, bind_assoc, simulateQ_bind,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esLoc none, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          keySlotFixedImpl, QueryImpl.add_apply_inl,
          QueryImpl.ofLift_apply, simulateQ_pure, bind_assoc, pure_bind]
        rfl
      have hMulti (la : Bool) (es : MultiES) (tbl : ℕ → SessHSt Pt ℓ) :
          rMul la
            (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inl n)) >>= r) es none tbl =
          (liftM (OracleSpec.query (spec := unifSpec) n) >>= fun u =>
            rMul la (r u) es none tbl) := by
        dsimp only [runMultiContSt]
        rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
        rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n es none, simulateQ_query_bind]
        simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
          StateT.run_bind, simulateQ_pure, StateT.run_pure, pubFsMultiImpl_inl_run,
          bind_assoc, pure_bind]
      rw [hLoc, hMulti false esM tblM, hMulti true esM tblL]
      exact lePhase_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
        ih u phase1 rem (by simpa [MakesAtMostQueriesDF] using hq.2 u)
          (by simpa [SendMsgsOkDF, badSendMsgDF] using hsh.2 u)
          ssLoc rsLoc esLoc esM tblM tblL hinv
    · have hpos : 0 < rem := by
        rcases hq.1 with hfalse | hpos
        · simp at hfalse
        · exact hpos
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
          (fun m : BMsg => atomicShortPubB m.1) (.inr qr) = false := by
        rcases hsh.1 with h0 | hpos0
        · simpa using h0
        · omega
      exact hStep phase1 rem' qr hbad r
        (fun ph' _ u => ih u ph' rem'
          (by simpa [MakesAtMostQueriesDF, Nat.add_sub_cancel] using hq.2 u)
          (by simpa [SendMsgsOkDF, hbad] using hsh.2 u))
        ssLoc rsLoc esLoc esM tblM tblL hinv

private theorem hkMultiOpt_fields {la : Bool} :
    let base := hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt) bFS 1 4 qep tL par la
    (hkM la).startSend = base.startSend ∧
    (hkM la).fsSend = base.fsSend ∧
    (hkM la).fsRecv = base.fsRecv ∧
    (hkM la).commit = (fun _ _ _ new => pure (some new)) ∧
    (∀ ctx P vp, (hkM la).reveal ctx P vp =
      if mode == some false &&
          (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) then
        pure none
      else base.reveal ctx P vp) ∧
    (∀ ctx P t0 γ0 σ0 tn0, (hkM la).startRecv ctx P t0 γ0 σ0 tn0 =
      if mode == some true then
        (hooksFSMultiDFBucketPaperMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          bFS 1 4 qep true tL par la).startRecv ctx P t0 γ0 σ0 tn0
      else base.startRecv ctx P t0 γ0 σ0 tn0) := by
  rcases mode with _ | (_ | _)
  all_goals exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private theorem runLocCont_inr_eq (qr : (FSpec).Domain) {α : Type}
    (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α)
    (esLoc : LocES) (hwin : esLoc.g.win = false) :
    rLoc (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inr qr)) >>= r)
      esLoc none =
    (simulateQ (keySlotFixedImpl ks)
      (((implEDFPaperBucketRaw hkL 3 qep maxForwardJumps (bucketAuthCfg 1 tL par))
        (.inr qr)).run esLoc) >>= fun p =>
      rLoc (r p.1) p.2
        (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h)
          (fun P => (esLoc.g.st P).tcur) qr p.2.g.win)) := by
  dsimp only [runLocCont]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr esLoc hwin]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]

private theorem runMultiCont_inr_eq {la : Bool} (qr : (FSpec).Domain) {α : Type}
    (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α)
    (es : MultiES) (tbl : ℕ → SessHSt Pt ℓ) (hwin : es.g.win = false) :
    rMulSt la (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inr qr)) >>= r)
      es none (fun _ => false, tbl) =
    ((simulateQ (pImpl la)
      (((implEDFPaperBucketRaw (hkM la) 3 qep maxForwardJumps (bucketAuthCfg 1 tL par))
        (.inr qr)).run es)).run (fun _ => false, tbl) >>= fun p =>
      rMulSt la (r p.1.1) p.1.2
        (calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket es.h)
          (fun P => (es.g.st P).tcur) qr p.1.2.g.win) p.2) := by
  dsimp only [runMultiContSt]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr es hwin]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]

private theorem exit_halted_leOne {α : Type}
    (oa : OracleComp (unifSpec + FSpec) α)
    (esLoc : LocES) (esM : MultiES) (we : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort) (hwin : esM.g.win = esLoc.g.win)
    (hleaks : esM.g.leaks = esLoc.g.leaks) (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne (rLoc oa esLoc we) (rMul false oa esM we tblM) := by
  have hhaltM : (esM.abort || esM.g.win) = true := by
    rw [habort, hwin]
    exact hhalt
  have hout : authOutBucket 3 tL (esLoc, we) = authOutBucket 3 tL (esM, we) := by
    cases we with
    | none => rfl
    | some tWin =>
      simp only [authOutBucket, authOut]
      rw [habort, hwin, authLosingConditionsAvoided_congr 3 tL tWin esLoc.g esM.g
        hleaks.symm hcorrs.symm]
  dsimp only [LeOne, runLocCont, runMultiContSt]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [evalDist_halted_direct _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
        isHonestHdrSlotBucket (keySlotFixedImpl ks) (fun _ => rfl)
        (authOutBucket 3 tL) oa esLoc we hhalt,
      evalDist_halted_stateT _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
        isHonestHdrFSMultiDFBucket (pImpl false)
        (fun n s => pubFsMultiImpl_inl_run _ n s) (authOutBucket 3 tL) oa esM we
        (fun _ => false, tblM) hhaltM,
      hout]

private theorem lePhase_of_pure_step {phase1 : Bool} {α : Type} (qr : (FSpec).Domain)
    (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α) (u : (FSpec).Range qr)
    (esLoc esLoc' : LocES) (esM esM' : MultiES) (tblM tblM' tblL tblL' : ℕ → SessHSt Pt ℓ)
    (hwinL : esLoc.g.win = false) (hwinM : esM.g.win = false)
    (hwinL' : esLoc'.g.win = false) (hwinM' : esM'.g.win = false)
    (hstepLoc : simulateQ (keySlotFixedImpl ks) (((rawE hkL) (.inr qr)).run esLoc) = pure (u, esLoc'))
    (hstepM : (simulateQ (pImpl false) (((rawE (hkM false)) (.inr qr)).run esM)).run
        (fun _ => false, tblM) = pure ((u, esM'), (fun _ => false, tblM')))
    (hstepL : phase1 = true → (simulateQ (pImpl true) (((rawE (hkM true)) (.inr qr)).run esM)).run
        (fun _ => false, tblL) = pure ((u, esM'), (fun _ => false, tblL')))
    (hcont : LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM')
      (rMul true (r u) esM' none tblL')) :
    LeStep phase1 qr r esLoc esM tblM tblL := by
  cases phase1
  all_goals
    dsimp only [LePhase] at hcont ⊢
    rw [runLocCont_inr_eq qr r esLoc hwinL, hstepLoc, pure_bind,
        runMultiCont_inr_eq qr r esM tblM hwinM, hstepM, pure_bind]
    try rw [runMultiCont_inr_eq qr r esM tblL hwinM, hstepL rfl, pure_bind]
    simpa only [hwinL', hwinM', calcWinEp, Bool.false_eq_true, ↓reduceIte] using hcont

private theorem lePhase_of_noop_step {phase1 : Bool} {rem : ℕ} {α : Type} (qr : (FSpec).Domain)
    (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α) (u : (FSpec).Range qr)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL)
    (hIH : SamePhaseIH phase1 rem r)
    (hstepLoc : simulateQ (keySlotFixedImpl ks) (((rawE hkL) (.inr qr)).run esLoc) = pure (u, esLoc))
    (hstepM : ∀ la tbl, (simulateQ (pImpl la) (((rawE (hkM la)) (.inr qr)).run esM)).run
        (fun _ => false, tbl) = pure ((u, esM), (fun _ => false, tbl))) :
    LeStep phase1 qr r esLoc esM tblM tblL :=
  lePhase_of_pure_step qr r u esLoc esLoc esM esM tblM tblM tblL tblL
    hinv.win_false hinv.win_M hinv.win_false hinv.win_M hstepLoc (hstepM false tblM)
    (fun _ => hstepM true tblL)
    (hIH u ssLoc rsLoc esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem)))

private theorem step_corr_v {phase1 : Bool} {rem : ℕ} {α : Type}
    (P : Party) (r : Option (Fig8St Pt) → OracleComp (unifSpec + FSpec) α)
    (hIH : ∀ ph', (ph' = true → phase1 = true) → SamePhaseIH ph' rem r)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL) :
    LeStep phase1 (.inl (.inr P)) r esLoc esM tblM tblL := by
  let qr : (FSpec).Domain := .inl (.inr P)
  by_cases hallow : esLoc.g.corrAllowedPaper P = true
  · have hallowM : esM.g.corrAllowedPaper P = true := (hinv.gsync.corrAllowedPaper_eq P).symm ▸ hallow
    have hepA : esLoc.g.epoch .A = esM.g.epoch .A := congrFun hinv.gsync.epoch_eq .A
    have hepB : esLoc.g.epoch .B = esM.g.epoch .B := congrFun hinv.gsync.epoch_eq .B
    have hcorr_loc (hL_val : Option (Fig8St Pt)) (hLoc_end : LocHS)
        (hrevL : simL((hkL).reveal esLoc.g P (esLoc.g.st P), esLoc.h) = pure (hL_val, hLoc_end)) :
        simL((rawE hkL) (.inr qr), esLoc) =
        match hL_val with
        | none => pure (none, { esLoc with h := hLoc_end, abort := true })
        | some st => pure (some st, { esLoc with g := esLoc.g.afterCorr P, h := hLoc_end }) := by
      cases hL_val
      all_goals
        dsimp only
        rw [corrE_raw_after_guards hkL qep maxForwardJumps _ P esLoc hinv.abort_loc hinv.win_false hallow,
          simulateQ_bind, hrevL, pure_bind]
        rfl
    have hcorr_multi (la : Bool) (tbl tbl1 : ℕ → SessHSt Pt ℓ) (hM1 : MultiHS)
        (hM_val : Option (Fig8St Pt))
        (hrevM : simM(la, (hkM la).reveal esM.g P (esM.g.st P), esM.h, tbl) =
          pure ((hM_val, hM1), (fun _ => false, tbl1))) :
        simM(la, (rawE (hkM la)) (.inr qr), esM, tbl) =
        match hM_val with
        | none => pure ((none, { esM with h := hM1, abort := true }), (fun _ => false, tbl1))
        | some st =>
          pure ((some st, { esM with g := esM.g.afterCorr P, h := hM1 }), (fun _ => false, tbl1)) := by
      cases hM_val
      all_goals
        dsimp only
        rw [corrE_raw_after_guards (hkM la) qep maxForwardJumps _ P esM hinv.abort_M hinv.win_M hallowM,
          simulateQ_bind, StateT.run_bind, hrevM, pure_bind]
        rfl
    let gCond (ep epA epB : ℕ) : Bool :=
      mode == some false && (!(ep < healEpoch tL) || !(max epA epB < healEpoch tL))
    let lc1 : Option ℕ :=
      if (!postLeak tL esLoc.g && esLoc.h.lc.isNone && !decide (esLoc.g.epoch P < healEpoch tL)) = true then
        some (esLoc.g.epoch P)
      else esLoc.h.lc
    have hrevL_guard : simL((hkL).reveal esLoc.g P (esLoc.g.st P), esLoc.h) =
        if gCond (esLoc.g.epoch P) (esLoc.g.epoch .A) (esLoc.g.epoch .B) then pure (none, esLoc.h)
        else pure (some (realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
          (esLoc.g.st P).vS (esLoc.g.st P).vR), { esLoc.h with lc := lc1 }) := by
      dsimp only [hooksSlotBucketOptLazy]
      change simulateQ _ (StateT.run
        (if gCond (esLoc.g.st P).tcur (esLoc.g.epoch .A) (esLoc.g.epoch .B) = true then _ else _) _) = _
      rw [(hinv.vp.tcur P).1]
      split_ifs
      · rfl
      · simp only [StateT.run_bind, StateT.run_get, pure_bind, lc1]
        split_ifs
        · simp [StateT.run_modify]
        · simp
    have hrevM_guard (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
        simM(la, (hkM la).reveal esM.g P (esM.g.st P), esM.h, tbl) =
        if gCond (esLoc.g.epoch P) (esLoc.g.epoch .A) (esLoc.g.epoch .B) then
          pure ((none, esM.h), (fun _ => false, tbl))
        else simM(la, (baseHkM la).reveal esM.g P (esM.g.st P), esM.h, tbl) := by
      rw [hkMultiOpt_fields.2.2.2.2.1]
      change StateT.run (simulateQ _ (StateT.run
        (if gCond (esM.g.st P).tcur (esM.g.epoch .A) (esM.g.epoch .B) = true then _ else _) _)) _ = _
      rw [(hinv.vp.tcur P).2, ← hepA, ← hepB]
      split_ifs
      all_goals rfl
    cases hguard : gCond (esLoc.g.epoch P) (esLoc.g.epoch .A) (esLoc.g.epoch .B) with
    | true =>
      apply lePhase_of_leOne
      rw [runLocCont_inr_eq qr r esLoc hinv.win_false,
          hcorr_loc none esLoc.h (by simp [hrevL_guard, hguard]), pure_bind,
          runMultiCont_inr_eq qr r esM tblM hinv.win_M,
          hcorr_multi false tblM tblM esM.h none (by simp [hrevM_guard, hguard]), pure_bind]
      simp only [hinv.win_false, hinv.win_M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
      exact exit_halted_leOne (r none)
        { esLoc with abort := true } { esM with abort := true } none tblM
        (by simp) rfl hinv.gsync.win_eq.symm hinv.gsync.leaks_eq.symm hinv.gsync.corrs_eq.symm
    | false =>
      let hLoc1 : LocHS := { esLoc.h with lc := lc1 }
      let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
        (esLoc.g.st P).vS (esLoc.g.st P).vR
      have hrev_any_f (p : ℕ → Bool)
          (hp : ∀ t, p t = true → ∃ sIdx, (esM.g.st P).vR t = some (.inr sIdx))
          (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) :
          (List.range (q + 1)).any p = false :=
        Bool.eq_false_iff.mpr fun hany => by
          obtain ⟨t, ht_mem, ht_m⟩ := List.any_eq_true.mp hany
          obtain ⟨s, hs⟩ := hp t ht_m
          exact hvR_no_inr t s (List.mem_range.mp ht_mem) hs
      have hrev_rp (vS' : Option BSS) (hvS : vS' = (esLoc.g.st P).vS)
          (f : ℕ → Option BRS) (hf_none : ∀ t, (esM.g.st P).vR t = none → f t = none)
          (hf_inl : ∀ t rs, (esM.g.st P).vR t = some (.inl rs) → f t = some rs)
          (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) :
          realParty (esM.g.st P) (esM.g.st P).γ (esM.g.st P).root vS'
            (fun t => if t < q + 1 then f t else none) = stOut := by
        refine realParty_eq_of_vp_sync ((hinv.vp.id P).1.trans (hinv.vp.id P).2.symm)
          ((hinv.vp.tcur P).1.trans (hinv.vp.tcur P).2.symm)
          (hinv.vp.γ P) (hinv.vp.root P) (hinv.vp.cka P) hvS (funext fun t => ?_)
        by_cases ht : t < q + 1
        · rcases hinv.vR_sync P t with ⟨h1, h2⟩ | ⟨rs, h1, h2⟩ | ⟨_, _, _, _, _, h2⟩
          · simp [ht, h1, hf_none t h2]
          · simp [ht, h1, hf_inl t rs h2]
          · exact False.elim (hvR_no_inr t _ ht h2)
        · simp only [ht, ↓reduceIte]
          rcases hinv.vR_sync P t with ⟨h1, _⟩ | hne
          · exact h1.symm
          · have h2 : ((esM.g.st P).vR t).isSome = true := by
              rcases hne with ⟨_, _, h2⟩ | ⟨_, _, _, _, _, h2⟩
              all_goals simp [h2]
            have := hinv.vR_dom P t h2
            have := hinv.epoch_bound P
            omega
      have hstepLoc := hcorr_loc (some stOut) hLoc1
        (by simpa only [hguard, Bool.false_eq_true, ↓reduceIte] using hrevL_guard)
      have hrev_inl (la : Bool) (tbl : ℕ → SessHSt Pt ℓ)
          (hvS : ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
            ∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss))
          (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) :
          simM(la, (baseHkM la).reveal esM.g P (esM.g.st P), esM.h, tbl) =
            pure ((some stOut, esM.h), (fun _ => false, tbl)) := by
        dsimp only [hooksFSMultiDFBucketPaper]
        rcases hvS with ⟨h1, h2⟩ | ⟨ss, h1, h2⟩
        all_goals
          rw [h2]
          simp only [pure_bind]
          rw [hrev_any_f _ (fun t hx => by
            rcases hv : (esM.g.st P).vR t with _ | (_ | s)
            · simp [hv] at hx
            · simp [hv] at hx
            · exact ⟨s, rfl⟩) hvR_no_inr]
          simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure]
          rw [hrev_rp _ h1.symm _ (fun t ht => by simp [ht]) (fun t rs ht => by simp [ht]) hvR_no_inr]
      have hfinish_corr (ph' : Bool) (hph : ph' = true → phase1 = true)
          (book1 : ℕ → Option (FSMultiBook Pt BCt)) (tblM1 : ℕ → SessHSt Pt ℓ)
          (hp1' : ph' = true → postLeak tL (esLoc.g.afterCorr P) = false ∧
            ∀ i, ((book1 i).getD {}).sCorr = false)
          (hp2' : ph' = false → postLeak tL (esLoc.g.afterCorr P) = true)
          (hrevM : simM(false, (baseHkM false).reveal esM.g P (esM.g.st P), esM.h, tblM) =
            pure ((some stOut, { esM.h with book := book1 }), (fun _ => false, tblM1)))
          (hrevL : ph' = true →
            simM(true, (baseHkM true).reveal esM.g P (esM.g.st P), esM.h, tblL) =
              pure ((some stOut, { esM.h with book := book1 }), (fun _ => false, tblL)))
          (hsinv1 : ∀ sIdx, ASInv (!((book1 sIdx).getD {}).sCorr) (ks sIdx)
            (ssLoc sIdx) (rsLoc sIdx) ((book1 sIdx).getD {}) (tblM1 sIdx) (tblL sIdx))
          (hbk_eq1 : ∀ sIdx, ((book1 sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
            ((book1 sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans)
          (hbf1 : ∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
            esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
            book1 (slotIdx(t1, j1)) = none) :
          LeStep phase1 qr r esLoc esM tblM tblL := by
        have hhealed_imp : ∀ t0, healedBy (esLoc.g.afterCorr P).tL 3 t0 = true →
            healedBy esLoc.g.tL 3 t0 = true :=
          fun t0 hh => (healedBy_leak_imp esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B)) 3 t0 hh).1
        have hstep_ph : LeStep ph' qr r esLoc esM tblM tblL := by
          refine lePhase_of_pure_step (phase1 := ph') qr r (some stOut) esLoc
            { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 }
            esM { esM with g := esM.g.afterCorr P, h := { esM.h with book := book1 } }
            tblM tblM1 tblL tblL
            hinv.win_false hinv.win_M hinv.win_false hinv.win_M hstepLoc
            (hcorr_multi false tblM tblM1 _ (some stOut)
              (by simpa only [hrevM_guard, hguard, Bool.false_eq_true, ↓reduceIte] using hrevM))
            (fun h => hcorr_multi true tblL tblL _ (some stOut)
              (by simpa only [hrevM_guard, hguard, Bool.false_eq_true, ↓reduceIte] using hrevL h)) ?_
          exact hIH ph' hph (some stOut) ssLoc rsLoc _ _ tblM1 tblL
            { hinv.mono_rem (Nat.le_succ rem) with
              gsync := hinv.gsync.afterCorr_sync P
              comp_unhealed := compUnhealed_afterCorr hinv.comp_unhealed
              tL_mem_leaks := fun cur hcur => by
                have hl := leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))
                exact (Option.some.inj (hl.1.symm.trans hcur)) ▸ hl.2.1
              phase1_props := hp1'
              phase2_props := hp2'
              hs := hinv.hs.of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (Nat.le_succ rem)
              vp := ⟨hinv.vp.id, hinv.vp.tcur, hinv.vp.γ, hinv.vp.root, hinv.vp.cka⟩
              sess_inv := hsinv1
              book_fresh_before_send := fun t0 j h1 h2 h3 h4 h5 => hbf1 t0 j h1 h2 h3 h4 (hhealed_imp t0 h5)
              healed_sender_idx := fun Q t0 j hs ht hv hh =>
                (hbk_eq1 _).1.symm ▸ hinv.healed_sender_idx Q t0 j hs ht hv (hhealed_imp t0 hh)
              healed_vR_pin := fun Q t0 sIdx hv hh => hinv.healed_vR_pin Q t0 sIdx hv (hhealed_imp t0 hh)
              healed_book_trans := fun t0 sIdx hh hro hp =>
                (hbk_eq1 sIdx).2.symm ▸ hinv.healed_book_trans t0 sIdx (hhealed_imp t0 hh) hro hp }
        cases ph' with
        | false => exact lePhase_of_leOne hstep_ph
        | true => exact hph rfl ▸ hstep_ph
      have hfin_keep (ph' : Bool) (hph : ph' = true → phase1 = true)
          (hp1' : ph' = true → postLeak tL (esLoc.g.afterCorr P) = false ∧
            ∀ i, ((esM.h.book i).getD {}).sCorr = false)
          (hp2' : ph' = false → postLeak tL (esLoc.g.afterCorr P) = true)
          (hrevM : ∀ la tbl, simM(la, (baseHkM la).reveal esM.g P (esM.g.st P), esM.h, tbl) =
            pure ((some stOut, esM.h), (fun _ => false, tbl))) :=
        hfinish_corr ph' hph esM.h.book tblM hp1' hp2' (hrevM false tblM) (fun _ => hrevM true tblL)
          hinv.sess_inv (fun _ => ⟨rfl, rfl⟩) hinv.book_fresh_before_send
      by_cases hpl_after : postLeak tL (esLoc.g.afterCorr P) = true
      · by_cases hany : ((List.range (q + 1)).any fun t =>
            match (esM.g.st P).vR t with
            | some (.inr _) => true
            | _ => false) = true
        · refine lePhase_of_lhs_zero ?_
          rw [runLocCont_inr_eq qr r esLoc hinv.win_false, hstepLoc, pure_bind]
          simp only [show (esLoc.g.afterCorr P).win = false from hinv.win_false,
            calcWinEp, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨t0, _, ht_inr⟩ := List.any_eq_true.mp hany
          rcases hinv.vR_sync P t0 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, hP_rec, hok0, _, _, h2⟩
          · simp [h2] at ht_inr
          · simp [h2] at ht_inr
          · exact df_cLoc_zero_of_receiver_corr (keySlotFixedImpl ks) hkL rfl qep maxForwardJumps
              (mode != some false) tL par isHonestHdrSlotBucket hok0.2
              (ltOpt_of_healedBy_le tL (healedBy_of_gen4 hok0.2) (hinv.vR_dom P t0 (by simp [h2])))
              (r (some stOut)) { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 } none
              (by
                rw [← hP_rec]
                simp [GameState.afterCorr, GameState.leak]) (Or.inl ⟨rfl, hinv.win_false⟩)
        · have hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx) :=
            fun t sIdx ht hv =>
              hany (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [hv]⟩)
          let hfin_f hvS := hfin_keep false (fun hp => Bool.noConfusion hp) (fun hp => Bool.noConfusion hp)
            (fun _ => hpl_after) (fun la tbl => hrev_inl la tbl hvS hvR_no_inr)
          rcases hinv.vS_sync P with h0 | h1 | ⟨t0, j, _, _, hP_send, hok0, hj_len, hv1, hv2⟩
          · exact hfin_f (.inl h0)
          · exact hfin_f (.inr h1)
          · let sIdx := slotIdx(t0, j)
            let bk0 := (esM.h.book sIdx).getD {}
            have hinv0 : ASInv false (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk0 (tblM sIdx) (tblL sIdx) := by
              cases hc : bk0.sCorr with
              | false => exact activeSessInv_to_phase2 C ℓ encT idOf (by simpa [bk0, hc] using hinv.sess_inv sIdx)
              | true => simpa [bk0, hc] using hinv.sess_inv sIdx
            rcases activeSessInv_corruptSender C ℓ encT idOf hinv0 with ⟨sM', hcs, hinv0'⟩
            let book1 := Function.update esM.h.book sIdx (some { bk0 with sCorr := true })
            refine hfinish_corr false (fun hp => Bool.noConfusion hp) book1
              (Function.update tblM sIdx sM') (fun hp => Bool.noConfusion hp) (fun _ => hpl_after)
              ?_ (fun hp => Bool.noConfusion hp) ?_ ?_ ?_
            · dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
              rw [hv2]
              dsimp only
              rw [StateT.run_bind, simulateQ_bind, StateT.run_bind,
                sim_liftFS_corruptSender_run C ℓ encT idOf sIdx esM.h tblM hcs, pure_bind]
              simp only [StateT.run_bind, StateT.run_modify, pure_bind]
              rw [hrev_any_f _ (fun t hx => by
                rcases hv : (esM.g.st P).vR t with _ | (_ | s)
                · simp [hv] at hx
                · simp [hv] at hx
                · exact ⟨s, rfl⟩) hvR_no_inr]
              simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, book1, bk0, sIdx]
              rw [hrev_rp (some (ssLoc sIdx)) hv1.symm _ (fun t ht => by simp [ht])
                (fun t rs ht => by simp [ht]) hvR_no_inr]
            · intro sIdx'
              rcases eq_or_ne sIdx' sIdx with rfl | hs
              · simpa [book1, bk0] using hinv0'
              · simp [book1, hs, hinv.sess_inv sIdx']
            · intro sIdx'
              rcases eq_or_ne sIdx' sIdx with rfl | hs
              all_goals simp [book1, bk0, *]
            · intro t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
              have hne_idx := hinv.hs.slot_ne htH1 hj1_lt hok0 hj_len (fun heq => by
                subst heq
                rw [← hP_send] at hep1_lt
                omega)
              simpa only [book1, sIdx, Function.update_of_ne hne_idx] using
                hinv.book_fresh_before_send t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
      · have hpl_after_f := Bool.eq_false_iff.mpr hpl_after
        have hp1_t : phase1 = true := by
          cases hp : phase1 with
          | false => exact absurd (postLeak_afterCorr_of_postLeak P (hinv.phase2_props hp)) hpl_after
          | true => rfl
        have hno_gen4_le : ∀ t0, t0 ≤ esLoc.g.epoch P →
            inStage2BucketGen 4 tL par t0 = false := fun t0 ht0_le =>
          Bool.eq_false_iff.mpr fun hbk' => hpl_after <| by
            have hlt_ep := ltOpt_of_healedBy_le tL (healedBy_of_gen4 hbk') ht0_le
            have hle_max := le_trans (show esLoc.g.epoch P ≤ max (esLoc.g.epoch .A) (esLoc.g.epoch .B) by
              cases P
              all_goals simp) (leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))).2.2.2.1
            cases tL with
            | none => rfl
            | some l =>
              simp only [postLeak, GameState.afterCorr, GameState.leak, ltOpt, decide_eq_true_eq] at hlt_ep ⊢
              omega
        have hvR_no_inr : ∀ t0 sIdx, (esM.g.st P).vR t0 ≠ some (.inr sIdx) := fun t0 sIdx hv => by
          rcases hinv.vR_sync P t0 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, hok0, _, _, _⟩
          · simp [hv] at h2
          · simp [hv] at h2
          · simp [hno_gen4_le t0 (hinv.vR_dom P t0 (by simp [hv]))] at hok0
        refine hfin_keep true (fun _ => hp1_t) (fun _ => ⟨hpl_after_f, (hinv.phase1_props hp1_t).2⟩)
          (fun hp => Bool.noConfusion hp) fun la tbl => ?_
        rcases hinv.vS_sync P with h0 | h1 | ⟨t0, _, ht0_le, _, _, hok0, _, _, _⟩
        · exact hrev_inl la tbl (.inl h0) (fun t s _ => hvR_no_inr t s)
        · exact hrev_inl la tbl (.inr h1) (fun t s _ => hvR_no_inr t s)
        · exact absurd hok0.2 (by simp [hno_gen4_le t0 ht0_le])
  · have hallow_f := Bool.eq_false_iff.mpr hallow
    have hallowM_f : esM.g.corrAllowedPaper P = false := (hinv.gsync.corrAllowedPaper_eq P).symm ▸ hallow_f
    exact lePhase_of_noop_step qr r none hinv (hIH phase1 id)
      (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_loc, hinv.win_false, hallow_f])
      (fun _ _ => by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hinv.win_M, hallowM_f])

private theorem sim_fsSend_multi_inr_nocheck_v {la : Bool}
    (ctx : Ctx DDHSt Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ) BMsg BCt)
    (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (m : BMsg)
    (hM : MultiHS) (tbl : ℕ → SessHSt Pt ℓ)
    (hnocheck : (!(ctx.safeCh 3 P) && !((hM.book sIdx).getD {}).sCorr) = false)
    {e : BCt} {s' : SessHSt Pt ℓ}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl sIdx) =
      pure (some e, s')) :
    let bk := (hM.book sIdx).getD {}
    let bk' := bookPush bk bk.sCorr h e
    simM(la, (baseHkM la).fsSend ctx P t0 (.inr sIdx) h m none, hM, tbl) =
    pure ((some (.inr sIdx, e), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx s')) := by
  intro bk bk'
  dsimp only [hooksFSMultiDFBucketPaper]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnocheck,
    Bool.false_eq_true, ↓reduceIte, Bool.not_true, simulateQ_bind]
  rw [sim_liftFS_transmit_run C ℓ encT idOf la sIdx h m hM tbl htx]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, bk', bk]

private inductive TxSlot (rsLoc : ℕ → BRS) (P : Party) (ep prevEp : ℕ) (hdr : Header Pt)
    (o_ct : BCt) (esM : MultiES) (sess' : ℕ → List Pt) (book' : ℕ → Option (FSMultiBook Pt BCt))
    (vSL' : Option BSS) (vSM' : Option (BSS ⊕ ℕ))
    (ssLoc ssLoc' : ℕ → BSS) (tblM tblM' tblL tblL' : ℕ → SessHSt Pt ℓ) : Prop
  | inl (ss' : BSS) :
    vSL' = some ss' → vSM' = some (.inl ss') →
    ssLoc' = ssLoc → book' = esM.h.book → tblM' = tblM → tblL' = tblL →
    (ep = prevEp → ∃ ss0, (esM.g.st P).vS = some (.inl ss0)) →
    TxSlot rsLoc P ep prevEp hdr o_ct esM sess' book'
      vSL' vSM' ssLoc ssLoc' tblM tblM' tblL tblL'
  | inr (j : ℕ) (ss' : BSS) (sc' : Bool) (sM' sL' : SessHSt Pt ℓ) :
    BkOk ep → j < (sess' ep).length →
    vSL' = some ss' → vSM' = some (.inr (slotIdx(ep, j))) →
    ssLoc' = Function.update ssLoc (slotIdx(ep, j)) ss' →
    book' = Function.update esM.h.book (slotIdx(ep, j))
      (some (bookPush ((esM.h.book (slotIdx(ep, j))).getD {}) sc' hdr o_ct)) →
    tblM' = Function.update tblM (slotIdx(ep, j)) sM' →
    tblL' = Function.update tblL (slotIdx(ep, j)) sL' →
    ASInv (!sc') (ks (slotIdx(ep, j))) ss' (rsLoc (slotIdx(ep, j)))
      (bookPush ((esM.h.book (slotIdx(ep, j))).getD {}) sc' hdr o_ct) sM' sL' →
    (ep = prevEp → (esM.g.st P).vS = some (.inr (slotIdx(ep, j)))) →
    TxSlot rsLoc P ep prevEp hdr o_ct esM sess' book'
      vSL' vSM' ssLoc ssLoc' tblM tblM' tblL tblL'

local notation "TxSl" =>
  TxSlot (Pt := Pt) (C := C) (encT := encT) (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep)
    (tL := tL) (par := par) (ks := ks)

private theorem BucketSimInv.of_transmit {phase1 phase1' : Bool} {rem : ℕ}
    {ssLoc ssLoc' rsLoc esLoc esM tblM tblM' tblL tblL'}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL)
    (P : Party) (m : BMsg) {bad : Bool}
    {s1Loc : GameState (LocVP Pt) BMsg (Fig8C Pt)}
    {s1M : GameState (MultiVP Pt) BMsg (Fig8C Pt)}
    (hepLoc : esLoc.g.epMgmt 3 qep P bad = some s1Loc)
    (hepM : esM.g.epMgmt 3 qep P bad = some s1M)
    (hgs1 : GSync s1Loc s1M)
    (stLoc' : LocVP Pt) (stM' : MultiVP Pt) (hdr : Header Pt) (idx' : ℕ) (o_ct : BCt)
    (hLoc' : LocHS) (hM' : MultiHS)
    (hP_sends : P.sendsIn (s1Loc.epoch P) = true)
    (hvp_P : stLoc'.id = P ∧ stM'.id = P ∧ stLoc'.tcur = s1Loc.epoch P ∧
      stM'.tcur = s1Loc.epoch P ∧ stLoc'.γ = stM'.γ ∧ stLoc'.root = stM'.root ∧
      stLoc'.curCkaMsg = stM'.curCkaMsg ∧
      stLoc'.vR = (esLoc.g.st P).vR ∧ stM'.vR = (esM.g.st P).vR)
    (hlfWin' : hM'.lfWin = false)
    (hp1' : phase1' = true → postLeak tL s1Loc = false ∧
      ∀ sIdx, ((hM'.book sIdx).getD {}).sCorr = false)
    (hp2' : phase1' = false → postLeak tL s1Loc = true)
    (hs' : HSync rem hLoc' hM')
    (hsess_le : ∀ τ, (esM.h.sessions τ).length ≤ (hM'.sessions τ).length)
    (hEp : (s1Loc.epoch P = esLoc.g.epoch P ∧ hM'.cache = esM.h.cache ∧
        stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧
        hdr = (s1Loc.epoch P, (esLoc.g.st P).curCkaMsg) ∧ idx' = esLoc.g.idx P + 1) ∨
      (s1Loc.epoch P = esLoc.g.epoch P + 1 ∧ ∃ Tc σ' kM optIdx,
        stLoc'.curCkaMsg = some Tc ∧ hdr = (s1Loc.epoch P, some Tc) ∧
        hM'.cache = Function.update esM.h.cache (s1Loc.epoch P) (some (Tc, σ', kM, optIdx)) ∧
        idx' = 1 ∧
        ((optIdx = none ∧ ∃ ss, stM'.vS = some (.inl ss)) ∨
         (∃ sIdx, optIdx = some sIdx ∧ stM'.vS = some (.inr sIdx)))))
    (hSlot : TxSl rsLoc P (s1Loc.epoch P) (esLoc.g.epoch P) hdr o_ct esM hM'.sessions hM'.book
      stLoc'.vS stM'.vS ssLoc ssLoc' tblM tblM' tblL tblL') :
    let rec_ : Record BMsg (Fig8C Pt) := ⟨⟨P, s1Loc.epoch P, idx'⟩, m, (hdr, o_ct)⟩
    let esLoc' : LocES := { esLoc with g := s1Loc.record 3 P stLoc' rec_ false, h := hLoc' }
    let esM' : MultiES := { esM with g := s1M.record 3 P stM' rec_ false, h := hM' }
    BSI phase1' rem ssLoc' rsLoc esLoc' esM' tblM' tblL' := by
  intro rec_ esLoc' esM'
  obtain ⟨hstLoc1, htrans1, hwin1, _, _, _, hcu1, htL1, hheal_imp, hep_ge⟩ :=
    epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstM1 : s1M.st = esM.g.st := epMgmt_st_eq hepM
  obtain ⟨h_ne_ep, h_ne_idx⟩ : (∀ Q, Q ≠ P → s1Loc.epoch Q = esLoc.g.epoch Q) ∧
      (∀ Q, Q ≠ P → s1Loc.idx Q = esLoc.g.idx Q) := by
    by_cases hs : P.sendsIn (esLoc.g.epoch P + 1) = true
    · obtain ⟨_, hep1, hidx1⟩ := epMgmt_some_sendsIn hepLoc hs
      exact ⟨fun Q hQ => by simp [hep1, Function.update_of_ne hQ],
        fun Q hQ => by simp [hidx1, Function.update_of_ne hQ]⟩
    · obtain ⟨_, heq⟩ := epMgmt_some_not_sendsIn hepLoc (Bool.eq_false_iff.mpr hs)
      subst heq
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  let ep := s1Loc.epoch P
  have hP_send : P = Party.senderOf ep := (sendsIn_iff_senderOf P ep).mp hP_sends
  have hrec_pr := record_preserve_props s1Loc P stLoc' rec_ rfl rfl hcu1 htL1
  have hvR_orig : ∀ Q τ, (Function.update s1Loc.st P stLoc' Q).vR τ = (esLoc.g.st Q).vR τ ∧
      (Function.update s1M.st P stM' Q).vR τ = (esM.g.st Q).vR τ := fun Q τ => by
    rcases eq_or_ne Q P with rfl | hQ
    · simp [hvp_P.2.2.2.2.2.2.2.1, hvp_P.2.2.2.2.2.2.2.2]
    · simp [Function.update_of_ne hQ, hstLoc1, hstM1]
  have hcache_ne : ∀ τ, τ ≠ ep → hM'.cache τ = esM.h.cache τ := fun τ hne => by
    rcases hEp with ⟨_, hc, _⟩ | ⟨_, _, _, _, _, _, _, hc, _⟩
    · rw [hc]
    · rw [hc, Function.update_of_ne hne]
  have hcache_mono : ∀ {τ x}, esM.h.cache τ = some x → hM'.cache τ = some x := fun {τ x} hca => by
    rcases hEp with ⟨_, hc, _⟩ | ⟨hep_eq, _⟩
    · exact hc.symm ▸ hca
    · rw [hcache_ne τ (fun heq => by
        subst heq
        rw [hinv.cache_empty_gt ep (hP_send ▸ (by omega))] at hca
        cases hca)]
      exact hca
  have hQ_ne_ep : ∀ Q, Q ≠ P → Q.sendsIn (esLoc.g.epoch Q) = true → esLoc.g.epoch Q ≠ ep :=
    fun Q hQ hQs heq => hQ ((sendsIn_iff_senderOf Q ep).mp (heq ▸ hQs) |>.trans hP_send.symm)
  have hτ_ne_ep {τ : ℕ} (hlt : s1Loc.epoch (Party.senderOf τ) < τ) : τ ≠ ep := fun heq => by
    rw [heq, ← hP_send] at hlt
    omega
  have hslot_frame : ∀ τ j', healEpoch tL ≤ τ → j' < q → τ ≠ ep →
      ssLoc' (slotIdx(τ, j')) = ssLoc (slotIdx(τ, j')) ∧
      hM'.book (slotIdx(τ, j')) = esM.h.book (slotIdx(τ, j')) := fun τ j' h2 h3 hne => by
    cases hSlot with
    | inl _ _ _ hss hbk _ _ _ => exact ⟨congrFun hss _, congrFun hbk _⟩
    | inr _ _ _ _ _ hok hj_len _ _ hss hbk _ _ _ _ =>
      have hne_s := hs'.slot_ne h2 h3 hok hj_len hne
      exact ⟨by rw [hss, Function.update_of_ne hne_s], by rw [hbk, Function.update_of_ne hne_s]⟩
  have hhdr_eq : hdr = (ep, stLoc'.curCkaMsg) := by
    rcases hEp with ⟨_, _, hcka, hhdr, _⟩ | ⟨_, _, _, _, _, hcka, hhdr, _⟩
    all_goals rw [hhdr, hcka]
  have hvp_cka_P :
      (ep = 0 ∧
        ((inStage2BucketGen 4 tL par 0 = false ∧ ∃ ss, stM'.vS = some (.inl ss)) ∨
         (inStage2BucketGen 4 tL par 0 = true ∧ stM'.vS = some (.inr 0)))) ∨
      (1 ≤ ep ∧ ∃ Tc σc kMulti optIdx, stLoc'.curCkaMsg = some Tc ∧
        hM'.cache ep = some (Tc, σc, kMulti, optIdx) ∧
        ((optIdx = none ∧ ∃ ss, stM'.vS = some (.inl ss)) ∨
         (∃ sIdx, optIdx = some sIdx ∧ stM'.vS = some (.inr sIdx)))) := by
    rcases hEp with ⟨hep_eq, hc, hcka, _, _⟩ | ⟨hep_eq, Tc, σ', kM, optIdx, hcka, _, hc, _, hopt⟩
    · have hPs0 : P.sendsIn (esLoc.g.epoch P) = true := hep_eq ▸ hP_sends
      dsimp only [ep]
      rw [hep_eq, hc, hcka]
      cases hSlot with
      | inl ss' _ hvM' _ _ _ _ hprev =>
        obtain ⟨ss0, hv0⟩ := hprev hep_eq
        rcases hinv.vp_cka_cache P hPs0 with ⟨h0, ⟨hb, _⟩ | ⟨_, hv⟩⟩ |
            ⟨h1, Tc, σc, kM, optIdx, hck, hca, ⟨ho, _⟩ | ⟨_, _, hv⟩⟩
        · exact Or.inl ⟨h0, Or.inl ⟨hb, ss', hvM'⟩⟩
        · exact absurd (hv0.symm.trans hv) (by simp)
        · exact Or.inr ⟨h1, Tc, σc, kM, optIdx, hck, hca, Or.inl ⟨ho, ss', hvM'⟩⟩
        · exact absurd (hv0.symm.trans hv) (by simp)
      | inr _ _ _ _ _ _ _ _ hvM' _ _ _ _ _ hprev =>
        rw [hvM', ← hprev hep_eq]
        exact hinv.vp_cka_cache P hPs0
    · exact Or.inr ⟨by omega, Tc, σ', kM, optIdx, hcka, by simp [hc, ep], hopt⟩
  have hpin_vS {sIdx' : ℕ} (hp : CPin hM' ep sIdx') : stM'.vS = some (.inr sIdx') := by
    rcases hp with ⟨h0, rfl, hb1, _⟩ | ⟨h1, _, _, _, hca'⟩
    · rcases hvp_cka_P with ⟨_, ⟨hb, _⟩ | ⟨_, hv⟩⟩ | ⟨h1, _⟩
      · exact absurd hb1 (by simp [hb])
      · exact hv
      · omega
    · rcases hvp_cka_P with ⟨h0, _⟩ | ⟨_, _, _, _, _, _, hca, ⟨rfl, _⟩ | ⟨_, rfl, hv⟩⟩
      · omega
      · exact absurd (hca.symm.trans hca') (by simp)
      · rw [hca] at hca'
        simp only [Option.some.injEq, Prod.mk.injEq] at hca'
        exact hca'.2.2.2 ▸ hv
  have htx_inr_ep {j : ℕ} (hok : BkOk ep) (hj_len : j < (hM'.sessions ep).length)
      (hprev : ep = esLoc.g.epoch P → (esM.g.st P).vS = some (.inr (slotIdx(ep, j))))
      (hh : healedBy s1Loc.tL 3 ep = true) :
      idx' = ((esM.h.book (slotIdx(ep, j))).getD {}).fsCount + 1 ∧
      ((esLoc.g.epoch (Party.receiverOf ep) < ep ∨
          (esM.g.st (Party.receiverOf ep)).vR ep = some (.inr (slotIdx(ep, j)))) →
        CPin hM' ep (slotIdx(ep, j)) →
        ((esM.h.book (slotIdx(ep, j))).getD {}).fsTrans =
          (esLoc.g.trans.filter (fun r => r.pos.epoch == ep)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))) := by
    rcases hEp with ⟨hep_eq, hc, _, _, hidx⟩ | ⟨hep_eq, _, _, _, _, _, _, _, hidx, _⟩
    · have hcnt := hinv.healed_sender_idx P (esLoc.g.epoch P) j (hep_eq ▸ hP_sends) rfl
        (by simpa only [ep, hep_eq] using hprev hep_eq) (hep_eq ▸ hheal_imp ep hh)
      refine ⟨by simpa only [ep, hep_eq] using hidx.trans (congrArg (· + 1) hcnt), fun hro' hp =>
        hinv.healed_book_trans ep (slotIdx(ep, j)) (hheal_imp ep hh) hro' (hc ▸ hp)⟩
    · have hbk_none : esM.h.book (slotIdx(ep, j)) = none :=
        hinv.book_fresh_before_send ep j (by omega) (healEpoch_le_of_gen4 hok.2)
          (hs'.j_lt_q hj_len) (hP_send ▸ (by omega)) (hheal_imp ep hh)
      have hfilt_nil : List.filter (fun r => r.pos.epoch == ep) esLoc.g.trans = [] :=
        List.filter_eq_nil_iff.mpr fun r' hr' hbeq => by
          rcases hinv.trans_meta r' hr' with ⟨_, hsend', hle', _⟩
          rw [eq_of_beq hbeq, ← hP_send] at hsend'
          rw [eq_of_beq hbeq, hsend'] at hle'
          omega
      exact ⟨by simp [hidx, hbk_none], fun _ _ => by simp [hbk_none, hfilt_nil]⟩
  exact
    { hinv with
      gsync := hgs1.record_sync 3 P stLoc' stM' rec_ false
      win_false := hrec_pr.2.2.2 ▸ hwin1 ▸ hinv.win_false
      lfWin_M := hlfWin'
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := hp1'
      phase2_props := hp2'
      hs := hs'
      vp := hinv.vp.update P stLoc' stM' (by simp [esLoc', GameState.record, hstLoc1])
        (by simp [esM', GameState.record, hstM1]) h_ne_ep
        ⟨hvp_P.1, hvp_P.2.1⟩ ⟨hvp_P.2.2.1, hvp_P.2.2.2.1⟩
        hvp_P.2.2.2.2.1 hvp_P.2.2.2.2.2.1 hvp_P.2.2.2.2.2.2.1
      vp_cka_cache := fun Q hQs => by
        dsimp only [esLoc', esM', GameState.record] at hQs ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self]
          exact hvp_cka_P
        · rw [h_ne_ep Q hQ] at hQs ⊢
          simp only [Function.update_of_ne hQ, hstLoc1, hstM1, hcache_ne _ (hQ_ne_ep Q hQ hQs)]
          exact hinv.vp_cka_cache Q hQs
      epoch_bound := fun Q => by
        dsimp only [esLoc', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · have := hinv.epoch_bound Q
          rcases hEp with ⟨h, _⟩ | ⟨h, _⟩
          all_goals omega
        · rw [h_ne_ep Q hQ]
          have := hinv.epoch_bound Q
          omega
      vS_sync := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self]
          cases hSlot with
          | inl ss' hvL' hvM' _ _ _ _ _ => exact Or.inr (Or.inl ⟨ss', hvL', hvM'⟩)
          | inr j ss' _ _ _ hok hj_len hvL' hvM' hss _ _ _ _ _ =>
            exact Or.inr (Or.inr ⟨ep, j, le_rfl, fun _ => rfl, hP_send, hok, hj_len,
              by simp [ep, hss, hvL'], hvM'⟩)
        · simp only [Function.update_of_ne hQ, hstLoc1, hstM1, h_ne_ep Q hQ]
          exact (hinv.vS_sync Q).imp id (Or.imp id fun ⟨τ, j', hle, hse, hQs, hok', hj', hv1, hv2⟩ =>
            ⟨τ, j', hle, hse, hQs, hok', lt_of_lt_of_le hj' (hsess_le τ),
              (hslot_frame τ j' (healEpoch_le_of_gen4 hok'.2) (hinv.hs.j_lt_q hj')
                (fun heq => hQ (hQs.trans (heq ▸ hP_send.symm)))).1.symm ▸ hv1, hv2⟩)
      vR_dom := fun Q τ hdom => le_trans (hinv.vR_dom Q τ ((hvR_orig Q τ).2 ▸ hdom)) (hep_ge Q)
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        rw [(hvR_orig Q τ).1, (hvR_orig Q τ).2]
        exact (hinv.vR_sync Q τ).imp id (Or.imp id fun ⟨j', hQr, hok', hj', hv1, hv2⟩ =>
          ⟨j', hQr, hok', lt_of_lt_of_le hj' (hsess_le τ), hv1, hv2⟩)
      sess_inv := fun i => by
        dsimp only [esM']
        cases hSlot with
        | inl _ _ _ hss hbk htM htL _ =>
          rw [hss, hbk, htM, htL]
          exact hinv.sess_inv i
        | inr j _ _ _ _ _ _ _ _ hss hbk htM htL hact _ =>
          rw [hss, hbk, htM, htL]
          rcases eq_or_ne i (slotIdx(ep, j)) with rfl | hi
          · simpa [ep] using hact
          · simpa [ep, Function.update_of_ne hi] using hinv.sess_inv i
      ss_fresh := fun τ j' h1 h2 h3 hlt => by
        rw [(hslot_frame τ j' h2 h3 (hτ_ne_ep hlt)).1]
        exact hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_ge _) hlt)
      rs_fresh := fun τ j' h1 h2 h3 hlt =>
        hinv.rs_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_ge _) hlt)
      book_fresh_before_send := fun τ j' h1 h2 h3 hlt hh => by
        dsimp only [esLoc', esM', GameState.record] at hlt hh ⊢
        rw [(hslot_frame τ j' h2 h3 (hτ_ne_ep hlt)).2]
        exact hinv.book_fresh_before_send τ j' h1 h2 h3 (lt_of_le_of_lt (hep_ge _) hlt)
          (hheal_imp τ hh)
      trans_meta := fun r' hr' => by
        dsimp only [esLoc', esM', GameState.record] at hr' ⊢
        rw [htrans1] at hr'
        rcases List.mem_cons.mp hr' with rfl | hr_old
        · refine ⟨by simp [rec_, hhdr_eq, ep], hP_send, le_rfl, fun h1 => ?_⟩
          rcases hvp_cka_P with ⟨h0', _⟩ | ⟨_, Tc, σc, kM, optIdx, hck, hca, _⟩
          · dsimp only [rec_, ep] at h1
            omega
          · exact ⟨Tc, by simp [rec_, hhdr_eq, hck, ep], σc, kM, optIdx, hca⟩
        · rcases hinv.trans_meta r' hr_old with ⟨h1, h2, h3, h5⟩
          exact ⟨h1, h2, le_trans h3 (hep_ge _), fun hpos =>
            let ⟨Tc', hct, σc, kM', optIdx', hc⟩ := h5 hpos
            ⟨Tc', hct, σc, kM', optIdx', hcache_mono hc⟩⟩
      cache_empty_gt := fun τ hlt => by
        dsimp only [esLoc', esM', GameState.record] at hlt ⊢
        rw [hcache_ne τ (hτ_ne_ep hlt)]
        exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hep_ge _) hlt)
      healed_sender_idx := fun Q τ j' hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self] at hvS ⊢
          cases hSlot with
          | inl _ _ hvM' _ _ _ _ _ =>
            rw [hvM'] at hvS
            cases hvS
          | inr j _ _ _ _ hok hj_len _ hvM' _ hbk _ _ _ hprev =>
            rw [hvM'] at hvS
            simp only [Option.some.injEq, Sum.inr.injEq] at hvS
            subst hτ
            have hj_eq : j' = j := by omega
            subst hj_eq
            simpa only [hbk, Function.update_self, Option.getD_some] using (htx_inr_ep hok hj_len hprev hh).1
        · simp only [Function.update_of_ne hQ, hstM1, h_ne_ep Q hQ, h_ne_idx Q hQ] at hsQ hτ hvS ⊢
          obtain ⟨hok', hj'_q⟩ := hinv.vS_inr_slot_props hsQ hτ hvS
          rw [(hslot_frame τ j' (healEpoch_le_of_gen4 hok'.2) hj'_q (hτ ▸ hQ_ne_ep Q hQ hsQ)).2]
          exact hinv.healed_sender_idx Q τ j' hsQ hτ hvS (hheal_imp τ hh)
      healed_vR_pin := fun Q τ sIdx' hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢
        rw [(hvR_orig Q τ).2] at hvR
        exact (hinv.healed_vR_pin Q τ sIdx' hvR (hheal_imp τ hh)).imp id
          fun ⟨h1, Tc', σc', kM', hc⟩ => ⟨h1, Tc', σc', kM', hcache_mono hc⟩
      healed_book_trans := fun τ sIdx' hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢
        rw [htrans1]
        have hro' : esLoc.g.epoch (Party.receiverOf τ) < τ ∨
            (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx') :=
          hro.imp (lt_of_le_of_lt (hep_ge _)) (by
            rw [(hvR_orig _ τ).2]
            exact id)
        rcases eq_or_ne τ ep with rfl | hτ_ep
        · cases hSlot with
          | inl _ _ hvM' _ _ _ _ _ =>
            have hv := hpin_vS hp
            rw [hvM'] at hv
            cases hv
          | inr j _ sc' _ _ hok hj_len _ hvM' _ hbk _ _ _ hprev =>
            have hs_eq : sIdx' = slotIdx(ep, j) := by
              have hv := hpin_vS hp
              rw [hvM'] at hv
              simpa [ep] using hv.symm
            subst hs_eq
            obtain ⟨hcnt, htr⟩ := htx_inr_ep hok hj_len hprev hh
            rw [hbk, show slotIdx(ep, j) = slotIdx(s1Loc.epoch P, j) from rfl,
              Function.update_self, List.filter_cons_of_pos (by simp [rec_, ep])]
            simp only [Option.getD_some, List.map_cons, rec_, ep, hcnt, htr hro' hp]
        · have hp_orig : CPin esM.h τ sIdx' :=
            hp.imp id fun ⟨h1, Tc, σc, kM, hca⟩ => ⟨h1, Tc, σc, kM, by rwa [hcache_ne τ hτ_ep] at hca⟩
          have hb_ne : (s1Loc.epoch P == τ) = false := beq_false_of_ne (Ne.symm hτ_ep)
          have hbk_eq : hM'.book sIdx' = esM.h.book sIdx' := by
            cases hSlot with
            | inl _ _ _ _ hbk _ _ _ => rw [hbk]
            | inr j _ _ _ _ hok hj_len _ _ _ hbk _ _ _ _ =>
              rw [hbk, Function.update_of_ne (hinv.hs.pin_slot_ne (healEpoch_le_of_gen4 hok.2)
                (hs'.j_lt_q hj_len) hτ_ep hp_orig)]
          simp only [List.filter_cons, rec_, hb_ne, Bool.false_eq_true, ↓reduceIte, hbk_eq]
          exact hinv.healed_book_trans τ sIdx' (hheal_imp τ hh) hro' hp_orig }

private def txNewEpMultiOut (P : Party) (m : BMsg) (t0 : ℕ) (γ' : DDHSt) (Tc : Pt) (σ' : BitVec 256)
    (esM : MultiES) (s1M : GameState (MultiVP Pt) BMsg (Fig8C Pt))
    (fsOut : (Option ((BSS ⊕ ℕ) × BCt) × MultiHS) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :
    (Option (Fig8C Pt) × MultiES) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) :=
  match fsOut.1.1 with
  | none => ((none, { esM with h := fsOut.1.2, abort := true }), fsOut.2)
  | some (v', e) =>
    ((some ((t0, some Tc), e), { esM with
      g := s1M.record 3 P
        { esM.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some v' }
        ⟨⟨P, t0, 1⟩, m, ((t0, some Tc), e)⟩ false
      h := fsOut.1.2 }), fsOut.2)

private theorem step_transmit_v {phase1 : Bool} {rem : ℕ} {α : Type}
    (hℓ : ℓ < 10 ^ 6) (P : Party) (m : BMsg) (r₀ : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + FSpec) α)
    (hIH : ∀ ph', (ph' = true → phase1 = true) → SamePhaseIH ph' rem r)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL) :
    LeStep phase1 (.inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))) r esLoc esM tblM tblL := by
  let qr : (FSpec).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
  rcases hinv.gsync.epMgmt_sync 3 qep P r₀.isSome with
      ⟨hnoneLoc, hnoneM⟩ | ⟨s1Loc, s1M, hepLoc, hepM, hgs1⟩
  · exact lePhase_of_noop_step qr r none hinv (hIH phase1 id)
      (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_loc, hinv.win_false, hnoneLoc])
      (fun _ _ => by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hinv.win_M, hnoneM])
  · have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
    by_cases hs : P.sendsIn (esLoc.g.epoch P + 1) = true
    · let t0 := esLoc.g.epoch P + 1
      obtain ⟨hq_not, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
      have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
      have hepM_eq : esM.g.epoch P = esLoc.g.epoch P := (congrFun hinv.gsync.epoch_eq P).symm
      have hwin1Loc : s1Loc.win = false := hpr.2.2.1 ▸ hinv.win_false
      have hwin1M : s1M.win = false := hgs1.win_eq ▸ hwin1Loc
      let hLoc1 : LocHS :=
        if postLeak tL s1Loc && esLoc.h.lc.isNone && decide (healEpoch tL < t0) then
          { esLoc.h with lc := some (t0 - 1) }
        else esLoc.h
      have hstepLoc : simL((rawE hkL) (.inr qr), esLoc) =
          (r0Comp r₀ >>= fun c =>
            let cOut := (bDH).send (esLoc.g.st P).γ c
            let hdr : Header Pt := (t0, some cOut.2.1)
            simL(rootSlotBucketLazy q (((qep + 2) - healEpoch tL) * q) bPRNG qep tL par
              t0 (postLeak tL s1Loc) cOut.2.2 (esLoc.g.st P).root, hLoc1) >>= fun rk =>
            let o := (bFS).send ((bFS).initSender rk.1.2) hdr m
            pure (some (hdr, o.2), { esLoc with
              g := s1Loc.record 3 P
                { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1,
                                    root := rk.1.1, vS := some o.1 }
                ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
              h := { rk.2 with cache := Function.update rk.2.cache t0 (some (cOut.2.1, rk.1.1, rk.1.2)) } })) := by
        have hsLoc_id : (esLoc.g.st P).id.sendsIn (esLoc.g.epoch P + 1) = true := (hinv.vp.id P).1.symm ▸ hs
        rw [transmitE_raw_after_guards hkL qep maxForwardJumps _ P m r₀ esLoc s1Loc
          hinv.abort_loc hinv.win_false hepLoc, simulateQ_bind]
        simp only [vSend, hpr.1, (hinv.vp.tcur P).1, hsLoc_id, ↓reduceIte, hooksSlotBucketOptLazy,
          StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, simulateQ_bind]
        have hlc_rw : ∀ {β} (k : HM (multiSessSpec (keySlotSpec (BitVec 256))) LocHS β),
            (if (postLeak tL s1Loc && esLoc.h.lc.isNone && decide (healEpoch tL < esLoc.g.epoch P + 1)) = true then do
              modify fun s : LocHS => { s with lc := some (esLoc.g.epoch P + 1 - 1) }
              k
            else k).run esLoc.h = k.run hLoc1 := fun k => by
          dsimp only [hLoc1, t0]
          split_ifs
          · simp
          · rfl
        rw [hlc_rw]
        cases r₀ with
        | none =>
          simp only [r0Comp, StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
            simulateQ_bind, simulateQ_pure, sim_fixed_sampleT, bind_assoc, pure_bind,
            hep1_loc, hidx1_loc, Function.update_self, zero_add, t0]
        | some c =>
          simp only [r0Comp, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
            hep1_loc, hidx1_loc, Function.update_self, zero_add, t0]
      have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
          simM(la, (rawE (hkM la)) (.inr qr), esM, tbl) =
          (r0Comp r₀ >>= fun c =>
            let cOut := (bDH).send (esLoc.g.st P).γ c
            simM(la, rootFSMultiDFBucketPaper (SS := BSS) (RS := BRS) (M := BMsg)
              bPRNG 4 qep tL par t0 (postLeakDFBucket tL s1M) cOut.2.2 (esLoc.g.st P).root, esM.h, tbl) >>=
              fun rk =>
            let reg := regSessOptMultiDFBucket (q + 1) tL t0 rk.1.1.2.2 rk.1.2
            let hM2 : MultiHS :=
              { reg.2 with cache := Function.update reg.2.cache t0 (some (cOut.2.1, rk.1.1.1, rk.1.1.2.1, reg.1)) }
            let ssv : BSS ⊕ ℕ := match reg.1 with
              | none => .inl ((bFS).initSender rk.1.1.2.1)
              | some sIdx => .inr sIdx
            StateT.run (simulateQ (pImpl la) (((baseHkM la).fsSend s1M P t0 ssv (t0, some cOut.2.1) m none).run hM2))
              rk.2 >>= fun fsOut =>
            pure (txNewEpMultiOut P m t0 cOut.1 cOut.2.1 rk.1.1.1 esM s1M fsOut)) := by
        obtain ⟨_, hep1_M, hidx1_M⟩ := epMgmt_some_sendsIn hepM (hepM_eq.symm ▸ hs)
        have hsM_id : (esM.g.st P).id.sendsIn (esLoc.g.epoch P + 1) = true := (hinv.vp.id P).2.symm ▸ hs
        rw [transmitE_raw_after_guards (hkM la) qep maxForwardJumps _ P m r₀ esM s1M
          hinv.abort_M hinv.win_M hepM, simulateQ_bind, StateT.run_bind]
        simp only [vSend, epMgmt_st_eq hepM, (hinv.vp.tcur P).2, hsM_id, ↓reduceIte,
          ← hinv.vp.γ P, ← hinv.vp.root P, hkMultiOpt_fields.1, hkMultiOpt_fields.2.1,
          StateT.run_bind, bind_assoc, simulateQ_bind]
        dsimp only [hooksFSMultiDFBucketPaper]
        cases r₀ with
        | none =>
          simp only [r0Comp, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
            StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
            sim_sampleT_pubImpl, t0]
          refine bind_congr fun c => bind_congr fun rk => bind_congr fun fsOut => ?_
          rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩
          all_goals simp [txNewEpMultiOut, hep1_M, hidx1_M, hepM_eq]
        | some c =>
          simp only [r0Comp, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, t0]
          refine bind_congr fun rk => bind_congr fun fsOut => ?_
          rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩
          all_goals simp [txNewEpMultiOut, hep1_M, hidx1_M, hepM_eq]
      have hfinish_newEp {ph' : Bool} (hph : ph' = true → phase1 = true)
          (cOut_γ : DDHSt) (Tc : Pt) (σ' kLoc kM : BitVec 256) (optIdx : Option ℕ)
          (v0M vSM : BSS ⊕ ℕ) (hLoc_mid : LocHS)
          (fM : ℕ → List (Pt × BitVec 256)) (sess : ℕ → List Pt)
          (book' : ℕ → Option (FSMultiBook Pt BCt)) {ssLoc' tblM' tblL'} :
          let hdr : Header Pt := (t0, some Tc)
          let o := (bFS).send ((bFS).initSender kLoc) hdr m
          let esLoc' : LocES := { esLoc with
            g := s1Loc.record 3 P
              { esLoc.g.st P with tcur := t0, γ := cOut_γ, curCkaMsg := some Tc, root := σ', vS := some o.1 }
              ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
            h := { hLoc_mid with cache := Function.update hLoc_mid.cache t0 (some (Tc, σ', kLoc)) } }
          let hM2 : MultiHS := { esM.h with
            cache := Function.update esM.h.cache t0 (some (Tc, σ', kM, optIdx)), fTable := fM, sessions := sess }
          let runM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :=
            simM(la, (baseHkM la).fsSend s1M P t0 v0M hdr m none, hM2, tbl) >>= fun fsOut =>
            let z := txNewEpMultiOut P m t0 cOut_γ Tc σ' esM s1M fsOut
            rMulSt la (r z.1.1) z.1.2 (calcWinEp (mode != some false)
              (isHonestHdrFSMultiDFBucket esM.h) (fun Q => (esM.g.st Q).tcur) qr z.1.2.g.win) z.2
          (ph' = true → postLeak tL s1Loc = false ∧ ∀ i, ((book' i).getD {}).sCorr = false) →
          (ph' = false → postLeak tL s1Loc = true) →
          HSync rem esLoc'.h { hM2 with book := book' } →
          (∀ τ, (esM.h.sessions τ).length ≤ (sess τ).length) →
          ((optIdx = none ∧ ∃ ss, vSM = .inl ss) ∨ (∃ sIdx, optIdx = some sIdx ∧ vSM = .inr sIdx)) →
          simM(false, (baseHkM false).fsSend s1M P t0 v0M hdr m none, hM2, tblM) =
            pure ((some (vSM, o.2), { hM2 with book := book' }), (fun _ => false, tblM')) →
          (ph' = true → simM(true, (baseHkM true).fsSend s1M P t0 v0M hdr m none, hM2, tblL) =
            pure ((some (vSM, o.2), { hM2 with book := book' }), (fun _ => false, tblL'))) →
          TxSl rsLoc P t0 (esLoc.g.epoch P) hdr o.2 esM sess book'
            (some o.1) (some vSM) ssLoc ssLoc' tblM tblM' tblL tblL' →
          LePhase ph' (rLoc (r (some (hdr, o.2))) esLoc' (calcWinEp (mode != some false)
              (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr esLoc'.g.win))
            (runM false tblM) (runM true tblL) := by
        intro hdr o esLoc' hM2 runM hp1 hp2 hs_upd hsess_le hopt hfsM hfsL hSlot
        have hinv' := hinv.of_transmit (phase1' := ph') (ssLoc' := ssLoc') (tblM' := tblM') (tblL' := tblL')
          P m hepLoc hepM hgs1
          { esLoc.g.st P with tcur := t0, γ := cOut_γ, curCkaMsg := some Tc, root := σ', vS := some o.1 }
          { esM.g.st P with tcur := t0, γ := cOut_γ, curCkaMsg := some Tc, root := σ', vS := some vSM }
          hdr 1 o.2 esLoc'.h { hM2 with book := book' } (hep1_P.symm ▸ hs)
          ⟨(hinv.vp.id P).1, (hinv.vp.id P).2, hep1_P.symm, hep1_P.symm, rfl, rfl, rfl, rfl, rfl⟩
          hinv.lfWin_M hp1 hp2 hs_upd hsess_le
          (Or.inr ⟨hep1_P, Tc, σ', kM, optIdx, rfl, by rw [hep1_P], by simp [hM2, hep1_P], rfl,
            by simpa only [Option.some.injEq] using hopt⟩) (hep1_P.symm ▸ hSlot)
        have hstep := hIH ph' hph (some (hdr, o.2)) ssLoc' rsLoc _ _ tblM' tblL' hinv'
        cases ph'
        all_goals
          dsimp only [runM, LePhase]
          rw [hfsM]
          try rw [hfsL rfl]
          simpa only [LePhase, pure_bind, txNewEpMultiOut, hep1_P, hwin1Loc, hwin1M,
            GameState.record, calcWinEp, Bool.false_eq_true, ↓reduceIte, esLoc', hdr, o] using hstep
      let hfinish_newEp_inl {ph' : Bool} hph cOut_γ Tc σ' kVal hLoc_mid hhLoc_mid hp1 hp2 :=
        hfinish_newEp (ph' := ph') hph cOut_γ Tc σ' kVal kVal none
          (.inl ((bFS).initSender kVal)) (.inl ((bFS).send ((bFS).initSender kVal) (t0, some Tc) m).1)
          hLoc_mid esM.h.fTable esM.h.sessions esM.h.book (ssLoc' := ssLoc) (tblM' := tblM) (tblL' := tblL)
          hp1 hp2
          ((hinv.hs.of_eq hhLoc_mid ⟨rfl, rfl, rfl⟩ (Nat.le_succ rem)).update_cache
            (by omega) Tc σ' kVal kVal none (Or.inl ⟨rfl, rfl⟩))
          (fun _ => le_rfl) (Or.inl ⟨rfl, _, rfl⟩)
          (by simp [hooksFSMultiDFBucketPaper]) (fun _ => by simp [hooksFSMultiDFBucketPaper])
          (TxSlot.inl _ rfl rfl rfl rfl rfl rfl (fun heq => by
            dsimp only [t0] at heq
            omega))
      by_cases hpl1 : postLeak tL s1Loc = true
      · apply lePhase_of_leOne
        have hplM : postLeakDFBucket tL s1M = true :=
          (postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm).trans hpl1
        have hhLoc1 : LocHFix hLoc1 esLoc.h := by
          dsimp only [hLoc1]
          split
          all_goals exact ⟨rfl, rfl, rfl⟩
        rw [runLocCont_inr_eq qr r esLoc hinv.win_false,
            runMultiCont_inr_eq qr r esM tblM hinv.win_M,
            hstepLoc, hstepM false tblM, bind_assoc, bind_assoc]
        refine leOne_bind (r0Comp r₀) fun c _ => ?_
        dsimp only
        rw [sim_rootSlotBucketLazy, sim_rootFSMultiDFBucketPaper]
        simp only [hpl1, hplM, Bool.true_or, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
        let cOut := (bDH).send (esLoc.g.st P).γ c
        let pr := (bPRNG).up (esLoc.g.st P).root cOut.2.2
        simpa only [LePhase, hpl1, Bool.false_eq_true, ↓reduceIte, hLoc1, t0,
          bind_assoc, pure_bind] using
          hfinish_newEp_inl (ph' := false) (fun hp => Bool.noConfusion hp)
            cOut.1 cOut.2.1 pr.1 pr.2 hLoc1 hhLoc1 (fun hp => Bool.noConfusion hp) (fun _ => hpl1)
      · have hpl1_f := Bool.eq_false_iff.mpr hpl1
        have hp1_t : phase1 = true := by
          cases hp : phase1 with
          | false => exact absurd (postLeak_epMgmt_of_postLeak (hinv.phase2_props hp) hepLoc) hpl1
          | true => rfl
        subst hp1_t
        obtain ⟨_, hscorr0⟩ := hinv.phase1_props rfl
        have hplM_f : postLeakDFBucket tL s1M = false :=
          (postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm).trans hpl1_f
        have hpl_or_f : (false || decide (qep + 1 < t0)) = false := by
          simp [t0]
          omega
        dsimp only [LePhase]
        rw [runLocCont_inr_eq qr r esLoc hinv.win_false,
            runMultiCont_inr_eq qr r esM tblM hinv.win_M,
            runMultiCont_inr_eq qr r esM tblL hinv.win_M,
            hstepLoc, hstepM false tblM, hstepM true tblL, bind_assoc, bind_assoc, bind_assoc]
        refine leAdd_bind (r0Comp r₀) fun coins _ => ?_
        let cOut := (bDH).send (esLoc.g.st P).γ coins
        let hdr : Header Pt := (t0, some cOut.2.1)
        dsimp only
        simp only [hLoc1, hpl1_f, hplM_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sim_rootSlotBucketLazy, sim_rootFSMultiDFBucketPaper, sim_rootFSMultiDFBucketPaper]
        simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte]
        have hfin_inl (σ' kVal : BitVec 256) :=
          hfinish_newEp_inl (ph' := true) id cOut.1 cOut.2.1 σ' kVal esLoc.h ⟨rfl, rfl, rfl⟩
            (fun _ => ⟨hpl1_f, hscorr0⟩) (fun hp => Bool.noConfusion hp)
        by_cases htH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · simp only [htH, ↓reduceIte, bind_assoc, pure_bind, regSessOptMultiDFBucket]
          exact leAdd_bind ($ᵗ Pt : ProbComp Pt) fun ir _ =>
            leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ =>
              hfin_inl ((bPRNG).up (esLoc.g.st P).root ir).1 kSample
        · simp only [Bool.eq_false_iff.mpr htH, Bool.false_eq_true, ↓reduceIte]
          by_cases hbk : inStage2BucketGen 4 tL par t0 = true
          · simp only [hbk, ↓reduceIte, bind_assoc, pure_bind]
            have hok : BkOk t0 := ⟨by simpa using hpl_or_f, hbk⟩
            have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
            have hsc1_M : s1M.safeCh 3 P = true := by
              rw [← hgs1.safeCh_eq 3 P]
              dsimp only [GameState.safeCh]
              rw [hep1_P]
              exact healedBy_of_not_postLeak tL s1Loc t0 hpl1_f (healedBy_of_gen4 hbk)
            let pIk := (bPRNG).up (esLoc.g.st P).root cOut.2.2
            refine lookup_sess_leAdd hinv.hs (by omega) hok cOut.2.2 tblM tblL
              fun j kMulti fL fM sess hj_len hreg hs_mid hsess_le => ?_
            let sIdx := slotIdx(t0, j)
            let hLoc_mid : LocHS := { esLoc.h with fTable := fL, sessions := sess }
            let o := (bFS).send ((bFS).initSender (ks sIdx)) hdr m
            let hM2 : MultiHS := { esM.h with
              cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, kMulti, some sIdx))
              fTable := fM, sessions := sess }
            let bk' := bookPush ((esM.h.book sIdx).getD {}) ((esM.h.book sIdx).getD {}).sCorr hdr o.2
            let book' := Function.update esM.h.book sIdx (some bk')
            have hss_init : ssLoc sIdx = (bFS).initSender (ks sIdx) :=
              hinv.ss_fresh t0 j (by omega) (healEpoch_le_of_gen4 hbk) (hs_mid.j_lt_q hj_len)
                (hP_send ▸ (by omega))
            obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ := activeSessInv_transmit C
              (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf
              (hinv.sess_inv sIdx) hdr m hshort
            have hnocheck : (!(s1M.safeCh 3 P) && !((hM2.book sIdx).getD {}).sCorr) = false := by
              simp [hsc1_M]
            simpa only [LePhase, ↓reduceIte, pure_bind, regSessOptMultiDFBucket, hreg,
              hLoc_mid, pIk, sIdx, cOut, hdr, t0] using
              hfinish_newEp (ph' := true) id cOut.1 cOut.2.1 pIk.1 (ks sIdx) kMulti (some sIdx)
                (.inr sIdx) (.inr sIdx) hLoc_mid fM sess book'
                (ssLoc' := Function.update ssLoc sIdx o.1)
                (tblM' := Function.update tblM sIdx sM') (tblL' := Function.update tblL sIdx sL')
                (fun _ => ⟨hpl1_f, sCorr_all_false_update hscorr0 (by simp [book', bk', hscorr0 sIdx])
                  (fun i hi => Function.update_of_ne hi _ _)⟩)
                (fun hp => Bool.noConfusion hp)
                ((hs_mid.update_cache (by omega) cOut.2.1 pIk.1 (ks sIdx) kMulti (some sIdx)
                  (Or.inr ⟨j, hj_len, hok, rfl, rfl⟩)).of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ le_rfl)
                hsess_le (Or.inr ⟨sIdx, rfl, rfl⟩)
                (by
                  simpa only [← hss_init, hM2, book', bk', o, hdr] using
                    sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblM hnocheck htxM)
                (fun _ => by
                  simpa only [← hss_init, hM2, book', bk', o, hdr] using
                    sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblL hnocheck
                      (htxL_imp (by simp [hscorr0 sIdx])))
                (TxSlot.inr j o.1 ((esM.h.book sIdx).getD {}).sCorr sM' sL' hok hj_len rfl rfl
                  rfl rfl rfl rfl (by simpa only [o, ← hss_init] using hsinv') (fun heq => by
                    dsimp only [t0] at heq
                    omega))
          · simp only [Bool.eq_false_iff.mpr hbk, Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
            exact hfin_inl ((bPRNG).up (esLoc.g.st P).root cOut.2.2).1
              ((bPRNG).up (esLoc.g.st P).root cOut.2.2).2
    · have hs_f := Bool.eq_false_iff.mpr hs
      have hsM_f : P.sendsIn (esM.g.epoch P + 1) = false := by
        rw [← hinv.gsync.epoch_eq]
        exact hs_f
      obtain ⟨_, hs1Loc_eq⟩ := epMgmt_some_not_sendsIn hepLoc hs_f
      obtain ⟨_, hs1M_eq⟩ := epMgmt_some_not_sendsIn hepM hsM_f
      subst hs1Loc_eq
      subst hs1M_eq
      let ep := esLoc.g.epoch P
      obtain ⟨hP_sends, _⟩ := sendsIn_of_not_sendsIn_succ P ep hs_f
      have hsM_id : (esM.g.st P).id.sendsIn ((esM.g.st P).tcur + 1) = false := by
        rw [(hinv.vp.id P).2, (hinv.vp.tcur P).2]
        exact hs_f
      let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
      have hhdr_M : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by
        rw [(hinv.vp.tcur P).2, ← hinv.vp.cka P]
      have hfinish_same (ss : BSS) (v0 v' : BSS ⊕ ℕ) (book' : ℕ → Option (FSMultiBook Pt BCt))
          (ssLoc' : ℕ → BSS) (tblM' tblL' : ℕ → SessHSt Pt ℓ) :
          let o := (bFS).send ss hdr m
          let hM' : MultiHS := { esM.h with book := book' }
          (esLoc.g.st P).vS = some ss → (esM.g.st P).vS = some v0 →
          simM(false, (baseHkM false).fsSend esM.g P (esM.g.st P).tcur v0 hdr m none, esM.h, tblM) =
            pure ((some (v', o.2), hM'), (fun _ => false, tblM')) →
          (phase1 = true →
            simM(true, (baseHkM true).fsSend esM.g P (esM.g.st P).tcur v0 hdr m none, esM.h, tblL) =
            pure ((some (v', o.2), hM'), (fun _ => false, tblL'))) →
          (phase1 = true → ∀ i, ((book' i).getD {}).sCorr = false) →
          TxSl rsLoc P ep ep hdr o.2 esM esM.h.sessions book'
            (some o.1) (some v') ssLoc ssLoc' tblM tblM' tblL tblL' →
          LeStep phase1 qr r esLoc esM tblM tblL := by
        intro o hM' hvL hvM hfsM hfsL hp1_sc hSlot
        let rec0 : Record BMsg (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
        let esLoc' : LocES := { esLoc with g := esLoc.g.record 3 P { esLoc.g.st P with vS := some o.1 } rec0 false }
        let esM' : MultiES := { esM with g := esM.g.record 3 P { esM.g.st P with vS := some v' } rec0 false, h := hM' }
        have hstepLoc : simL((rawE hkL) (.inr qr), esLoc) = pure (some (hdr, o.2), esLoc') := by
          rw [transmitE_raw_after_guards hkL qep maxForwardJumps _ P m r₀ esLoc esLoc.g
            hinv.abort_loc hinv.win_false hepLoc, simulateQ_bind]
          simp only [vSend, (hinv.vp.id P).1, (hinv.vp.tcur P).1, hs_f, Bool.false_eq_true, ↓reduceIte,
            hvL, hooksSlotBucketOptLazy, StateT.run_pure, simulateQ_pure, pure_bind, esLoc', rec0, hdr, ep, o]
        have hstepM (la : Bool) (tbl tbl' : ℕ → SessHSt Pt ℓ)
            (hfs : simM(la, (baseHkM la).fsSend esM.g P (esM.g.st P).tcur v0 hdr m none, esM.h, tbl) =
              pure ((some (v', o.2), hM'), (fun _ => false, tbl'))) :
            simM(la, (rawE (hkM la)) (.inr qr), esM, tbl) = pure ((some (hdr, o.2), esM'), (fun _ => false, tbl')) := by
          have hrec_eq : (⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ : Record BMsg (Fig8C Pt)) = rec0 := by
            simp [rec0, ep, ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P]
          rw [transmitE_raw_after_guards (hkM la) qep maxForwardJumps _ P m r₀ esM esM.g
            hinv.abort_M hinv.win_M hepM, simulateQ_bind, StateT.run_bind]
          simp only [vSend, hsM_id, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
            simulateQ_bind, pure_bind, hvM, hhdr_M, hkMultiOpt_fields.2.1, bind_assoc]
          rw [hfs]
          simp only [pure_bind, StateT.run_pure, simulateQ_pure, hrec_eq, esM']
        refine lePhase_of_pure_step qr r (some (hdr, o.2)) esLoc esLoc' esM esM'
          tblM tblM' tblL tblL' hinv.win_false hinv.win_M hinv.win_false hinv.win_M
          hstepLoc (hstepM false tblM tblM' hfsM) (fun h1 => hstepM true tblL tblL' (hfsL h1)) ?_
        exact hIH phase1 id (some (hdr, o.2)) ssLoc' rsLoc _ _ tblM' tblL'
          (hinv.of_transmit P m hepLoc hepM hinv.gsync
            { esLoc.g.st P with vS := some o.1 } { esM.g.st P with vS := some v' }
            hdr (esLoc.g.idx P + 1) o.2 esLoc.h hM' hP_sends
            ⟨(hinv.vp.id P).1, (hinv.vp.id P).2, (hinv.vp.tcur P).1, (hinv.vp.tcur P).2,
              hinv.vp.γ P, hinv.vp.root P, hinv.vp.cka P, rfl, rfl⟩
            hinv.lfWin_M (fun h => ⟨(hinv.phase1_props h).1, hp1_sc h⟩)
            hinv.phase2_props (hinv.hs.of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (Nat.le_succ rem))
            (fun _ => le_rfl) (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hSlot)
      rcases hinv.vS_sync P with ⟨_, hvM_none⟩ | ⟨ss, hvLoc, hvM⟩ |
          ⟨t0_v, j, _, ht0_eq, _, hok, hj_len, hvLoc, hvM⟩
      · exfalso
        rcases hinv.vp_cka_cache P hP_sends with ⟨_, ⟨_, _, hv⟩ | ⟨_, hv⟩⟩ |
            ⟨_, _, _, _, _, _, _, ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩
        all_goals
          rw [hvM_none] at hv
          cases hv
      · exact hfinish_same ss (.inl ss) (.inl ((bFS).send ss hdr m).1) esM.h.book ssLoc tblM tblL
          hvLoc hvM (by simp [hooksFSMultiDFBucketPaper]) (fun _ => by simp [hooksFSMultiDFBucketPaper])
          (fun h => (hinv.phase1_props h).2)
          (TxSlot.inl _ rfl rfl rfl rfl rfl rfl (fun _ => ⟨ss, hvM⟩))
      · have ht0_eq_ep : t0_v = ep := ht0_eq hP_sends
        subst ht0_eq_ep
        let sIdx := slotIdx(ep, j)
        let bk := (esM.h.book sIdx).getD {}
        let o := (bFS).send (ssLoc sIdx) hdr m
        let hfin_inr (sc' : Bool) (sM' sL' : SessHSt Pt ℓ) (hsc_p1 : phase1 = true → sc' = false)
            (hsinv' : _) (hfsM : _) (hfsL : _) :=
          hfinish_same (ssLoc sIdx) (.inr sIdx) (.inr sIdx)
            (Function.update esM.h.book sIdx (some (bookPush bk sc' hdr o.2)))
            (Function.update ssLoc sIdx o.1) (Function.update tblM sIdx sM')
            (Function.update tblL sIdx sL') hvLoc hvM hfsM hfsL
            (fun h => sCorr_all_false_update (hinv.phase1_props h).2 (by simp [hsc_p1 h])
              (fun i hi => Function.update_of_ne hi _ _))
            (TxSlot.inr j o.1 sc' sM' sL' hok hj_len rfl rfl rfl rfl rfl rfl hsinv' (fun _ => hvM))
        by_cases hchk : (!(esM.g.safeCh 3 P) && !bk.sCorr) = true
        · have hp1_imp : ∀ {Q : Prop}, phase1 = true → Q := fun hp => by
            have hsc_M : esM.g.safeCh 3 P = true := by
              rw [← hinv.gsync.safeCh_eq 3 P]
              exact healedBy_of_not_postLeak tL esLoc.g ep (hinv.phase1_props hp).1 (healedBy_of_gen4 hok.2)
            simp [hsc_M] at hchk
          obtain ⟨_, hscorr_not⟩ := Bool.and_eq_true_iff.mp hchk
          have hsinv0 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx)
            (by simpa [bk, hscorr_not] using hinv.sess_inv sIdx)
          obtain ⟨sM1, hcorr_run, hsinv1⟩ := activeSessInv_corruptSender C ℓ encT idOf hsinv0
          obtain ⟨sM2, sL2, htx_run, _, hsinv2⟩ := activeSessInv_transmit C
            (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf hsinv1 hdr m hshort
          refine hfin_inr true sM2 sL2 hp1_imp hsinv2 ?_ hp1_imp
          dsimp only [bk] at hchk
          dsimp only [hooksFSMultiDFBucketPaper]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hchk, ↓reduceIte, simulateQ_bind]
          rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx esM.h tblM hcorr_run]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, simulateQ_bind,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let hM1 : MultiHS := { esM.h with book := Function.update esM.h.book sIdx (some { bk with sCorr := true }) }
          let tbl1 := Function.update tblM sIdx sM1
          rw [sim_liftFS_transmit_run C ℓ encT idOf false sIdx hdr m hM1 tbl1 (by simpa [tbl1] using htx_run)]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
            tbl1, hM1, Function.update_self, Function.update_idem, Option.getD_some, bk, o]
        · have hchk_f := Bool.eq_false_iff.mpr hchk
          obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ := activeSessInv_transmit C
            (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf
            (hinv.sess_inv sIdx) hdr m hshort
          exact hfin_inr bk.sCorr sM' sL' (fun h1 => (hinv.phase1_props h1).2 sIdx) hsinv'
            (sim_fsSend_multi_inr_nocheck_v esM.g P (esM.g.st P).tcur sIdx hdr m esM.h tblM hchk_f htxM)
            (fun h1 => sim_fsSend_multi_inr_nocheck_v esM.g P (esM.g.st P).tcur sIdx hdr m esM.h tblL hchk_f
              (htxL_imp (by simp [(hinv.phase1_props h1).2 sIdx])))

private theorem BucketSimInv.reject_book_update {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL)
    (t0 j : ℕ) (hok : BkOk t0) (hj_len : j < (esM.h.sessions t0).length)
    {book' : ℕ → Option (FSMultiBook Pt BCt)} {sM' sL' : SessHSt Pt ℓ}
    (hbook_ne : ∀ i, i ≠ slotIdx(t0, j) → book' i = esM.h.book i)
    (hsc_p1 : phase1 = true → ((book' (slotIdx(t0, j))).getD {}).sCorr = false)
    (hcnt : ((book' (slotIdx(t0, j))).getD {}).fsCount = ((esM.h.book (slotIdx(t0, j))).getD {}).fsCount)
    (hheal_eq : healedBy esM.g.tL 3 t0 = true → book' = esM.h.book)
    (hinv_s' : ASInv (!((book' (slotIdx(t0, j))).getD {}).sCorr) (ks (slotIdx(t0, j)))
      (ssLoc (slotIdx(t0, j))) (rsLoc (slotIdx(t0, j))) ((book' (slotIdx(t0, j))).getD {}) sM' sL') :
    BSI phase1 rem ssLoc rsLoc esLoc { esM with h := { esM.h with book := book' } }
      (Function.update tblM (slotIdx(t0, j)) sM') (Function.update tblL (slotIdx(t0, j)) sL') := by
  let sIdx := slotIdx(t0, j)
  exact
    { hinv with
      hs := hinv.hs.of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ le_rfl
      phase1_props := fun h => ⟨(hinv.phase1_props h).1,
        sCorr_all_false_update (hinv.phase1_props h).2 (hsc_p1 h) hbook_ne⟩
      sess_inv := fun i => by
        dsimp only
        rcases eq_or_ne i sIdx with rfl | hi
        · simpa only [sIdx, Function.update_self] using hinv_s'
        · simpa only [sIdx, hbook_ne i hi, Function.update_of_ne hi] using hinv.sess_inv i
      book_fresh_before_send := fun t1 j1 h1 h2 h3 h4 h5 => by
        dsimp only
        rcases eq_or_ne (slotIdx(t1, j1)) sIdx with heq | hne
        · by_cases hhe : healedBy esLoc.g.tL 3 t0 = true
          · rw [hheal_eq (hinv.gsync.tL_eq ▸ hhe)]
            exact hinv.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
          · exact False.elim (hinv.hs.slot_ne h2 h3 hok hj_len (fun h => hhe (h ▸ h5)) heq)
        · rw [hbook_ne _ hne]
          exact hinv.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
      healed_sender_idx := fun Q τ j' hs hτ hv hh => by
        dsimp only
        have hcnt' : ((book' (slotIdx(τ, j'))).getD {}).fsCount =
            ((esM.h.book (slotIdx(τ, j'))).getD {}).fsCount := by
          rcases eq_or_ne (slotIdx(τ, j')) sIdx with heq | hne
          · exact heq.symm ▸ hcnt
          · rw [hbook_ne _ hne]
        exact hcnt'.symm ▸ hinv.healed_sender_idx Q τ j' hs hτ hv hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only
        rcases eq_or_ne i sIdx with rfl | hi
        · rcases eq_or_ne τ t0 with rfl | hτ
          · rw [hheal_eq (hinv.gsync.tL_eq ▸ hh)]
            exact hinv.healed_book_trans τ sIdx hh hro hp
          · exact False.elim (hinv.hs.pin_slot_ne (healEpoch_le_of_gen4 hok.2)
              (hinv.hs.j_lt_q hj_len) hτ hp rfl)
        · rw [hbook_ne i hi]
          exact hinv.healed_book_trans τ i hh hro hp }

private inductive RecvSlot (phase1 : Bool) (P : Party) (pos : Pos) (esLoc : LocES) (esM : MultiES)
    (s₁Loc : LocVP Pt) (rs' : BRS) (vM' : BRS ⊕ ℕ) (book' : ℕ → Option (FSMultiBook Pt BCt))
    (ssLoc : ℕ → BSS) (rsLoc rsLoc' : ℕ → BRS) (tblM tblM' tblL tblL' : ℕ → SessHSt Pt ℓ) : Prop
  | inl :
    vM' = .inl rs' → rsLoc' = rsLoc → book' = esM.h.book → tblM' = tblM → tblL' = tblL →
    RecvSlot phase1 P pos esLoc esM s₁Loc rs' vM' book' ssLoc rsLoc rsLoc' tblM tblM' tblL tblL'
  | inr (j : ℕ) (sM' sL' : SessHSt Pt ℓ) :
    BkOk pos.epoch → j < (esM.h.sessions pos.epoch).length →
    vM' = .inr (slotIdx(pos.epoch, j)) →
    rsLoc' = Function.update rsLoc (slotIdx(pos.epoch, j)) rs' →
    (∀ i, i ≠ slotIdx(pos.epoch, j) → book' i = esM.h.book i) →
    tblM' = Function.update tblM (slotIdx(pos.epoch, j)) sM' →
    tblL' = Function.update tblL (slotIdx(pos.epoch, j)) sL' →
    (phase1 = true → ((book' (slotIdx(pos.epoch, j))).getD {}).sCorr = false) →
    ASInv (!((book' (slotIdx(pos.epoch, j))).getD {}).sCorr)
      (ks (slotIdx(pos.epoch, j))) (ssLoc (slotIdx(pos.epoch, j)))
      rs' ((book' (slotIdx(pos.epoch, j))).getD {}) sM' sL' →
    (healedBy esLoc.g.tL 3 pos.epoch = true →
      pos.epoch ≤ esLoc.g.epoch (Party.senderOf pos.epoch) ∧
      CPin esM.h pos.epoch (slotIdx(pos.epoch, j)) ∧
      ((book' (slotIdx(pos.epoch, j))).getD {}).fsCount =
        ((esM.h.book (slotIdx(pos.epoch, j))).getD {}).fsCount ∧
      ((book' (slotIdx(pos.epoch, j))).getD {}).fsTrans =
        ((esLoc.g.accept P { s₁Loc with vR := Function.update s₁Loc.vR pos.epoch (some rs') }
          pos).trans.filter (fun r => r.pos.epoch == pos.epoch)).map
          (fun r => (r.pos.idx, r.ct.1, r.ct.2))) →
    RecvSlot phase1 P pos esLoc esM s₁Loc rs' vM' book' ssLoc rsLoc rsLoc' tblM tblM' tblL tblL'

local notation "RecvSl" =>
  RecvSlot (Pt := Pt) (C := C) (encT := encT) (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep)
    (tL := tL) (par := par) (ks := ks)

private theorem BucketSimInv.of_accept {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc rsLoc' esLoc esM tblM tblM' tblL tblL'}
    (hinv : BSI phase1 rem ssLoc rsLoc esLoc esM tblM tblL)
    (P : Party) (pos : Pos) (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    (s₁Loc : LocVP Pt) (s₁M : MultiVP Pt) (rs' : BRS) (vM' : BRS ⊕ ℕ)
    {book' : ℕ → Option (FSMultiBook Pt BCt)}
    (hvp_P : VPAtRecv P (esLoc.g.epoch P) pos.epoch (esLoc.g.st P) (esM.g.st P) s₁Loc s₁M)
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → s₁Loc.vR τ = (esLoc.g.st P).vR τ ∧ s₁M.vR τ = (esM.g.st P).vR τ)
    (hSlot : RecvSl phase1 P pos esLoc esM s₁Loc rs' vM' book' ssLoc rsLoc rsLoc' tblM tblM' tblL tblL') :
    let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR pos.epoch (some rs') }
    let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR pos.epoch (some vM') }
    let esLoc' : LocES := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES :=
      { esM with g := esM.g.accept P stM' pos, h := { esM.h with book := book' } }
    BSI phase1 rem ssLoc rsLoc' esLoc' esM' tblM' tblL' := by
  intro stLoc' stM' esLoc' esM'
  have hP_ns : P.sendsIn pos.epoch = false := (not_sendsIn_iff_receiverOf P pos.epoch).mpr hP_recv
  obtain ⟨hepP, hepQ, htL_eq, hleaks_eq⟩ := accept_epoch_eq esLoc.g P stLoc' pos
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ esLoc'.g.epoch Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · exact hepP.symm ▸ le_max_left _ _
    · exact (hepQ Q hQ).symm ▸ le_rfl
  have hsend_P : P.sendsIn (esLoc'.g.epoch P) = true → esLoc'.g.epoch P = esLoc.g.epoch P := fun hs => by
    dsimp only [esLoc'] at hs ⊢
    rw [hepP] at hs ⊢
    by_cases hle : pos.epoch ≤ esLoc.g.epoch P
    · exact Nat.max_eq_left hle
    · rw [Nat.max_eq_right (by omega), hP_ns] at hs
      cases hs
  have hst_P : esLoc'.g.st P = stLoc' ∧ esM'.g.st P = stM' :=
    ⟨by simp [esLoc', GameState.accept, GameState.delete], by simp [esM', GameState.accept, GameState.delete]⟩
  have hst_ne : ∀ Q, Q ≠ P → esLoc'.g.st Q = esLoc.g.st Q ∧ esM'.g.st Q = esM.g.st Q := fun Q hQ =>
    ⟨by simp [esLoc', GameState.accept, GameState.delete, Function.update_of_ne hQ],
     by simp [esM', GameState.accept, GameState.delete, Function.update_of_ne hQ]⟩
  have hs_orig (Q : Party) (hQs : Q.sendsIn (esLoc'.g.epoch Q) = true) :
      esLoc'.g.epoch Q = esLoc.g.epoch Q ∧ (esLoc'.g.st Q).curCkaMsg = (esLoc.g.st Q).curCkaMsg ∧
      (esM'.g.st Q).vS = (esM.g.st Q).vS := by
    rcases eq_or_ne Q P with rfl | hQ
    · exact ⟨hsend_P hQs, hst_P.1.symm ▸ hvp_P.ckaL, hst_P.2.symm ▸ hvp_P.vSM⟩
    · exact ⟨hepQ Q hQ, by rw [(hst_ne Q hQ).1], by rw [(hst_ne Q hQ).2]⟩
  have hvR_eq_ne (Q : Party) (τ : ℕ) (hτ : τ ≠ pos.epoch) :
      (esLoc'.g.st Q).vR τ = (esLoc.g.st Q).vR τ ∧ (esM'.g.st Q).vR τ = (esM.g.st Q).vR τ := by
    rcases eq_or_ne Q P with rfl | hQ
    · rw [hst_P.1, hst_P.2]
      exact ⟨(Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).1,
        (Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).2⟩
    · rw [(hst_ne Q hQ).1, (hst_ne Q hQ).2]
      exact ⟨rfl, rfl⟩
  have hslot_ne (τ j' : ℕ) (h2 : healEpoch tL ≤ τ) (h3 : j' < q) (hτ : τ ≠ pos.epoch) :
      rsLoc' (slotIdx(τ, j')) = rsLoc (slotIdx(τ, j')) ∧
      book' (slotIdx(τ, j')) = esM.h.book (slotIdx(τ, j')) := by
    cases hSlot with
    | inl _ hrs hbk _ _ => exact ⟨congrFun hrs _, congrFun hbk _⟩
    | inr _ _ _ hok hj_len _ hrs hbk_ne _ _ _ _ _ =>
      have hne := hinv.hs.slot_ne h2 h3 hok hj_len hτ
      exact ⟨by rw [hrs, Function.update_of_ne hne], hbk_ne _ hne⟩
  have hvR_P_inr {i : ℕ} (hv : (esM'.g.st P).vR pos.epoch = some (.inr i))
      (hh : healedBy esLoc.g.tL 3 pos.epoch = true) :
      CPin esM.h pos.epoch i ∧
      ((book' i).getD {}).fsTrans =
        (esLoc'.g.trans.filter (fun r => r.pos.epoch == pos.epoch)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
    rw [hst_P.2] at hv
    cases hSlot with
    | inl hvM _ _ _ _ => simp [stM', hvM] at hv
    | inr _ _ _ _ _ hvM _ _ _ _ _ _ hheal_t0 =>
      simp only [stM', hvM, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hv
      exact hv ▸ ⟨(hheal_t0 hh).2.1, (hheal_t0 hh).2.2.2⟩
  exact
    { hinv with
      gsync := hinv.gsync.accept_sync P stLoc' stM' pos
      comp_unhealed := accept_compUnhealed esLoc.g P stLoc' pos hinv.comp_unhealed
      tL_mem_leaks := fun cur hc => hleaks_eq.symm ▸ hinv.tL_mem_leaks cur (htL_eq ▸ hc)
      phase1_props := fun h => ⟨(hinv.phase1_props h).1, by
        dsimp only [esM']
        cases hSlot with
        | inl _ _ hbk _ _ => exact hbk.symm ▸ (hinv.phase1_props h).2
        | inr j _ _ _ _ _ _ hbk_ne _ _ hsc _ _ =>
          exact sCorr_all_false_update (hinv.phase1_props h).2 (hsc h) hbk_ne⟩
      hs := hinv.hs.of_eq ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ le_rfl
      vp := hinv.vp.update P stLoc' stM' (by simp [esLoc', GameState.accept, GameState.delete])
        (by simp [esM', GameState.accept, GameState.delete]) hepQ
        ⟨hvp_P.idL, hvp_P.idM⟩ ⟨hepP.symm ▸ hvp_P.tcurL, hepP.symm ▸ hvp_P.tcurM⟩
        hvp_P.γ hvp_P.root (hvp_P.ckaL.trans ((hinv.vp.cka P).trans hvp_P.ckaM.symm))
      vp_cka_cache := fun Q hQ_sends => by
        obtain ⟨heq, hckL, hvSM⟩ := hs_orig Q hQ_sends
        rw [heq, hckL, hvSM]
        exact hinv.vp_cka_cache Q (heq ▸ hQ_sends)
      epoch_bound := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · exact hepP.symm ▸ hep_bound_P
        · exact (hepQ Q hQ).symm ▸ hinv.epoch_bound Q
      vS_sync := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hst_P.1, hst_P.2]
          rw [hvp_P.vSL, hvp_P.vSM]
          exact (hinv.vS_sync Q).imp id (Or.imp id fun ⟨τ, j', hle, hse, hQ_send, hok, hj, hv1, hv2⟩ =>
            ⟨τ, j', le_trans hle (hep_mono Q), fun hs => by
              rw [hsend_P hs]
              exact hse (by rwa [← hsend_P hs]),
              hQ_send, hok, hj, hv1, hv2⟩)
        · rw [(hst_ne Q hQ).1, (hst_ne Q hQ).2]
          exact (hepQ Q hQ).symm ▸ hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rcases eq_or_ne Q P with rfl | hQ
          · exact hepP.symm ▸ le_max_right _ _
          · exact (hepQ Q hQ).symm ▸ hinv.vR_dom Q pos.epoch ((hst_ne Q hQ).2 ▸ hdom)
        · exact le_trans (hinv.vR_dom Q τ ((hvR_eq_ne Q τ hτ).2 ▸ hdom)) (hep_mono Q)
      vR_sync := fun Q τ => by
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rcases eq_or_ne Q P with rfl | hQ
          · rw [hst_P.1, hst_P.2]
            cases hSlot with
            | inl hvM _ _ _ _ =>
              exact Or.inr (Or.inl ⟨rs', Function.update_self _ _ _, by simp [stM', hvM]⟩)
            | inr j _ _ hok hj_len hvM hrs _ _ _ _ _ _ =>
              exact Or.inr (Or.inr ⟨j, hP_recv, hok, hj_len, by simp [stLoc', hrs], by simp [stM', hvM]⟩)
          · rw [(hst_ne Q hQ).1, (hst_ne Q hQ).2]
            exact (hinv.vR_sync Q pos.epoch).imp id (Or.imp id fun ⟨_, hQr, _⟩ =>
              False.elim (hQ (hQr.trans hP_recv.symm)))
        · rw [(hvR_eq_ne Q τ hτ).1, (hvR_eq_ne Q τ hτ).2]
          exact (hinv.vR_sync Q τ).imp id (Or.imp id fun ⟨j', hQr, hok', hj', hv1, hv2⟩ =>
            ⟨j', hQr, hok', hj',
              (hslot_ne τ j' (healEpoch_le_of_gen4 hok'.2) (hinv.hs.j_lt_q hj') hτ).1.symm ▸ hv1, hv2⟩)
      sess_inv := fun i => by
        dsimp only [esM']
        cases hSlot with
        | inl _ hrs hbk htM htL =>
          rw [hrs, hbk, htM, htL]
          exact hinv.sess_inv i
        | inr j _ _ _ _ _ hrs hbk_ne htM htL _ hact _ =>
          rw [hrs, htM, htL]
          rcases eq_or_ne i (slotIdx(pos.epoch, j)) with rfl | hi
          · simpa using hact
          · rw [hbk_ne i hi, Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
            exact hinv.sess_inv i
      ss_fresh := fun τ j' h1 h2 h3 hlt =>
        hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      rs_fresh := fun τ j' h1 h2 h3 hlt => by
        have hτ : τ ≠ pos.epoch := fun heq => by
          have := heq ▸ hlt
          dsimp only [esLoc'] at this
          rw [← hP_recv, hepP] at this
          omega
        exact (hslot_ne τ j' h2 h3 hτ).1.symm ▸ hinv.rs_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      book_fresh_before_send := fun τ j' h1 h2 h3 hlt hh => by
        dsimp only [esM']
        have hbk_eq : book' (slotIdx(τ, j')) = esM.h.book (slotIdx(τ, j')) := by
          cases hSlot with
          | inl _ _ hbk _ _ => rw [hbk]
          | inr j _ _ hok hj_len _ _ hbk_ne _ _ _ _ hheal_t0 =>
            have hτ : τ ≠ pos.epoch := fun heq => by
              subst heq
              have := (hheal_t0 hh).1
              have := lt_of_le_of_lt (hep_mono _) hlt
              omega
            exact hbk_ne _ (hinv.hs.slot_ne h2 h3 hok hj_len hτ)
        exact hbk_eq.symm ▸ hinv.book_fresh_before_send τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt) hh
      trans_meta := fun r hr => by
        rcases hinv.trans_meta r (List.mem_filter.mp hr).1 with ⟨h1, h2, h3, h5⟩
        exact ⟨h1, h2, le_trans h3 (hep_mono _), h5⟩
      cache_empty_gt := fun τ hlt => hinv.cache_empty_gt τ (lt_of_le_of_lt (hep_mono _) hlt)
      healed_sender_idx := fun Q τ j' hs hτ hv hh => by
        obtain ⟨heq, _, hvSM⟩ := hs_orig Q hs
        rw [heq] at hs hτ
        rw [hvSM] at hv
        have hcnt : ((book' (slotIdx(τ, j'))).getD {}).fsCount =
            ((esM.h.book (slotIdx(τ, j'))).getD {}).fsCount := by
          cases hSlot with
          | inl _ _ hbk _ _ => rw [hbk]
          | inr j _ _ hok hj_len _ _ hbk_ne _ _ _ _ hheal_t0 =>
            rcases eq_or_ne (slotIdx(τ, j')) (slotIdx(pos.epoch, j)) with heq' | hne
            · obtain ⟨hok', hj'_q⟩ := hinv.vS_inr_slot_props hs hτ hv
              have hτ_eq := (bucketSlot_inj (healEpoch_le_of_gen4 hok'.2)
                (healEpoch_le_of_gen4 hok.2) hj'_q (hinv.hs.j_lt_q hj_len) heq').1
              subst hτ_eq
              exact heq'.symm ▸ (hheal_t0 hh).2.2.1
            · rw [hbk_ne _ hne]
        exact hcnt.symm ▸ hinv.healed_sender_idx Q τ j' hs hτ hv hh
      healed_vR_pin := fun Q τ i hv hh => by
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rcases eq_or_ne Q P with rfl | hQ
          · exact (hvR_P_inr hv hh).1
          · exact hinv.healed_vR_pin Q pos.epoch i ((hst_ne Q hQ).2 ▸ hv) hh
        · exact hinv.healed_vR_pin Q τ i ((hvR_eq_ne Q τ hτ).2 ▸ hv) hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rw [← hP_recv] at hro
          rcases hro with hlt | hvR
          · dsimp only [esLoc'] at hlt
            rw [hepP] at hlt
            omega
          · exact (hvR_P_inr hvR hh).2
        · have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨
              (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr i) :=
            hro.imp (lt_of_le_of_lt (hep_mono _)) (fun hvR => (hvR_eq_ne _ τ hτ).2 ▸ hvR)
          have hbk_eq : book' i = esM.h.book i := by
            cases hSlot with
            | inl _ _ hbk _ _ => rw [hbk]
            | inr j _ _ hok hj_len _ _ hbk_ne _ _ _ _ _ =>
              exact hbk_ne i (hinv.hs.pin_slot_ne (healEpoch_le_of_gen4 hok.2)
                (hinv.hs.j_lt_q hj_len) hτ hp)
          dsimp only [esLoc', GameState.accept, GameState.delete]
          rw [hbk_eq, filter_delete_pos_ne esLoc.g.trans pos τ hτ]
          exact hinv.healed_book_trans τ i hh hro_orig hp }

private theorem recv_inTransit_some_props {esLoc : LocES} {esM : MultiES}
    (hgs : GSync esLoc.g esM.g)
    (htr : ∀ r ∈ esLoc.g.trans,
      r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
      r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
      (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
        ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx)))
    {P : Party} {c : Fig8C Pt} {r0 : Record BMsg (Fig8C Pt)}
    (hinT : esLoc.g.inTransit P.other c = some r0) :
    esM.g.inTransit P.other c = some r0 ∧ r0 ∈ esLoc.g.trans ∧ r0.pos.sender = P.other ∧
    r0.ct = c ∧ r0.pos.epoch = c.1.1 ∧ P = Party.receiverOf c.1.1 ∧ P.sendsIn c.1.1 = false ∧
    (1 ≤ c.1.1 → ∃ Tc, c.1 = (c.1.1, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache c.1.1 = some (Tc, σc, kMulti, optIdx)) := by
  have hinM : esM.g.inTransit P.other c = some r0 := by
    unfold GameState.inTransit at hinT ⊢
    rw [← hgs.trans_eq]
    exact hinT
  have hmem : r0 ∈ esLoc.g.trans := List.mem_of_find?_eq_some hinT
  have hpred := List.find?_some hinT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  obtain ⟨hsend, hct⟩ := hpred
  obtain ⟨hep_ct, hsend_of, _, hpos1⟩ := htr r0 hmem
  have hep : r0.pos.epoch = c.1.1 := by rw [← hep_ct, hct]
  have hP_other : P.other = Party.senderOf c.1.1 := by rw [← hsend, hsend_of, hep]
  have hP : P = Party.receiverOf c.1.1 := by
    unfold Party.receiverOf
    rw [← hP_other]
    cases P with
    | A => rfl
    | B => rfl
  refine ⟨hinM, hmem, hsend, hct, hep, hP, (not_sendsIn_iff_receiverOf P c.1.1).mpr hP, fun h1 => ?_⟩
  obtain ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩ := hpos1 (by omega)
  rw [hct, hep] at hct1
  rw [hep] at hcache
  exact ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩

private theorem sim_fsRecv_multi_inr {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctx : Ctx DDHSt Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ) BMsg BCt)
    (P : Party) (t0 sIdx : ℕ) (c : Fig8C Pt) (rec : Option (Record BMsg (Fig8C Pt)))
    (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS) (hM : MultiHS) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hp1 : phase1 = true → healedBy ctx.tL 3 t0 = true ∧ ((hM.book sIdx).getD {}).sCorr = false)
    (hinv_s : ASInv (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))
    (hrec_heal : rec.isSome = true → healedBy ctx.tL 3 t0 = true →
      (((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2))).isSome = true) :
    (phase1 = true ∧ rec = none ∧ ∃ sL',
      simM(true, (hkM true).fsRecv ctx P t0 (.inr sIdx) c.1 c.2 rec, hM, tblL) =
        pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL'))) ∨
    (match (bFS).receive (rsLoc sIdx) c.1 c.2 with
    | none =>
      ∃ book' sM' sL',
        simM(false, (hkM false).fsRecv ctx P t0 (.inr sIdx) c.1 c.2 rec, hM, tblM) =
          pure ((some none, { hM with book := book' }), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true →
          simM(true, (hkM true).fsRecv ctx P t0 (.inr sIdx) c.1 c.2 rec, hM, tblL) =
            pure ((some none, { hM with book := book' }), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((book' sIdx).getD {}).sCorr = false) ∧
        (∀ i, i ≠ sIdx → book' i = hM.book i) ∧
        ((book' sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true → book' = hM.book) ∧
        ASInv (!((book' sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) (rsLoc sIdx) ((book' sIdx).getD {}) sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      (phase1 = false ∧ rec = none ∧ healedBy ctx.tL 3 t0 = true) ∨
      ∃ book' sM' sL',
        simM(false, (hkM false).fsRecv ctx P t0 (.inr sIdx) c.1 c.2 rec, hM, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), { hM with book := book' }),
            (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true → rec.isSome = true →
          simM(true, (hkM true).fsRecv ctx P t0 (.inr sIdx) c.1 c.2 rec, hM, tblL) =
            pure ((some (some (.inr sIdx, idxOut, pmOut)), { hM with book := book' }),
              (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((book' sIdx).getD {}).sCorr = false) ∧
        (∀ i, i ≠ sIdx → book' i = hM.book i) ∧
        ((book' sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (∀ mE, ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some mE →
          ((book' sIdx).getD {}).fsTrans = ((hM.book sIdx).getD {}).fsTrans.filter (·.1 != mE.1)) ∧
        ((rec.isSome = true ∨ healedBy ctx.tL 3 t0 = false) →
          ASInv (!((book' sIdx).getD {}).sCorr) (ks sIdx)
            (ssLoc sIdx) rsLoc' ((book' sIdx).getD {}) sM' sL')) := by
  rcases c with ⟨hdr, idxC, ctC⟩
  dsimp only at hrec_heal ⊢
  obtain ⟨hrt, hℓ'⟩ := hrt_and_len_check ℓ hℓ
  have hfind_eq (L : List (ℕ × (Header Pt × BCt))) :
      L.find? (fun x =>
        @BEq.beq (Header Pt × BCt)
          (@instBEqProd (Header Pt) BCt
            (@instBEqProd ℕ (Option Pt) instBEqOfDecidableEq instBEqOption)
            instBEqOfDecidableEq) x.2 (hdr, (idxC, ctC))) =
      L.find? (fun x => x.2 == (hdr, (idxC, ctC))) :=
    congrArg (List.find? · L) (funext fun x => congrArg (x.2.1 == hdr && ·)
      (Bool.eq_iff_iff.mpr (by simp)))
  let aeadR := lAeadR C protoSignalCodec ℓ encT idOf
  let cprg := lChainPRG C.F
  have hdeliv_run {la : Bool} (tbl : ℕ → SessHSt Pt ℓ) (mEntry : ℕ × Header Pt × BCt)
      (p : LibsignalMsgPublicPart) (res : Option (ℕ × Plain ℓ)) (s' : SessHSt Pt ℓ)
      (hmatch : ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = some mEntry)
      (hpub : lPubOf protoSignalCodec ctC = some p)
      (hstep : (deliverH aeadR cprg maxForwardJumps (hp 0 0 la) (DG cprg)
        (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), (idxC, ctC))).run (tbl sIdx) =
        pure (some (match res with
          | none => .rejected
          | some (i, m) => .accepted i (some m)), s')) :
      simM(la, (hkM la).fsRecv ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec, hM, tbl) =
      match res with
      | none => pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s'))
      | some (idxOut, msg) =>
        let bk := (hM.book sIdx).getD {}
        let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
        pure ((some (some (.inr sIdx, idxOut, (p, msg))),
          { hM with book := Function.update hM.book sIdx (some bk') }),
          (fun _ => false, Function.update tbl sIdx s')) := by
    rw [hkMultiOpt_fields.2.2.1]
    dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [hfind_eq, hmatch]
    simp only [Option.isNone_some, Option.isSome_some, Bool.false_and, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rw [sim_liftFS_deliver_some_run C ℓ encT idOf _ sIdx hdr idxC ctC p hpub hM tbl hstep]
    rcases res with _ | ⟨idxOut, msg⟩
    · simp [Option.map, withPub, StateT.run_pure]
    · simp [Option.map, withPub, StateT.run_modify, StateT.run_pure]
  have hinj_run_of {la : Bool} (hM' : MultiHS) (tbl tbl' : ℕ → SessHSt Pt ℓ)
      (res : Option (ℕ × BMsg))
      (hmatch' : ((hM'.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
      (hnc' : (!(healedBy ctx.tL (2 + 1) t0) && !((hM'.book sIdx).getD {}).sCorr) = false)
      (hlift : simM(la, liftFSMultiDFBucket sIdx (injectQuery (SenderState := BSS)
          (ReceiverState := BRS) (Message := BMsg) hdr (idxC, ctC)), hM', tbl) =
        pure ((some (match res with
          | none => .rejected
          | some (i, m) => .accepted i (some m)), hM'), (fun _ => false, tbl'))) :
      simM(la, (hkM la).fsRecv ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec, hM', tbl) =
      match res with
      | none => pure ((some none, hM'), (fun _ => false, tbl'))
      | some (idxOut, msg) =>
        let bk := (hM'.book sIdx).getD {}
        if (la = true ∧ bk.sCorr = false) ∧ bk.fsCount < idxOut then
          pure ((none, { hM' with lfWin := true }), (fun _ => false, tbl'))
        else
          let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
          pure ((some (some (.inr sIdx, idxOut, msg)),
            { hM' with book := Function.update hM'.book sIdx (some bk') }),
            (fun _ => false, tbl')) := by
    rw [hkMultiOpt_fields.2.2.1]
    dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [hfind_eq, hmatch']
    simp only [Option.isNone_none, Option.isSome_none, Bool.true_and, hnc', Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    rcases res with _ | ⟨idxOut, msg⟩
    · dsimp only at hlift ⊢
      rw [hlift]
      simp [StateT.run_pure]
    · dsimp only at hlift ⊢
      rw [hlift]
      by_cases hlw : (la = true ∧ ((hM'.book sIdx).getD {}).sCorr = false) ∧
          ((hM'.book sIdx).getD {}).fsCount < idxOut
      all_goals simp [hlw]
  let bk := (hM.book sIdx).getD {}
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) with
  | some mEntry =>
    right
    obtain ⟨p, hpub, hdeliv⟩ := activeSessInv_deliver C hD hrt ℓ hℓ' encT idOf hinv_s hdr (idxC, ctC) hmatch
    cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
    | none =>
      rw [hrecv] at hdeliv
      obtain ⟨sM', sL', hstepM, hstepL_imp, hinv_s'⟩ := hdeliv
      exact ⟨hM.book, sM', sL', hdeliv_run tblM mEntry p none sM' hmatch hpub hstepM,
        fun h1 => ⟨hdeliv_run tblL mEntry p none sL' hmatch hpub (hstepL_imp (by simp [(hp1 h1).2])),
          (hp1 h1).2⟩,
        fun _ _ => rfl, rfl, fun _ => rfl, hinv_s'⟩
    | some val =>
      rcases val with ⟨rsLoc', idxOut, pmOut⟩
      rw [hrecv] at hdeliv
      obtain ⟨_, sM', sL', hstepM, hstepL_imp, hp_eq, hinv_s'⟩ := hdeliv
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      refine Or.inr ⟨Function.update hM.book sIdx (some { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }),
        sM', sL',
        (by simpa [hpm, bk] using hdeliv_run tblM mEntry p (some (idxOut, pmOut.2)) sM' hmatch hpub hstepM),
        fun h1 _ => ⟨(by
            simpa [hpm, bk] using hdeliv_run tblL mEntry p (some (idxOut, pmOut.2)) sL' hmatch hpub
              (hstepL_imp (by simp [(hp1 h1).2]))),
          by simp [bk, (hp1 h1).2]⟩,
        fun i hi => Function.update_of_ne hi _ _, by simp [bk],
        fun mE hmE => by
          rw [Option.some.injEq] at hmE
          simp [bk, hmE],
        fun _ => by simpa [bk] using hinv_s'⟩
  | none =>
    have hrec_heal_n : healedBy ctx.tL 3 t0 = true → rec = none := fun hh => by
      cases hr : rec with
      | none => rfl
      | some _ => exact absurd (hrec_heal (by simp [hr]) hh) (by simp [bk, hmatch])
    obtain ⟨book_c, sM_c, hcs_eq, hc_oth, hbkc_eq, hheal_bk, hinv_c⟩ :
        ∃ (book_c : ℕ → Option (FSMultiBook Pt BCt)) (sM_c : SessHSt Pt ℓ),
          simM(false, (hkM false).fsRecv ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec, hM, tblM) =
          simM(false, (hkM false).fsRecv ctx P t0 (.inr sIdx) hdr (idxC, ctC) rec,
            { hM with book := book_c }, Function.update tblM sIdx sM_c) ∧
          (∀ i, i ≠ sIdx → book_c i = hM.book i) ∧
          (book_c sIdx).getD {} = { bk with sCorr := bk.sCorr || !(healedBy ctx.tL 3 t0) } ∧
          (healedBy ctx.tL 3 t0 = true → book_c = hM.book ∧ sM_c = tblM sIdx) ∧
          ASInv (!((book_c sIdx).getD {}).sCorr) (ks sIdx) (ssLoc sIdx) (rsLoc sIdx)
            ((book_c sIdx).getD {}) sM_c (tblL sIdx) := by
      by_cases hcs_need : healedBy ctx.tL 3 t0 = false ∧ bk.sCorr = false
      · obtain ⟨hheal, hsc⟩ := hcs_need
        obtain ⟨sM_c, hcs, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf
          (activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hsc] using hinv_s))
        let book_c := Function.update hM.book sIdx (some { bk with sCorr := true })
        have hbkc_raw : (book_c sIdx).getD {} = { bk with sCorr := true } := by simp [book_c]
        refine ⟨book_c, sM_c, ?_, fun i hi => by simp [book_c, Function.update_of_ne hi],
          by simp [book_c, hheal], fun h => by simp [hheal] at h, hbkc_raw.symm ▸ hinv_c⟩
        rw [hkMultiOpt_fields.2.2.1]
        dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]
        rw [hfind_eq, hmatch, hfind_eq, hbkc_raw]
        dsimp only
        rw [hmatch]
        simp only [Option.isNone_none, Bool.true_and, show healedBy ctx.tL (2 + 1) t0 = false from hheal,
          show ((hM.book sIdx).getD {}).sCorr = false from hsc, Bool.not_false, Bool.not_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
        rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tblM hcs]
        simp [StateT.run_bind, StateT.run_modify, book_c, bk]
      · refine ⟨hM.book, tblM sIdx, by rw [Function.update_eq_self], fun _ _ => rfl, ?_,
          fun _ => ⟨rfl, rfl⟩, hinv_s⟩
        have hsc_or : (bk.sCorr || !(healedBy ctx.tL 3 t0)) = bk.sCorr := by
          cases h1 : healedBy ctx.tL 3 t0
          · cases h2 : bk.sCorr
            · exact absurd ⟨h1, h2⟩ hcs_need
            · rfl
          · simp
        rw [hsc_or]
    let hM_c : MultiHS := { hM with book := book_c }
    let tblM_c := Function.update tblM sIdx sM_c
    have hbkc_cnt : ((book_c sIdx).getD {}).fsCount = bk.fsCount := by simp [hbkc_eq]
    have hmatch_c : ((hM_c.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none := by
      simpa [hM_c, hbkc_eq] using hmatch
    have hnc_c : (!(healedBy ctx.tL (2 + 1) t0) && !((hM_c.book sIdx).getD {}).sCorr) = false := by
      change (!(healedBy ctx.tL 3 t0) && !((book_c sIdx).getD {}).sCorr) = false
      rw [hbkc_eq]
      cases healedBy ctx.tL 3 t0
      all_goals simp
    cases hpub : lPubOf protoSignalCodec ctC with
    | none =>
      right
      rw [lFS_receive_eq, hpub]
      exact ⟨book_c, sM_c, tblL sIdx,
        hcs_eq.trans (hinj_run_of hM_c tblM_c tblM_c none hmatch_c hnc_c
          (sim_liftFS_inject_none_run C ℓ encT idOf false sIdx hdr idxC ctC hpub hM_c tblM_c)),
        fun h1 =>
          let heq := (hheal_bk (hp1 h1).1).1
          ⟨(by
            simpa [heq, Function.update_eq_self] using hinj_run_of hM tblL tblL none hmatch (heq ▸ hnc_c)
              (sim_liftFS_inject_none_run C ℓ encT idOf true sIdx hdr idxC ctC hpub hM tblL)),
            heq.symm ▸ (hp1 h1).2⟩,
        hc_oth, hbkc_cnt, fun hh => (hheal_bk hh).1, hinv_c⟩
    | some p =>
      have hinj_some {la : Bool} (hM' : MultiHS) (tbl : ℕ → SessHSt Pt ℓ) (res : Option (ℕ × Plain ℓ))
          (s' : SessHSt Pt ℓ)
          (hm' : ((hM'.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
          (hnc' : (!(healedBy ctx.tL (2 + 1) t0) && !((hM'.book sIdx).getD {}).sCorr) = false)
          (hst : (injectH aeadR cprg maxForwardJumps (hp 0 0 la) (DG cprg)
            (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), (idxC, ctC))).run (tbl sIdx) =
            pure (some (match res with
              | none => .rejected
              | some (i, m) => .accepted i (some m)), s')) :=
        hinj_run_of hM' tbl (Function.update tbl sIdx s') (res.map fun (i, m) => (i, (p, m))) hm' hnc'
          (by
            have hs := sim_liftFS_inject_some_run C ℓ encT idOf la sIdx hdr idxC ctC p hpub hM' tbl hst
            rcases res with _ | ⟨i, m⟩
            all_goals simpa only [Option.map, withPub] using hs)
      cases hphase : phase1 with
      | true =>
        obtain ⟨hh_t, hsc_f⟩ := hp1 hphase
        obtain ⟨rfl, rfl⟩ := hheal_bk hh_t
        have hrec_n : rec = none := hrec_heal_n hh_t
        subst hrec_n
        have hact1 : ASInv true (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk (tblM sIdx) (tblL sIdx) := by
          simpa [bk, hsc_f] using hinv_s
        rcases activeSessInv_inject_phase1 C ℓ encT idOf hact1 hdr (idxC, ctC) hmatch p hpub with
          ⟨msg, sL', _, hlt, hinjL⟩ | hres
        · exact Or.inl ⟨rfl, rfl, sL', by
            simpa [bk, hsc_f, hlt] using
              hinj_some hM tblL (some (idxC, msg)) sL' hmatch hnc_c hinjL⟩
        · right
          cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            rw [hrecv] at hres
            obtain ⟨sM', sL', hinjM, hinjL, hact'⟩ := hres
            exact ⟨hM.book, sM', sL', hinj_some hM tblM none sM' hmatch hnc_c hinjM,
              fun _ => ⟨hinj_some hM tblL none sL' hmatch hnc_c hinjL, hsc_f⟩,
              fun _ _ => rfl, rfl, fun _ => rfl, by simpa [bk, hsc_f] using hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrecv] at hres
            obtain ⟨sM', sL', hinjM, _, _, hp_eq, _⟩ := hres
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            exact Or.inr ⟨Function.update hM.book sIdx (some { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }),
              sM', sL',
              (by simpa [hpm, bk] using hinj_some hM tblM (some (idxOut, pmOut.2)) sM' hmatch hnc_c hinjM),
              (fun _ h => by cases h), fun i hi => Function.update_of_ne hi _ _,
              by simp [bk], (fun _ hmE => by cases hmE), fun h => h.elim (by simp) (by simp [hh_t])⟩
      | false =>
        right
        cases hrecv : (bFS).receive (rsLoc sIdx) hdr (idxC, ctC) with
        | none =>
          obtain ⟨sM', sL', hinjM, hact'⟩ : ∃ sM' sL',
              (injectH aeadR cprg maxForwardJumps (hp 0 0 false) (DG cprg)
                (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), (idxC, ctC))).run sM_c =
                pure (some .rejected, sM') ∧
              ASInv (!((book_c sIdx).getD {}).sCorr) (ks sIdx) (ssLoc sIdx) (rsLoc sIdx)
                ((book_c sIdx).getD {}) sM' sL' := by
            cases hsc : ((book_c sIdx).getD {}).sCorr with
            | true =>
              have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [hsc] using hinv_c)
                hsc hdr (idxC, ctC) hmatch_c p hpub
              rw [hrecv] at h2
              obtain ⟨sM', hm, ha⟩ := h2
              exact ⟨sM', tblL sIdx, hm, by simpa [hsc] using ha⟩
            | false =>
              obtain ⟨sM', sL', hm, ha⟩ := activeSessInv_inject_receive_none C ℓ encT idOf
                (by simpa [hsc] using hinv_c) hdr (idxC, ctC) hmatch_c p hpub hrecv
              exact ⟨sM', sL', hm, by simpa [hsc] using ha⟩
          exact ⟨book_c, sM', sL',
            (by
              simpa [tblM_c, Function.update_idem] using hcs_eq.trans
                (hinj_some hM_c tblM_c none sM' hmatch_c hnc_c (by simpa [tblM_c] using hinjM))),
            fun hp => Bool.noConfusion hp, hc_oth, hbkc_cnt, fun hh => (hheal_bk hh).1, hact'⟩
        | some val =>
          rcases val with ⟨rsLoc', idxOut, pmOut⟩
          cases hheal : healedBy ctx.tL 3 t0 with
          | true => exact Or.inl ⟨rfl, hrec_heal_n hheal, rfl⟩
          | false =>
            have hsc_c : ((book_c sIdx).getD {}).sCorr = true := by simp [hbkc_eq, hheal]
            have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [hsc_c] using hinv_c)
              hsc_c hdr (idxC, ctC) hmatch_c p hpub
            rw [hrecv] at h2
            obtain ⟨sM', hinjM, hp_eq, hact'⟩ := h2
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            exact Or.inr ⟨Function.update book_c sIdx
                (some { (book_c sIdx).getD {} with
                  fsTrans := ((book_c sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }),
              sM', tblL sIdx,
              (by
                simpa [hpm, tblM_c, Function.update_idem, hM_c] using hcs_eq.trans
                  (hinj_some hM_c tblM_c (some (idxOut, pmOut.2)) sM' hmatch_c hnc_c
                    (by simpa [tblM_c] using hinjM))),
              fun hp => Bool.noConfusion hp,
              fun i hi => by simp [Function.update_of_ne hi, hc_oth i hi],
              by simp [hbkc_cnt, bk], (fun _ hmE => by cases hmE),
              fun _ => by simpa [hsc_c] using hact'⟩

private theorem vRecvTail_loc_eq (ctx : Ctx DDHSt Pt (BitVec 256) BSS BRS BMsg BCt)
    (P : Party) (s₁ : LocVP Pt) (c : Fig8C Pt) (rec : Option (Record BMsg (Fig8C Pt)))
    (hLoc : LocHS) (rs : BRS) (hv : s₁.vR c.1.1 = some rs) :
    simL(vRecvTail hkL ctx P s₁ c rec, hLoc) =
    pure (some (((bFS).receive rs c.1 c.2).map fun o =>
      ({ s₁ with vR := Function.update s₁.vR c.1.1 (some o.1) }, c.1.1, o.2.1, o.2.2)), hLoc) := by
  unfold vRecvTail
  rw [hv]
  simp only [hooksSlotBucketOptLazy, pure_bind]
  cases (bFS).receive rs c.1 c.2
  all_goals simp

private theorem vRecvTail_multi_inl_eq {la : Bool}
    (ctx : Ctx DDHSt Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ) BMsg BCt)
    (P : Party) (s₁ : MultiVP Pt) (c : Fig8C Pt) (rec : Option (Record BMsg (Fig8C Pt)))
    (hM : MultiHS) (tbl : ℕ → SessHSt Pt ℓ) (rs : BRS) (hv : s₁.vR c.1.1 = some (.inl rs)) :
    simM(la, vRecvTail (hkM la) ctx P s₁ c rec, hM, tbl) =
    pure ((some (((bFS).receive rs c.1 c.2).map fun o =>
      ({ s₁ with vR := Function.update s₁.vR c.1.1 (some (.inl o.1)) }, c.1.1, o.2.1, o.2.2)), hM),
      (fun _ => false, tbl)) := by
  unfold vRecvTail
  rw [hv]
  simp only [hkMultiOpt_fields.2.2.1, hooksFSMultiDFBucketPaper, pure_bind]
  cases (bFS).receive rs c.1 c.2
  all_goals simp

private theorem vRecvTail_multi_inr_eq {la : Bool}
    (ctx : Ctx DDHSt Pt (BitVec 256) (BSS ⊕ ℕ) (BRS ⊕ ℕ) BMsg BCt)
    (P : Party) (s₁ : MultiVP Pt) (c : Fig8C Pt) (rec : Option (Record BMsg (Fig8C Pt)))
    (hM : MultiHS) (tbl : ℕ → SessHSt Pt ℓ) (sIdx : ℕ) (hv : s₁.vR c.1.1 = some (.inr sIdx)) :
    simM(la, vRecvTail (hkM la) ctx P s₁ c rec, hM, tbl) =
    (simM(la, (hkM la).fsRecv ctx P c.1.1 (.inr sIdx) c.1 c.2 rec, hM, tbl) >>= fun p =>
      pure ((p.1.1.map (Option.map fun o =>
        ({ s₁ with vR := Function.update s₁.vR c.1.1 (some o.1) }, c.1.1, o.2.1, o.2.2)), p.1.2), p.2)) := by
  unfold vRecvTail
  rw [hv]
  simp only [StateT.run_bind, simulateQ_bind]
  refine bind_congr fun p => ?_
  rcases p with ⟨⟨_ | (_ | ⟨v', i, m⟩), _⟩, _⟩
  all_goals simp [StateT.run_pure, simulateQ_pure]

private theorem vRecv_stage_existing {phase1 : Bool} {rem : ℕ}
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL)
    (P : Party) (c : Fig8C Pt) (rec : Option (Record BMsg (Fig8C Pt)))
    (hP_ns : P.sendsIn c.1.1 = false) (hngt : ¬ esLoc.g.epoch P + 1 < c.1.1)
    (hcase : c.1.1 ≠ esLoc.g.epoch P + 1 ∨
      (c.1.1 = esLoc.g.epoch P + 1 ∧ ∃ Tc, c.1.2 = some Tc ∧
        ∃ σc kM optIdx, esM.h.cache c.1.1 = some (Tc, σc, kM, optIdx))) :
    (simL(vRecv hkL esLoc.g P (esLoc.g.st P) c rec, esLoc.h) = pure (some none, esLoc.h) ∧
      ∀ la tbl, simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c rec, esM.h, tbl) =
        pure ((some none, esM.h), (fun _ => false, tbl))) ∨
    (∃ (s₁Loc : LocVP Pt) (s₁M : MultiVP Pt),
      VPAtRecv P (esLoc.g.epoch P) c.1.1 (esLoc.g.st P) (esM.g.st P) s₁Loc s₁M ∧
      (∀ τ, τ ≠ c.1.1 → s₁Loc.vR τ = (esLoc.g.st P).vR τ ∧ s₁M.vR τ = (esM.g.st P).vR τ) ∧
      simL(vRecv hkL esLoc.g P (esLoc.g.st P) c rec, esLoc.h) =
        simL(vRecvTail hkL esLoc.g P s₁Loc c rec, esLoc.h) ∧
      (∀ la tbl, simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c rec, esM.h, tbl) =
        simM(la, vRecvTail (hkM la) esM.g P s₁M c rec, esM.h, tbl)) ∧
      ((∃ rs0, s₁Loc.vR c.1.1 = some rs0 ∧ s₁M.vR c.1.1 = some (.inl rs0)) ∨
       (∃ j, BkOk c.1.1 ∧ j < (esM.h.sessions c.1.1).length ∧
         s₁Loc.vR c.1.1 = some (rsLoc (slotIdx(c.1.1, j))) ∧
         s₁M.vR c.1.1 = some (.inr (slotIdx(c.1.1, j))) ∧
         (healedBy esLoc.g.tL 3 c.1.1 = true → CPin esM.h c.1.1 (slotIdx(c.1.1, j))) ∧
         (esLoc.g.epoch (Party.receiverOf c.1.1) < c.1.1 ∨
           (esM.g.st (Party.receiverOf c.1.1)).vR c.1.1 = some (.inr (slotIdx(c.1.1, j))))))) := by
  have hP_recv : P = Party.receiverOf c.1.1 := (not_sendsIn_iff_receiverOf P c.1.1).mp hP_ns
  have hidL : (esLoc.g.st P).id = P := (hinv.vp.id P).1
  have hidM : (esM.g.st P).id = P := (hinv.vp.id P).2
  have htcurL : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp.tcur P).1
  have htcurM : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp.tcur P).2
  have hγ_sync : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp.γ P).symm
  have hroot_sync : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp.root P).symm
  rcases hcase with hne | ⟨hnew, Tc, hc2, σc, kMulti, optIdx, hcacheM⟩
  · have hep_max : max (esLoc.g.epoch P) c.1.1 = esLoc.g.epoch P := Nat.max_eq_left (by omega)
    have hvL_eq := vRecv_oldEp_eq hkL esLoc.g P (esLoc.g.st P) c rec
      (hidL.symm ▸ hP_ns) (htcurL.symm ▸ hngt) (htcurL.symm ▸ hne)
    have hvM_eq (la : Bool) := vRecv_oldEp_eq (hkM la) esM.g P (esM.g.st P) c rec
      (hidM.symm ▸ hP_ns) (htcurM.symm ▸ hngt) (htcurM.symm ▸ hne)
    have hvp0 : VPAtRecv P (esLoc.g.epoch P) c.1.1 (esLoc.g.st P) (esM.g.st P)
        (esLoc.g.st P) (esM.g.st P) :=
      ⟨hidL, hidM, htcurL.trans hep_max.symm, htcurM.trans hep_max.symm,
        hγ_sync.symm, hroot_sync.symm, rfl, rfl, rfl, rfl⟩
    rcases hinv.vR_sync P c.1.1 with ⟨hvLoc_n, hvM_n⟩ | ⟨rs, hvLoc, hvM⟩ |
        ⟨j, _, hok, hj_len, hvLoc, hvM⟩
    · refine Or.inl ⟨?_, fun la tbl => ?_⟩
      · rw [hvL_eq]
        simp [vRecvTail, hvLoc_n]
      · rw [hvM_eq la]
        simp [vRecvTail, hvM_n]
    · exact Or.inr ⟨esLoc.g.st P, esM.g.st P, hvp0, fun _ _ => ⟨rfl, rfl⟩,
        by rw [hvL_eq], fun la _ => by rw [hvM_eq la], Or.inl ⟨rs, hvLoc, hvM⟩⟩
    · exact Or.inr ⟨esLoc.g.st P, esM.g.st P, hvp0, fun _ _ => ⟨rfl, rfl⟩,
        by rw [hvL_eq], fun la _ => by rw [hvM_eq la],
        Or.inr ⟨j, hok, hj_len, hvLoc, hvM, hinv.healed_vR_pin P c.1.1 _ hvM,
          Or.inr (hP_recv ▸ hvM)⟩⟩
  · have ht1 : 1 ≤ c.1.1 := by omega
    have hep_max : max (esLoc.g.epoch P) c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
    have hvL_eq := vRecv_newEp_eq hkL esLoc.g P (esLoc.g.st P) c rec Tc
      (hidL.symm ▸ hP_ns) (htcurL.symm ▸ hnew) hc2
    have hvM_eq (la : Bool) := vRecv_newEp_eq (hkM la) esM.g P (esM.g.st P) c rec Tc
      (hidM.symm ▸ hP_ns) (htcurM.symm ▸ hnew) hc2
    let γ' := ((bDH).receive (esLoc.g.st P).γ Tc).1
    let vM : BRS ⊕ ℕ := optIdx.elim (.inl ((bFS).initReceiver kMulti)) .inr
    have hsrM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
        simM(la, (hkM la).startRecv esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc, esM.h, tbl) =
        pure ((some (some (γ', σc, vM)), esM.h), (fun _ => false, tbl)) := by
      rw [hkMultiOpt_fields.2.2.2.2.2]
      cases hm : (mode == some true)
      all_goals
        cases optIdx
        all_goals simp [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, hcacheM, γ', vM]
    have hmk_new (kLoc : BitVec 256) (vL : BRS)
        (hcLoc : esLoc.h.cache c.1.1 = some (Tc, σc, kLoc)) (hvL_eq_k : (bFS).initReceiver kLoc = vL) :
        let s₁Loc : LocVP Pt :=
          { esLoc.g.st P with
            tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esLoc.g.st P).vR c.1.1 (some vL) }
        let s₁M : MultiVP Pt :=
          { esM.g.st P with
            tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esM.g.st P).vR c.1.1 (some vM) }
        VPAtRecv P (esLoc.g.epoch P) c.1.1 (esLoc.g.st P) (esM.g.st P) s₁Loc s₁M ∧
        (∀ τ, τ ≠ c.1.1 → s₁Loc.vR τ = (esLoc.g.st P).vR τ ∧ s₁M.vR τ = (esM.g.st P).vR τ) ∧
        simL(vRecv hkL esLoc.g P (esLoc.g.st P) c rec, esLoc.h) =
          simL(vRecvTail hkL esLoc.g P s₁Loc c rec, esLoc.h) ∧
        (∀ la tbl, simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c rec, esM.h, tbl) =
          simM(la, vRecvTail (hkM la) esM.g P s₁M c rec, esM.h, tbl)) := by
      refine ⟨⟨hidL, hidM, hep_max.symm, hep_max.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩, ?_, fun la tbl => ?_⟩
      · rw [hvL_eq, StateT.run_bind, simulateQ_bind,
          show ((hkL).startRecv esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esLoc.h =
            pure (some (some (γ', σc, (bFS).initReceiver kLoc)), esLoc.h) by
              simp [hooksSlotBucketOptLazy, hcLoc, γ'], hvL_eq_k]
        simp only [pure_bind, simulateQ_pure, γ']
      · rw [hvM_eq la, StateT.run_bind, simulateQ_bind, StateT.run_bind, hγ_sync, hroot_sync, hsrM la tbl]
        simp only [pure_bind, vM, γ']
    rcases hinv.hs.cache_sync c.1.1 with ⟨_, hcn⟩ | ⟨Tc', σc', kVal, _, hcLoc, hcM⟩ |
        ⟨Tc', σc', kMulti', j, _, hj_len, hok, hcLoc, hcM⟩
    · rw [hcn] at hcacheM
      cases hcacheM
    · rw [hcacheM] at hcM
      simp only [Option.some.injEq, Prod.mk.injEq] at hcM
      rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hmk_new kMulti ((bFS).initReceiver kMulti) hcLoc rfl
      exact Or.inr ⟨_, _, h1, h2, h3, h4, Or.inl ⟨_, Function.update_self _ _ _, by simp [vM]⟩⟩
    · rw [hcacheM] at hcM
      simp only [Option.some.injEq, Prod.mk.injEq] at hcM
      rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
      have hep_recv_lt : esLoc.g.epoch (Party.receiverOf c.1.1) < c.1.1 := by
        rw [← hP_recv]
        omega
      obtain ⟨h1, h2, h3, h4⟩ := hmk_new (ks (slotIdx(c.1.1, j))) (rsLoc (slotIdx(c.1.1, j))) hcLoc
        (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hok.2) (hinv.hs.j_lt_q hj_len) hep_recv_lt).symm
      exact Or.inr ⟨_, _, h1, h2, h3, h4,
        Or.inr ⟨j, hok, hj_len, Function.update_self _ _ _, by simp [vM],
          fun _ => Or.inr ⟨ht1, Tc, σc, kMulti, hcacheM⟩, Or.inl hep_recv_lt⟩⟩

private theorem step_deliver_v {phase1 : Bool} {rem : ℕ} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6) (P : Party) (c : Fig8C Pt)
    (r : (FSpec).Range (.inl (.inl (.inl (.inr ⟨P, c⟩)))) → OracleComp (unifSpec + FSpec) α)
    (hIH : SamePhaseIH phase1 rem r)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL) :
    LeStep phase1 (.inl (.inl (.inl (.inr ⟨P, c⟩)))) r esLoc esM tblM tblL := by
  let qr : (FSpec).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    have hinM : esM.g.inTransit P.other c = none := by
      unfold GameState.inTransit at hinT ⊢
      rw [← hinv.gsync.trans_eq]
      exact hinT
    exact lePhase_of_noop_step qr r none hinv hIH
      (by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_loc, hinv.win_false, hinT])
      (fun _ _ => by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_M, hinv.win_M, hinM])
  | some r0 =>
    obtain ⟨hinM, hr0_mem, hr0_send, hr0_ct, hr0_ep, hP_recv, hP_ns, hpos1⟩ :=
      recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
    let t0 := c.1.1
    have hdeliv_L (vOut : Option (LocVP Pt × ℕ × ℕ × BMsg))
        (hvR : simL(vRecv hkL esLoc.g P (esLoc.g.st P) c (some r0), esLoc.h) = pure (some vOut, esLoc.h)) :
        simL((rawE hkL) (.inr qr), esLoc) =
        match vOut with
        | none => pure (some .rejected, esLoc)
        | some (stLoc', t', i', m') =>
          pure (some (.accepted t' i' (if esLoc.g.chall.contains r0.pos then none else some m')),
            { esLoc with g := esLoc.g.accept P stLoc' r0.pos }) := by
      rcases vOut with _ | ⟨st', t', i', m'⟩
      all_goals
        dsimp only
        rw [deliverE_raw_after_guards hkL qep maxForwardJumps _ rfl rfl P c esLoc r0
          hinv.abort_loc hinv.win_false hinT, simulateQ_bind, hvR, pure_bind]
        rfl
    have hdeliv_M (la : Bool) (hM' : MultiHS) (tbl tbl' : ℕ → SessHSt Pt ℓ)
        (vOut : Option (MultiVP Pt × ℕ × ℕ × BMsg))
        (hvR : simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c (some r0), esM.h, tbl) =
          pure ((some vOut, hM'), (fun _ => false, tbl'))) :
        simM(la, (rawE (hkM la)) (.inr qr), esM, tbl) =
        match vOut with
        | none => pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tbl'))
        | some (stM', t', i', m') =>
          pure ((some (.accepted t' i' (if esLoc.g.chall.contains r0.pos then none else some m')),
            { esM with g := esM.g.accept P stM' r0.pos, h := hM' }), (fun _ => false, tbl')) := by
      rcases vOut with _ | ⟨st', t', i', m'⟩
      all_goals
        dsimp only
        rw [deliverE_raw_after_guards (hkM la) qep maxForwardJumps _ hkMultiOpt_fields.2.2.2.1 rfl
          P c esM r0 hinv.abort_M hinv.win_M hinM, simulateQ_bind, StateT.run_bind, hvR, pure_bind]
        simp only [hinv.gsync.chall_eq, simulateQ_pure, StateT.run_pure]
    have hrej (hL : simL(vRecv hkL esLoc.g P (esLoc.g.st P) c (some r0), esLoc.h) = pure (some none, esLoc.h))
        (hM : ∀ la tbl, simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c (some r0), esM.h, tbl) =
          pure ((some none, esM.h), (fun _ => false, tbl))) :=
      lePhase_of_noop_step qr r (some .rejected) hinv hIH (hdeliv_L none hL)
        (fun la tbl => hdeliv_M la esM.h tbl tbl none (hM la tbl))
    by_cases ht_gt : esLoc.g.epoch P + 1 < t0
    · exact hrej
        (by simp [vRecv, t0, (hinv.vp.id P).1, hP_ns, (hinv.vp.tcur P).1, ht_gt, StateT.run_pure])
        (fun _ _ => by
          simp [vRecv, t0, (hinv.vp.id P).2, hP_ns, (hinv.vp.tcur P).2, ht_gt, StateT.run_pure])
    · have hcase : t0 ≠ esLoc.g.epoch P + 1 ∨
          (t0 = esLoc.g.epoch P + 1 ∧ ∃ Tc, c.1.2 = some Tc ∧
            ∃ σc kM optIdx, esM.h.cache t0 = some (Tc, σc, kM, optIdx)) := by
        by_cases hnew : t0 = esLoc.g.epoch P + 1
        · obtain ⟨Tc, hc1, σc, kM, optIdx, hcacheM⟩ := hpos1 (by omega)
          exact Or.inr ⟨hnew, Tc, hc1 ▸ rfl, σc, kM, optIdx, hcacheM⟩
        · exact Or.inl hnew
      rcases vRecv_stage_existing hinv P c (some r0) hP_ns ht_gt hcase with
          ⟨hvLoc, hvM⟩ | ⟨s₁Loc, s₁M, hvp_P, hvR_ne, hvL_eq, hvM_eq, hvAt⟩
      · exact hrej hvLoc hvM
      · have haccept (rs' : BRS) (vM' : BRS ⊕ ℕ) (idxOut : ℕ) (pmOut : BMsg)
            (book' : ℕ → Option (FSMultiBook Pt BCt))
            (rsLoc' : ℕ → BRS) (tblM' tblL' : ℕ → SessHSt Pt ℓ) :
            let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR r0.pos.epoch (some rs') }
            let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR r0.pos.epoch (some vM') }
            let hM' : MultiHS := { esM.h with book := book' }
            simL(vRecv hkL esLoc.g P (esLoc.g.st P) c (some r0), esLoc.h) =
              pure (some (some (stLoc', t0, idxOut, pmOut)), esLoc.h) →
            simM(false, vRecv (hkM false) esM.g P (esM.g.st P) c (some r0), esM.h, tblM) =
              pure ((some (some (stM', t0, idxOut, pmOut)), hM'), (fun _ => false, tblM')) →
            (phase1 = true →
              simM(true, vRecv (hkM true) esM.g P (esM.g.st P) c (some r0), esM.h, tblL) =
              pure ((some (some (stM', t0, idxOut, pmOut)), hM'), (fun _ => false, tblL'))) →
            RecvSl phase1 P r0.pos esLoc esM s₁Loc rs' vM' book'
              ssLoc rsLoc rsLoc' tblM tblM' tblL tblL' →
            LeStep phase1 qr r esLoc esM tblM tblL := fun hL_run hM_run hL_mrun hSlot => by
          refine lePhase_of_pure_step qr r
            (some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)))
            esLoc { esLoc with g := esLoc.g.accept P _ r0.pos }
            esM { esM with g := esM.g.accept P _ r0.pos, h := { esM.h with book := book' } }
            tblM tblM' tblL tblL' hinv.win_false hinv.win_M hinv.win_false hinv.win_M
            (hdeliv_L (some (_, t0, idxOut, pmOut)) hL_run)
            (hdeliv_M false _ tblM tblM' (some (_, t0, idxOut, pmOut)) hM_run)
            (fun h1 => hdeliv_M true _ tblL tblL' (some (_, t0, idxOut, pmOut)) (hL_mrun h1)) ?_
          exact hIH _ ssLoc rsLoc' _ _ tblM' tblL' ((hinv.mono_rem (Nat.le_succ rem)).of_accept
            (book' := book') (rsLoc' := rsLoc') (tblM' := tblM') (tblL' := tblL')
            P r0.pos (hr0_ep ▸ hP_recv)
            (hr0_ep.symm ▸ (by
              have := hinv.epoch_bound P
              omega))
            s₁Loc s₁M rs' vM' (hr0_ep ▸ hvp_P) (fun τ hτ => hvR_ne τ (hr0_ep ▸ hτ)) hSlot)
        rcases hvAt with ⟨rs, hvL, hvM⟩ | ⟨j, hok, hj_len, hvL, hvM, hpin_t0, hro_pre⟩
        · rw [vRecvTail_loc_eq esLoc.g P s₁Loc c (some r0) esLoc.h rs hvL] at hvL_eq
          have hvM_eq' (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :=
            (hvM_eq la tbl).trans (vRecvTail_multi_inl_eq esM.g P s₁M c (some r0) esM.h tbl rs hvM)
          cases hrecv : (bFS).receive rs c.1 c.2 with
          | none =>
            rw [hrecv] at hvL_eq
            exact hrej hvL_eq (fun la tbl => by simpa [hrecv] using hvM_eq' la tbl)
          | some val =>
            rcases val with ⟨rs', idxOut, pmOut⟩
            rw [hrecv] at hvL_eq
            exact haccept rs' (.inl rs') idxOut pmOut esM.h.book rsLoc tblM tblL
              (by simpa [hr0_ep] using hvL_eq)
              (by simpa [hrecv, hr0_ep, t0] using hvM_eq' false tblM)
              (fun _ => by simpa [hrecv, hr0_ep, t0] using hvM_eq' true tblL)
              (RecvSlot.inl rfl rfl rfl rfl rfl)
        · let sIdx := slotIdx(t0, j)
          rw [vRecvTail_loc_eq esLoc.g P s₁Loc c (some r0) esLoc.h (rsLoc sIdx) hvL] at hvL_eq
          have hvM_eq' (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :=
            (hvM_eq la tbl).trans (vRecvTail_multi_inr_eq esM.g P s₁M c (some r0) esM.h tbl sIdx hvM)
          have hheal_match : healedBy esM.g.tL 3 t0 = true →
              ((esM.h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) =
                some (r0.pos.idx, c.1, c.2) := fun hhM => by
            have hh : healedBy esLoc.g.tL 3 t0 = true := by rwa [hinv.gsync.tL_eq]
            rw [hinv.healed_book_trans t0 sIdx hh hro_pre (hpin_t0 hh)]
            have hff := find_filter_map_trans esLoc.g.trans c.1.1 P.other c
              (fun r' hr' => ⟨(hinv.trans_meta r' hr').1, (hinv.trans_meta r' hr').2.1⟩)
              (by rw [← hr0_send, (hinv.trans_meta r0 hr0_mem).2.1, hr0_ep]) rfl
            dsimp only [t0]
            rw [hff, show (fun rec : Record BMsg (Fig8C Pt) => rec.pos.sender == P.other && rec.ct == c) =
                (fun rec => rec.pos.sender == P.other && decide (rec.ct = c)) from funext fun rec =>
              congrArg (rec.pos.sender == P.other && ·) (Bool.eq_iff_iff.mpr <| by
                change (rec.ct.1 == c.1 && rec.ct.2 == c.2) = true ↔ decide (rec.ct = c) = true
                rw [Bool.and_eq_true, hdr_beq_iff_local, ct_beq_iff_local]
                simp [Prod.ext_iff])]
            change (esLoc.g.inTransit P.other c).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) = _
            rw [hinT, Option.map_some, hr0_ct]
          have hvM_of {la : Bool} {tbl tbl' : ℕ → SessHSt Pt ℓ} {hM' : MultiHS}
              {vOut : Option ((BRS ⊕ ℕ) × ℕ × BMsg)}
              (hfs : simM(la, (hkM la).fsRecv esM.g P t0 (.inr sIdx) c.1 c.2 (some r0), esM.h, tbl) =
                pure ((some vOut, hM'), (fun _ => false, tbl'))) := by
            have h := hvM_eq' la tbl
            rw [hfs] at h
            simpa only [pure_bind, Option.map, t0] using h
          have hsim_inr := sim_fsRecv_multi_inr (mode := mode) (Dh := Dh) (encPt := encPt)
            (q := q) (qep := qep) (tL := tL) (par := par) hD hℓ esM.g P t0 sIdx c (some r0)
            ssLoc rsLoc esM.h tblM tblL (hinv.healed_of_phase1 hok.2) (hinv.sess_inv sIdx)
            (fun _ hh => by simp [hheal_match hh])
          rcases hsim_inr with ⟨_, hno, _⟩ | hsim_inr
          · cases hno
          · cases hrecv : (bFS).receive (rsLoc sIdx) c.1 c.2 with
            | none =>
              rw [hrecv] at hvL_eq hsim_inr
              obtain ⟨book', sM', sL', hfsM, hfsL_imp, hoth, hcnt, hheal_eq, hinv_s'⟩ := hsim_inr
              let hM' : MultiHS := { esM.h with book := book' }
              refine lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM { esM with h := hM' }
                tblM (Function.update tblM sIdx sM') tblL (Function.update tblL sIdx sL')
                hinv.win_false hinv.win_M hinv.win_false hinv.win_M (hdeliv_L none hvL_eq)
                (hdeliv_M false hM' tblM _ none (hvM_of hfsM))
                (fun h1 => hdeliv_M true hM' tblL _ none (hvM_of (hfsL_imp h1).1)) ?_
              exact hIH (some .rejected) ssLoc rsLoc esLoc { esM with h := hM' } _ _
                ((hinv.mono_rem (Nat.le_succ rem)).reject_book_update t0 j hok hj_len hoth
                  (fun h1 => (hfsL_imp h1).2) hcnt hheal_eq hinv_s')
            | some val =>
              rcases val with ⟨rsLoc_new, idxOut, pmOut⟩
              rw [hrecv] at hvL_eq hsim_inr
              rcases hsim_inr with ⟨_, hno, _⟩ |
                  ⟨book', sM', sL', hfsM, hfsL_imp, hoth, hcnt, htr_filt, hinv_s'⟩
              · cases hno
              · obtain ⟨_, hr0_send_of, hr0_le_ep, _⟩ := hinv.trans_meta r0 hr0_mem
                refine haccept rsLoc_new (.inr sIdx) idxOut pmOut book'
                  (Function.update rsLoc sIdx rsLoc_new) (Function.update tblM sIdx sM')
                  (Function.update tblL sIdx sL') (by simpa [hr0_ep] using hvL_eq)
                  (by simpa [hr0_ep] using hvM_of hfsM)
                  (fun h1 => by simpa [hr0_ep] using hvM_of (hfsL_imp h1 rfl).1)
                  (RecvSlot.inr j sM' sL' (hr0_ep ▸ hok) (hr0_ep ▸ hj_len) (by rw [hr0_ep]) (by rw [hr0_ep])
                    (hr0_ep ▸ hoth) (by rw [hr0_ep]) (by rw [hr0_ep]) (fun h1 => hr0_ep ▸ (hfsL_imp h1 rfl).2)
                    (hr0_ep ▸ hinv_s' (Or.inl rfl)) (fun hh => by
                      have hh_t0 : healedBy esLoc.g.tL 3 t0 = true := by simpa only [t0, ← hr0_ep] using hh
                      have hsend : ∀ r ∈ esLoc.g.trans, r.pos.epoch = r0.pos.epoch → r.pos.sender = r0.pos.sender :=
                        fun r hr heq => by rw [(hinv.trans_meta r hr).2.1, hr0_send_of, heq]
                      have htr_eq := filter_map_delete_pos esLoc.g.trans r0.pos r0.pos.epoch rfl hsend
                      refine ⟨hr0_send_of ▸ hr0_le_ep, hr0_ep ▸ hpin_t0 hh_t0, hr0_ep ▸ hcnt, ?_⟩
                      rw [hr0_ep, htr_filt _ (hheal_match (hinv.gsync.tL_eq ▸ hh_t0)),
                          hinv.healed_book_trans c.1.1 sIdx hh_t0 hro_pre (hpin_t0 hh_t0)]
                      simpa only [GameState.accept, GameState.delete, hr0_ep] using htr_eq.symm))

/-- Unified post-`vRecv` continuation after `s₁` has been computed (with `.inl rs0` or `.inr sIdx` at `c.1.1`). -/
private theorem inj_finish_after_s1 {phase1 : Bool} {rem : ℕ} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult BMsg) → OracleComp (unifSpec + FSpec) α)
    (hIH : SamePhaseIH phase1 rem r)
    {ssLoc rsLoc esLoc1 esM1 tblM tblL} {rem1 : ℕ}
    (hinv1 : BSI phase1 rem1 ssLoc rsLoc esLoc1 esM1 tblM tblL)
    (hrem : rem ≤ rem1) (hep_P : esLoc1.g.epoch P + (rem + 1) ≤ q)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hP_recv : P = Party.receiverOf c.1.1) (ht0_le : c.1.1 ≤ esLoc1.g.epoch P + 1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1))
    (s₁Loc : LocVP Pt) (s₁M : MultiVP Pt)
    (hvp_P : VPAtRecv P (esLoc1.g.epoch P) c.1.1 (esLoc1.g.st P) (esM1.g.st P) s₁Loc s₁M)
    (hvR_ne : ∀ τ, τ ≠ c.1.1 → s₁Loc.vR τ = (esLoc1.g.st P).vR τ ∧ s₁M.vR τ = (esM1.g.st P).vR τ)
    (hvR_at : (∃ rs0, s₁Loc.vR c.1.1 = some rs0 ∧ s₁M.vR c.1.1 = some (.inl rs0)) ∨
      (∃ j, BkOk c.1.1 ∧ j < (esM1.h.sessions c.1.1).length ∧
        s₁Loc.vR c.1.1 = some (rsLoc (slotIdx(c.1.1, j))) ∧
        s₁M.vR c.1.1 = some (.inr (slotIdx(c.1.1, j))))) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × BMsg)) × LocHS) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc1 p
      rLoc (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool)
        (p : (Option (Option (MultiVP Pt × ℕ × ℕ × BMsg)) × MultiHS) ×
          ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM1 p.1
      rMulSt la (r z.1) z.2 (weFn z.2.g.win) p.2
    LePhase phase1
      (simL(vRecvTail hkL esLoc1.g P s₁Loc c none, esLoc1.h) >>= postL)
      (simM(false, vRecvTail (hkM false) esM1.g P s₁M c none, esM1.h, tblM) >>= postM false)
      (simM(true, vRecvTail (hkM true) esM1.g P s₁M c none, esM1.h, tblL) >>= postM true) := by
  intro postL postM
  have hIH_lp (u : Option (RecvResult BMsg)) (rsLoc' : ℕ → BRS) (esLoc' : LocES) (esM' : MultiES)
      (tblM' tblL' : ℕ → SessHSt Pt ℓ)
      (h : BSI phase1 rem ssLoc rsLoc' esLoc' esM' tblM' tblL')
      (cL : ProbComp Bool) (hcL : phase1 = true → cL = rMul true (r u) esM' none tblL') :
      LePhase phase1 (rLoc (r u) esLoc' none) (rMul false (r u) esM' none tblM') cL := by
    have hr := hIH u ssLoc rsLoc' esLoc' esM' tblM' tblL' h
    cases phase1
    all_goals
      try rw [hcL rfl]
      exact hr
  have hpost_some (rs' : BRS) (vM' : BRS ⊕ ℕ) (idxOut : ℕ) (pmOut : BMsg)
      (book' : ℕ → Option (FSMultiBook Pt BCt)) (rsLoc' : ℕ → BRS) (tblM' tblL' : ℕ → SessHSt Pt ℓ)
      (cL : ProbComp Bool) (hbad : badCond c.1.1 = false) :
      let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
      (esLoc1.g.trivial 3 pos = false → (bucketAuthCfg (Msg := BMsg) 1 tL par).injectFull c.1.1 = false →
        LePhase phase1 (rLoc (r (some .rejected)) esLoc1 none)
          (rMul false (r (some .rejected)) { esM1 with h := { esM1.h with book := book' } } none tblM') cL) →
      (esLoc1.g.trivial 3 pos = true → phase1 = true →
        cL = rMul true (r (some (.accepted c.1.1 idxOut (some pmOut))))
          { esM1 with
            g := esM1.g.accept P { s₁M with vR := Function.update s₁M.vR c.1.1 (some vM') } pos
            h := { esM1.h with book := book' } } none tblL') →
      (esLoc1.g.trivial 3 pos = true →
        RecvSl phase1 P pos esLoc1 esM1 s₁Loc rs' vM' book' ssLoc rsLoc rsLoc' tblM tblM' tblL tblL') →
      LePhase phase1
        (postL (some (some ({ s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') },
          c.1.1, idxOut, pmOut)), esLoc1.h))
        (postM false ((some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some vM') },
          c.1.1, idxOut, pmOut)), { esM1.h with book := book' }), (fun _ => false, tblM'))) cL := by
    intro pos hwin_or_rej hacc_cL hSlot
    have htriv_eq : esLoc1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = esM1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ :=
      hinv1.gsync.trivial_eq 3 pos
    dsimp only [postL, postM]
    cases htrivL : esLoc1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ with
    | false =>
      cases hinjF : (bucketAuthCfg (Msg := BMsg) 1 tL par).injectFull c.1.1 with
      | false =>
        simp only [injPostVRecv, hbad, htrivL, htriv_eq ▸ htrivL, hinjF,
          Bool.false_eq_true, ↓reduceIte, hinv1.win_false, hinv1.win_M, hwe_f]
        exact hwin_or_rej htrivL hinjF
      | true =>
        simp only [injPostVRecv, hbad, htrivL, htriv_eq ▸ htrivL, hinjF, Bool.false_eq_true, ↓reduceIte]
        exact lePhase_of_leOne (exit_halted_leOne (r (some .rejected)) _ _ (weFn true) tblM'
          (by simp) (hinv1.abort_M.trans hinv1.abort_loc.symm) rfl
          hinv1.gsync.leaks_eq.symm hinv1.gsync.corrs_eq.symm)
    | true =>
      simp only [injPostVRecv, hbad, htrivL, htriv_eq ▸ htrivL, Bool.false_eq_true, ↓reduceIte]
      rw [show (esLoc1.g.accept P _ pos).win = false from hinv1.win_false,
          show (esM1.g.accept P _ pos).win = false from hinv1.win_M, hwe_f]
      exact hIH_lp (some (.accepted c.1.1 idxOut (some pmOut))) rsLoc' _ _ tblM' tblL'
        ((hinv1.mono_rem hrem).of_accept (book' := book') (rsLoc' := rsLoc')
          (tblM' := tblM') (tblL' := tblL') P pos hP_recv (by
            dsimp only [pos]
            omega)
          s₁Loc s₁M rs' vM' hvp_P hvR_ne (hSlot htrivL)) cL (hacc_cL htrivL)
  rcases hvR_at with ⟨rs0, hvL, hvM⟩ | ⟨j, hok, hj_len, hvL, hvM⟩
  · rw [vRecvTail_loc_eq esLoc1.g P s₁Loc c none esLoc1.h rs0 hvL,
        vRecvTail_multi_inl_eq esM1.g P s₁M c none esM1.h tblM rs0 hvM,
        vRecvTail_multi_inl_eq esM1.g P s₁M c none esM1.h tblL rs0 hvM,
        pure_bind, pure_bind, pure_bind]
    have hrej_goal := hIH_lp (some .rejected) rsLoc esLoc1 esM1 tblM tblL (hinv1.mono_rem hrem)
      (rMul true (r (some .rejected)) esM1 none tblL) (fun _ => rfl)
    cases hrecv : (bFS).receive rs0 c.1 c.2 with
    | none =>
      simp only [Option.map, postL, postM, injPostVRecv, hinv1.win_false, hinv1.win_M, hwe_f]
      exact hrej_goal
    | some val =>
      rcases val with ⟨rs', idxOut, pmOut⟩
      cases hbad : badCond c.1.1 with
      | true =>
        simp only [Option.map, postL, postM, injPostVRecv, hbad, ↓reduceIte, hinv1.win_false, hinv1.win_M, hwe_f]
        exact hrej_goal
      | false =>
        exact hpost_some rs' (.inl rs') idxOut pmOut esM1.h.book rsLoc tblM tblL _ hbad
          (fun htriv hinjF => by
            simpa only [Option.map, postM, injPostVRecv, hbad,
              hinv1.gsync.trivial_eq 3 ⟨P.other, c.1.1, idxOut⟩ ▸ htriv, hinjF,
              Bool.false_eq_true, ↓reduceIte, hinv1.win_M, hwe_f] using hrej_goal)
          (fun htriv _ => by
            simp only [Option.map, postM, injPostVRecv, hbad,
              hinv1.gsync.trivial_eq 3 ⟨P.other, c.1.1, idxOut⟩ ▸ htriv, Bool.false_eq_true, ↓reduceIte]
            rw [show (esM1.g.accept P _ ⟨P.other, c.1.1, idxOut⟩).win = false from hinv1.win_M, hwe_f])
          (fun _ => RecvSlot.inl rfl rfl rfl rfl rfl)
  · let sIdx := slotIdx(c.1.1, j)
    have hstep := sim_fsRecv_multi_inr (mode := mode) (Dh := Dh) (encPt := encPt)
      (q := q) (qep := qep) (tL := tL) (par := par) hD hℓ esM1.g P c.1.1 sIdx c none
      ssLoc rsLoc esM1.h tblM tblL (hinv1.healed_of_phase1 hok.2) (hinv1.sess_inv sIdx) (fun h => by cases h)
    rcases hstep with ⟨rfl, _, sL', hlf_run⟩ | hstep
    · rw [vRecvTail_multi_inr_eq esM1.g P s₁M c none esM1.h tblL sIdx hvM, hlf_run, pure_bind, pure_bind]
      dsimp only [Option.map, postM, injPostVRecv]
      rw [hinv1.win_M, hwe_f]
      apply leAdd_of_la_one
      dsimp only [runMultiContSt]
      simp only [↓reduceIte]
      rw [evalDist_halted_stateT _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
        isHonestHdrFSMultiDFBucket (pImpl true)
        (fun n s => pubFsMultiImpl_inl_run _ n s) (fun p => p.1.h.lfWin) (r none) _ none
        (fun _ => false, Function.update tblL sIdx sL') (by simp)]
      simp
    · rw [vRecvTail_loc_eq esLoc1.g P s₁Loc c none esLoc1.h (rsLoc sIdx) hvL,
          vRecvTail_multi_inr_eq esM1.g P s₁M c none esM1.h tblM sIdx hvM,
          vRecvTail_multi_inr_eq esM1.g P s₁M c none esM1.h tblL sIdx hvM]
      cases hrecv : (bFS).receive (rsLoc sIdx) c.1 c.2 with
      | none =>
        rw [hrecv] at hstep
        obtain ⟨book', sM', sL', hfsM, hfsL_imp, hbk_ne, hcnt, hheal_eq, hact'⟩ := hstep
        have hinv_rej := (hinv1.mono_rem hrem).reject_book_update c.1.1 j hok hj_len hbk_ne
          (fun hp1 => (hfsL_imp hp1).2) hcnt hheal_eq hact'
        rw [hfsM, pure_bind, pure_bind, pure_bind]
        simp only [Option.map, postL, postM, injPostVRecv, hinv1.win_false, hinv1.win_M, hwe_f]
        exact hIH_lp (some .rejected) rsLoc esLoc1 { esM1 with h := { esM1.h with book := book' } }
          (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') hinv_rej _
          (fun hp => by
            rw [(hfsL_imp hp).1, pure_bind, pure_bind]
            simp only [hinv1.win_M, hwe_f])
      | some val =>
        rcases val with ⟨rs', idxOut, pmOut⟩
        rw [hrecv] at hstep
        have hbad_f : badCond c.1.1 = false := by
          rw [hbad_iff]
          simpa using hok.1
        have hinjF : (bucketAuthCfg (Msg := BMsg) 1 tL par).injectFull c.1.1 = true := hok.2
        rcases hstep with ⟨rfl, _, hhealM⟩ | ⟨book', sM', sL', hfsM, _, hbk_ne, _, _, hact_unh⟩
        · have hhealL : healedBy esLoc1.g.tL 3 c.1.1 = true := hinv1.gsync.tL_eq ▸ hhealM
          have htrivL : esLoc1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = false :=
            trivial_eq_false_of_healed hinv1.comp_unhealed hhealL
          rw [pure_bind]
          simp only [Option.map, postL, injPostVRecv, hbad_f, htrivL, hinjF, Bool.false_eq_true, ↓reduceIte]
          apply leOne_of_lhs_zero
          dsimp only [runLocCont]
          rw [evalDist_halted_direct _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
            isHonestHdrSlotBucket (keySlotFixedImpl ks) (fun _ => rfl) (authOutBucket 3 tL) _ _ (weFn true) (by simp)]
          rcases hwe_t with hwn | hws
          · simp [hwn, authOutBucket]
          · rw [hws]
            have hpl := hinv1.phase2_props rfl
            cases htL : esLoc1.g.tL with
            | none => simp [postLeak, htL] at hpl
            | some cur =>
              rw [htL] at hhealL
              simp only [postLeak, htL] at hpl
              simp only [healedBy, decide_eq_true_eq] at hhealL
              have hno : authLosingConditionsAvoided 3 tL c.1.1 { esLoc1.g with win := true } = false :=
                authLosing_false_of_leak_lt_tWin (hinv1.tL_mem_leaks cur htL) hpl (by omega)
              rw [← htL]
              simp only [authOutBucket, authOut, hno, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · rw [hfsM, pure_bind, pure_bind, pure_bind]
          have hheal_of_triv (htr : esLoc1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = true) :
              healedBy esLoc1.g.tL 3 c.1.1 = false :=
            Bool.eq_false_iff.mpr fun hh =>
              absurd (trivial_eq_false_of_healed hinv1.comp_unhealed (pos := ⟨P.other, c.1.1, idxOut⟩) hh)
                (by simp [htr])
          have hp1_of_triv {Q : Prop} (htr : esLoc1.g.trivial 3 ⟨P.other, c.1.1, idxOut⟩ = true)
              (hp : phase1 = true) : Q :=
            absurd ((hinv1.healed_of_phase1 hok.2 (sIdx := sIdx) hp).1)
              (by simp [← hinv1.gsync.tL_eq, hheal_of_triv htr])
          exact hpost_some rs' (.inr sIdx) idxOut pmOut book' (Function.update rsLoc sIdx rs')
            (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') _ hbad_f
            (fun _ hf => by simp [hinjF] at hf) hp1_of_triv (fun htr =>
              RecvSlot.inr j sM' sL' hok hj_len rfl rfl hbk_ne rfl rfl (hp1_of_triv htr)
                (hact_unh (Or.inr (hinv1.gsync.tL_eq ▸ hheal_of_triv htr)))
                (by simp [hheal_of_triv htr]))

/-- Unified `vRecv` coupling for both `injectE` and `deliverForgeE` across both `phase1 = false` and `phase1 = true`. -/
private theorem inj_vRecv_step {phase1 : Bool} {rem : ℕ} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult BMsg) → OracleComp (unifSpec + FSpec) α)
    (hIH : SamePhaseIH phase1 rem r)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1)) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × BMsg)) × LocHS) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
      rLoc (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool)
        (p : (Option (Option (MultiVP Pt × ℕ × ℕ × BMsg)) × MultiHS) ×
          ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p.1
      rMulSt la (r z.1) z.2 (weFn z.2.g.win) p.2
    LePhase phase1 (simL(vRecv hkL esLoc.g P (esLoc.g.st P) c none, esLoc.h) >>= postL)
      (simM(false, vRecv (hkM false) esM.g P (esM.g.st P) c none, esM.h, tblM) >>= postM false)
      (simM(true, vRecv (hkM true) esM.g P (esM.g.st P) c none, esM.h, tblL) >>= postM true) := by
  intro postL postM
  let injGoal : Prop :=
    LePhase phase1 (simL(vRecv hkL esLoc.g P (esLoc.g.st P) c none, esLoc.h) >>= postL)
      (simM(false, vRecv (hkM false) esM.g P (esM.g.st P) c none, esM.h, tblM) >>= postM false)
      (simM(true, vRecv (hkM true) esM.g P (esM.g.st P) c none, esM.h, tblL) >>= postM true)
  change injGoal
  have hidL : (esLoc.g.st P).id = P := (hinv.vp.id P).1
  have hidM : (esM.g.st P).id = P := (hinv.vp.id P).2
  have htcurL : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp.tcur P).1
  have htcurM : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp.tcur P).2
  have hγ_eq : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp.γ P).symm
  have hroot_eq : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp.root P).symm
  have hep_P : esLoc.g.epoch P + (rem + 1) ≤ q := hinv.epoch_bound P
  have hpure_rej (hL : simL(vRecv hkL esLoc.g P (esLoc.g.st P) c none, esLoc.h) = pure (some none, esLoc.h))
      (hM : ∀ la tbl, simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c none, esM.h, tbl) =
        pure ((some none, esM.h), (fun _ => false, tbl))) : injGoal := by
    dsimp only [injGoal]
    rw [hL, hM false tblM, hM true tblL]
    simp only [pure_bind, postL, postM, injPostVRecv, hinv.win_false, hinv.win_M, hwe_f]
    exact hIH (some .rejected) ssLoc rsLoc esLoc esM tblM tblL (hinv.mono_rem (Nat.le_succ rem))
  by_cases hbad_ep : (P.sendsIn c.1.1 || decide (esLoc.g.epoch P + 1 < c.1.1)) = true
  · exact hpure_rej
      (by simp [vRecv, hidL, htcurL, hbad_ep, StateT.run_pure])
      (fun _ _ => by simp [vRecv, hidM, htcurM, hbad_ep, StateT.run_pure])
  · have hbad_f := Bool.eq_false_iff.mpr hbad_ep
    obtain ⟨hP_ns, hgt_f⟩ := Bool.or_eq_false_iff.mp hbad_f
    have hnot_gt : ¬ (esLoc.g.epoch P + 1 < c.1.1) := decide_eq_false_iff_not.mp hgt_f
    have hP_recv : P = Party.receiverOf c.1.1 := (not_sendsIn_iff_receiverOf P c.1.1).mp hP_ns
    have ht0_le : c.1.1 ≤ esLoc.g.epoch P + 1 := Nat.le_of_not_lt hnot_gt
    have hrun_existing
        (hcase : c.1.1 ≠ esLoc.g.epoch P + 1 ∨
          (c.1.1 = esLoc.g.epoch P + 1 ∧ ∃ Tc, c.1.2 = some Tc ∧
            ∃ σc kM optIdx, esM.h.cache c.1.1 = some (Tc, σc, kM, optIdx))) : injGoal := by
      rcases vRecv_stage_existing hinv P c none hP_ns hnot_gt hcase with
          ⟨hL, hM⟩ | ⟨s₁Loc, s₁M, hvp_P, hvR_ne, hvL_eq, hvM_eq, hvAt⟩
      · exact hpure_rej hL hM
      · dsimp only [injGoal]
        rw [hvL_eq, hvM_eq false tblM, hvM_eq true tblL]
        exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P
          hwe_f hwe_t hP_recv ht0_le hbad_iff s₁Loc s₁M hvp_P hvR_ne
          (hvAt.imp id fun ⟨j, hok, hj_len, hvL, hvM, _, _⟩ => ⟨j, hok, hj_len, hvL, hvM⟩)
    by_cases hnew : c.1.1 = esLoc.g.epoch P + 1
    · have ht1 : 1 ≤ c.1.1 := by omega
      have hmax : max (esLoc.g.epoch P) c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
      cases hc2 : c.1.2 with
      | none =>
        exact hpure_rej
          (by simp [vRecv, hidL, htcurL, hnew, hc2, StateT.run_pure])
          (fun _ _ => by simp [vRecv, hidM, htcurM, hnew, hc2, StateT.run_pure])
      | some Tn =>
        by_cases hhit : ∃ σc kM optIdx, esM.h.cache c.1.1 = some (Tn, σc, kM, optIdx)
        · exact hrun_existing (Or.inr ⟨hnew, Tn, hc2, hhit⟩)
        · have hvL_sr : simL(vRecv hkL esLoc.g P (esLoc.g.st P) c none, esLoc.h) =
              (simL((hkL).startRecv esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn, esLoc.h) >>=
                fun p =>
                match p.1 with
                | none => pure (none, p.2)
                | some none => pure (some none, p.2)
                | some (some (γ', σ', v0)) =>
                  simL(vRecvTail hkL esLoc.g P
                    { esLoc.g.st P with
                      tcur := c.1.1, γ := γ', root := σ'
                      vR := Function.update (esLoc.g.st P).vR c.1.1 (some v0) } c none, p.2)) := by
            rw [vRecv_newEp_eq hkL esLoc.g P (esLoc.g.st P) c none Tn (hidL.symm ▸ hP_ns)
              (htcurL.symm ▸ hnew) hc2, StateT.run_bind, simulateQ_bind]
            refine bind_congr fun ⟨o, h'⟩ => ?_
            rcases o with _ | (_ | ⟨γ', σ', v0⟩)
            all_goals simp
          have hvM_sr (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
              simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c none, esM.h, tbl) =
              (simM(la, (hkM la).startRecv esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn,
                  esM.h, tbl) >>= fun p =>
                match p.1.1 with
                | none => pure ((none, p.1.2), p.2)
                | some none => pure ((some none, p.1.2), p.2)
                | some (some (γ', σ', v0)) =>
                  StateT.run (simulateQ (pImpl la) ((vRecvTail (hkM la) esM.g P
                    { esM.g.st P with
                      tcur := c.1.1, γ := γ', root := σ'
                      vR := Function.update (esM.g.st P).vR c.1.1 (some v0) } c none).run p.1.2)) p.2) := by
            rw [vRecv_newEp_eq (hkM la) esM.g P (esM.g.st P) c none Tn (hidM.symm ▸ hP_ns)
              (htcurM.symm ▸ hnew) hc2, hγ_eq, hroot_eq, StateT.run_bind, simulateQ_bind, StateT.run_bind]
            refine bind_congr fun ⟨⟨o, h'⟩, st'⟩ => ?_
            rcases o with _ | (_ | ⟨γ', σ', v0⟩)
            all_goals simp
          have hfin_new (hLoc1 : LocHS) (hM1 : MultiHS)
              (hinv1 : BSI phase1 rem ssLoc rsLoc { esLoc with h := hLoc1 } { esM with h := hM1 } tblM tblL)
              (γ' : DDHSt) (σ' : BitVec 256) (vL : BRS) (vM : BRS ⊕ ℕ)
              (hvAt : (∃ rs0, vL = rs0 ∧ vM = .inl rs0) ∨
                (∃ j, BkOk c.1.1 ∧ j < (hM1.sessions c.1.1).length ∧
                  vL = rsLoc (slotIdx(c.1.1, j)) ∧ vM = .inr (slotIdx(c.1.1, j)))) := by
            refine inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv1 le_rfl hep_P
              hwe_f hwe_t hP_recv ht0_le hbad_iff
              { esLoc.g.st P with
                tcur := c.1.1, γ := γ', root := σ'
                vR := Function.update (esLoc.g.st P).vR c.1.1 (some vL) }
              { esM.g.st P with
                tcur := c.1.1, γ := γ', root := σ'
                vR := Function.update (esM.g.st P).vR c.1.1 (some vM) }
              ⟨hidL, hidM, hmax.symm, hmax.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩) ?_
            rcases hvAt with ⟨rs0, rfl, rfl⟩ | ⟨j, hok, hj, rfl, rfl⟩
            · exact Or.inl ⟨vL, Function.update_self _ _ _, Function.update_self _ _ _⟩
            · exact Or.inr ⟨j, hok, hj, Function.update_self _ _ _, Function.update_self _ _ _⟩
          have hcL_ne : ∀ Tc σc kV, esLoc.h.cache c.1.1 = some (Tc, σc, kV) → Tc ≠ Tn := by
            intro Tc σc kV hc heq
            subst heq
            rcases hinv.hs.cache_sync c.1.1 with ⟨h1, _⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, h1, h2⟩
            · rw [h1] at hc
              cases hc
            all_goals
              rw [hc] at h1
              simp only [Option.some.injEq, Prod.mk.injEq] at h1
              exact hhit ⟨_, _, _, h1.1 ▸ h2⟩
          have hcM_ne : ∀ Tc σc kV opt, esM.h.cache c.1.1 = some (Tc, σc, kV, opt) → Tc ≠ Tn :=
            fun _ σc kV opt hc heq => hhit ⟨σc, kV, opt, heq ▸ hc⟩
          have hst : inStage2Bucket 1 tL par c.1.1 = inStage2BucketGen 4 tL par c.1.1 := rfl
          let kk := (bDH).receive (esLoc.g.st P).γ Tn
          let pr := (bPRNG).up (esLoc.g.st P).root kk.2
          cases hrej : ((mode == some true) || !(!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1)) with
          | true =>
            refine hpure_rej ?_ fun la tbl => ?_
            · rw [hvL_sr]
              dsimp only [hooksSlotBucketOptLazy]
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              rcases hcL : esLoc.h.cache c.1.1 with _ | ⟨Tc, σc, kV⟩
              all_goals
                try simp only [hcL_ne _ _ _ hcL, ↓reduceIte]
                cases hm : (mode == some true) with
                | true =>
                  cases hgen : inStage2BucketGen 4 tL par c.1.1
                  · simp [StateT.run_pure]
                  · have htH : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by
                      simpa [beq_iff_eq] using tH_check_false_of_gen4 hgen
                    simp [htH, StateT.run_pure]
                | false =>
                  simp only [hm, Bool.false_or, Bool.not_eq_true'] at hrej
                  simp [hst, hrej, StateT.run_pure]
            · rw [hvM_sr la tbl, hkMultiOpt_fields.2.2.2.2.2]
              cases hm : (mode == some true) with
              | true =>
                simp only [↓reduceIte, hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper,
                  StateT.run_bind, StateT.run_get, pure_bind]
                rcases hcM : esM.h.cache c.1.1 with _ | ⟨Tc, σc, kV, opt⟩
                all_goals
                  try simp only [hcM_ne _ _ _ _ hcM, ↓reduceIte]
                  cases hgen : inStage2BucketGen 4 tL par c.1.1
                  · simp [StateT.run_pure]
                  · simp [tH_check_false_of_gen4 hgen, StateT.run_pure]
              | false =>
                simp only [hm, Bool.false_or, Bool.not_eq_true'] at hrej
                simp only [Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper,
                  StateT.run_bind, StateT.run_get, pure_bind]
                rcases hcM : esM.h.cache c.1.1 with _ | ⟨Tc, σc, kV, opt⟩
                all_goals
                  try simp only [hcM_ne _ _ _ _ hcM, ↓reduceIte]
                  simp [hrej, StateT.run_pure]
          | false =>
            obtain ⟨hm_f, hok_b⟩ := Bool.or_eq_false_iff.mp hrej
            have hok : BkOk c.1.1 := Bool.and_eq_true_iff.mp (by simpa using hok_b)
            have hcap : (!decide (qep + 1 < c.1.1)) = true := hok.1
            have hle : c.1.1 ≤ qep + 1 := by simpa using hok.1
            have htH : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by
              simpa [beq_iff_eq] using tH_check_false_of_gen4 hok.2
            have hsrL : simL((hkL).startRecv esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn, esLoc.h) =
                if postLeak tL esLoc.g = true then
                  pure (some (some (kk.1, pr.1, (bFS).initReceiver pr.2)), esLoc.h)
                else
                  simL(lookupSlotBucketLazy q (((qep + 2) - healEpoch tL) * q) tL c.1.1 kk.2, esLoc.h) >>= fun p =>
                    pure (some (some (kk.1, pr.1, (bFS).initReceiver p.1)), p.2) := by
              dsimp only [hooksSlotBucketOptLazy]
              simp only [StateT.run_bind, StateT.run_get, pure_bind]
              rcases hcL : esLoc.h.cache c.1.1 with _ | ⟨Tc, σc, kV⟩
              all_goals
                try simp only [hcL_ne _ _ _ hcL, ↓reduceIte]
                cases postLeak tL esLoc.g
                · simp only [hm_f, hst, hcap, hok.2, htH, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
                    StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure, kk, pr]
                · simp [hm_f, hst, hle, hok.2, htH, kk, pr]
            have hsrM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
                simM(la, (hkM la).startRecv esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn, esM.h, tbl) =
                if postLeakDFBucket tL esM.g = true then
                  pure ((some (some (kk.1, pr.1, .inl ((bFS).initReceiver pr.2))), esM.h), (fun _ => false, tbl))
                else
                  simM(la, lookupMultiDFBucketF c.1.1 kk.2, esM.h, tbl) >>= fun p =>
                    let reg := regSessMultiDFBucket (q + 1) tL c.1.1 kk.2 p.1.2
                    pure ((some (some (kk.1, pr.1, .inr reg.1)), reg.2), p.2) := by
              rw [hkMultiOpt_fields.2.2.2.2.2]
              simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper,
                StateT.run_bind, StateT.run_get, pure_bind]
              rcases hcM : esM.h.cache c.1.1 with _ | ⟨Tc, σc, kV, opt⟩
              all_goals
                try simp only [hcM_ne _ _ _ _ hcM, ↓reduceIte]
                cases postLeakDFBucket tL esM.g
                · simp only [hcap, hok.2, tH_check_false_of_gen4 hok.2, Bool.and_self, Bool.false_eq_true,
                    ↓reduceIte, StateT.run_bind, simulateQ_bind, StateT.run_get, StateT.run_set,
                    StateT.run_pure, simulateQ_pure, pure_bind, kk, pr]
                · simp [hle, hok.2, tH_check_false_of_gen4 hok.2, kk, pr]
            cases hp : phase1 with
            | false =>
              subst hp
              have hplL : postLeak tL esLoc.g = true := hinv.phase2_props rfl
              have hplM : postLeakDFBucket tL esM.g = true :=
                (postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm).trans hplL
              dsimp only [injGoal]
              rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM]
              simp only [hplL, hplM, ↓reduceIte, pure_bind]
              exact hfin_new esLoc.h esM.h (hinv.mono_rem (Nat.le_succ rem)) kk.1 pr.1
                ((bFS).initReceiver pr.2) (.inl ((bFS).initReceiver pr.2)) (Or.inl ⟨_, rfl, rfl⟩)
            | true =>
              subst hp
              have hplL : postLeak tL esLoc.g = false := (hinv.phase1_props rfl).1
              have hplM : postLeakDFBucket tL esM.g = false :=
                (postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm).trans hplL
              have hep_recv_lt : esLoc.g.epoch (Party.receiverOf c.1.1) < c.1.1 := by
                rw [← hP_recv]
                omega
              dsimp only [injGoal]
              rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM,
                  hvM_sr true tblL, hsrM true tblL]
              simp only [hplL, hplM, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
              refine lookup_sess_leAdd hinv.hs ht1 hok kk.2 tblM tblL
                fun j kMulti fL fM sess hj_len hreg hs1 hsess_le => ?_
              let sIdx := slotIdx(c.1.1, j)
              have hrs_eq : (bFS).initReceiver (ks sIdx) = rsLoc sIdx :=
                (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hok.2)
                  (hs1.j_lt_q hj_len) hep_recv_lt).symm
              simpa only [LePhase, ↓reduceIte, pure_bind, hreg, hrs_eq, sIdx, postL, postM, injPostVRecv_h] using
                hfin_new { esLoc.h with fTable := fL, sessions := sess }
                  { esM.h with fTable := fM, sessions := sess }
                  { hinv.mono_rem (Nat.le_succ rem) with
                    hs := hs1
                    vS_sync := fun Q => (hinv.vS_sync Q).imp id (Or.imp id fun ⟨τ, j', h1, h2, h3, h4, hj', h5, h6⟩ =>
                      ⟨τ, j', h1, h2, h3, h4, lt_of_lt_of_le hj' (hsess_le τ), h5, h6⟩)
                    vR_sync := fun Q τ => (hinv.vR_sync Q τ).imp id (Or.imp id fun ⟨j', h1, h2, hj', h3, h4⟩ =>
                      ⟨j', h1, h2, lt_of_lt_of_le hj' (hsess_le τ), h3, h4⟩) }
                  kk.1 pr.1 (rsLoc sIdx) (.inr sIdx) (Or.inr ⟨j, hok, hj_len, rfl, rfl⟩)
    · exact hrun_existing (Or.inl hnew)

private theorem inj_vRecv_run_bridge {phase1 : Bool} {rem : ℕ} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (qr : (FSpec).Domain) (heq_range : (FSpec).Range qr = Option (RecvResult BMsg))
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool)
    (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α)
    (hIH : SamePhaseIH phase1 rem r)
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL)
    (hwe_t : calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr true = none ∨
      calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr true = some c.1.1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1))
    (hrawL : ((rawE hkL) (.inr qr)).run esLoc =
      ((vRecv hkL esLoc.g P (esLoc.g.st P) c none).run esLoc.h >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
        pure (heq_range ▸ z.1, z.2)))
    (hrawM : ∀ la, ((rawE (hkM la)) (.inr qr)).run esM =
      ((vRecv (hkM la) esM.g P (esM.g.st P) c none).run esM.h >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p
        pure (heq_range ▸ z.1, z.2))) :
    LeStep phase1 qr r esLoc esM tblM tblL := by
  have hhon_eq : isHonestHdrSlotBucket esLoc.h = isHonestHdrFSMultiDFBucket esM.h := by
    funext ⟨t0, o⟩
    cases o with
    | none => simp [isHonestHdrSlotBucket, toLocalBucketState, isHonestHdrLocalBucket,
        isHonestHdrFSMultiDFBucket]
    | some _ =>
      rcases hinv.hs.cache_sync t0 with ⟨h1, h2⟩ | ⟨_, _, _, _, h1, h2⟩ | ⟨_, _, _, _, _, _, _, h1, h2⟩
      all_goals simp [isHonestHdrSlotBucket, toLocalBucketState, isHonestHdrLocalBucket,
        isHonestHdrFSMultiDFBucket, h1, h2]
  have hwe_sync (w : Bool) :
      calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr w =
      calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket esM.h) (fun Q => (esM.g.st Q).tcur) qr w := by
    rw [hhon_eq, funext fun Q => (hinv.vp.tcur Q).1.trans (hinv.vp.tcur Q).2.symm]
  let weFn := calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr
  have hstep := inj_vRecv_step hD hℓ P c badCond weFn (fun u => r (heq_range ▸ u))
    (fun u => hIH (heq_range ▸ u)) hinv rfl hwe_t hbad_iff
  have hLoc_rw : rLoc
      (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inr qr)) >>= r) esLoc none =
      (simL(vRecv hkL esLoc.g P (esLoc.g.st P) c none, esLoc.h) >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
        rLoc (r (heq_range ▸ z.1)) z.2 (weFn z.2.g.win)) := by
    rw [runLocCont_inr_eq qr r esLoc hinv.win_false, hrawL]
    simp [weFn]
  have hMulti_rw (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) : rMul la
      (liftM (OracleSpec.query (spec := unifSpec + FSpec) (.inr qr)) >>= r) esM none tbl =
      (simM(la, vRecv (hkM la) esM.g P (esM.g.st P) c none, esM.h, tbl) >>= fun p =>
        let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p.1
        rMulSt la (r (heq_range ▸ z.1)) z.2 (weFn z.2.g.win) p.2) := by
    rw [runMultiCont_inr_eq qr r esM tbl hinv.win_M, hrawM la, simulateQ_bind, StateT.run_bind, bind_assoc]
    refine bind_congr fun p => ?_
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, ← hwe_sync, weFn]
  cases phase1
  all_goals
    dsimp only [LePhase] at hstep ⊢
    rw [hLoc_rw, hMulti_rw false tblM]
    rw [hMulti_rw true tblL]
    exact hstep

private theorem step_dispatch (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (phase1 : Bool) (rem : ℕ) (qr : (FSpec).Domain)
    (hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : BMsg => atomicShortPubB m.1) (.inr qr) = false)
    {α : Type} (r : (FSpec).Range qr → OracleComp (unifSpec + FSpec) α)
    (hIH : ∀ ph', (ph' = true → phase1 = true) → SamePhaseIH ph' rem r)
    (ssLoc : ℕ → BSS) (rsLoc : ℕ → BRS)
    (esLoc : LocES) (esM : MultiES) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BSI phase1 (rem + 1) ssLoc rsLoc esLoc esM tblM tblL) :
    LeStep phase1 qr r esLoc esM tblM tblL := by
  have hcomM (la : Bool) : (hkM la).commit = fun _ _ _ new => pure (some new) :=
    hkMultiOpt_fields.2.2.2.1
  have hinT_eq (P : Party) (c : Fig8C Pt) : esLoc.g.inTransit P.other c = esM.g.inTransit P.other c := by
    unfold GameState.inTransit
    rw [hinv.gsync.trans_eq]
  rcases qr with ((((⟨P, m, r₀⟩ | ⟨P, m₀, m₁, r₀⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · exact step_transmit_v hℓ P m r₀ (atomicShortPubB_imp_shortB (by simpa [badSendMsgDF] using hbad)) r hIH hinv
  · exact lePhase_of_noop_step _ r none hinv (hIH phase1 id)
      (by simp [implEDFPaperBucketRaw, challEBucket])
      (fun _ _ => by simp [implEDFPaperBucketRaw, challEBucket])
  · exact step_deliver_v hD hℓ P c r (hIH phase1 id) hinv
  · have hsafe_eq : esLoc.g.safeInj 3 = esM.g.safeInj 3 := by
      unfold GameState.safeInj
      simp [hinv.gsync.epoch_eq, hinv.gsync.tL_eq]
    have hg_eq : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) =
        (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) := by
      rw [hinv.abort_loc, hinv.abort_M, hinv.win_false, hinv.win_M, hinT_eq, hsafe_eq]
    cases hg : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) with
    | true =>
      exact lePhase_of_noop_step _ r none hinv (hIH phase1 id)
        (by
          simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte, StateT.run_pure, simulateQ_pure])
        (fun _ _ => by
          simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hg_eq ▸ hg, ↓reduceIte, StateT.run_pure, simulateQ_pure])
    | false =>
      exact inj_vRecv_run_bridge hD hℓ _ rfl P c (fun t' => decide (qep + 1 < t')) r (hIH phase1 id) hinv
        (by
          dsimp only [calcWinEp]
          cases (mode != some false)
          · by_cases h : (decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestHdrSlotBucket esLoc.h c.1) = true
            all_goals simp [h]
          · exact Or.inr rfl)
        rfl (injectE_raw_after_guards _ qep maxForwardJumps _ rfl P c esLoc hinv.abort_loc hg)
        (fun la => injectE_raw_after_guards _ qep maxForwardJumps _ (hcomM la) P c esM hinv.abort_M (hg_eq ▸ hg))
  · exact step_corr_v P r hIH hinv
  · cases hinT : esLoc.g.inTransit P.other c with
    | none =>
      exact lePhase_of_noop_step _ r none hinv (hIH phase1 id)
        (by simp [implEDFPaperBucketRaw, deliverForgeE, hinv.abort_loc, hinv.win_false, hinT])
        (fun _ _ => by simp [implEDFPaperBucketRaw, deliverForgeE, hinv.abort_M, hinv.win_M, hinT_eq P c ▸ hinT])
    | some r_rec =>
      obtain ⟨hinM, _, _, _, hr_ep, _, _, _⟩ := recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
      have hg2_eq : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) =
          ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r_rec.pos || (c.1 != c'.1)) := by
        rw [hinT_eq, hinv.gsync.comp_eq]
      cases hg2 : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) with
      | true =>
        exact lePhase_of_noop_step _ r none hinv (hIH phase1 id)
          (by
            simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr, StateT.run_bind,
              StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hinT, hg2, StateT.run_pure, simulateQ_pure])
          (fun _ _ => by
            simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr, StateT.run_bind,
              StateT.run_get, pure_bind, hinv.abort_M, hinv.win_M, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hinM, hg2_eq ▸ hg2, StateT.run_pure, simulateQ_pure])
      | false =>
        have hhdr_eq : c.1 = c'.1 := by
          simpa [bne_eq_false_iff_eq] using (Bool.or_eq_false_iff.mp hg2).2
        exact inj_vRecv_run_bridge hD hℓ _ rfl P c' (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch))
          r (hIH phase1 id) hinv
          (by
            dsimp only [calcWinEp]
            cases (mode != some false)
            all_goals simp [dfQueryTargetEpoch])
          (by
            rw [← hhdr_eq, hr_ep]
            simp)
          (deliverForgeE_raw_after_guards _ qep maxForwardJumps _ rfl P c c' esLoc r_rec
            hinv.abort_loc hinv.win_false hinT hg2)
          (fun la => deliverForgeE_raw_after_guards _ qep maxForwardJumps _ (hcomM la) P c c' esM r_rec
            hinv.abort_M hinv.win_M hinM (hg2_eq ▸ hg2))

end PerKeyBody

end PerKeyCoupling

end W7PerKeyCoupling

private theorem localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split
    (mode : Option Bool) (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (hℓ : ℓ < 10 ^ 6) (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A)
    𝒟[localAuthDFPaperBucketOpt mode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  let cka := dhScheme Dh
  let prng := rootPRNG C.F encPt
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  by_cases hq0 : q = 0
  · subst hq0
    rw [localAuthDFPaperBucketOpt_eq_zero_of_q_zero mode cka prng fs lam 1 qep tL par A hq]
    simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    let M := ((qep + 2) - healEpoch tL) * q
    refine le_multiSessRealWinProb_of_perKey C ℓ encT idOf Adv
      (localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A)
      (fun ks => simulateQ (keySlotFixedImpl ks) (localSlotBucketOptProg mode q M cka prng fs lam qep tL par A))
      M (0 : BitVec 256)
      (by
        have hdist :
            𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] =
            𝒟[sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) (0 : BitVec 256) M >>= fun ks =>
                simulateQ (keySlotFixedImpl ks) (localSlotBucketOptProg mode q M cka prng fs lam qep tL par A)] := by
          rw [localAuthDFPaperBucketOpt_evalDist_eq_lazy hq_pos mode M cka prng fs lam qep tL par A hq,
              keySlot_lazy_eq_eager (0 : BitVec 256) M _
                (localSlotBucketOptProg_offRange mode q M cka prng fs lam qep tL par A hq)]
          exact evalDist_bind_congr _ _ _ fun ks => congrArg evalDist (simulateQ_sessLift_keySlotImpl_fst ks _)
        exact le_of_eq (congrArg (fun μ => μ {true}) hdist))
      (fun la => multiSessPubToAD_offRange protoSignalCodec _ M
        (redFSAuthDFPaperMultiBucketOpt_offRange mode cka prng fs lam qep tL par la A hq))
      (fun ks bs => ?_)
    dsimp only [Adv]
    rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
      simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
    exact init_coupled_leAdd (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (idOf := idOf) (ℓ := ℓ) (q := q) (qep := qep) (tL := tL) (par := par) (ks := ks)
      lam hq_pos bs A (fun ssLoc rsLoc esLoc esM tblM tblL hinv =>
        phase_opt_lePhase (step_dispatch hD hℓ) A true q hq hsh ssLoc rsLoc esLoc esM tblM tblL hinv)

/-! ### Glue Theorems (`localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split` & `Mode`) -/

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketRaw_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A)
    𝒟[localAuthDFPaperBucketRaw (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true :=
  localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split none ℓ Pt C Dh hD encPt encT idOf lam hℓ q qep tL par A hq hsh

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketMode_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketMode_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep gMain la tL par A)
    𝒟[localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep gMain tL par A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true :=
  localAuthDFPaperBucketOpt_le_multiSessRealWinProb_split (some gMain) ℓ Pt C Dh hD encPt encT idOf lam hℓ q qep tL par A hq hsh

end

end Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit

