/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.SessionCostedFig8.TopAssembly
import Computational.Proofs.E2E.SessionAuthLazy
import Computational.Proofs.E2E.SessionAuthFS
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucketInactive
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.SignalWireRoundTrip
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions

/-!
# R64/R69 Split for `SessionAuthMultiRealBucket` (`W7`)

Splits `localAuthDFPaperBucketRaw_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
and `localAuthDFPaperBucketMode_le_multiSessRealWinProb` (`SessionAuthMultiRealBucket.lean`)
into independent sub-lemmas with `0`-sorry glue theorems:
- `localAuthBucketOpt_le_sampleVec`: lazy-to-eager slot key pre-sampling (`hH1`) for unified
  `mode : Option Bool` (`none` = `Raw`, `some true` = `Main`, `some false` = `ForgedHdr`) (`0` sorry).
- `redFSAuthDFPaperMultiBucketMode_offRange`: off-range `0`-query bound (`hH3`) for `Mode` (`0` sorry).
- `localSlotBucketRaw_leAdd_pubFs`: per-`(ks, bs)` `LeAdd` simulation coupling (`hK`) for `Raw`.
- `localSlotBucketMode_leAdd_pubFs`: per-`(ks, bs)` `LeAdd` simulation coupling (`hK`) for `Mode`.-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD.Thm5 (hInit hp)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult Config healedBy ltOpt maxOpt
  canon lastLeakGuessAdmissible authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Engine (VP EState Hooks HM Ctx vSend vRecv commitE
  deliverE injectE abortE coinsE)
open _root_.CryptoGames.SM.Construction (PartyState Header healEpoch realParty mkParties sampleT
  FSMultiBook FSMultiDFBucketState hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  initFSMultiDFBucketPaper redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket
  redFSAuthDFPaperMultiBucketMode isHonestHdrFSMultiDFBucket regSessMultiDFBucket
  regSessOptMultiDFBucket lookupMultiDFBucketF rootFSMultiDFBucketPaper postLeakDFBucket
  inStage2BucketGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF partyPar
  MakesAtMostQueriesDF bucketAuthCfg engRunDFPaperBucket engRunDFPaperBucketMode
  implEDFPaperBucket implEDFPaperBucketMode implEDFPaperBucketRaw withWinEpDF withWinEpDFMode
  transmitEBucket challEBucket corrEPaperBucket deliverForgeE authOutBucket authOutBucketPaper
  inStage2Bucket LocalBucketState hooksLocalBucket hooksLocalBucketMain hooksLocalBucketForgedHdr
  isHonestHdrLocalBucket initLocalBucket rootLocalBucket lookupLocalBucketF postLeak
  localAuthDFPaperBucketMode localAuthDFPaperBucketMain localAuthDFPaperBucketForgedHdr
  localAuthDFPaperBucketSplit)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  dummyKey lFS lAead lAeadR lIdeal lPubOf lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit sessLift multiSessSpec sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl fsSpec)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.E2E.SessionAuthMultiReal (localAuthDFPaperBucketRaw)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeAdd leAdd_bind leAdd_bind_dummy_loc sampleVec multiFsEager_le_real
  isQueryBoundP_sessOffRange_of_ge_zero pubFsMultiImpl
  simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (SessHSt)

private def bucketRawOut {VP M C HS : Type} (Δ : ℕ) (tL : Option ℕ) :
    Option (Bool × (EState VP M C HS × Option ℕ)) → Bool
  | none => false
  | some (_, st) =>
    match st.2 with
    | none => false
    | some tWin => !st.1.abort && st.1.g.win && authLosingConditionsAvoided Δ tL tWin st.1.g

private theorem localAuthDFPaperBucketRaw_eq_map
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A =
      bucketRawOut (2 + Δcka) tL <$>
        simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (engRunDFPaperBucket (hooksLocalBucket cka prng fs Δcka qep tL par)
            (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) := by
  unfold localAuthDFPaperBucketRaw bucketRawOut
  rw [map_eq_bind_pure_comp]
  congr 1; funext r; rcases r with _ | ⟨_, _⟩ <;> rfl

section BucketPureHelpers

private theorem ltOpt_of_inStage2BucketGen_le {tL : Option ℕ} {par : Bool} {t0 e : ℕ}
    (h0 : inStage2BucketGen 4 tL par t0 = true) (hle : t0 ≤ e) :
    ltOpt tL e = true := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at h0
  cases tL with
  | none => rfl
  | some l =>
    simp only [decide_eq_true_eq] at h0
    simp only [ltOpt, decide_eq_true_eq]
    omega

private theorem bucketSlot_lt_mSess {q qep : ℕ} {tL : Option ℕ} {par : Bool} {t0 idx : ℕ}
    (hcap : !(qep + 1 < t0) = true)
    (hbk : inStage2BucketGen 4 tL par t0 = true)
    (hidx : idx < q) :
    q * (t0 - healEpoch tL) + idx < ((qep + 2) - healEpoch tL) * q := by
  have hcap' : t0 ≤ qep + 1 := by simpa using hcap
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  have htH : healEpoch tL ≤ t0 := by
    cases tL with
    | none => simp [healEpoch]
    | some l =>
      simp only [decide_eq_true_eq] at hbk
      simp only [healEpoch]; omega
  generalize healEpoch tL = h at htH ⊢
  have hsub : t0 - h + 1 ≤ (qep + 2) - h := by omega
  calc
    q * (t0 - h) + idx < q * (t0 - h) + q := by omega
    _ = q * (t0 - h + 1) := by ring
    _ ≤ q * ((qep + 2) - h) := Nat.mul_le_mul_left q hsub
    _ = ((qep + 2) - h) * q := Nat.mul_comm _ _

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

private theorem not_tH_of_inStage2BucketGen_some {l : ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 (some l) par t0 = true) :
    t0 ≠ healEpoch (some l) := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true,
    decide_eq_true_eq, healEpoch] at hbk ⊢
  omega

end BucketPureHelpers

section ModeDispatchedDefs

private theorem liftH_run_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv T Sv SSv RSv M E HS α : Type}
    (x : _root_.CryptoGames.SM.Engine.HM tspec HS α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (_root_.CryptoGames.SM.Engine.liftH x).run es =
      (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private def localAuthDFPaperBucketOpt
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool :=
  match mode with
  | none => localAuthDFPaperBucketRaw cka prng fs lam Δcka qep tL par A
  | some gMain => localAuthDFPaperBucketMode cka prng fs lam Δcka qep gMain tL par A

private def hooksLocalBucketOpt
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool) :
    _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS :=
  match mode with
  | none => hooksLocalBucket cka prng fs Δcka qep tL par
  | some true => hooksLocalBucketMain cka prng fs Δcka qep tL par
  | some false => hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par

private def redFSAuthDFPaperMultiBucketOpt
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka Δbucket qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    _root_.CryptoGames.SM.Engine.TComp
      (_root_.CryptoGames.SM.Construction.FSMultiSpec SS RS T M E) Bool :=
  match mode with
  | none => redFSAuthDFPaperMultiBucket L cka prng fs lam Δcka Δbucket qep la tL par A
  | some gMain => redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A

end ModeDispatchedDefs

section ZeroQueriesBase

private theorem simulateQ_implEDFPaperBucketMode_zero_winEp
    {Γ CCoins T Sig SS RS M E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonest : HS → Header T → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (h0 : oa.IsQueryBoundP (· matches .inr _) 0)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS) :
    ∀ z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((simulateQ (implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) oa).run (es, none))),
      z.2.2 = none := by
  induction oa using OracleComp.inductionOn generalizing es with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at h0
    rcases t with n | qdf
    · have hcont : ∀ u, (r u).IsQueryBoundP (· matches .inr _) 0 :=
        fun u => by simpa using h0.2 u
      intro z hz
      cases gMain
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, implEDFPaperBucketMode, withWinEpDFMode,
          Bool.false_eq_true, ↓reduceIte, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        have hnot : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hzu
        exact ih u (hcont u) es z hzu
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte,
          withWinEpDF, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨u, _, hzu⟩ := hz
        have hnot : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
        simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hzu
        exact ih u (hcont u) es z hzu
    · exfalso
      exact Nat.not_lt_zero _ (h0.1.resolve_left (by simp))

private theorem evalDist_singleton_true_eq_zero_of_support {oa : ProbComp Bool}
    (h : ∀ b ∈ support oa, b = false) : 𝒟[oa] {true} = 0 := by
  have heq : 𝒟[oa] = 𝒟[(pure false : ProbComp Bool)] := by
    induction oa using OracleComp.inductionOn with
    | pure a =>
      rw [h a (by simp)]
    | query_bind t r ih =>
      trans 𝒟[(query (spec := unifSpec) t : ProbComp _) >>= fun _ => (pure false : ProbComp Bool)]
      · exact evalDist_bind_congr _ _ _ fun u => ih u fun b hb =>
          h b (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hb⟩)
      · exact OracleComp.evalDist_bind_const (query (spec := unifSpec) t : ProbComp _) (pure false)
  rw [heq]
  simp

private theorem localAuthDFPaperBucketOpt_eq_zero_of_q_zero
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
    (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq0 : MakesAtMostQueriesDF A 0) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam Δcka qep tL par A] {true} = 0 := by
  unfold MakesAtMostQueriesDF at hq0
  have hraw : ∀ (hk : _root_.CryptoGames.SM.Engine.Hooks
        _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
        (LocalBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS)
      (gMain : Bool)
      (outFn : Option (Bool × (EState (VP Γ T Sig SS RS) M (Header T × E)
        (LocalBucketState T Sig K I) × Option ℕ)) → Bool),
      outFn none = false →
      (∀ b es, outFn (some (b, (es, none))) = false) →
      𝒟[simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (engRunDFPaperBucketMode hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfg Δcka tL par)
            gMain isHonestHdrLocalBucket
            (initLocalBucket cka prng fs lam (3 + Δcka) qep tL par) {} false A) >>=
        fun r => pure (outFn r)] {true} = 0 := by
    intro hk gMain outFn hNone hSomeNone
    apply evalDist_singleton_true_eq_zero_of_support
    intro b hb
    rw [mem_support_bind_iff] at hb
    obtain ⟨r, hr, hbr⟩ := hb
    simp only [support_pure, Set.mem_singleton_iff] at hbr
    unfold engRunDFPaperBucketMode at hr
    simp only [simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨⟨vs, h0⟩, _, hr2⟩ := hr
    rcases vs with _ | ⟨vA, vB⟩
    · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr2
      subst hr2; simpa [hNone] using hbr
    · simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hr2
      obtain ⟨z, hz, rfl⟩ := hr2
      have hnone := simulateQ_implEDFPaperBucketMode_zero_winEp hk (2 + Δcka) qep fs.maxSkip
        (bucketAuthCfg Δcka tL par) gMain isHonestHdrLocalBucket A
        (by convert hq0 using 1; funext x; rcases x with _ | _ <;> rfl)
        { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h0 } z hz
      rcases z with ⟨bOut, esOut, winEpOut⟩
      dsimp only at hnone; subst hnone
      simpa [hSomeNone] using hbr
  rcases mode with _ | gMain
  · dsimp only [localAuthDFPaperBucketOpt]
    rw [localAuthDFPaperBucketRaw_eq_map, map_eq_bind_pure_comp]
    exact hraw (hooksLocalBucket cka prng fs Δcka qep tL par) true
      (bucketRawOut (2 + Δcka) tL) rfl (fun _ _ => rfl)
  · cases gMain
    · simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode,
        localAuthDFPaperBucketSplit, Bool.false_eq_true, ↓reduceIte, localAuthDFPaperBucketForgedHdr]
      exact hraw (hooksLocalBucketForgedHdr cka prng fs Δcka qep tL par) false
        (fun r => match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st)
        rfl (fun _ _ => rfl)
    · simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode,
        localAuthDFPaperBucketSplit, ↓reduceIte, localAuthDFPaperBucketMain]
      exact hraw (hooksLocalBucketMain cka prng fs Δcka qep tL par) true
        (fun r => match r with | none => false | some (_, st) => authOutBucketPaper (2 + Δcka) tL st)
        rfl (fun _ _ => rfl)

end ZeroQueriesBase

section OffRangeBound

open _root_.CryptoGames.FSAEAD (
  transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.SM.Construction (
  sampleT bucketAuthCfgGen FSMultiSpec liftFSMultiDFBucket redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Engine (Hooks HM TComp liftH)

private inductive OffZeroBound {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (P : spec.Domain → Bool) (post : α → Prop) : OracleComp spec α → Prop where
  | pure {a : α} (ha : post a) : OffZeroBound P post (Pure.pure a)
  | query_bind {t : spec.Domain} {k : spec.Range t → OracleComp spec α}
      (ht : P t = false) (hk : ∀ y, OffZeroBound P post (k y)) :
      OffZeroBound P post (liftM (OracleSpec.query t) >>= k)

private theorem OffZeroBound.bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Bool} {mid : α → Prop} {post : β → Prop}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (h : OffZeroBound P mid mx) (hf : ∀ a, mid a → OffZeroBound P post (f a)) :
    OffZeroBound P post (mx >>= f) := by
  induction h with
  | pure ha => rw [pure_bind]; exact hf _ ha
  | query_bind ht _ ih => rw [bind_assoc]; exact OffZeroBound.query_bind ht ih

private theorem OffZeroBound.query_false {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {P : spec.Domain → Bool} {t : spec.Domain} (ht : P t = false) :
    OffZeroBound P (fun _ => True) (query (spec := spec) t) := by
  have hq : (query (spec := spec) t : OracleComp spec _) = liftM (OracleSpec.query t) >>= Pure.pure := by
    rw [show (query (spec := spec) t : OracleComp spec _) = liftM (OracleSpec.query t) from rfl, bind_pure]
  rw [hq]; exact OffZeroBound.query_bind ht fun _ => OffZeroBound.pure trivial

private theorem OffZeroBound.to_isQueryBoundP {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : spec.Domain → Bool} {post : α → Prop} {oa : OracleComp spec α} (h : OffZeroBound P post oa) :
    oa.IsQueryBoundP (fun x => P x = true) 0 := by
  induction h with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind ht _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [ht]), fun y => by simpa [ht] using ih y⟩

private theorem OffZeroBound.of_probComp {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {P : (unifSpec + spec₀).Domain → Bool} (hInl : ∀ u, P (.inl u) = false) (oa : ProbComp α) :
    OffZeroBound P (fun _ => True) (liftM oa : OracleComp (unifSpec + spec₀) α) := by
  induction oa using OracleComp.inductionOn with
  | pure a => change OffZeroBound P (fun _ => True) (Pure.pure a); exact OffZeroBound.pure trivial
  | query_bind t k ih =>
    change OffZeroBound P (fun _ => True)
      ((query (spec := unifSpec + spec₀) (.inl t)) >>= fun u => (liftM (k u) : OracleComp (unifSpec + spec₀) α))
    exact (OffZeroBound.query_false (hInl t)).bind fun u _ => ih u

private theorem off_sampleT_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {P : (unifSpec + tspec).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] : OffZeroBound P (fun _ => True) (sampleT (tspec := tspec) α) :=
  OffZeroBound.of_probComp hInl ($ᵗ α : ProbComp α)

private theorem off_lift_sampleT_zeroBound {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀} {HS : Type}
    (P : (unifSpec + tspec).Domain → Bool) (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] (Q : HS → Prop) (h : HS) (hQ : Q h) :
    OffZeroBound P (fun z => Q z.2) ((StateT.lift (sampleT (tspec := tspec) α)).run h) := by
  rw [StateT.run_lift]; exact (off_sampleT_zeroBound hInl α).bind fun _ _ => OffZeroBound.pure hQ

private theorem off_simulateQ_run_fuel {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (P : (unifSpec + spec₂).Domain → Bool) (Inv : ℕ → S → Prop)
    (impl : QueryImpl (unifSpec + spec₁) (StateT S (OracleComp (unifSpec + spec₂))))
    (hInl : ∀ (u : unifSpec.Domain) (st : S) (rem : ℕ),
      Inv rem st → OffZeroBound P (fun z => Inv rem z.2) ((impl (.inl u)).run st))
    (hInr : ∀ (qr : spec₁.Domain) (st : S) (rem : ℕ),
      Inv (rem + 1) st → OffZeroBound P (fun z => Inv rem z.2) ((impl (.inr qr)).run st)) :
    ∀ (rem : ℕ) (oa : OracleComp (unifSpec + spec₁) α)
      (_hq : oa.IsQueryBoundP (fun x => x.isRight = true) rem) (st : S),
      Inv rem st → OffZeroBound P (fun _ => True) ((simulateQ impl oa).run st) := by
  intro rem oa
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => intro _ st _; change OffZeroBound P (fun _ => True) (Pure.pure (a, st)); exact OffZeroBound.pure trivial
  | query_bind t k ih =>
    intro hq st hst; simp only [simulateQ_query_bind, StateT.run_bind]; rw [isQueryBoundP_query_bind_iff] at hq
    rcases t with u | qr
    · exact (hInl u st rem hst).bind fun z hz => ih z.1 rem (by simpa using hq.2 z.1) z.2 hz
    · rcases rem with _ | rem'
      · simp at hq
      · exact (hInr qr st rem' hst).bind fun z hz => ih z.1 rem' (by simpa using hq.2 z.1) z.2 hz

private structure InRangeH {T RSt K I E : Type}
    (q qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (h : FSMultiDFBucketState T RSt K I E) : Prop where
  pos_len : ∀ u, 1 ≤ u → (h.sessions u).length + rem ≤ q
  cache_lt : ∀ u Tc σc k sIdx,
    h.cache u = some (Tc, σc, k, some sIdx) → sIdx < ((qep + 2) - healEpoch tL) * q

private theorem InRangeH.mono {T RSt K I E : Type} {q qep rem₁ rem₂ : ℕ} {tL : Option ℕ} {par : Bool}
    {h : FSMultiDFBucketState T RSt K I E} (hle : rem₁ ≤ rem₂)
    (hH : InRangeH q qep tL par rem₂ h) : InRangeH q qep tL par rem₁ h :=
  ⟨fun u hu => by have := hH.pos_len u hu; omega, hH.cache_lt⟩

private def InRangeVP {Γ T RSt SS RS : Type} (M_sess : ℕ) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) : Prop :=
  (∀ sIdx, vp.vS = some (.inr sIdx) → sIdx < M_sess) ∧
  (∀ u sIdx, vp.vR u = some (.inr sIdx) → sIdx < M_sess)

private structure InRangeES {Γ T RSt SS RS M E K I : Type}
    (q qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiDFBucketState T RSt K I E)) : Prop where
  vp_ok : ∀ P, InRangeVP (((qep + 2) - healEpoch tL) * q) (es.g.st P)
  h_ok : InRangeH q qep tL par rem es.h

private theorem InRangeES.mono {Γ T RSt SS RS M E K I : Type}
    {q qep rem₁ rem₂ : ℕ} {tL : Option ℕ} {par : Bool}
    {es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiDFBucketState T RSt K I E)} (hle : rem₁ ≤ rem₂)
    (hes : InRangeES q qep tL par rem₂ es) : InRangeES q qep tL par rem₁ es :=
  ⟨hes.vp_ok, hes.h_ok.mono hle⟩

private theorem regSessMultiDFBucket_pos_lt {T RSt K I E : Type} [DecidableEq I]
    {q qep rem t0 : ℕ} {tL : Option ℕ} {par : Bool} (ik : I)
    {h : FSMultiDFBucketState T RSt K I E}
    (ht0 : 1 ≤ t0) (hcap : (!decide (qep + 1 < t0)) = true) (hbk : inStage2BucketGen 4 tL par t0 = true)
    (hH : InRangeH q qep tL par (rem + 1) h) :
    let (sIdx, h') := regSessMultiDFBucket (q + 1) tL t0 ik h
    sIdx < ((qep + 2) - healEpoch tL) * q ∧ InRangeH q qep tL par rem h' := by
  have hcap' : !(qep + 1 < t0) = true := by simpa using hcap
  have hlen : (h.sessions t0).length < q := by have := hH.pos_len t0 ht0; omega
  dsimp only [regSessMultiDFBucket]
  have hsub : (q + 1) - 1 = q := Nat.add_sub_cancel q 1
  rw [hsub]
  by_cases hmem : ik ∈ h.sessions t0
  · simp only [hmem, ↓reduceIte]
    have hidx : (h.sessions t0).idxOf ik < q := Nat.lt_trans (List.idxOf_lt_length_of_mem hmem) hlen
    exact ⟨bucketSlot_lt_mSess hcap' hbk hidx, hH.mono (Nat.le_succ rem)⟩
  · simp only [hmem, ↓reduceIte]
    refine ⟨bucketSlot_lt_mSess hcap' hbk hlen, ?_, hH.cache_lt⟩
    intro u hu
    by_cases hut : u = t0
    · subst hut
      simp only [Function.update_self, List.length_append, List.length_singleton]
      have := hH.pos_len u hu; omega
    · simpa only [Function.update_of_ne hut] using (hH.mono (Nat.le_succ rem)).pos_len u hu

private theorem off_liftFSMultiDFBucket_lt {SS RS T M E RSt K I : Type}
    {M_sess sIdx : ℕ} (hlt : sIdx < M_sess)
    (q_fs : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    {Q : FSMultiDFBucketState T RSt K I E → Prop}
    (h : FSMultiDFBucketState T RSt K I E) (hQ : Q h) :
    OffZeroBound (sessOffRange M_sess) (fun z => Q z.2)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E) sIdx
        (query (spec := _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E) q_fs)).run h) := by
  have hfalse : sessOffRange M_sess (.inr ⟨sIdx, q_fs⟩) = false := by
    simp [sessOffRange]; omega
  unfold liftFSMultiDFBucket
  simp only [StateT.run_lift]
  change OffZeroBound (sessOffRange M_sess) (fun z => Q z.2)
    ((query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q_fs⟩)) >>= fun y => pure (y, h))
  exact (OffZeroBound.query_false hfalse).bind fun _ _ => OffZeroBound.pure hQ

private theorem lookupMultiDFBucketF_inRange {SS RS T M E RSt K I : Type}
    [DecidableEq I] [SampleableType K]
    {M_sess q qep rem t0 : ℕ} {tL : Option ℕ} {par : Bool} (ik : I)
    (h : FSMultiDFBucketState T RSt K I E) (hH : InRangeH q qep tL par rem h) :
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧ z.2.sessions = h.sessions)
      ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) := by
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases (h.fTable t0).lookup ik with _ | k
  · simp only [StateT.run_bind]
    refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) K
      (fun h' => InRangeH q qep tL par rem h' ∧ h'.sessions = h.sessions) h ⟨hH, rfl⟩).bind
      fun ⟨k', h1⟩ ⟨hH1, hs1⟩ => ?_
    simp only [StateT.run_modify, StateT.run_pure, pure_bind]
    exact OffZeroBound.pure ⟨⟨hH1.pos_len, hH1.cache_lt⟩, hs1⟩
  · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hH, rfl⟩

private theorem rootFSMultiDFBucketPaper_inRange {KR RSt I K SS RS T M E : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) {M_sess q qep rem t0 : ℕ} {tL : Option ℕ} {par : Bool}
    (pl : Bool) (ik0 : I) (σ0 : RSt)
    (h : FSMultiDFBucketState T RSt K I E) (hH : InRangeH q qep tL par rem h) :
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧ z.2.sessions = h.sessions ∧
        (z.1.2.2.isSome = true → (!decide (qep + 1 < t0)) = true ∧ inStage2BucketGen 4 tL par t0 = true))
      ((rootFSMultiDFBucketPaper (SS := SS) (RS := RS) (M := M) prng 4 qep tL par t0 pl ik0 σ0).run h) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure]
    apply OffZeroBound.pure; exact ⟨hH, rfl, by simp⟩
  · have hcap : (!decide (qep + 1 < t0)) = true := by
      cases hlt : decide (qep + 1 < t0)
      · rfl
      · exfalso; simp [hlt] at h1
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : inStage2BucketGen 4 tL par t0 = true
    · simp only [h2, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind]
        refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) I
          (fun h' => InRangeH q qep tL par rem h' ∧ h'.sessions = h.sessions) h ⟨hH, rfl⟩).bind
          fun ⟨ir, h_1⟩ ⟨hH1, hs1⟩ => ?_
        refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) K
          (fun h' => InRangeH q qep tL par rem h' ∧ h'.sessions = h.sessions) h_1 ⟨hH1, hs1⟩).bind
          fun ⟨kS, h_2⟩ ⟨hH2, hs2⟩ => ?_
        simp only [StateT.run_pure]
        apply OffZeroBound.pure; exact ⟨hH2, hs2, fun _ => ⟨hcap, trivial⟩⟩
      · simp only [StateT.run_bind]
        refine (lookupMultiDFBucketF_inRange ik0 h hH).bind fun ⟨kL, h_1⟩ ⟨hH1, hs1⟩ => ?_
        simp only [StateT.run_pure]
        apply OffZeroBound.pure; exact ⟨hH1, hs1, fun _ => ⟨hcap, trivial⟩⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind]
        refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) I
          (fun h' => InRangeH q qep tL par rem h' ∧ h'.sessions = h.sessions) h ⟨hH, rfl⟩).bind
          fun ⟨ir, h_1⟩ ⟨hH1, hs1⟩ => ?_
        refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) K
          (fun h' => InRangeH q qep tL par rem h' ∧ h'.sessions = h.sessions) h_1 ⟨hH1, hs1⟩).bind
          fun ⟨kS, h_2⟩ ⟨hH2, hs2⟩ => ?_
        simp only [StateT.run_pure]
        apply OffZeroBound.pure; exact ⟨hH2, hs2, by simp⟩
      · simp only [StateT.run_pure]
        apply OffZeroBound.pure; exact ⟨hH, rfl, by simp⟩

private theorem startSend_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem t0 : ℕ} (ht0 : 1 ≤ t0)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
    (γ0 : Γ) (σ0 : RSt) (r0 : Option CCoins)
    (h : FSMultiDFBucketState T RSt K I E) (hH : InRangeH q qep tL par (rem + 1) h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧
        ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → ∀ sIdx, ssv = .inr sIdx → sIdx < M_sess)
      (((hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).startSend
        ctx P t0 γ0 σ0 r0).run h) := by
  intro M_sess
  have hMode : (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).startSend =
      (hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).startSend := by
    cases gMain <;> rfl
  rw [hMode]
  rcases r0 with _ | coins
  · dsimp only [hooksFSMultiDFBucketPaper]
    rw [StateT.run_bind]
    refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) CCoins
      (fun h' => InRangeH q qep tL par (rem + 1) h') h hH).bind fun ⟨coins, h1⟩ hH1 => ?_
    rw [StateT.run_bind]
    refine (rootFSMultiDFBucketPaper_inRange prng (postLeakDFBucket tL ctx)
      (cka.send γ0 coins).2.2 σ0 h1 hH1).bind fun ⟨⟨σ', kVal, optSid⟩, h2⟩ ⟨hH2, _, hopt⟩ => ?_
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
    rcases optSid with _ | ik
    · dsimp only [regSessOptMultiDFBucket]
      apply OffZeroBound.pure
      refine ⟨⟨(hH2.mono (Nat.le_succ rem)).pos_len, ?_⟩, ?_⟩
      · intro u Tc σc k sIdx hcu
        by_cases hut : u = t0
        · subst hut
          dsimp only at hcu
          simp [Function.update_self] at hcu
        · dsimp only at hcu
          rw [Function.update_of_ne hut] at hcu
          exact hH2.cache_lt u Tc σc k sIdx hcu
      · intro _ _ _ _ hEq _ hsIdx; simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, _, _, rfl⟩; cases hsIdx
    · obtain ⟨hcap, hbk⟩ := hopt rfl
      have hreg := regSessMultiDFBucket_pos_lt ik ht0 hcap hbk hH2
      rcases hres : regSessMultiDFBucket (q + 1) tL t0 ik h2 with ⟨sIdx0, h3⟩
      rw [hres] at hreg
      dsimp only [regSessOptMultiDFBucket]
      rw [hres]
      dsimp only
      apply OffZeroBound.pure
      refine ⟨⟨hreg.2.pos_len, ?_⟩, ?_⟩
      · intro u Tc σc k sIdx hcu
        by_cases hut : u = t0
        · subst hut
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hcu
          rcases hcu with ⟨_, _, _, rfl⟩; exact hreg.1
        · dsimp only at hcu
          rw [Function.update_of_ne hut] at hcu
          exact hreg.2.cache_lt u Tc σc k sIdx hcu
      · intro _ _ _ _ hEq sIdx hsIdx
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, _, _, rfl⟩
        cases hsIdx; exact hreg.1
  · dsimp only [hooksFSMultiDFBucketPaper]
    rw [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_bind]
    refine (rootFSMultiDFBucketPaper_inRange prng (postLeakDFBucket tL ctx)
      (cka.send γ0 coins).2.2 σ0 h hH).bind fun ⟨⟨σ', kVal, optSid⟩, h2⟩ ⟨hH2, _, hopt⟩ => ?_
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
    rcases optSid with _ | ik
    · dsimp only [regSessOptMultiDFBucket]
      apply OffZeroBound.pure
      refine ⟨⟨(hH2.mono (Nat.le_succ rem)).pos_len, ?_⟩, ?_⟩
      · intro u Tc σc k sIdx hcu
        by_cases hut : u = t0
        · subst hut
          dsimp only at hcu
          simp [Function.update_self] at hcu
        · dsimp only at hcu
          rw [Function.update_of_ne hut] at hcu
          exact hH2.cache_lt u Tc σc k sIdx hcu
      · intro _ _ _ _ hEq _ hsIdx; simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, _, _, rfl⟩; cases hsIdx
    · obtain ⟨hcap, hbk⟩ := hopt rfl
      have hreg := regSessMultiDFBucket_pos_lt ik ht0 hcap hbk hH2
      rcases hres : regSessMultiDFBucket (q + 1) tL t0 ik h2 with ⟨sIdx0, h3⟩
      rw [hres] at hreg
      dsimp only [regSessOptMultiDFBucket]
      rw [hres]
      dsimp only
      apply OffZeroBound.pure
      refine ⟨⟨hreg.2.pos_len, ?_⟩, ?_⟩
      · intro u Tc σc k sIdx hcu
        by_cases hut : u = t0
        · subst hut
          simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hcu
          rcases hcu with ⟨_, _, _, rfl⟩; exact hreg.1
        · dsimp only at hcu
          rw [Function.update_of_ne hut] at hcu
          exact hreg.2.cache_lt u Tc σc k sIdx hcu
      · intro _ _ _ _ hEq sIdx hsIdx
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨_, _, _, rfl⟩
        cases hsIdx; exact hreg.1

private theorem startRecv_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem t0 : ℕ} (ht0 : 1 ≤ t0)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
    (γ0 : Γ) (σ0 : RSt) (tn0 : T)
    (h : FSMultiDFBucketState T RSt K I E) (hH : InRangeH q qep tL par (rem + 1) h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧
        ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → ∀ sIdx, rsv = .inr sIdx → sIdx < M_sess)
      (((hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).startRecv
        ctx P t0 γ0 σ0 tn0).run h) := by
  intro M_sess
  have hmono := hH.mono (Nat.le_succ rem)
  cases gMain
  · -- gMain = false: hooksFSMultiDFBucketPaper.startRecv
    simp only [hooksFSMultiDFBucketPaperMode, Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hcache : h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
    · dsimp only
      by_cases hcond : (!(decide (qep + 1 < t0)) && inStage2BucketGen 4 tL par t0) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true] at hcond
        split_ifs
        · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
        · simp only [StateT.run_pure]
          apply OffZeroBound.pure
          exact ⟨hmono, fun _ _ _ hEq _ hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩; cases hs⟩
        · simp only [StateT.run_bind]
          refine (lookupMultiDFBucketF_inRange (cka.receive γ0 tn0).2 h hH).bind fun ⟨_, h1⟩ ⟨hH1, _⟩ => ?_
          simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
          have hreg := regSessMultiDFBucket_pos_lt (cka.receive γ0 tn0).2 ht0 hcond.1 hcond.2 hH1
          rcases hres : regSessMultiDFBucket (q + 1) tL t0 (cka.receive γ0 tn0).2 h1 with ⟨sIdx0, h2⟩
          rw [hres] at hreg
          apply OffZeroBound.pure
          refine ⟨hreg.2, fun _ _ _ hEq sIdx hs => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨_, _, rfl⟩; cases hs; exact hreg.1
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
    · by_cases heq : tCached = tn0
      · simp only [heq, ↓reduceIte, StateT.run_pure]
        rcases optIdx with _ | sIdx0
        · apply OffZeroBound.pure
          exact ⟨hmono, fun _ _ _ hEq _ hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩; cases hs⟩
        · have hlt := hH.cache_lt t0 tCached σc kVal sIdx0 hcache
          apply OffZeroBound.pure
          exact ⟨hmono, fun _ _ _ hEq sIdx hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩
            cases hs; exact hlt⟩
      · simp only [heq, ↓reduceIte]
        by_cases hcond : (!(decide (qep + 1 < t0)) && inStage2BucketGen 4 tL par t0) = true
        · simp only [hcond, ↓reduceIte]
          simp only [Bool.and_eq_true] at hcond
          split_ifs
          · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
          · simp only [StateT.run_pure]
            apply OffZeroBound.pure
            exact ⟨hmono, fun _ _ _ hEq _ hs => by
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩; cases hs⟩
          · simp only [StateT.run_bind]
            refine (lookupMultiDFBucketF_inRange (cka.receive γ0 tn0).2 h hH).bind fun ⟨_, h1⟩ ⟨hH1, _⟩ => ?_
            simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
            have hreg := regSessMultiDFBucket_pos_lt (cka.receive γ0 tn0).2 ht0 hcond.1 hcond.2 hH1
            rcases hres : regSessMultiDFBucket (q + 1) tL t0 (cka.receive γ0 tn0).2 h1 with ⟨sIdx0, h2⟩
            rw [hres] at hreg
            apply OffZeroBound.pure
            refine ⟨hreg.2, fun _ _ _ hEq sIdx hs => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨_, _, rfl⟩; cases hs; exact hreg.1
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
          apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
  · -- gMain = true
    simp only [hooksFSMultiDFBucketPaperMode, ↓reduceIte]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hcache : h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
    · split_ifs <;> simp only [StateT.run_pure] <;>
        (apply OffZeroBound.pure; exact ⟨hmono, by simp⟩)
    · by_cases heq : tCached = tn0
      · simp only [heq, ↓reduceIte, StateT.run_pure]
        rcases optIdx with _ | sIdx0
        · apply OffZeroBound.pure
          exact ⟨hmono, fun _ _ _ hEq _ hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩; cases hs⟩
        · have hlt := hH.cache_lt t0 tCached σc kVal sIdx0 hcache
          apply OffZeroBound.pure
          exact ⟨hmono, fun _ _ _ hEq sIdx hs => by
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq; rcases hEq with ⟨_, _, rfl⟩
            cases hs; exact hlt⟩
      · simp only [heq, ↓reduceIte]
        split_ifs <;> simp only [StateT.run_pure] <;>
          (apply OffZeroBound.pure; exact ⟨hmono, by simp⟩)

private theorem fsSend_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party) (t0 : ℕ)
    (ssv : SS ⊕ ℕ) (hdr : Header T) (m : M) (pair : Option (M × M))
    (h : FSMultiDFBucketState T RSt K I E)
    (hssv : ∀ sIdx, ssv = .inr sIdx → sIdx < ((qep + 2) - healEpoch tL) * q)
    (hH : InRangeH q qep tL par rem h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧
        ∀ vc, z.1 = some vc → ∀ sIdx, vc.1 = .inr sIdx → sIdx < M_sess)
      (((hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).fsSend
        ctx P t0 ssv hdr m pair).run h) := by
  intro M_sess
  dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]
  rcases ssv with ss | sIdx
  · simp only [StateT.run_pure]
    apply OffZeroBound.pure
    exact ⟨hH, fun vc hvc _ hs => by
      simp only [Option.some.injEq] at hvc; subst hvc; cases hs⟩
  · have hlt : sIdx < M_sess := hssv sIdx rfl
    have htail : ∀ (h0 : FSMultiDFBucketState T RSt K I E), InRangeH q qep tL par rem h0 →
        OffZeroBound (sessOffRange M_sess)
          (fun z => InRangeH q qep tL par rem z.2 ∧
            ∀ vc, z.1 = some vc → ∀ sIdx', vc.1 = .inr sIdx' → sIdx' < M_sess)
          ((do
            let e? ← match pair with
              | some (m₀, m₁) => liftFSMultiDFBucket sIdx (challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
              | none => liftFSMultiDFBucket sIdx (transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
            match e? with
            | none => return (none : Option ((SS ⊕ ℕ) × E))
            | some e =>
              modify fun (st : FSMultiDFBucketState T RSt K I E) =>
                let b := (st.book sIdx).getD {}
                let cnt' := b.fsCount + 1
                let b' : FSMultiBook T E := { b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans }
                { st with book := Function.update st.book sIdx (some b') }
              return some (.inr sIdx, e)).run h0) := by
      intro h0 hH0
      rcases pair with _ | ⟨m₀, m₁⟩ <;>
        simp only [StateT.run_bind, challengeQuery, transmitQuery] <;>
        (refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hlt _ h0 hH0).bind
           fun ⟨e?, h1⟩ hH1 => ?_;
         rcases e? with _ | e;
         · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
         · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
           apply OffZeroBound.pure
           exact ⟨⟨hH1.pos_len, hH1.cache_lt⟩, fun vc hvc sIdx' hs => by
             simp only [Option.some.injEq] at hvc; subst hvc; cases hs; exact hlt⟩)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_bind, corruptSenderQuery]
      refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hlt _ h hH).bind
        fun ⟨o, h1⟩ hH1 => ?_
      rcases o with _ | _
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]
        apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact htail _ ⟨hH1.pos_len, hH1.cache_lt⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact htail h hH

private theorem fsRecv_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party) (t0 : ℕ)
    (rsv : RS ⊕ ℕ) (hdr : Header T) (e : E)
    (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E)))
    (h : FSMultiDFBucketState T RSt K I E)
    (hrsv : ∀ sIdx, rsv = .inr sIdx → sIdx < ((qep + 2) - healEpoch tL) * q)
    (hH : InRangeH q qep tL par rem h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧
        ∀ vim, z.1 = some (some vim) → ∀ sIdx, vim.1 = .inr sIdx → sIdx < M_sess)
      (((hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).fsRecv
        ctx P t0 rsv hdr e rec).run h) := by
  intro M_sess
  dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]
  rcases rsv with rs | sIdx
  · simp only [StateT.run_pure]
    apply OffZeroBound.pure
    refine ⟨hH, fun vim hvim _ hs => ?_⟩
    rcases hrec : fs.receive rs hdr e with _ | o
    · simp [hrec] at hvim
    · simp only [hrec, Option.map_some, Option.some.injEq] at hvim; subst hvim; cases hs
  · have hlt : sIdx < M_sess := hrsv sIdx rfl
    have htail : ∀ (matched : Option (ℕ × Header T × E)) (h0 : FSMultiDFBucketState T RSt K I E),
        InRangeH q qep tL par rem h0 →
        OffZeroBound (sessOffRange M_sess)
          (fun (z : Option (Option ((RS ⊕ ℕ) × ℕ × M)) × FSMultiDFBucketState T RSt K I E) =>
            InRangeH q qep tL par rem z.2 ∧
              ∀ vim, z.1 = some (some vim) → ∀ sIdx', vim.1 = Sum.inr sIdx' → sIdx' < M_sess)
          ((do
            let res ← if matched.isSome then
                liftFSMultiDFBucket sIdx (deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
              else
                liftFSMultiDFBucket sIdx (injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
            match res with
            | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
            | some .rejected => return some none
            | some (.accepted i mo') =>
              let s1 ← get
              let bk1 := (s1.book sIdx).getD {}
              if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
                modify fun (st : FSMultiDFBucketState T RSt K I E) => { st with lfWin := true }
                return none
              else
                let drop := (matched.map (fun (x : ℕ × Header T × E) => x.1)).getD i
                modify fun (st : FSMultiDFBucketState T RSt K I E) =>
                  let b := (st.book sIdx).getD {}
                  let b' : FSMultiBook T E := { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
                  { st with book := Function.update st.book sIdx (some b') }
                match mo', rec with
                | some m, _ => return some (some (.inr sIdx, i, m))
                | none, some r => return some (some (.inr sIdx, i, r.msg))
                | none, none => return none).run h0) := by
      intro matched h0 hH0
      split_ifs <;>
        simp only [StateT.run_bind, deliverQuery, injectQuery] <;>
        (refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hlt _ h0 hH0).bind
           fun ⟨res, h1⟩ hH1 => ?_;
         rcases res with _ | (_ | ⟨i, mo'⟩);
         · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
         · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
         · simp only [StateT.run_bind, StateT.run_get, pure_bind]
           split_ifs
           · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
             apply OffZeroBound.pure; exact ⟨⟨hH1.pos_len, hH1.cache_lt⟩, by simp⟩
           · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
             rcases mo' with _ | m
             · rcases rec with _ | r
               · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨⟨hH1.pos_len, hH1.cache_lt⟩, by simp⟩
               · simp only [StateT.run_pure]
                 apply OffZeroBound.pure
                 exact ⟨⟨hH1.pos_len, hH1.cache_lt⟩, fun vim hvim _ hs => by
                   simp only [Option.some.injEq] at hvim; subst hvim; cases hs; exact hlt⟩
             · simp only [StateT.run_pure]
               apply OffZeroBound.pure
               exact ⟨⟨hH1.pos_len, hH1.cache_lt⟩, fun vim hvim _ hs => by
                 simp only [Option.some.injEq] at hvim; subst hvim; cases hs; exact hlt⟩)
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_bind, corruptSenderQuery]
      refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hlt _ h hH).bind fun ⟨o, h1⟩ hH1 => ?_
      rcases o with _ | _
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]
        apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact htail _ _ ⟨hH1.pos_len, hH1.cache_lt⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact htail _ h hH

private theorem reveal_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
    (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (h : FSMultiDFBucketState T RSt K I E)
    (hvp : InRangeVP (((qep + 2) - healEpoch tL) * q) vp)
    (hH : InRangeH q qep tL par (rem + 1) h) :
    OffZeroBound (sessOffRange (((qep + 2) - healEpoch tL) * q))
      (fun z => InRangeH q qep tL par rem z.2)
      (((hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la).reveal
        ctx P vp).run h) := by
  have hmono := hH.mono (Nat.le_succ rem)
  have hbase : OffZeroBound (sessOffRange (((qep + 2) - healEpoch tL) * q))
      (fun z => InRangeH q qep tL par rem z.2)
      (((hooksFSMultiDFBucketPaper (q + 1) cka prng fs 1 4 qep tL par la).reveal
        ctx P vp).run h) := by
    dsimp only [hooksFSMultiDFBucketPaper]
    rcases hvs : vp.vS with _ | (ss | sIdx)
    · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure hmono
    · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure hmono
    · have hlt : sIdx < ((qep + 2) - healEpoch tL) * q := hvp.1 sIdx hvs
      simp only [StateT.run_bind, corruptSenderQuery]
      refine (off_liftFSMultiDFBucket_lt (SS := SS) (RS := RS) (M := M) hlt _ h hmono).bind
        fun ⟨o, h1⟩ hH1 => ?_
      rcases o with _ | ss
      · simp only [StateT.run_pure, pure_bind]; exact OffZeroBound.pure hH1
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        split_ifs <;> simp only [StateT.run_pure] <;> exact OffZeroBound.pure ⟨hH1.pos_len, hH1.cache_lt⟩
  cases gMain
  · simp only [hooksFSMultiDFBucketPaperMode, Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · exact hbase
  · simp only [hooksFSMultiDFBucketPaperMode, ↓reduceIte]; exact hbase

private theorem vSend_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
    (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (m : M) (pair : Option (M × M)) (r0 : Option CCoins)
    (h : FSMultiDFBucketState T RSt K I E)
    (hvp : InRangeVP (((qep + 2) - healEpoch tL) * q) vp)
    (hH : InRangeH q qep tL par (rem + 1) h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par rem z.2 ∧
        ∀ vp' ct, z.1 = some (vp', ct) → InRangeVP M_sess vp')
      ((vSend (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la)
        ctx P vp m pair r0).run h) := by
  intro M_sess
  unfold vSend
  dsimp only
  by_cases hs : vp.id.sendsIn (vp.tcur + 1)
  · simp only [hs, ↓reduceIte, StateT.run_bind]
    refine (startSend_mode_inRange (Nat.succ_pos _) cka prng fs gMain tL par la ctx P vp.γ vp.root r0 h hH).bind
      fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
    rcases out with _ | ⟨γ', T', σ', ssv⟩
    · simp only [pure_bind, StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
    · simp only [pure_bind, StateT.run_bind]
      refine (fsSend_mode_inRange cka prng fs gMain tL par la ctx P (vp.tcur + 1) ssv
        (vp.tcur + 1, some T') m pair h1 (hout γ' T' σ' ssv rfl) hH1).bind fun ⟨res, h2⟩ ⟨hH2, hres⟩ => ?_
      rcases res with _ | ⟨ssv', ct⟩
      · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
      · simp only [StateT.run_pure]
        apply OffZeroBound.pure
        refine ⟨hH2, fun vp' _ hEq => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, _⟩
        exact ⟨fun sIdx hs => hres (ssv', ct) rfl sIdx (Option.some.inj hs), hvp.2⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rcases hvs : vp.vS with _ | ssv
    · dsimp only
      simp only [StateT.run_pure]
      apply OffZeroBound.pure
      refine ⟨hH.mono (Nat.le_succ rem), fun vp' _ hEq => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, _⟩; exact hvp
    · dsimp only
      simp only [StateT.run_bind]
      refine (fsSend_mode_inRange cka prng fs gMain tL par la ctx P vp.tcur ssv
        (vp.tcur, vp.curCkaMsg) m pair h (fun sIdx hs => hvp.1 sIdx (hvs.trans (congrArg some hs)))
        (hH.mono (Nat.le_succ rem))).bind fun ⟨res, h2⟩ ⟨hH2, hres⟩ => ?_
      rcases res with _ | ⟨ssv', ct⟩
      · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
      · simp only [StateT.run_pure]
        apply OffZeroBound.pure
        refine ⟨hH2, fun vp' _ hEq => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, _⟩
        exact ⟨fun sIdx hs => hres (ssv', ct) rfl sIdx (Option.some.inj hs), hvp.2⟩

private theorem vRecv_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
    (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (c : Header T × E)
    (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E)))
    (h : FSMultiDFBucketState T RSt K I E)
    (hvp : InRangeVP (((qep + 2) - healEpoch tL) * q) vp)
    (hH : InRangeH q qep tL par (rem + 1) h) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    OffZeroBound (sessOffRange M_sess)
      (fun (z : Option (Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × ℕ × ℕ × M)) ×
          FSMultiDFBucketState T RSt K I E) =>
        InRangeH q qep tL par rem z.2 ∧
          ∀ vp' t' i' m', z.1 = some (some (vp', t', i', m')) → InRangeVP M_sess vp')
      ((vRecv (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la)
        ctx P vp c rec).run h) := by
  intro M_sess
  have hmono := hH.mono (Nat.le_succ rem)
  unfold vRecv
  dsimp only
  by_cases hg : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : c.1.1 = vp.tcur + 1
    · simp only [ht, ↓reduceIte]
      rcases c.1.2 with _ | Tn
      · simp only [pure_bind, StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
      · simp only [StateT.run_bind]
        refine (startRecv_mode_inRange (by omega) cka prng fs gMain tL par la ctx P vp.γ vp.root Tn h hH).bind
          fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
        rcases out with _ | (_ | ⟨γ', σ', rsv⟩)
        · simp only [pure_bind, StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
        · simp only [pure_bind, StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH1, by simp⟩
        · simp only [pure_bind, Function.update_self, StateT.run_bind]
          refine (fsRecv_mode_inRange cka prng fs gMain tL par la ctx P (vp.tcur + 1) rsv
            c.1 c.2 rec h1 (hout γ' σ' rsv rfl) hH1).bind fun ⟨res, h2⟩ ⟨hH2, hres⟩ => ?_
          rcases res with _ | (_ | ⟨rsv', i', m'⟩)
          · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
          · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
          · simp only [StateT.run_pure]
            apply OffZeroBound.pure
            refine ⟨hH2, fun vp' _ _ _ hEq => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, _, _, _⟩
            refine ⟨hvp.1, fun u sIdx hu => ?_⟩
            by_cases huc : u = vp.tcur + 1
            · subst huc
              simp only [Function.update_self, Option.some.injEq] at hu
              exact hres (rsv', i', m') rfl sIdx hu
            · dsimp only at hu
              simp only [Function.update_of_ne huc] at hu
              exact hvp.2 u sIdx hu
    · simp only [ht, ↓reduceIte, pure_bind]
      rcases hvr : vp.vR c.1.1 with _ | rsv
      · dsimp only; simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hmono, by simp⟩
      · dsimp only; simp only [StateT.run_bind]
        refine (fsRecv_mode_inRange cka prng fs gMain tL par la ctx P c.1.1 rsv c.1 c.2 rec h
          (fun sIdx hs => hvp.2 c.1.1 sIdx (hvr.trans (congrArg some hs))) hmono).bind
          fun ⟨res, h2⟩ ⟨hH2, hres⟩ => ?_
        rcases res with _ | (_ | ⟨rsv', i', m'⟩)
        · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
        · simp only [StateT.run_pure]; apply OffZeroBound.pure; exact ⟨hH2, by simp⟩
        · simp only [StateT.run_pure]
          apply OffZeroBound.pure
          refine ⟨hH2, fun vp' _ _ _ hEq => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, _, _, _⟩
          refine ⟨hvp.1, fun u sIdx hu => ?_⟩
          by_cases huc : u = c.1.1
          · subst huc
            simp only [Function.update_self, Option.some.injEq] at hu
            exact hres (rsv', i', m') rfl sIdx hu
          · dsimp only at hu
            simp only [Function.update_of_ne huc] at hu
            exact hvp.2 u sIdx hu

private theorem inRangeVP_update {Γ T RSt SS RS : Type} {M_sess : ℕ}
    {st : Party → VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hst : ∀ Q, InRangeVP M_sess (st Q))
    (P : Party) {vp' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} (hvp' : InRangeVP M_sess vp') :
    ∀ Q, InRangeVP M_sess (Function.update st P vp' Q) := by
  intro Q
  by_cases hQP : Q = P
  · subst hQP; simpa only [Function.update_self] using hvp'
  · simpa only [Function.update_of_ne hQP] using hst Q

private theorem epMgmt_st_eq {St Msg C : Type} {g s₁ : GameState St Msg C}
    {Δ qep : ℕ} {P : Party} {bad : Bool} (h : g.epMgmt Δ qep P bad = some s₁) : s₁.st = g.st := by
  unfold GameState.epMgmt at h
  split at h
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; dsimp only; split <;> rfl
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h; subst h; rfl

private theorem implEDFPaperBucketRaw_mode_inRange {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q qep rem : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool)
    (qdf : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiDFBucketState T RSt K I E))
    (hes : InRangeES q qep tL par (rem + 1) es) :
    OffZeroBound (sessOffRange (((qep + 2) - healEpoch tL) * q))
      (fun z => InRangeES q qep tL par rem z.2)
      ((implEDFPaperBucketRaw
        (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la)
        3 qep fs.maxSkip (bucketAuthCfgGen 4 tL par) (.inr qdf)).run es) := by
  have hmono := hes.mono (Nat.le_succ rem)
  have hcommit : ∀ (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E) (P : Party)
      (old new : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (pos : Pos)
      (es0 : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiDFBucketState T RSt K I E)),
      (∀ Q, InRangeVP (((qep + 2) - healEpoch tL) * q) (s.st Q)) →
      InRangeVP (((qep + 2) - healEpoch tL) * q) new →
      InRangeES q qep tL par rem es0 →
      OffZeroBound (sessOffRange (((qep + 2) - healEpoch tL) * q))
        (fun z => InRangeES q qep tL par rem z.2 ∧
          ∀ s₁, z.1 = some s₁ → ∀ Q, InRangeVP (((qep + 2) - healEpoch tL) * q) (s₁.st Q))
        ((commitE (hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la)
          s P old new pos).run es0) := by
    intro s P old new pos es0 hs_vp hnew hes0
    unfold commitE abortE
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]
    simp only [StateT.run_bind, liftH_run_eq, StateT.run_pure, pure_bind]
    apply OffZeroBound.pure
    refine ⟨hes0, fun s₁ hs₁ => ?_⟩
    simp only [Option.some.injEq] at hs₁; subst hs₁
    have hacc : (s.accept P new pos).st = Function.update s.st P new := rfl
    simpa only [hacc] using inRangeVP_update (inRangeVP_update hs_vp P hnew) P hnew
  rcases qdf with ((((⟨P, m, r0⟩ | ⟨P, m₀, m₁, r0⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · -- transmitEBucket
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · rcases hep : es.g.epMgmt 3 qep P r0.isSome with _ | s₁
      · dsimp only; simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · dsimp only
        have hs₁_st := epMgmt_st_eq hep
        have hs₁_vp : ∀ Q, InRangeVP (((qep + 2) - healEpoch tL) * q) (s₁.st Q) :=
          fun Q => hs₁_st ▸ hes.vp_ok Q
        unfold abortE
        simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
        refine (vSend_mode_inRange cka prng fs gMain tL par la s₁ P (s₁.st P) m none r0 es.h
          (hs₁_vp P) hes.h_ok).bind fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
        rcases out with _ | ⟨vp', ct⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          have hrec_st : ∀ ic, (s₁.record 3 P vp' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩ ic).st =
              Function.update s₁.st P vp' := fun _ => rfl
          exact OffZeroBound.pure ⟨by simpa only [hrec_st] using inRangeVP_update hs₁_vp P (hout vp' ct rfl), hH1⟩
  · -- challEBucket
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      challEBucket, StateT.run_pure]
    exact OffZeroBound.pure hmono
  · -- deliverE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · rcases htr : es.g.inTransit P.other c with _ | r
      · dsimp only; simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · dsimp only
        unfold abortE
        simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
        refine (vRecv_mode_inRange cka prng fs gMain tL par la es.g P (es.g.st P) c (some r) es.h
          (hes.vp_ok P) hes.h_ok).bind fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
        rcases out with _ | (_ | ⟨vp', t', i', m'⟩)
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
        · split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
            exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
        · simp only [StateT.run_bind]
          refine (hcommit es.g P (es.g.st P) vp' r.pos { es with h := h1 } hes.vp_ok
            (hout vp' t' i' m' rfl) ⟨hes.vp_ok, hH1⟩).bind fun ⟨cOut, es2⟩ ⟨hes2, hcOut⟩ => ?_
          rcases cOut with _ | s₁
          · simp only [StateT.run_pure]; exact OffZeroBound.pure hes2
          · split_ifs <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
              exact OffZeroBound.pure ⟨hcOut s₁ rfl, hes2.h_ok⟩
  · -- injectE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · unfold abortE
      simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
      refine (vRecv_mode_inRange cka prng fs gMain tL par la es.g P (es.g.st P) c none es.h
        (hes.vp_ok P) hes.h_ok).bind fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
      rcases out with _ | (_ | ⟨vp', t', i', m'⟩)
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
      · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
      · dsimp only
        split_ifs with hcap htriv hinj
        · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
        · simp only [StateT.run_bind]
          refine (hcommit es.g P (es.g.st P) vp' ⟨P.other, t', i'⟩ { es with h := h1 } hes.vp_ok
            (hout vp' t' i' m' rfl) ⟨hes.vp_ok, hH1⟩).bind fun ⟨cOut, es2⟩ ⟨hes2, hcOut⟩ => ?_
          rcases cOut with _ | s₁
          · simp only [StateT.run_pure]; exact OffZeroBound.pure hes2
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure ⟨hcOut s₁ rfl, hes2.h_ok⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
        · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
  · -- corrEPaperBucket
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · unfold abortE
      simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
      refine (reveal_mode_inRange cka prng fs gMain tL par la es.g P (es.g.st P) es.h
        (hes.vp_ok P) hes.h_ok).bind fun ⟨out, h1⟩ hH1 => ?_
      rcases out with _ | stP
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
  · -- deliverForgeE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
      deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · rcases htr : es.g.inTransit P.other c with _ | r
      · dsimp only; simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · dsimp only
        split_ifs
        · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
        · unfold abortE
          simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
          refine (vRecv_mode_inRange cka prng fs gMain tL par la es.g P (es.g.st P) c' none es.h
            (hes.vp_ok P) hes.h_ok).bind fun ⟨out, h1⟩ ⟨hH1, hout⟩ => ?_
          rcases out with _ | (_ | ⟨vp', t', i', m'⟩)
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
          · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
          · dsimp only
            split_ifs with hcap htriv hinj
            · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
            · simp only [StateT.run_bind]
              refine (hcommit es.g P (es.g.st P) vp' ⟨P.other, t', i'⟩ { es with h := h1 } hes.vp_ok
                (hout vp' t' i' m' rfl) ⟨hes.vp_ok, hH1⟩).bind fun ⟨cOut, es2⟩ ⟨hes2, hcOut⟩ => ?_
              rcases cOut with _ | s₁
              · simp only [StateT.run_pure]; exact OffZeroBound.pure hes2
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
                exact OffZeroBound.pure ⟨hcOut s₁ rfl, hes2.h_ok⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
              exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩
            · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.vp_ok, hH1⟩

private theorem redFSAuthDFPaperMultiBucketMode_sessOffRange_zero_gen
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hqpos : 0 < q)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam 1 4 qep gMain la tL par A).IsQueryBoundP
      (fun t => sessOffRange (((qep + 2) - healEpoch tL) * q) t = true) 0 := by
  let M_sess := ((qep + 2) - healEpoch tL) * q
  suffices h : OffZeroBound (sessOffRange M_sess) (fun _ => True)
      (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam 1 4 qep gMain la tL par A) from
    h.to_isQueryBoundP
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := by
    unfold MakesAtMostQueriesDF at hq
    convert hq using 1; funext x; rcases x with _ | _ <;> rfl
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode
    implEDFPaperBucketMode
  rw [bind_assoc]
  have hinit0 : InRangeH q qep tL par q ({} : FSMultiDFBucketState T RSt K I E) :=
    ⟨fun u _ => by simp, fun _ _ _ _ _ hc => by cases hc⟩
  have hinit : OffZeroBound (sessOffRange M_sess)
      (fun z => InRangeH q qep tL par q z.2 ∧
        ∀ vA vB, z.1 = some (vA, vB) → InRangeVP M_sess vA ∧ InRangeVP M_sess vB)
      ((initFSMultiDFBucketPaper (q + 1) cka prng fs lam 4 qep tL par).run {}) := by
    unfold initFSMultiDFBucketPaper
    simp only [StateT.run_bind]
    refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) KR
      (fun h' => InRangeH q qep tL par q h' ∧ h'.sessions = ({} : FSMultiDFBucketState T RSt K I E).sessions)
      {} ⟨hinit0, rfl⟩).bind fun ⟨kr, h1⟩ ⟨hH1, hs1⟩ => ?_
    refine (off_lift_sampleT_zeroBound (sessOffRange M_sess) (fun _ => rfl) KC
      (fun h' => InRangeH q qep tL par q h' ∧ h'.sessions = h1.sessions)
      h1 ⟨hH1, rfl⟩).bind fun ⟨kc, h2⟩ ⟨hH2, hs2⟩ => ?_
    refine (rootFSMultiDFBucketPaper_inRange prng false lam (prng.init kr) h2 hH2).bind
      fun ⟨⟨σ, kVal, optSid⟩, h3⟩ ⟨hH3, hs3, hopt⟩ => ?_
    have hs30 : h3.sessions 0 = [] := by
      have h0s : ({} : FSMultiDFBucketState T RSt K I E).sessions 0 = [] := rfl
      rw [← h0s, ← hs1, ← hs2, ← hs3]
    dsimp only [MonadStateOf.get, StateT.get, MonadStateOf.set, StateT.set]
    simp only [StateT.run_get, StateT.run_pure, pure_bind]
    rcases optSid with _ | ik
    · dsimp only [regSessOptMultiDFBucket]
      apply OffZeroBound.pure
      refine ⟨hH3, fun vA vB hv => ?_⟩
      simp only [Option.some.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
      refine ⟨⟨by simp, fun u sIdx hu => ?_⟩, ⟨by simp, fun u sIdx hu => ?_⟩⟩
      · by_cases hu0 : u = 0 <;> simp [hu0] at hu
      · by_cases hu0 : u = 0 <;> simp at hu
    · obtain ⟨_, hbk⟩ := hopt rfl
      have hcap' : !(qep + 1 < 0) = true := by simp
      dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
      have hsub : (q + 1) - 1 = q := Nat.add_sub_cancel q 1
      rw [hsub]
      simp only [hs30, List.not_mem_nil, ↓reduceIte, List.nil_append, List.length_nil]
      have hsIdx_lt : q * (0 - healEpoch tL) + 0 < M_sess :=
        bucketSlot_lt_mSess hcap' hbk hqpos
      apply OffZeroBound.pure
      refine ⟨⟨fun u hu => ?_, hH3.cache_lt⟩, fun vA vB hv => ?_⟩
      · have hu0 : u ≠ 0 := by omega
        simpa only [Function.update_of_ne hu0] using hH3.pos_len u hu
      · simp only [Option.some.injEq] at hv; rcases hv with ⟨rfl, rfl⟩
        refine ⟨⟨?_, fun u sIdx hu => ?_⟩, ⟨?_, fun u sIdx hu => ?_⟩⟩
        · intro sIdx hs
          simp only [reduceCtorEq] at hs
        · by_cases hu0 : u = 0
          · subst hu0
            simp only [↓reduceIte, Option.some.injEq, Sum.inr.injEq] at hu
            try (subst hu; exact hsIdx_lt)
          · simp [hu0] at hu
        · intro sIdx hs
          simp only [Option.some.injEq, Sum.inr.injEq] at hs
          try (subst hs; exact hsIdx_lt)
        · by_cases hu0 : u = 0
          · subst hu0
            simp only [reduceCtorEq] at hu
          · simp at hu
  refine hinit.bind fun ⟨vs, h⟩ ⟨hH, hvs⟩ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind]; exact OffZeroBound.pure trivial
  · simp only [bind_assoc]
    obtain ⟨hvA, hvB⟩ := hvs vA vB rfl
    let es₀ : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
        (FSMultiDFBucketState T RSt K I E) :=
      { g := { st := (fun P => match P with | .A => vA | .B => vB), b := false }, h := h }
    have hes₀ : InRangeES q qep tL par q es₀ :=
      ⟨fun P => by cases P with | A => exact hvA | B => exact hvB, hH⟩
    let hk := hooksFSMultiDFBucketPaperMode (q + 1) cka prng fs 1 4 qep gMain tL par la
    let rawImpl := implEDFPaperBucketRaw hk 3 qep fs.maxSkip (bucketAuthCfgGen 4 tL par)
    let impl := withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur) rawImpl
    have hWithInl : ∀ (u : unifSpec.Domain) st rem,
        InRangeES q qep tL par rem st.1 →
        OffZeroBound (sessOffRange M_sess) (fun z => InRangeES q qep tL par rem z.2.1)
          ((impl (.inl u)).run st) := by
      intro u ⟨es, we⟩ rem hes
      cases gMain
      · simp only [impl, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
          rawImpl, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind]
        exact (OffZeroBound.query_false (by simp [sessOffRange])).bind fun _ _ =>
          OffZeroBound.pure hes
      · simp only [impl, withWinEpDFMode, ↓reduceIte, withWinEpDF,
          rawImpl, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind]
        exact (OffZeroBound.query_false (by simp [sessOffRange])).bind fun _ _ =>
          OffZeroBound.pure hes
    have hWithInr : ∀ qr st rem,
        InRangeES q qep tL par (rem + 1) st.1 →
        OffZeroBound (sessOffRange M_sess) (fun z => InRangeES q qep tL par rem z.2.1)
          ((impl (.inr qr)).run st) := by
      intro qr ⟨es, we⟩ rem hes
      cases gMain
      · simp only [impl, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
          StateT.run_mk]
        exact (implEDFPaperBucketRaw_mode_inRange cka prng fs false tL par la qr es hes).bind
          fun ⟨_, es'⟩ hes' => OffZeroBound.pure hes'
      · simp only [impl, withWinEpDFMode, ↓reduceIte, withWinEpDF,
          StateT.run_mk]
        exact (implEDFPaperBucketRaw_mode_inRange cka prng fs true tL par la qr es hes).bind
          fun ⟨_, es'⟩ hes' => OffZeroBound.pure hes'
    refine (off_simulateQ_run_fuel (sessOffRange M_sess)
      (fun rem st => InRangeES q qep tL par rem st.1) impl hWithInl hWithInr
      q A hq' (es₀, none) hes₀).bind fun _ _ => ?_
    simp only [pure_bind]; exact OffZeroBound.pure trivial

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

private def lookupSlotBucketAt {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) (tL : Option ℕ) (t0 : ℕ) (ik : I) :
    _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalSlotBucketState T Sig K I) K := do
  let st ← get
  match (st.fTable t0).lookup ik with
  | some k => return k
  | none =>
    let kDrawn ← StateT.lift (_root_.CryptoGames.SM.Construction.sampleT K)
    let sIdx := q * (t0 - healEpoch tL) + (st.sessions t0).length
    let kUse := if sIdx < m then ks sIdx else kDrawn
    modify fun s =>
      { s with
        fTable := Function.update s.fTable t0 ((ik, kUse) :: s.fTable t0)
        sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }
    return kUse

private def rootSlotBucketAt {KR Sig I K T : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K) (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) :
    _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalSlotBucketState T Sig K I) (Sig × K) := do
  let tH := healEpoch tL
  let pIk := prng.up σ0 ik0
  if pl || qep + 1 < t0 then
    return (pIk.1, pIk.2)
  else if tL.isSome && t0 = tH then
    let ir ← StateT.lift (_root_.CryptoGames.SM.Construction.sampleT I)
    let kSample ← StateT.lift (_root_.CryptoGames.SM.Construction.sampleT K)
    return ((prng.up σ0 ir).1, kSample)
  else if inStage2BucketGen 4 tL par t0 then
    let kLookup ← lookupSlotBucketAt q m ks tL t0 ik0
    return (pIk.1, kLookup)
  else
    return (pIk.1, pIk.2)

private def hooksSlotBucketOptAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalSlotBucketState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig SS RS where
  startSend ctx _ t0 γ0 σ0 r0 := do
    let tH := healEpoch tL
    let pl := postLeak tL ctx
    let h0 ← get
    if pl && h0.lc.isNone && tH < t0 then
      modify fun s => { s with lc := some (t0 - 1) }
    let coins ← match r0 with
      | some c => pure c
      | none => StateT.lift (_root_.CryptoGames.SM.Construction.sampleT CCoins)
    let c := cka.send γ0 coins
    let (σ', kVal) ← rootSlotBucketAt q m ks prng qep tL par t0 pl c.2.2 σ0
    modify fun s => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
    return some (c.1, c.2.1, σ', fs.initSender kVal)
  startRecv ctx _ t0 γ0 σ0 tn0 := do
    let tH := healEpoch tL
    let pl := postLeak tL ctx
    let honest := match (← get).cache t0 with
      | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
      | none => none
    match honest with
    | some (σc, kVal) =>
      return some (some ((cka.receive γ0 tn0).1, σc, fs.initReceiver kVal))
    | none =>
      if mode == some true then
        if !(qep + 1 < t0) && inStage2BucketGen 4 tL par t0 &&
            (tL.isSome && decide (t0 = tH)) then
          return none
        else
          return some none
      else if !(qep + 1 < t0) && inStage2Bucket 1 tL par t0 then
        if tL.isSome && t0 = tH then
          return none
        else if pl then
          let kk := cka.receive γ0 tn0
          let p := prng.up σ0 kk.2
          return some (some (kk.1, p.1, fs.initReceiver p.2))
        else
          let kk := cka.receive γ0 tn0
          let k' ← lookupSlotBucketAt q m ks tL t0 kk.2
          return some (some (kk.1, (prng.up σ0 kk.2).1, fs.initReceiver k'))
      else
        return some none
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
      if !pl && h0.lc.isNone && !(e < tH) then
        modify fun s => { s with lc := some e }
      return some (realParty vp vp.γ vp.root vp.vS vp.vR)

private def initSlotBucketAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K]
    (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      (LocalSlotBucketState T Sig K I)
      (Option (VP Γ T Sig SS RS × VP Γ T Sig SS RS)) := do
  let kr ← StateT.lift (_root_.CryptoGames.SM.Construction.sampleT KR)
  let kc ← StateT.lift (_root_.CryptoGames.SM.Construction.sampleT KC)
  let (σ, kVal) ← rootSlotBucketAt q m ks prng qep tL par 0 false lam (prng.init kr)
  return some (mkParties (cka.initA kc) (cka.initB kc) σ
    (fs.initSender kVal) (fs.initReceiver kVal))

private def localSlotBucketOptAt {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool :=
  bucketRawOut 3 tL <$>
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (engRunDFPaperBucketMode (hooksSlotBucketOptAt mode q m ks cka prng fs qep tL par)
        3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket
        (initSlotBucketAt q m ks cka prng fs lam qep tL par) {} false A)

private theorem lookupSlotBucketAt_zero_map {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q : ℕ) (ks : ℕ → K) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (s : LocalSlotBucketState T Sig K I) :
    Prod.map id toLocalBucketState <$> (lookupSlotBucketAt q 0 ks tL t0 ik).run s =
      (lookupLocalBucketF t0 ik).run (toLocalBucketState s) := by
  unfold lookupSlotBucketAt lookupLocalBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind, toLocalBucketState]
  rcases hlk : (s.fTable t0).lookup ik with _ | k
  · simp [StateT.run_lift, StateT.run_modify, Prod.map, toLocalBucketState]
  · simp [StateT.run_pure, Prod.map, toLocalBucketState]

private theorem rootSlotBucketAt_zero_map {KR Sig I K T : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (q : ℕ) (ks : ℕ → K) (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : Sig) (s : LocalSlotBucketState T Sig K I) :
    Prod.map id toLocalBucketState <$>
        (rootSlotBucketAt q 0 ks prng qep tL par t0 pl ik0 σ0).run s =
      (rootLocalBucket prng 4 qep tL par t0 pl ik0 σ0).run (toLocalBucketState s) := by
  unfold rootSlotBucketAt rootLocalBucket
  dsimp only
  have hbg : inStage2BucketGen 4 tL par t0 =
      _root_.CryptoGames.SM.Construction.DeliverForge.inStage2BucketGen 4 tL par t0 := rfl
  rw [hbg]
  split_ifs
  · simp [StateT.run_pure, Prod.map]
  · simp [StateT.run_bind, StateT.run_lift, map_bind, Prod.map]
  · simp only [StateT.run_bind, StateT.run_pure, map_bind]
    rw [← lookupSlotBucketAt_zero_map q ks tL t0 ik0 s, bind_map_left]
    simp [Prod.map]
  · simp [StateT.run_pure, Prod.map]


private def mapEStateH {VPt M C HS₁ HS₂ : Type} (f : HS₁ → HS₂)
    (es : EState VPt M C HS₁) : EState VPt M C HS₂ :=
  { g := es.g, h := f es.h, abort := es.abort }

private structure HooksMapStep
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ : Type}
    (Inv : ℕ → HS₁ → Prop) (f : HS₁ → HS₂)
    (hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS) :
    Prop where
  mono : ∀ rem s, Inv (rem + 1) s → Inv rem s
  startSend_eq : ∀ rem ctx P t0 γ0 σ0 r0 s, 1 ≤ t0 → Inv (rem + 1) s →
    Prod.map id f <$> (hk₁.startSend ctx P t0 γ0 σ0 r0).run s =
      (hk₂.startSend ctx P t0 γ0 σ0 r0).run (f s) ∧
    ∀ z ∈ support ((hk₁.startSend ctx P t0 γ0 σ0 r0).run s), Inv rem z.2
  startRecv_eq : ∀ rem ctx P t0 γ0 σ0 tn0 s, 1 ≤ t0 → Inv (rem + 1) s →
    Prod.map id f <$> (hk₁.startRecv ctx P t0 γ0 σ0 tn0).run s =
      (hk₂.startRecv ctx P t0 γ0 σ0 tn0).run (f s) ∧
    ∀ z ∈ support ((hk₁.startRecv ctx P t0 γ0 σ0 tn0).run s), Inv rem z.2
  fsSend_pure : ∀ ctx P t0 ss h m r,
    ∃ res, hk₁.fsSend ctx P t0 ss h m r = pure res ∧ hk₂.fsSend ctx P t0 ss h m r = pure res
  fsRecv_pure : ∀ ctx P t0 rs h e rec,
    ∃ res, hk₁.fsRecv ctx P t0 rs h e rec = pure res ∧ hk₂.fsRecv ctx P t0 rs h e rec = pure res
  commit_pure : ∀ ctx P old new,
    ∃ res, hk₁.commit ctx P old new = pure res ∧ hk₂.commit ctx P old new = pure res
  reveal_eq : ∀ rem ctx P vp s, Inv (rem + 1) s →
    Prod.map id f <$> (hk₁.reveal ctx P vp).run s = (hk₂.reveal ctx P vp).run (f s) ∧
    ∀ z ∈ support ((hk₁.reveal ctx P vp).run s), Inv rem z.2

private theorem vSend_map_step
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ : Type} [Inhabited E]
    {Inv : ℕ → HS₁ → Prop} {f : HS₁ → HS₂}
    {hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (hH : HooksMapStep Inv f hk₁ hk₂)
    (rem : ℕ) (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (m_msg : M) (pair : Option (M × M)) (r : Option CCoins) (s : HS₁)
    (hInv : Inv (rem + 1) s) :
    Prod.map id f <$> (vSend hk₁ ctx P vp m_msg pair r).run s =
      (vSend hk₂ ctx P vp m_msg pair r).run (f s) ∧
    ∀ z ∈ support ((vSend hk₁ ctx P vp m_msg pair r).run s), Inv rem z.2 := by
  unfold vSend
  dsimp only
  by_cases hs : vp.id.sendsIn (vp.tcur + 1)
  · obtain ⟨heq, hsupp⟩ := hH.startSend_eq rem ctx P (vp.tcur + 1) vp.γ vp.root r s (by omega) hInv
    refine ⟨?_, ?_⟩
    · simp only [hs, ↓reduceIte, StateT.run_bind, pure_bind, map_bind,
        ← heq, bind_map_left]
      refine bind_congr fun ⟨out, s1⟩ => ?_
      dsimp only [Prod.map, id_eq]
      rcases out with _ | ⟨γ', T', σ', ss⟩
      · simp [StateT.run_pure, Prod.map]
      · dsimp only
        obtain ⟨res, hr1, hr2⟩ := hH.fsSend_pure ctx P (vp.tcur + 1) ss (vp.tcur + 1, some T') m_msg pair
        rw [hr1, hr2]
        rcases res with _ | ⟨ss', e⟩ <;> simp [StateT.run_pure, pure_bind, Prod.map]
    · intro z hz
      simp only [hs, ↓reduceIte, StateT.run_bind, pure_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨out, s1⟩, hm1, hz2⟩ := hz
      have hInv1 := hsupp (out, s1) hm1
      rcases out with _ | ⟨γ', T', σ', ss⟩
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
        subst hz2; exact hInv1
      · dsimp only at hz2
        obtain ⟨res, hr1, _⟩ := hH.fsSend_pure ctx P (vp.tcur + 1) ss (vp.tcur + 1, some T') m_msg pair
        rw [hr1] at hz2
        rcases res with _ | ⟨ss', e⟩ <;>
          (simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz2;
           subst hz2; exact hInv1)
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rcases hvs : vp.vS with _ | ss
    · refine ⟨?_, ?_⟩
      · simp [StateT.run_pure, Prod.map]
      · intro z hz
        simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; exact hH.mono rem s hInv
    · dsimp only
      obtain ⟨res, hr1, hr2⟩ := hH.fsSend_pure ctx P vp.tcur ss (vp.tcur, vp.curCkaMsg) m_msg pair
      refine ⟨?_, ?_⟩
      · rw [hr1, hr2]
        rcases res with _ | ⟨ss', e⟩ <;> simp [StateT.run_pure, pure_bind, Prod.map]
      · intro z hz
        rw [hr1] at hz
        rcases res with _ | ⟨ss', e⟩ <;>
          (simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz;
           subst hz; exact hH.mono rem s hInv)

private theorem vRecv_map_step
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ : Type} [Inhabited E]
    {Inv : ℕ → HS₁ → Prop} {f : HS₁ → HS₂}
    {hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (hH : HooksMapStep Inv f hk₁ hk₂)
    (rem : ℕ) (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (s : HS₁)
    (hInv : Inv (rem + 1) s) :
    Prod.map id f <$> (vRecv hk₁ ctx P vp c rec).run s =
      (vRecv hk₂ ctx P vp c rec).run (f s) ∧
    ∀ z ∈ support ((vRecv hk₁ ctx P vp c rec).run s), Inv rem z.2 := by
  rcases c with ⟨⟨t_hdr, optTn⟩, e_ct⟩
  unfold vRecv
  dsimp only
  by_cases hguard : (vp.id.sendsIn t_hdr || decide (vp.tcur + 1 < t_hdr)) = true
  · simp only [hguard, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
      Set.mem_singleton_iff, forall_eq]
    exact ⟨rfl, hH.mono rem s hInv⟩
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : t_hdr = vp.tcur + 1
    · subst ht
      simp only [↓reduceIte]
      rcases optTn with _ | Tn
      · simp only [StateT.run_pure, pure_bind, map_pure, Prod.map, support_pure,
          Set.mem_singleton_iff, forall_eq]
        exact ⟨rfl, hH.mono rem s hInv⟩
      · obtain ⟨heq, hsupp⟩ := hH.startRecv_eq rem ctx P (vp.tcur + 1) vp.γ vp.root Tn s (by omega) hInv
        refine ⟨?_, ?_⟩
        · simp only [StateT.run_bind, pure_bind, map_bind, ← heq, bind_map_left]
          refine bind_congr fun ⟨out, s1⟩ => ?_
          dsimp only [Prod.map, id_eq]
          rcases out with _ | (_ | ⟨γ', σ', rs⟩)
          · simp [StateT.run_pure, Prod.map]
          · simp [StateT.run_pure, Prod.map]
          · dsimp only
            simp only [Function.update_self]
            obtain ⟨res, hr1, hr2⟩ := hH.fsRecv_pure ctx P (vp.tcur + 1) rs (vp.tcur + 1, some Tn) e_ct rec
            rw [hr1, hr2]
            rcases res with _ | (_ | ⟨v', i, m⟩) <;>
              simp [StateT.run_pure, pure_bind, Prod.map]
        · intro z hz
          simp only [StateT.run_bind, pure_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨out, s1⟩, hm1, hz2⟩ := hz
          have hInv1 := hsupp (out, s1) hm1
          rcases out with _ | (_ | ⟨γ', σ', rs⟩)
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
            subst hz2; exact hInv1
          · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
            subst hz2; exact hInv1
          · dsimp only at hz2
            simp only [Function.update_self] at hz2
            obtain ⟨res, hr1, _⟩ := hH.fsRecv_pure ctx P (vp.tcur + 1) rs (vp.tcur + 1, some Tn) e_ct rec
            rw [hr1] at hz2
            rcases res with _ | (_ | ⟨v', i, m⟩) <;>
              (simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz2;
               subst hz2; exact hInv1)
    · simp only [ht, ↓reduceIte, pure_bind]
      rcases vp.vR t_hdr with _ | v
      · simp only [StateT.run_pure, map_pure, Prod.map, support_pure, Set.mem_singleton_iff, forall_eq]
        exact ⟨rfl, hH.mono rem s hInv⟩
      · dsimp only
        obtain ⟨res, hr1, hr2⟩ := hH.fsRecv_pure ctx P t_hdr v (t_hdr, optTn) e_ct rec
        refine ⟨?_, ?_⟩
        · rw [hr1, hr2]
          rcases res with _ | (_ | ⟨v', i, m⟩) <;>
            simp [StateT.run_pure, pure_bind, Prod.map]
        · intro z hz
          rw [hr1] at hz
          rcases res with _ | (_ | ⟨v', i, m⟩) <;>
            (simp only [StateT.run_pure, pure_bind, support_pure, Set.mem_singleton_iff] at hz;
             subst hz; exact hH.mono rem s hInv)

private theorem commitE_map_step
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ : Type} [DecidableEq M] [DecidableEq T] [DecidableEq E]
    [Inhabited E]
    {Inv : ℕ → HS₁ → Prop} {f : HS₁ → HS₂}
    {hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (hH : HooksMapStep Inv f hk₁ hk₂)
    (s : Ctx Γ T Sig SS RS M E) (P : Party) (old new : VP Γ T Sig SS RS) (pos : Pos)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS₁) :
    Prod.map id (mapEStateH f) <$> (commitE hk₁ s P old new pos).run es =
      (commitE hk₂ s P old new pos).run (mapEStateH f es) ∧
    ∀ z ∈ support ((commitE hk₁ s P old new pos).run es), z.2.h = es.h := by
  obtain ⟨res, hr1, hr2⟩ := hH.commit_pure (s.accept P new pos) P old new
  unfold commitE abortE
  dsimp only
  simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
  have hfe : (mapEStateH f es).h = f es.h := rfl
  rw [hfe, hr1, hr2]
  rcases res with _ | new' <;>
    simp [StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]

private theorem implEDFPaperBucketRaw_map_step
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ : Type}
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    {Inv : ℕ → HS₁ → Prop} {f : HS₁ → HS₂}
    {hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (hH : HooksMapStep Inv f hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (rem : ℕ)
    (qdf : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS₁)
    (hInv : Inv (rem + 1) es.h) :
    Prod.map id (mapEStateH f) <$>
        (implEDFPaperBucketRaw hk₁ Δ qep maxSkip cfg (.inr qdf)).run es =
      (implEDFPaperBucketRaw hk₂ Δ qep maxSkip cfg (.inr qdf)).run (mapEStateH f es) ∧
    ∀ z ∈ support ((implEDFPaperBucketRaw hk₁ Δ qep maxSkip cfg (.inr qdf)).run es),
      Inv rem z.2.h := by
  have hmono := hH.mono rem es.h hInv
  have hfe : (mapEStateH f es).h = f es.h := rfl
  rcases qdf with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · -- transmitEBucket
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind]
    have hg : (mapEStateH f es).g = es.g := rfl
    have hab : (mapEStateH f es).abort = es.abort := rfl
    rw [hab, hg]
    by_cases h0 : (es.abort || es.g.win) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨rfl, hmono⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rcases hep : es.g.epMgmt Δ qep P r.isSome with _ | s₁
      · simp only [StateT.run_pure, map_pure, Prod.map, support_pure, Set.mem_singleton_iff, forall_eq]
        exact ⟨rfl, hmono⟩
      · dsimp only
        obtain ⟨heq, hsupp⟩ := vSend_map_step hH rem s₁ P (s₁.st P) m none r es.h hInv
        refine ⟨?_, ?_⟩
        · unfold abortE
          simp only [StateT.run_bind, liftH_run_eq, map_bind, bind_assoc, pure_bind, hfe]
          rw [← heq, bind_map_left]
          refine bind_congr fun ⟨out, h1⟩ => ?_
          dsimp only [Prod.map, id_eq]
          rcases out with _ | ⟨st', ct⟩ <;>
            simp [StateT.run_modify, Prod.map, mapEStateH]
        · intro z hz
          unfold abortE at hz
          simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨out, h1⟩, hm1, hz2⟩ := hz
          have hInv1 := hsupp (out, h1) hm1
          rcases out with _ | ⟨st', ct⟩ <;>
            (simp only [] at hz2;
             subst hz2; exact hInv1)
  · -- challEBucket
    simp [implEDFPaperBucketRaw, challEBucket, StateT.run_pure, Prod.map, hmono]
  · -- deliverE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hg : (mapEStateH f es).g = es.g := rfl
    have hab : (mapEStateH f es).abort = es.abort := rfl
    rw [hab, hg]
    by_cases h0 : (es.abort || es.g.win) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨rfl, hmono⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rcases htr : es.g.inTransit P.other c with _ | r
      · simp only [StateT.run_pure, map_pure, Prod.map, support_pure, Set.mem_singleton_iff, forall_eq]
        exact ⟨rfl, hmono⟩
      · dsimp only
        obtain ⟨heq, hsupp⟩ := vRecv_map_step hH rem es.g P (es.g.st P) c (some r) es.h hInv
        refine ⟨?_, ?_⟩
        · unfold abortE
          simp only [StateT.run_bind, liftH_run_eq, map_bind, bind_assoc, pure_bind, hfe]
          rw [← heq, bind_map_left]
          refine bind_congr fun ⟨out, h1⟩ => ?_
          dsimp only [Prod.map, id_eq]
          rcases out with _ | (_ | ⟨st', t', i', m'⟩)
          · simp [StateT.run_modify, Prod.map, mapEStateH]
          · by_cases hmust : (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) = true <;>
              simp only [hmust, id_eq, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                StateT.run_modify, pure_bind, map_pure, Prod.map, mapEStateH]
          · simp only [StateT.run_bind, map_bind]
            obtain ⟨hcEq, _⟩ := commitE_map_step hH es.g P (es.g.st P) st' r.pos { es with h := h1 }
            have hmf : mapEStateH f { es with h := h1 } = { mapEStateH f es with h := f h1 } := rfl
            rw [← hmf, ← hcEq, bind_map_left]
            refine bind_congr fun ⟨cOut, es2⟩ => ?_
            dsimp only [Prod.map, id_eq]
            rcases cOut with _ | s₁ <;>
              simp [StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]
        · intro z hz
          unfold abortE at hz
          simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨out, h1⟩, hm1, hz2⟩ := hz
          have hInv1 := hsupp (out, h1) hm1
          rcases out with _ | (_ | ⟨st', t', i', m'⟩)
          · simp only [] at hz2
            subst hz2; exact hInv1
          · by_cases hmust : (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) = true <;>
              (simp only [hmust, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                 StateT.run_modify, pure_bind, support_pure, Set.mem_singleton_iff] at hz2;
               subst hz2; exact hInv1)
          · simp only [StateT.run_bind, mem_support_bind_iff] at hz2
            obtain ⟨⟨cOut, es2⟩, hmc, hz3⟩ := hz2
            obtain ⟨_, hcSupp⟩ := commitE_map_step hH es.g P (es.g.st P) st' r.pos { es with h := h1 }
            have hh2 := hcSupp (cOut, es2) hmc
            dsimp only at hh2
            rcases cOut with _ | s₁ <;>
              (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz3;
               subst hz3; dsimp only; rw [hh2]; exact hInv1)
  · -- injectE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hg : (mapEStateH f es).g = es.g := rfl
    have hab : (mapEStateH f es).abort = es.abort := rfl
    rw [hab, hg]
    by_cases h0 : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj Δ)) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨rfl, hmono⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨heq, hsupp⟩ := vRecv_map_step hH rem es.g P (es.g.st P) c none es.h hInv
      refine ⟨?_, ?_⟩
      · unfold abortE
        simp only [StateT.run_bind, liftH_run_eq, map_bind, bind_assoc, pure_bind, hfe]
        rw [← heq, bind_map_left]
        refine bind_congr fun ⟨out, h1⟩ => ?_
        dsimp only [Prod.map, id_eq]
        rcases out with _ | (_ | ⟨st', t', i', m'⟩)
        · simp [StateT.run_modify, Prod.map, mapEStateH]
        · simp [StateT.run_pure, Prod.map, mapEStateH]
        · by_cases hqep : qep + 1 < t'
          · simp [hqep, StateT.run_pure, Prod.map, mapEStateH]
          · simp only [hqep, ↓reduceIte]
            by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
            · simp only [htriv, ↓reduceIte, StateT.run_bind, map_bind]
              obtain ⟨hcEq, _⟩ := commitE_map_step hH es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ { es with h := h1 }
              have hmf : mapEStateH f { es with h := h1 } = { mapEStateH f es with h := f h1 } := rfl
              rw [← hmf, ← hcEq, bind_map_left]
              refine bind_congr fun ⟨cOut, es2⟩ => ?_
              dsimp only [Prod.map, id_eq]
              rcases cOut with _ | s₁ <;>
                simp [StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
              by_cases hfull : cfg.injectFull t' = true <;>
                simp [hfull, StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]
      · intro z hz
        unfold abortE at hz
        simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨out, h1⟩, hm1, hz2⟩ := hz
        have hInv1 := hsupp (out, h1) hm1
        rcases out with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [] at hz2
          subst hz2; exact hInv1
        · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
          subst hz2; exact hInv1
        · by_cases hqep : qep + 1 < t'
          · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
            subst hz2; exact hInv1
          · simp only [hqep, ↓reduceIte] at hz2
            by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
            · simp only [htriv, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hz2
              obtain ⟨⟨cOut, es2⟩, hmc, hz3⟩ := hz2
              obtain ⟨_, hcSupp⟩ := commitE_map_step hH es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ { es with h := h1 }
              have hh2 := hcSupp (cOut, es2) hmc
              dsimp only at hh2
              rcases cOut with _ | s₁ <;>
                (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz3;
                 subst hz3; dsimp only; rw [hh2]; exact hInv1)
            · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hz2
              by_cases hfull : cfg.injectFull t' = true <;>
                (simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                   StateT.run_modify, pure_bind, support_pure, Set.mem_singleton_iff] at hz2;
                 subst hz2; exact hInv1)
  · -- corrEPaperBucket
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
      corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind]
    have hg : (mapEStateH f es).g = es.g := rfl
    have hab : (mapEStateH f es).abort = es.abort := rfl
    rw [hab, hg]
    by_cases h0 : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨rfl, hmono⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨heq, hsupp⟩ := hH.reveal_eq rem es.g P (es.g.st P) es.h hInv
      refine ⟨?_, ?_⟩
      · unfold abortE
        simp only [StateT.run_bind, liftH_run_eq, map_bind, bind_assoc, pure_bind, hfe,
          ← heq, bind_map_left]
        refine bind_congr fun ⟨out, h1⟩ => ?_
        dsimp only [Prod.map, id_eq]
        rcases out with _ | st <;>
          simp [StateT.run_modify, Prod.map, mapEStateH]
      · intro z hz
        unfold abortE at hz
        simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨out, h1⟩, hm1, hz2⟩ := hz
        have hInv1 := hsupp (out, h1) hm1
        rcases out with _ | st <;>
          (simp only [] at hz2;
           subst hz2; exact hInv1)
  · -- deliverForgeE
    simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, deliverForgeE,
      StateT.run_bind, StateT.run_get, pure_bind]
    have hg : (mapEStateH f es).g = es.g := rfl
    have hab : (mapEStateH f es).abort = es.abort := rfl
    rw [hab, hg]
    by_cases h0 : (es.abort || es.g.win) = true
    · simp only [h0, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
        Set.mem_singleton_iff, forall_eq]
      exact ⟨rfl, hmono⟩
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      rcases htr : es.g.inTransit P.other c with _ | r
      · simp only [StateT.run_pure, map_pure, Prod.map, support_pure, Set.mem_singleton_iff, forall_eq]
        exact ⟨rfl, hmono⟩
      · dsimp only
        by_cases h1 : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || (c.1 != c'.1)) = true
        · simp only [h1, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, support_pure,
            Set.mem_singleton_iff, forall_eq]
          exact ⟨rfl, hmono⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨heq, hsupp⟩ := vRecv_map_step hH rem es.g P (es.g.st P) c' none es.h hInv
          refine ⟨?_, ?_⟩
          · unfold abortE
            simp only [StateT.run_bind, liftH_run_eq, map_bind, bind_assoc, pure_bind, hfe,
              ← heq, bind_map_left]
            refine bind_congr fun ⟨out, h2⟩ => ?_
            dsimp only [Prod.map, id_eq]
            rcases out with _ | (_ | ⟨st', t', i', m'⟩)
            · simp [StateT.run_modify, Prod.map, mapEStateH]
            · simp [StateT.run_pure, Prod.map, mapEStateH]
            · by_cases hqep : (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true
              · simp only [hqep, id_eq, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, mapEStateH]
              · simp only [hqep, Bool.false_eq_true, ↓reduceIte]
                by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
                · simp only [htriv, ↓reduceIte, StateT.run_bind, map_bind]
                  obtain ⟨hcEq, _⟩ := commitE_map_step hH es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ { es with h := h2 }
                  have hmf : mapEStateH f { es with h := h2 } = { mapEStateH f es with h := f h2 } := rfl
                  rw [← hmf, ← hcEq, bind_map_left]
                  refine bind_congr fun ⟨cOut, es2⟩ => ?_
                  dsimp only [Prod.map, id_eq]
                  rcases cOut with _ | s₁ <;>
                    simp [StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                  by_cases hfull : cfg.injectFull t' = true <;>
                    simp [hfull, StateT.run_pure, StateT.run_modify, Prod.map, mapEStateH]
          · intro z hz
            unfold abortE at hz
            simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind, mem_support_bind_iff] at hz
            obtain ⟨⟨out, h2⟩, hm1, hz2⟩ := hz
            have hInv1 := hsupp (out, h2) hm1
            rcases out with _ | (_ | ⟨st', t', i', m'⟩)
            · simp only [] at hz2
              subst hz2; exact hInv1
            · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
              subst hz2; exact hInv1
            · by_cases hqep : (decide (qep + 1 < t') || (t' != r.pos.epoch)) = true
              · simp only [hqep, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz2
                subst hz2; exact hInv1
              · simp only [hqep, Bool.false_eq_true, ↓reduceIte] at hz2
                by_cases htriv : es.g.trivial Δ ⟨P.other, t', i'⟩ = true
                · simp only [htriv, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hz2
                  obtain ⟨⟨cOut, es2⟩, hmc, hz3⟩ := hz2
                  obtain ⟨_, hcSupp⟩ := commitE_map_step hH es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ { es with h := h2 }
                  have hh2 := hcSupp (cOut, es2) hmc
                  dsimp only at hh2
                  rcases cOut with _ | s₁ <;>
                    (simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz3;
                     subst hz3; dsimp only; rw [hh2]; exact hInv1)
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte] at hz2
                  by_cases hfull : cfg.injectFull t' = true <;>
                    (simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
                       StateT.run_modify, pure_bind, support_pure, Set.mem_singleton_iff] at hz2;
                     subst hz2; exact hInv1)

private theorem bind_congr_support_nilSpec {α β : Type}
    (m : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α)
    {k₁ k₂ : α → OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) β}
    (h : ∀ a ∈ support m, k₁ a = k₂ a) :
    m >>= k₁ = m >>= k₂ := by
  induction m using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    exact h a (by simp)
  | query_bind t r ih =>
    rcases t with n | e
    · simp only [bind_assoc]
      refine bind_congr fun u => ih u fun a ha => h a ?_
      rw [mem_support_bind_iff]
      exact ⟨u, by simp, ha⟩
    · exact e.elim

private theorem simulateQ_implEDFPaperBucketMode_map_eq_on
    {Γ CCoins T Sig SS RS M E HS₁ HS₂ α : Type}
    [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    {Inv : ℕ → HS₁ → Prop} {f : HS₁ → HS₂}
    {hk₁ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : _root_.CryptoGames.SM.Engine.Hooks
      _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (hH : HooksMapStep Inv f hk₁ hk₂)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonest₁ : HS₁ → Header T → Bool) (isHonest₂ : HS₂ → Header T → Bool)
    (hHonest : ∀ s hdr, isHonest₂ (f s) hdr = isHonest₁ s hdr)
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    {rem : ℕ} (hq : oa.IsQueryBoundP (· matches .inr _) rem)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS₁) (winEp : Option ℕ)
    (hInv : Inv rem es.h) :
    Prod.map id (Prod.map (mapEStateH f) id) <$>
        (simulateQ (implEDFPaperBucketMode hk₁ Δ qep maxSkip cfg gMain isHonest₁) oa).run (es, winEp) =
      (simulateQ (implEDFPaperBucketMode hk₂ Δ qep maxSkip cfg gMain isHonest₂) oa).run
        (mapEStateH f es, winEp) := by
  induction oa using OracleComp.inductionOn generalizing rem es winEp with
  | pure a =>
    simp [Prod.map]
  | query_bind t r ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases t with n | qdf
    · have hcont : ∀ u, (r u).IsQueryBoundP (· matches .inr _) rem :=
        fun u => by simpa using hq.2 u
      cases gMain
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
          implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        refine bind_congr fun u => ?_
        have hg : (mapEStateH f es).g.win = es.g.win := rfl
        rw [hg]
        exact ih u (hcont u) es _ hInv
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF,
          implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE,
          StateT.run_bind, StateT.run_mk, StateT.run_lift,
          bind_assoc, pure_bind, map_bind]
        refine bind_congr fun u => ?_
        have hg : (mapEStateH f es).g.win = es.g.win := rfl
        rw [hg]
        exact ih u (hcont u) es _ hInv
    · rcases rem with _ | rem'
      · exact absurd (hq.1.resolve_left (by simp)) (Nat.not_lt_zero _)
      have hcont : ∀ u, (r u).IsQueryBoundP (· matches .inr _) rem' :=
        fun u => by simpa using hq.2 u
      obtain ⟨heq, hsupp⟩ := implEDFPaperBucketRaw_map_step hH Δ qep maxSkip cfg rem' qdf es hInv
      cases gMain
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, map_bind]
        rw [← heq, bind_map_left]
        refine bind_congr_support_nilSpec _ fun ⟨u, es1⟩ hum => ?_
        have hg0 : (mapEStateH f es).g.win = es.g.win := rfl
        have hg1 : (mapEStateH f es1).g.win = es1.g.win := rfl
        have hgst : (mapEStateH f es).g.st = es.g.st := rfl
        have hhh : (mapEStateH f es).h = f es.h := rfl
        simp only [Prod.map, id_eq, hg0, hg1, hgst, hhh]
        rcases qdf with (((( _ | _ ) | _ ) | ⟨P, c⟩) | _) | _
        · dsimp only; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
        · dsimp only; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
        · dsimp only; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
        · dsimp only; rw [hHonest]; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
        · dsimp only; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
        · dsimp only; exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF,
          StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, map_bind]
        rw [← heq, bind_map_left]
        refine bind_congr_support_nilSpec _ fun ⟨u, es1⟩ hum => ?_
        have hg0 : (mapEStateH f es).g.win = es.g.win := rfl
        have hg1 : (mapEStateH f es1).g.win = es1.g.win := rfl
        simp only [Prod.map, id_eq, hg0, hg1]
        exact ih u (hcont u) es1 _ (hsupp (u, es1) hum)

private theorem hooksSlotBucketOptAt_zero_step {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool) :
    HooksMapStep (fun _ _ => True) toLocalBucketState
      (hooksSlotBucketOptAt mode q 0 ks cka prng fs qep tL par)
      (hooksLocalBucketOpt mode cka prng fs 1 qep tL par) where
  mono _ _ _ := trivial
  startSend_eq _ ctx P t0 γ0 σ0 r0 s _ _ := by
    refine ⟨?_, fun _ _ => trivial⟩
    have hRHS : (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).startSend ctx P t0 γ0 σ0 r0 =
        (hooksLocalBucket cka prng fs 1 qep tL par).startSend ctx P t0 γ0 σ0 r0 := by
      rcases mode with _ | (_ | _) <;> rfl
    rw [hRHS]
    dsimp only [hooksSlotBucketOptAt, hooksLocalBucket]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    have hlc : (toLocalBucketState s).lc = s.lc := rfl
    rw [hlc]
    by_cases hcond : (postLeak tL ctx && s.lc.isNone && decide (healEpoch tL < t0)) = true <;>
      (rcases r0 with _ | c0 <;>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure,
          StateT.run_lift, StateT.run_bind, map_bind, bind_assoc, pure_bind])
    · refine bind_congr fun coins => ?_
      have hrt := rootSlotBucketAt_zero_map q ks prng qep tL par t0 (postLeak tL ctx)
        (cka.send γ0 coins).2.2 σ0 { s with lc := some (t0 - 1) }
      have hst_eq : toLocalBucketState { s with lc := some (t0 - 1) } =
          { toLocalBucketState s with lc := some (t0 - 1) } := rfl
      rw [← hst_eq, ← hrt, bind_map_left]
      refine bind_congr fun ⟨⟨σ', kVal⟩, s1⟩ => ?_
      simp [Prod.map, toLocalBucketState]
    · have hrt := rootSlotBucketAt_zero_map q ks prng qep tL par t0 (postLeak tL ctx)
        (cka.send γ0 c0).2.2 σ0 { s with lc := some (t0 - 1) }
      have hst_eq : toLocalBucketState { s with lc := some (t0 - 1) } =
          { toLocalBucketState s with lc := some (t0 - 1) } := rfl
      rw [← hst_eq, ← hrt, bind_map_left]
      refine bind_congr fun ⟨⟨σ', kVal⟩, s1⟩ => ?_
      simp [Prod.map, toLocalBucketState]
    · refine bind_congr fun coins => ?_
      have hrt := rootSlotBucketAt_zero_map q ks prng qep tL par t0 (postLeak tL ctx)
        (cka.send γ0 coins).2.2 σ0 s
      rw [← hrt, bind_map_left]
      refine bind_congr fun ⟨⟨σ', kVal⟩, s1⟩ => ?_
      simp [Prod.map, toLocalBucketState]
    · have hrt := rootSlotBucketAt_zero_map q ks prng qep tL par t0 (postLeak tL ctx)
        (cka.send γ0 c0).2.2 σ0 s
      rw [← hrt, bind_map_left]
      refine bind_congr fun ⟨⟨σ', kVal⟩, s1⟩ => ?_
      simp [Prod.map, toLocalBucketState]
  startRecv_eq _ ctx P t0 γ0 σ0 tn0 s _ _ := by
    refine ⟨?_, fun _ _ => trivial⟩
    have hcache : (toLocalBucketState s).cache = s.cache := rfl
    have hbg : inStage2BucketGen 4 tL par t0 = inStage2Bucket 1 tL par t0 := rfl
    by_cases hm : (mode == some true) = true
    · have hmode : mode = some true := by rcases mode with _ | (_ | _) <;> simp_all
      subst hmode
      dsimp only [hooksSlotBucketOptAt, hooksLocalBucketOpt, hooksLocalBucketMain]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcache]
      rcases hc : s.cache t0 with _ | ⟨tCached, σc, kVal⟩
      · simp only [hm, hbg, ↓reduceIte]
        split_ifs <;> simp_all [StateT.run_pure, Prod.map, toLocalBucketState]
      · by_cases ht : tCached = tn0
        · simp [ht, StateT.run_pure, Prod.map, toLocalBucketState]
        · simp only [ht, hm, hbg, ↓reduceIte]
          split_ifs <;> simp_all [StateT.run_pure, Prod.map, toLocalBucketState]
    · simp only [Bool.not_eq_true] at hm
      have hRHS : (hooksLocalBucketOpt mode cka prng fs 1 qep tL par).startRecv ctx P t0 γ0 σ0 tn0 =
          (hooksLocalBucket cka prng fs 1 qep tL par).startRecv ctx P t0 γ0 σ0 tn0 := by
        rcases mode with _ | (_ | _) <;> simp_all [hooksLocalBucketOpt, hooksLocalBucketForgedHdr]
      rw [hRHS]
      dsimp only [hooksSlotBucketOptAt, hooksLocalBucket]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hcache]
      have hc1 : ((!decide (qep + 1 < t0) && inStage2Bucket 1 tL par t0) = true) ↔
          (t0 ≤ qep + 1 ∧ inStage2Bucket 1 tL par t0 = true) := by simp
      have hc2 : ((tL.isSome && decide (t0 = healEpoch tL)) = true) ↔
          (tL.isSome = true ∧ t0 = healEpoch tL) := by simp
      let G : K → Option (Option (Γ × Sig × RS)) := fun kVal =>
        some (some ((cka.receive γ0 tn0).1, (prng.up σ0 (cka.receive γ0 tn0).2).1, fs.initReceiver kVal))
      have hLkEq : Prod.map id toLocalBucketState <$>
          ((lookupSlotBucketAt q 0 ks tL t0 (cka.receive γ0 tn0).2 >>= fun kVal => pure (G kVal)).run s) =
          (G <$> lookupLocalBucketF t0 (cka.receive γ0 tn0).2).run (toLocalBucketState s) := by
        rw [show G <$> lookupLocalBucketF t0 (cka.receive γ0 tn0).2 =
            (lookupLocalBucketF t0 (cka.receive γ0 tn0).2 >>= fun kVal => pure (G kVal)) by
          rw [map_eq_bind_pure_comp]; rfl]
        simp only [StateT.run_bind, StateT.run_pure, map_bind, map_pure,
          ← lookupSlotBucketAt_zero_map q ks tL t0 (cka.receive γ0 tn0).2 s,
          bind_map_left, Prod.map, id_eq]
      rcases hc : s.cache t0 with _ | ⟨tCached, σc, kVal⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte, hc1, hc2]
        split_ifs
        · simp [StateT.run_pure, Prod.map, toLocalBucketState]
        · simp [StateT.run_pure, Prod.map, toLocalBucketState]
        · exact hLkEq
        · simp [StateT.run_pure, Prod.map, toLocalBucketState]
      · by_cases ht : tCached = tn0
        · simp [ht, StateT.run_pure, Prod.map, toLocalBucketState]
        · simp only [ht, hm, Bool.false_eq_true, ↓reduceIte, hc1, hc2]
          split_ifs
          · simp [StateT.run_pure, Prod.map, toLocalBucketState]
          · simp [StateT.run_pure, Prod.map, toLocalBucketState]
          · exact hLkEq
          · simp [StateT.run_pure, Prod.map, toLocalBucketState]
  fsSend_pure _ _ _ ss h m _ := by rcases mode with _ | (_ | _) <;> exact ⟨some (fs.send ss h m), rfl, rfl⟩
  fsRecv_pure _ _ _ rs h e _ := by rcases mode with _ | (_ | _) <;> exact ⟨some (fs.receive rs h e), rfl, rfl⟩
  commit_pure _ _ _ new := by rcases mode with _ | (_ | _) <;> exact ⟨some new, rfl, rfl⟩
  reveal_eq _ ctx _ vp s _ := by
    refine ⟨?_, fun _ _ => trivial⟩
    have hlc : (toLocalBucketState s).lc = s.lc := rfl
    rcases mode with _ | gMain
    · dsimp only [hooksSlotBucketOptAt, hooksLocalBucketOpt, hooksLocalBucket]
      have hm : (none == some false) = false := rfl
      rw [hm]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind, hlc]
      split_ifs <;> simp [StateT.run_modify, StateT.run_pure, Prod.map, toLocalBucketState]
    · cases gMain
      · dsimp only [hooksSlotBucketOptAt, hooksLocalBucketOpt, hooksLocalBucketForgedHdr, hooksLocalBucket]
        have hm : (some false == some false) = true := rfl
        rw [hm]
        simp only [Bool.true_and]
        by_cases hfg : (!(decide (vp.tcur < healEpoch tL)) || !(decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL))) = true
        · have hfg' : healEpoch tL ≤ vp.tcur ∨ healEpoch tL ≤ ctx.epoch .A ∨ healEpoch tL ≤ ctx.epoch .B := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hfg
            omega
          simp only [hfg, ↓reduceIte, StateT.run_pure, map_pure, Prod.map, id_eq]
        · have hlt : decide (vp.tcur < healEpoch tL) = true := by
            cases hd : decide (vp.tcur < healEpoch tL)
            · exfalso; apply hfg; simp [hd]
            · rfl
          simp only [hlt, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [StateT.run_pure, Prod.map, toLocalBucketState]
      · dsimp only [hooksSlotBucketOptAt, hooksLocalBucketOpt, hooksLocalBucketMain, hooksLocalBucket]
        have hm : (some true == some false) = false := rfl
        rw [hm]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          StateT.run_bind, StateT.run_get, pure_bind, hlc]
        split_ifs <;> simp [StateT.run_modify, StateT.run_pure, Prod.map, toLocalBucketState]

private theorem localSlotBucketOptAt_zero_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q : ℕ) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    localSlotBucketOptAt mode q 0 ks cka prng fs lam qep tL par A =
      localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A := by
  unfold MakesAtMostQueriesDF at hq
  have hRHS : localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A =
      bucketRawOut 3 tL <$>
        simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (engRunDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
            3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket
            (initLocalBucket cka prng fs lam 4 qep tL par) {} false A) := by
    rcases mode with _ | gMain
    · exact localAuthDFPaperBucketRaw_eq_map cka prng fs lam 1 qep tL par A
    · cases gMain <;> {
        simp only [localAuthDFPaperBucketOpt, localAuthDFPaperBucketMode,
          localAuthDFPaperBucketSplit, Bool.false_eq_true, ↓reduceIte,
          localAuthDFPaperBucketMain, localAuthDFPaperBucketForgedHdr,
          hooksLocalBucketOpt, map_eq_bind_pure_comp, Function.comp_def]
        congr 1; funext r
        rcases r with _ | ⟨_, ⟨es, we⟩⟩
        · rfl
        · rcases we with _ | tWin <;>
            simp [bucketRawOut, authOutBucketPaper, authOutBucket,
              _root_.CryptoGames.SM.Engine.authOut]
      }
  rw [hRHS]
  unfold localSlotBucketOptAt
  rw [← simulateQ_map, ← simulateQ_map]
  congr 1
  unfold engRunDFPaperBucketMode initSlotBucketAt initLocalBucket
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, map_bind]
  refine bind_congr fun kr => bind_congr fun kc => ?_
  have hrt := rootSlotBucketAt_zero_map (T := T) q ks prng qep tL par 0 false lam (prng.init kr) {}
  have h0 : toLocalBucketState ({} : LocalSlotBucketState T Sig K I) = {} := rfl
  rw [h0] at hrt
  rw [← hrt, bind_map_left]
  refine bind_congr fun ⟨⟨σ, kVal⟩, s0⟩ => ?_
  simp only [Prod.map, id_eq]
  let parties := mkParties (T := T) (cka.initA kc) (cka.initB kc) σ (fs.initSender kVal) (fs.initReceiver kVal)
  let es0 : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalSlotBucketState T Sig K I) :=
    { g := { st := fun P => match P with | .A => parties.1 | .B => parties.2, b := false }, h := s0 }
  have hsim := simulateQ_implEDFPaperBucketMode_map_eq_on
    (hooksSlotBucketOptAt_zero_step mode q ks cka prng fs qep tL par) 3 qep fs.maxSkip
    (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket isHonestHdrLocalBucket
    (fun _ _ => rfl) A (rem := q) (by convert hq using 1; funext x; rcases x with _ | _ <;> rfl) es0 none trivial
  change (do
      let a ← (simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q 0 ks cka prng fs qep tL par)
        3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) A).run (es0, none)
      bucketRawOut 3 tL <$> pure (some a)) =
    (do
      let a ← (simulateQ (implEDFPaperBucketMode (hooksLocalBucketOpt mode cka prng fs 1 qep tL par)
        3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrLocalBucket) A).run
        (mapEStateH toLocalBucketState es0, none)
      bucketRawOut 3 tL <$> pure (some a))
  rw [← hsim, bind_map_left]
  refine bind_congr fun ⟨bOut, esOut, winEpOut⟩ => ?_
  simp [Prod.map, bucketRawOut, mapEStateH]
private structure SlotInv {T Sig K I : Type} (q m rem : ℕ) (tL : Option ℕ) (used : Bool)
    (st : LocalSlotBucketState T Sig K I) : Prop where
  len_zero : (st.sessions 0).length ≤ 1
  len_pos : ∀ t0, 1 ≤ t0 → (st.sessions t0).length + rem ≤ q
  used_iff : used = true ↔
    ∃ t0 i, healEpoch tL ≤ t0 ∧ i < (st.sessions t0).length ∧
      q * (t0 - healEpoch tL) + i = m

private theorem SlotInv.mono_rem {T Sig K I : Type} {q m rem₁ rem₂ : ℕ} {tL : Option ℕ}
    {used : Bool} {st : LocalSlotBucketState T Sig K I}
    (h : SlotInv q m rem₁ tL used st) (hle : rem₂ ≤ rem₁) :
    SlotInv q m rem₂ tL used st :=
  ⟨h.len_zero, fun t0 ht0 => by have := h.len_pos t0 ht0; omega, h.used_iff⟩

private theorem SlotInv.upd_other {T Sig K I : Type} {q m rem : ℕ} {tL : Option ℕ}
    {used : Bool} {st st' : LocalSlotBucketState T Sig K I}
    (h : SlotInv q m rem tL used st) (hses : st'.sessions = st.sessions) :
    SlotInv q m rem tL used st' := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hses]; exact h.len_zero
  · intro t0 ht0; rw [hses]; exact h.len_pos t0 ht0
  · rw [hses]; exact h.used_iff

private theorem SlotInv.slot_ne_m_of_true {T Sig K I : Type} {q m rem : ℕ} {tL : Option ℕ}
    {st : LocalSlotBucketState T Sig K I}
    (hq0 : 0 < q) (h : SlotInv q m (rem + 1) tL true st)
    {t0 : ℕ} (ht0 : 1 ≤ t0) (htH : healEpoch tL ≤ t0) :
    q * (t0 - healEpoch tL) + (st.sessions t0).length ≠ m := by
  intro heq
  obtain ⟨t1, i1, htH1, hi1, heq1⟩ := h.used_iff.mp rfl
  have hi1_lt_q : i1 < q := by
    by_cases ht1 : t1 = 0
    · subst ht1; have := h.len_zero; omega
    · have := h.len_pos t1 (by omega); omega
  have hlen_lt_q : (st.sessions t0).length < q := by
    have := h.len_pos t0 ht0; omega
  obtain ⟨rfl, hlen_eq⟩ := bucketSlot_inj htH1 htH hi1_lt_q hlen_lt_q (heq1.trans heq.symm)
  omega

private def ShiftCont {T Sig K I α : Type} [SampleableType K]
    (q m rem : ℕ) (tL : Option ℕ) (ks : ℕ → K)
    (K_cont : (α × LocalSlotBucketState T Sig K I) → ℕ → (ℕ → K) → ProbComp Bool) : Prop :=
  (∀ a st, SlotInv q m rem tL false st →
    𝒟[($ᵗ K : ProbComp K) >>= fun v =>
        K_cont (a, st) (m + 1) (Function.update ks m v)] =
      𝒟[K_cont (a, st) m ks]) ∧
  (∀ a st, SlotInv q m rem tL true st → ∀ v : K,
    𝒟[K_cont (a, st) (m + 1) (Function.update ks m v)] =
      𝒟[K_cont (a, st) m ks])

private structure ShiftHM {T Sig K I α : Type} [SampleableType K]
    (q m rem rem' : ℕ) (tL : Option ℕ)
    (act : ℕ → (ℕ → K) →
      _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
        (LocalSlotBucketState T Sig K I) α) : Prop where
  run : ∀ (ks : ℕ → K)
    (K_cont : (α × LocalSlotBucketState T Sig K I) → ℕ → (ℕ → K) → ProbComp Bool),
    ShiftCont q m rem' tL ks K_cont →
    ShiftCont (α := Unit) q m rem tL ks (fun p m' ks' =>
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl ((act m' ks').run p.2) >>=
        fun z => K_cont z m' ks')

private theorem ShiftHM.state_pure {T Sig K I α : Type} [SampleableType K]
    (q m rem : ℕ) (tL : Option ℕ)
    (f : LocalSlotBucketState T Sig K I → α × LocalSlotBucketState T Sig K I)
    (hses : ∀ s, (f s).2.sessions = s.sessions) :
    ShiftHM q m rem rem tL (fun _ _ => StateT.mk fun s => pure (f s)) := by
  constructor
  intro ks K_cont ⟨hF, hT⟩
  refine ⟨fun _ st hInv => ?_, fun _ st hInv v => ?_⟩
  · simp only [StateT.run_mk, simulateQ_pure, pure_bind]
    exact hF (f st).1 (f st).2 (hInv.upd_other (hses st))
  · simp only [StateT.run_mk, simulateQ_pure, pure_bind]
    exact hT (f st).1 (f st).2 (hInv.upd_other (hses st)) v

private theorem ShiftHM.pure_val {T Sig K I α : Type} [SampleableType K]
    (q m rem : ℕ) (tL : Option ℕ) (x : α) :
    ShiftHM (T := T) (Sig := Sig) (K := K) (I := I) q m rem rem tL (fun _ _ => pure x) :=
  ShiftHM.state_pure q m rem tL (fun s => (x, s)) (fun _ => rfl)

private theorem ShiftHM.get_st {T Sig K I : Type} [SampleableType K]
    (q m rem : ℕ) (tL : Option ℕ) :
    ShiftHM q m rem rem tL (fun _ _ => (get : StateT (LocalSlotBucketState T Sig K I) _ _)) :=
  ShiftHM.state_pure q m rem tL (fun s => (s, s)) (fun _ => rfl)

private theorem ShiftHM.modify_other {T Sig K I : Type} [SampleableType K]
    (q m rem : ℕ) (tL : Option ℕ)
    (g : LocalSlotBucketState T Sig K I → LocalSlotBucketState T Sig K I)
    (hses : ∀ s, (g s).sessions = s.sessions) :
    ShiftHM q m rem rem tL (fun _ _ => modify g) :=
  ShiftHM.state_pure q m rem tL (fun s => ((), g s)) hses

private theorem ShiftHM.weaken {T Sig K I α : Type} [SampleableType K]
    {q m rem₁ rem₂ rem₁' rem₂' : ℕ} {tL : Option ℕ}
    {act : ℕ → (ℕ → K) →
      _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
        (LocalSlotBucketState T Sig K I) α}
    (h : ShiftHM q m rem₁' rem₂' tL act) (h1 : rem₁' ≤ rem₁) (h2 : rem₂ ≤ rem₂') :
    ShiftHM q m rem₁ rem₂ tL act := by
  constructor
  intro ks K_cont ⟨hF, hT⟩
  have hC' : ShiftCont q m rem₂' tL ks K_cont :=
    ⟨fun a st hi => hF a st (hi.mono_rem h2), fun a st hi v => hT a st (hi.mono_rem h2) v⟩
  obtain ⟨hF', hT'⟩ := h.run ks K_cont hC'
  exact ⟨fun a st hi => hF' a st (hi.mono_rem h1), fun a st hi v => hT' a st (hi.mono_rem h1) v⟩

private theorem ShiftHM.bind {T Sig K I α γ : Type} [SampleableType K]
    {q m rem rem₁ rem₂ : ℕ} {tL : Option ℕ}
    {act₁ : ℕ → (ℕ → K) →
      _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
        (LocalSlotBucketState T Sig K I) α}
    {act₂ : α → ℕ → (ℕ → K) →
      _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
        (LocalSlotBucketState T Sig K I) γ}
    (h1 : ShiftHM q m rem rem₁ tL act₁) (h2 : ∀ x, ShiftHM q m rem₁ rem₂ tL (act₂ x)) :
    ShiftHM q m rem rem₂ tL (fun m' ks' => act₁ m' ks' >>= fun x => act₂ x m' ks') := by
  constructor
  intro ks K_cont hC
  let K₁ : (α × LocalSlotBucketState T Sig K I) → ℕ → (ℕ → K) → ProbComp Bool :=
    fun ⟨x, st₁⟩ m' ks' =>
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl ((act₂ x m' ks').run st₁) >>=
        fun z => K_cont z m' ks'
  have hC₁ : ShiftCont q m rem₁ tL ks K₁ :=
    ⟨fun x st₁ hi => ((h2 x).run ks K_cont hC).1 () st₁ hi,
     fun x st₁ hi v => ((h2 x).run ks K_cont hC).2 () st₁ hi v⟩
  obtain ⟨hF, hT⟩ := h1.run ks K₁ hC₁
  refine ⟨fun u st hi => ?_, fun u st hi v => ?_⟩
  · simpa only [StateT.run_bind, simulateQ_bind, bind_assoc, K₁] using hF u st hi
  · simpa only [StateT.run_bind, simulateQ_bind, bind_assoc, K₁] using hT u st hi v

private theorem ShiftHM.lift_sampleT {T Sig K I X : Type} [SampleableType K] [SampleableType X]
    (q m rem : ℕ) (tL : Option ℕ) :
    ShiftHM (T := T) (Sig := Sig) (K := K) (I := I) q m rem rem tL
      (fun _ _ => StateT.lift (_root_.CryptoGames.SM.Construction.sampleT X)) := by
  constructor
  intro ks K_cont ⟨hF, hT⟩
  refine ⟨fun _ st hInv => ?_, fun _ st hInv v => ?_⟩
  · simp only [_root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
      bind_assoc, pure_bind]
    rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ X : ProbComp X) _).evalDist_eq]
    exact evalDist_bind_congr ($ᵗ X : ProbComp X) _ _ fun x => hF x st hInv
  · simp only [_root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
      bind_assoc, pure_bind]
    exact evalDist_bind_congr ($ᵗ X : ProbComp X) _ _ fun x => hT x st hInv v

private theorem ShiftHM.lookup_pos {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    {q m rem t0 : ℕ} {tL : Option ℕ} (hq0 : 0 < q) (ht0 : 1 ≤ t0) (htH : healEpoch tL ≤ t0)
    (ik : I) :
    ShiftHM (T := T) (Sig := Sig) (K := K) (I := I) q m (rem + 1) rem tL
      (fun m' ks' => lookupSlotBucketAt q m' ks' tL t0 ik) := by
  constructor
  intro ks K_cont ⟨hF, hT⟩
  refine ⟨fun _ st hInv => ?_, fun _ st hInv v => ?_⟩
  · dsimp only [lookupSlotBucketAt]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hlk : (st.fTable t0).lookup ik with
    | some k =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hF k st (hInv.mono_rem (Nat.le_succ rem))
    | none =>
      simp only [StateT.run_bind, simulateQ_bind, _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
        StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, bind_assoc]
      let sIdx := q * (t0 - healEpoch tL) + (st.sessions t0).length
      let mkSt : K → LocalSlotBucketState T Sig K I := fun kUse =>
        { st with
          fTable := Function.update st.fTable t0 ((ik, kUse) :: st.fTable t0)
          sessions := Function.update st.sessions t0 (st.sessions t0 ++ [ik]) }
      by_cases hsm : sIdx = m
      · have hlt1 : sIdx < m + 1 := by omega
        have hnlt0 : ¬ (sIdx < m) := by omega
        simp only [sIdx] at hlt1 hnlt0
        simp only [hlt1, hnlt0, ↓reduceIte]
        have hupd_self : ∀ v : K, Function.update ks m v (q * (t0 - healEpoch tL) + (st.sessions t0).length) = v := by
          intro v; rw [show q * (t0 - healEpoch tL) + (st.sessions t0).length = m from hsm]; exact Function.update_self m v ks
        simp_rw [hupd_self]
        trans 𝒟[($ᵗ K : ProbComp K) >>= fun v =>
            K_cont (v, mkSt v) (m + 1) (Function.update ks m v)]
        · refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun v => ?_
          exact OracleComp.evalDist_bind_const ($ᵗ K : ProbComp K) _
        · refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun w => ?_
          have hInv' : SlotInv q m rem tL true (mkSt w) := by
            refine ⟨?_, ?_, ?_⟩
            · have ht0_ne : (0 : ℕ) ≠ t0 := by omega
              simp [mkSt, Function.update_of_ne ht0_ne, hInv.len_zero]
            · intro t' ht'
              by_cases htt : t' = t0
              · subst htt
                have := hInv.len_pos t' ht'
                simp [mkSt]; omega
              · simp [mkSt, Function.update_of_ne htt,
                  (hInv.mono_rem (Nat.le_succ rem)).len_pos t' ht']
            · simp only [true_iff]
              refine ⟨t0, (st.sessions t0).length, htH, ?_, hsm⟩
              simp [mkSt]
          exact hT w (mkSt w) hInv' w
      · have hiff_lt : (sIdx < m + 1) ↔ (sIdx < m) := by omega
        have hupd_ne : ∀ v : K, Function.update ks m v sIdx = ks sIdx := fun v =>
          Function.update_of_ne hsm v ks
        rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ K : ProbComp K) _).evalDist_eq]
        refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun kDrawn => ?_
        have hkUse : ∀ v : K,
            (if sIdx < m + 1 then Function.update ks m v sIdx else kDrawn) =
              (if sIdx < m then ks sIdx else kDrawn) := by
          intro v
          by_cases hlt : sIdx < m
          · have hlt' : sIdx < m + 1 := hiff_lt.mpr hlt
            simp [hlt, hlt', hupd_ne v]
          · have hlt' : ¬ (sIdx < m + 1) := fun hc => hlt (hiff_lt.mp hc)
            simp [hlt, hlt']
        let kUse := if sIdx < m then ks sIdx else kDrawn
        have hInv' : SlotInv q m rem tL false (mkSt kUse) := by
          refine ⟨?_, ?_, ?_⟩
          · have ht0_ne : (0 : ℕ) ≠ t0 := by omega
            simp [mkSt, Function.update_of_ne ht0_ne, hInv.len_zero]
          · intro t' ht'
            by_cases htt : t' = t0
            · subst htt
              have := hInv.len_pos t' ht'
              simp [mkSt]; omega
            · simp [mkSt, Function.update_of_ne htt,
                (hInv.mono_rem (Nat.le_succ rem)).len_pos t' ht']
          · simp only [Bool.false_eq_true, false_iff]
            rintro ⟨t1, i1, htH1, hi1, heq1⟩
            by_cases htt : t1 = t0
            · subst htt
              simp only [mkSt, Function.update_self, List.length_append, List.length_singleton] at hi1
              by_cases hi_eq : i1 = (st.sessions t1).length
              · subst hi_eq; exact hsm heq1
              · have hi_lt : i1 < (st.sessions t1).length := by omega
                exact Bool.false_ne_true (hInv.used_iff.mpr ⟨t1, i1, htH1, hi_lt, heq1⟩)
            · simp only [mkSt, Function.update_of_ne htt] at hi1
              exact Bool.false_ne_true (hInv.used_iff.mpr ⟨t1, i1, htH1, hi1, heq1⟩)
        simpa only [sIdx, mkSt, hkUse, kUse] using hF kUse (mkSt kUse) hInv'
  · dsimp only [lookupSlotBucketAt]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases hlk : (st.fTable t0).lookup ik with
    | some k =>
      simp only [StateT.run_pure, simulateQ_pure, pure_bind]
      exact hT k st (hInv.mono_rem (Nat.le_succ rem)) v
    | none =>
      simp only [StateT.run_bind, simulateQ_bind, _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
        StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, bind_assoc]
      have hsm : q * (t0 - healEpoch tL) + (st.sessions t0).length ≠ m :=
        hInv.slot_ne_m_of_true hq0 ht0 htH
      let sIdx := q * (t0 - healEpoch tL) + (st.sessions t0).length
      have hiff_lt : (sIdx < m + 1) ↔ (sIdx < m) := by omega
      refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun kDrawn => ?_
      have hkUse :
          (if sIdx < m + 1 then Function.update ks m v sIdx else kDrawn) =
            (if sIdx < m then ks sIdx else kDrawn) := by
        by_cases hlt : sIdx < m
        · have hlt' : sIdx < m + 1 := hiff_lt.mpr hlt
          simp only [hlt, hlt', ↓reduceIte]; exact Function.update_of_ne hsm v ks
        · have hlt' : ¬ (sIdx < m + 1) := fun hc => hlt (hiff_lt.mp hc)
          simp [hlt, hlt']
      let kUse := if sIdx < m then ks sIdx else kDrawn
      let st' : LocalSlotBucketState T Sig K I :=
        { st with
          fTable := Function.update st.fTable t0 ((ik, kUse) :: st.fTable t0)
          sessions := Function.update st.sessions t0 (st.sessions t0 ++ [ik]) }
      have hInv' : SlotInv q m rem tL true st' := by
        refine ⟨?_, ?_, ?_⟩
        · have ht0_ne : (0 : ℕ) ≠ t0 := by omega
          simp [st', Function.update_of_ne ht0_ne, hInv.len_zero]
        · intro t' ht'
          by_cases htt : t' = t0
          · subst htt; have := hInv.len_pos t' ht'; simp [st']; omega
          · simp [st', Function.update_of_ne htt,
              (hInv.mono_rem (Nat.le_succ rem)).len_pos t' ht']
        · simp only [true_iff]
          obtain ⟨t1, i1, htH1, hi1, heq1⟩ := hInv.used_iff.mp rfl
          refine ⟨t1, i1, htH1, ?_, heq1⟩
          by_cases htt : t1 = t0
          · subst htt; simp [st']; omega
          · simp [st', Function.update_of_ne htt, hi1]
      simpa only [sIdx, hkUse, kUse, st'] using hT kUse st' hInv' v

private theorem healEpoch_le_of_inStage2Bucket {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2Bucket 1 tL par t0 = true) :
    healEpoch tL ≤ t0 := by
  simp only [inStage2Bucket, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  cases tL with
  | none => simp [healEpoch]
  | some l => simp only [decide_eq_true_eq] at hbk; simp only [healEpoch]; omega

private theorem ShiftHM.root_pos {KR T Sig I K : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    {q m rem t0 : ℕ} (hq0 : 0 < q) (ht0 : 1 ≤ t0)
    (prng : PRFPRNG KR Sig I K) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (pl : Bool) (ik0 : I) (σ0 : Sig) :
    ShiftHM (T := T) (Sig := Sig) (K := K) (I := I) q m (rem + 1) rem tL
      (fun m' ks' => rootSlotBucketAt q m' ks' prng qep tL par t0 pl ik0 σ0) := by
  unfold rootSlotBucketAt
  dsimp only
  split_ifs with h1 h2 h3
  · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
  · exact ((ShiftHM.lift_sampleT (X := I) q m rem tL).bind fun ir =>
      (ShiftHM.lift_sampleT (X := K) q m rem tL).bind fun kS =>
        ShiftHM.pure_val q m rem tL ((prng.up σ0 ir).1, kS)).weaken (Nat.le_succ rem) le_rfl
  · exact (ShiftHM.lookup_pos hq0 ht0 (healEpoch_le_of_inStage2Bucket h3) ik0).bind fun kL =>
      ShiftHM.pure_val q m rem tL ((prng.up σ0 ik0).1, kL)
  · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl

private theorem ShiftHM.startSend_pos {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m rem t0 : ℕ} (hq0 : 0 < q) (ht0 : 1 ≤ t0)
    (mode : Option Bool) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (γ0 : Γ) (σ0 : Sig) (r0 : Option CCoins) :
    ShiftHM q m (rem + 1) rem tL (fun m' ks' =>
      (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par).startSend ctx P t0 γ0 σ0 r0) := by
  dsimp only [hooksSlotBucketOptAt]
  refine (ShiftHM.get_st q m (rem + 1) tL).bind fun h0 => ?_
  have hrest : ∀ (coins : CCoins), ShiftHM (T := T) (Sig := Sig) (K := K) (I := I) q m (rem + 1) rem tL
      (fun m' ks' => do
        let c := cka.send γ0 coins
        let (σ', kVal) ← rootSlotBucketAt q m' ks' prng qep tL par t0 (postLeak tL ctx) c.2.2 σ0
        modify fun s => { s with cache := Function.update s.cache t0 (some (c.2.1, σ', kVal)) }
        return some (c.1, c.2.1, σ', fs.initSender kVal)) := fun coins => by
    refine ShiftHM.bind (ShiftHM.root_pos hq0 ht0 prng qep tL par (postLeak tL ctx)
      (cka.send γ0 coins).2.2 σ0) fun ⟨σ', kVal⟩ => ?_
    exact ShiftHM.bind (ShiftHM.modify_other q m rem tL _ (fun _ => rfl)) fun _ =>
      ShiftHM.pure_val q m rem tL _
  split_ifs
  · refine ShiftHM.bind (ShiftHM.modify_other q m (rem + 1) tL _ (fun _ => rfl)) fun _ => ?_
    rcases r0 with _ | c0
    · exact ShiftHM.bind (ShiftHM.lift_sampleT q m (rem + 1) tL) hrest
    · exact ShiftHM.bind (ShiftHM.pure_val q m (rem + 1) tL c0) hrest
  · rcases r0 with _ | c0
    · exact ShiftHM.bind (ShiftHM.lift_sampleT q m (rem + 1) tL) hrest
    · exact ShiftHM.bind (ShiftHM.pure_val q m (rem + 1) tL c0) hrest


private theorem ShiftHM.startRecv_pos {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m rem t0 : ℕ} (hq0 : 0 < q) (ht0 : 1 ≤ t0)
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (γ0 : Γ) (σ0 : Sig) (tn0 : T) :
    ShiftHM q m (rem + 1) rem tL (fun m' ks' =>
      (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par).startRecv ctx P t0 γ0 σ0 tn0) := by
  dsimp only [hooksSlotBucketOptAt]
  refine (ShiftHM.get_st q m (rem + 1) tL).bind fun h0 => ?_
  rcases hhon : (match h0.cache t0 with
    | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
    | none => none) with _ | ⟨σc, kVal⟩
  · simp only [hhon]
    by_cases hm : (mode == some true) = true
    · simp only [hm, ↓reduceIte]
      split_ifs <;> exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h1 h2 h3
      · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
      · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
      · simp only [Bool.and_eq_true] at h1
        exact (ShiftHM.lookup_pos hq0 ht0 (healEpoch_le_of_inStage2Bucket h1.2)
          (cka.receive γ0 tn0).2).bind fun k' =>
            ShiftHM.pure_val q m rem tL _
      · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
  · simp only [hhon]
    exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl

private theorem ShiftHM.reveal_any {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS) :
    ShiftHM q m rem rem tL (fun m' ks' =>
      (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par).reveal ctx P vp) := by
  dsimp only [hooksSlotBucketOptAt]
  by_cases hfg : (mode == some false &&
      (!(decide (vp.tcur < healEpoch tL)) || !(decide (max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)))) = true
  · simp only [hfg, ↓reduceIte]
    exact ShiftHM.pure_val q m rem tL none
  · simp only [hfg, Bool.false_eq_true, ↓reduceIte]
    refine (ShiftHM.get_st q m rem tL).bind fun h0 => ?_
    split_ifs
    · exact ShiftHM.bind (ShiftHM.modify_other q m rem tL _ (fun _ => rfl)) fun _ =>
        ShiftHM.pure_val q m rem tL _
    · exact ShiftHM.pure_val q m rem tL _

private theorem ShiftHM.vSend_step {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m rem : ℕ} (hq0 : 0 < q) (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (m_msg : M) (pair : Option (M × M)) (r0 : Option CCoins) :
    ShiftHM q m (rem + 1) rem tL (fun m' ks' =>
      vSend (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par) ctx P vp m_msg pair r0) := by
  unfold vSend
  dsimp only
  by_cases hs : vp.id.sendsIn (vp.tcur + 1)
  · simp only [hs, ↓reduceIte, pure_bind]
    refine (ShiftHM.startSend_pos hq0 (Nat.succ_pos _) mode cka prng fs qep tL par
      ctx P vp.γ vp.root r0).bind fun o => ?_
    rcases o with _ | ⟨γ', T', σ', ss⟩
    · exact ShiftHM.pure_val q m rem tL none
    · dsimp only [hooksSlotBucketOptAt]
      simp only [pure_bind]
      exact ShiftHM.pure_val q m rem tL _
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rcases vp.vS with _ | ss
    · exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl
    · dsimp only [hooksSlotBucketOptAt]
      simp only [pure_bind]
      exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl

private theorem ShiftHM.vRecv_step {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m rem : ℕ} (hq0 : 0 < q) (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) :
    ShiftHM q m (rem + 1) rem tL (fun m' ks' =>
      vRecv (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par) ctx P vp c rec) := by
  rcases c with ⟨⟨t_hdr, optTn⟩, e_ct⟩
  unfold vRecv
  dsimp only
  by_cases hg : (vp.id.sendsIn t_hdr || decide (vp.tcur + 1 < t_hdr)) = true
  · simp only [hg, ↓reduceIte]
    exact (ShiftHM.pure_val q m rem tL (some none)).weaken (Nat.le_succ rem) le_rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : t_hdr = vp.tcur + 1
    · subst heq
      simp only [↓reduceIte]
      rcases optTn with _ | Tn
      · simp only [pure_bind]
        exact (ShiftHM.pure_val q m rem tL (some none)).weaken (Nat.le_succ rem) le_rfl
      · refine (ShiftHM.startRecv_pos (t0 := vp.tcur + 1) hq0 (by omega) mode cka prng fs qep tL par
          ctx P vp.γ vp.root Tn).bind fun o => ?_
        rcases o with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [pure_bind]; exact ShiftHM.pure_val q m rem tL none
        · simp only [pure_bind]; exact ShiftHM.pure_val q m rem tL (some none)
        · dsimp only [hooksSlotBucketOptAt]
          simp only [pure_bind, Function.update_self]
          rcases fs.receive rs (vp.tcur + 1, some Tn) e_ct with _ | ⟨v', i', msg'⟩ <;>
            exact ShiftHM.pure_val q m rem tL _
    · simp only [heq, ↓reduceIte, pure_bind]
      rcases vp.vR t_hdr with _ | rs
      · exact (ShiftHM.pure_val q m rem tL (some none)).weaken (Nat.le_succ rem) le_rfl
      · dsimp only [hooksSlotBucketOptAt]
        simp only [pure_bind]
        rcases fs.receive rs (t_hdr, optTn) e_ct with _ | ⟨v', i', msg'⟩ <;>
          exact (ShiftHM.pure_val q m rem tL _).weaken (Nat.le_succ rem) le_rfl

private theorem commitE_hooksSlotBucketAt_run {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (q m' : ℕ) (ks' : ℕ → K) (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s : Ctx Γ T Sig SS RS M E) (P : Party) (old new : VP Γ T Sig SS RS) (pos : Pos)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalSlotBucketState T Sig K I)) :
    (commitE (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par) s P old new pos).run es =
      pure (some { (s.accept P new pos) with st := Function.update (s.accept P new pos).st P new }, es) := by
  unfold commitE
  dsimp only
  simp [hooksSlotBucketOptAt, StateT.run_bind, StateT.run_pure]

private theorem ShiftEM_raw_step {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m rem : ℕ} (hq0 : 0 < q) (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (qdf : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (g0 : Ctx Γ T Sig SS RS M E) (ab0 : Bool) (ks : ℕ → K)
    (K_cont : (((_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range qdf ×
        Ctx Γ T Sig SS RS M E × Bool) × LocalSlotBucketState T Sig K I) →
      ℕ → (ℕ → K) → ProbComp Bool)
    (hC : ShiftCont q m rem tL ks K_cont) :
    ShiftCont q m (rem + 1) tL ks (fun ⟨(_ : Unit), st⟩ m' ks' =>
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (.inr qdf)).run
          { g := g0, h := st, abort := ab0 }) >>=
        fun ⟨r, es'⟩ => K_cont ((r, es'.g, es'.abort), es'.h) m' ks') := by
  have hPure : ∀ r g' ab',
      ShiftCont q m (rem + 1) tL ks (fun ⟨(_ : Unit), st⟩ m' ks' =>
        K_cont ((r, g', ab'), st) m' ks') := fun r g' ab' =>
    ⟨fun _ st hi => hC.1 (r, g', ab') st (hi.mono_rem (Nat.le_succ rem)),
     fun _ st hi v => hC.2 (r, g', ab') st (hi.mono_rem (Nat.le_succ rem)) v⟩
  rcases qdf with ((((⟨P, m_msg, r0⟩ | ⟨P, m₀, m₁, r0⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · by_cases h0 : (ab0 || g0.win) = true
    · obtain ⟨hF, hT⟩ := hPure none g0 ab0
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hF () st hi
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hT () st hi v
    · rcases hep : g0.epMgmt 3 qep P r0.isSome with _ | s₁
      · obtain ⟨hF, hT⟩ := hPure none g0 ab0
        refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, hep, StateT.run_pure, simulateQ_pure]
          exact hF () st hi
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, hep, StateT.run_pure, simulateQ_pure]
          exact hT () st hi v
      · let K_vs : (Option (VP Γ T Sig SS RS × (Header T × E)) × LocalSlotBucketState T Sig K I) →
            ℕ → (ℕ → K) → ProbComp Bool := fun ⟨out, st1⟩ m' ks' =>
          match out with
          | none => K_cont ((none, g0, true), st1) m' ks'
          | some (st', ct) =>
            K_cont ((some ct, s₁.record 3 P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m_msg, ct⟩ false, ab0),
              st1) m' ks'
        have hC_vs : ShiftCont q m rem tL ks K_vs := by
          refine ⟨fun out st1 hi => ?_, fun out st1 hi v => ?_⟩
          · rcases out with _ | ⟨st', ct⟩ <;> exact hC.1 _ st1 hi
          · rcases out with _ | ⟨st', ct⟩ <;> exact hC.2 _ st1 hi v
        obtain ⟨hF, hT⟩ := (ShiftHM.vSend_step hq0 mode cka prng fs qep tL par s₁ P (s₁.st P)
          m_msg none r0).run ks K_vs hC_vs
        have hEqRun : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
                (.inr (.inl (.inl (.inl (.inl (.inl (P, m_msg, r0)))))))).run
                { g := g0, h := st, abort := ab0 }) >>=
              (fun ⟨r, es'⟩ => K_cont ((r, es'.g, es'.abort), es'.h) m' ks') =
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((vSend (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                s₁ P (s₁.st P) m_msg none r0).run st) >>=
              fun z => K_vs z m' ks' := by
          intro m' ks' st
          simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, hep, liftH_run_eq, abortE, simulateQ_bind, bind_assoc]
          refine bind_congr fun ⟨out, st1⟩ => ?_
          rcases out with _ | ⟨st', ct⟩ <;>
            simp [StateT.run_modify, simulateQ_pure, K_vs]
        exact ⟨fun _ st hi => by simpa only [hEqRun] using hF () st hi,
               fun _ st hi v => by simpa only [hEqRun] using hT () st hi v⟩
  · obtain ⟨hF, hT⟩ := hPure none g0 ab0
    refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        challEBucket, StateT.run_pure, simulateQ_pure, pure_bind]
      exact hF () st hi
    · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        challEBucket, StateT.run_pure, simulateQ_pure, pure_bind]
      exact hT () st hi v
  · by_cases h0 : (ab0 || g0.win) = true
    · obtain ⟨hF, hT⟩ := hPure none g0 ab0
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          deliverE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hF () st hi
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          deliverE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hT () st hi v
    · rcases htr : g0.inTransit P.other c with _ | r
      · obtain ⟨hF, hT⟩ := hPure none g0 ab0
        refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            deliverE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, htr, StateT.run_pure, simulateQ_pure]
          exact hF () st hi
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            deliverE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, htr, StateT.run_pure, simulateQ_pure]
          exact hT () st hi v
      · let must := (bucketAuthCfg (Msg := M) 1 tL par).deliverWin && g0.mustBeCorrect fs.maxSkip P r
        let K_vr : (Option (Option (VP Γ T Sig SS RS × ℕ × ℕ × M)) × LocalSlotBucketState T Sig K I) →
            ℕ → (ℕ → K) → ProbComp Bool := fun ⟨out, st1⟩ m' ks' =>
          match out with
          | none => K_cont ((none, g0, true), st1) m' ks'
          | some none =>
            K_cont ((some .rejected, if must then { g0 with win := true } else g0, ab0), st1) m' ks'
          | some (some (st', t', i', msg')) =>
            let s₁ := { (g0.accept P st' r.pos) with
                        st := Function.update (g0.accept P st' r.pos).st P st' }
            let bad := must && !(decide ((t', i', msg') = (r.pos.epoch, r.pos.idx, r.msg)))
            K_cont ((some (.accepted t' i' (if g0.chall.contains r.pos then none else some msg')),
              if bad then { s₁ with win := true } else s₁, ab0), st1) m' ks'
        have hC_vr : ShiftCont q m rem tL ks K_vr := by
          refine ⟨fun out st1 hi => ?_, fun out st1 hi v => ?_⟩
          · rcases out with _ | (_ | ⟨st', t', i', msg'⟩) <;> exact hC.1 _ st1 hi
          · rcases out with _ | (_ | ⟨st', t', i', msg'⟩) <;> exact hC.2 _ st1 hi v
        obtain ⟨hF, hT⟩ := (ShiftHM.vRecv_step hq0 mode cka prng fs qep tL par g0 P (g0.st P)
          c (some r)).run ks K_vr hC_vr
        have hEqRun : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
                (.inr (.inl (.inl (.inl (.inr (P, c))))))).run
                { g := g0, h := st, abort := ab0 }) >>=
              (fun ⟨res, es'⟩ => K_cont ((res, es'.g, es'.abort), es'.h) m' ks') =
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((vRecv (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                g0 P (g0.st P) c (some r)).run st) >>=
              fun z => K_vr z m' ks' := by
          intro m' ks' st
          simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            deliverE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, htr, liftH_run_eq, abortE, simulateQ_bind, bind_assoc]
          refine bind_congr fun ⟨out, st1⟩ => ?_
          rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
          · simp [StateT.run_modify, simulateQ_pure, K_vr]
          · by_cases hm : must = true <;>
              simp [must, hm, StateT.run_modify, StateT.run_pure, simulateQ_pure, K_vr]
          · dsimp only [K_vr]
            simp only [commitE_hooksSlotBucketAt_run, StateT.run_bind, StateT.run_pure,
              simulateQ_bind, simulateQ_pure, pure_bind]
            by_cases hbad : (must && !(decide ((t', i', msg') = (r.pos.epoch, r.pos.idx, r.msg)))) = true <;>
              simp only [must, hbad, Bool.false_eq_true, ↓reduceIte, StateT.run_modify,
                simulateQ_pure, pure_bind]
        exact ⟨fun _ st hi => by simpa only [hEqRun] using hF () st hi,
               fun _ st hi v => by simpa only [hEqRun] using hT () st hi v⟩
  · by_cases h0 : (ab0 || g0.win || (g0.inTransit P.other c).isSome || !(g0.safeInj 3)) = true
    · obtain ⟨hF, hT⟩ := hPure none g0 ab0
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          injectE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hF () st hi
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          injectE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hT () st hi v
    · let K_vr : (Option (Option (VP Γ T Sig SS RS × ℕ × ℕ × M)) × LocalSlotBucketState T Sig K I) →
          ℕ → (ℕ → K) → ProbComp Bool := fun ⟨out, st1⟩ m' ks' =>
        match out with
        | none => K_cont ((none, g0, true), st1) m' ks'
        | some none => K_cont ((some .rejected, g0, ab0), st1) m' ks'
        | some (some (st', t', i', msg')) =>
          if qep + 1 < t' then K_cont ((some .rejected, g0, ab0), st1) m' ks'
          else
            let pos : Pos := ⟨P.other, t', i'⟩
            if g0.trivial 3 pos then
              let s₁ := { (g0.accept P st' pos) with
                          st := Function.update (g0.accept P st' pos).st P st' }
              K_cont ((some (.accepted t' i' (some msg')), s₁, ab0), st1) m' ks'
            else
              let g' := if (bucketAuthCfg (Msg := M) 1 tL par).injectFull t' then
                { g0 with win := true } else g0
              K_cont ((some .rejected, g', ab0), st1) m' ks'
      have hC_vr : ShiftCont q m rem tL ks K_vr := by
        refine ⟨fun out st1 hi => ?_, fun out st1 hi v => ?_⟩
        · rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
          · exact hC.1 _ st1 hi
          · exact hC.1 _ st1 hi
          · dsimp only [K_vr]; split_ifs <;> exact hC.1 _ st1 hi
        · rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
          · exact hC.2 _ st1 hi v
          · exact hC.2 _ st1 hi v
          · dsimp only [K_vr]; split_ifs <;> exact hC.2 _ st1 hi v
      obtain ⟨hF, hT⟩ := (ShiftHM.vRecv_step hq0 mode cka prng fs qep tL par g0 P (g0.st P)
        c none).run ks K_vr hC_vr
      have hEqRun : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
              (.inr (.inl (.inl (.inr (P, c)))))).run
              { g := g0, h := st, abort := ab0 }) >>=
            (fun ⟨res, es'⟩ => K_cont ((res, es'.g, es'.abort), es'.h) m' ks') =
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((vRecv (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              g0 P (g0.st P) c none).run st) >>=
            fun z => K_vr z m' ks' := by
        intro m' ks' st
        simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          injectE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
          ↓reduceIte, liftH_run_eq, abortE, simulateQ_bind, bind_assoc]
        refine bind_congr fun ⟨out, st1⟩ => ?_
        rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
        · simp [StateT.run_modify, simulateQ_pure, K_vr]
        · simp [StateT.run_pure, simulateQ_pure, K_vr]
        · dsimp only [K_vr]
          split_ifs <;>
            simp_all [commitE_hooksSlotBucketAt_run, StateT.run_bind, StateT.run_modify,
              StateT.run_pure, simulateQ_pure]
      exact ⟨fun _ st hi => by simpa only [hEqRun] using hF () st hi,
             fun _ st hi v => by simpa only [hEqRun] using hT () st hi v⟩
  · by_cases h0 : (ab0 || g0.win || !(g0.corrAllowedPaper P)) = true
    · obtain ⟨hF, hT⟩ := hPure none g0 ab0
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hF () st hi
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hT () st hi v
    · let K_rev : (Option (PartyState Γ T Sig SS RS) × LocalSlotBucketState T Sig K I) →
          ℕ → (ℕ → K) → ProbComp Bool := fun ⟨out, st1⟩ m' ks' =>
        match out with
        | none => K_cont ((none, g0, true), st1) m' ks'
        | some stP => K_cont ((some stP, g0.afterCorr P, ab0), st1) m' ks'
      have hC_rev : ShiftCont q m rem tL ks K_rev := by
        refine ⟨fun out st1 hi => ?_, fun out st1 hi v => ?_⟩
        · rcases out with _ | stP <;> exact hC.1 _ st1 hi
        · rcases out with _ | stP <;> exact hC.2 _ st1 hi v
      obtain ⟨hF, hT⟩ := ((ShiftHM.reveal_any mode q m rem cka prng fs qep tL par g0 P (g0.st P)).weaken
        (Nat.le_succ rem) le_rfl).run ks K_rev hC_rev
      have hEqRun : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
              (.inr (.inl (.inr P)))).run
              { g := g0, h := st, abort := ab0 }) >>=
            (fun ⟨res, es'⟩ => K_cont ((res, es'.g, es'.abort), es'.h) m' ks') =
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            (((hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par).reveal g0 P (g0.st P)).run st) >>=
            fun z => K_rev z m' ks' := by
        intro m' ks' st
        simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
          ↓reduceIte, liftH_run_eq, abortE, simulateQ_bind, bind_assoc]
        refine bind_congr fun ⟨out, st1⟩ => ?_
        rcases out with _ | stP <;>
          simp [StateT.run_modify, simulateQ_pure, K_rev]
      exact ⟨fun _ st hi => by simpa only [hEqRun] using hF () st hi,
             fun _ st hi v => by simpa only [hEqRun] using hT () st hi v⟩
  · by_cases h0 : (ab0 || g0.win) = true
    · obtain ⟨hF, hT⟩ := hPure none g0 ab0
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
          deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hF () st hi
      · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
          deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, ↓reduceIte,
          StateT.run_pure, simulateQ_pure]
        exact hT () st hi v
    · rcases htr : g0.inTransit P.other c with _ | r
      · obtain ⟨hF, hT⟩ := hPure none g0 ab0
        refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
            deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, htr, StateT.run_pure, simulateQ_pure]
          exact hF () st hi
        · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
            deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
            ↓reduceIte, htr, StateT.run_pure, simulateQ_pure]
          exact hT () st hi v
      · dsimp only
        by_cases h1 : ((g0.inTransit P.other c').isSome || g0.comp.contains r.pos || c.1 != c'.1) = true
        · obtain ⟨hF, hT⟩ := hPure none g0 ab0
          refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
          · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
              deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
              ↓reduceIte, htr, h1, StateT.run_pure, simulateQ_pure]
            exact hF () st hi
          · simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
              deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
              ↓reduceIte, htr, h1, StateT.run_pure, simulateQ_pure]
            exact hT () st hi v
        · let K_vr : (Option (Option (VP Γ T Sig SS RS × ℕ × ℕ × M)) × LocalSlotBucketState T Sig K I) →
              ℕ → (ℕ → K) → ProbComp Bool := fun ⟨out, st1⟩ m' ks' =>
            match out with
            | none => K_cont ((none, g0, true), st1) m' ks'
            | some none => K_cont ((some .rejected, g0, ab0), st1) m' ks'
            | some (some (st', t', i', msg')) =>
              if (decide (qep + 1 < t') || t' != r.pos.epoch) then
                K_cont ((some .rejected, g0, ab0), st1) m' ks'
              else
                let pos : Pos := ⟨P.other, t', i'⟩
                if g0.trivial 3 pos then
                  let s₁ := { (g0.accept P st' pos) with
                              st := Function.update (g0.accept P st' pos).st P st' }
                  K_cont ((some (.accepted t' i' (some msg')), s₁, ab0), st1) m' ks'
                else
                  let g' := if (bucketAuthCfg (Msg := M) 1 tL par).injectFull t' then
                    { g0 with win := true } else g0
                  K_cont ((some .rejected, g', ab0), st1) m' ks'
          have hC_vr : ShiftCont q m rem tL ks K_vr := by
            refine ⟨fun out st1 hi => ?_, fun out st1 hi v => ?_⟩
            · rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
              · exact hC.1 _ st1 hi
              · exact hC.1 _ st1 hi
              · dsimp only [K_vr]; split_ifs <;> exact hC.1 _ st1 hi
            · rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
              · exact hC.2 _ st1 hi v
              · exact hC.2 _ st1 hi v
              · dsimp only [K_vr]; split_ifs <;> exact hC.2 _ st1 hi v
          obtain ⟨hF, hT⟩ := (ShiftHM.vRecv_step hq0 mode cka prng fs qep tL par g0 P (g0.st P)
            c' none).run ks K_vr hC_vr
          have hEqRun : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
              simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                  3 qep fs.maxSkip (bucketAuthCfg 1 tL par)
                  (.inr (.inr (P, c, c')))).run
                  { g := g0, h := st, abort := ab0 }) >>=
                (fun ⟨res, es'⟩ => K_cont ((res, es'.g, es'.abort), es'.h) m' ks') =
              simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                ((vRecv (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                  g0 P (g0.st P) c' none).run st) >>=
                fun z => K_vr z m' ks' := by
            intro m' ks' st
            simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr,
              deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, h0, Bool.false_eq_true,
              ↓reduceIte, htr, h1, liftH_run_eq, abortE, simulateQ_bind, bind_assoc]
            refine bind_congr fun ⟨out, st1⟩ => ?_
            rcases out with _ | (_ | ⟨st', t', i', msg'⟩)
            · simp [StateT.run_modify, simulateQ_pure, K_vr]
            · simp [StateT.run_pure, simulateQ_pure, K_vr]
            · dsimp only [K_vr]
              by_cases hbad : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
              · simp only [hbad, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                by_cases htriv : g0.trivial 3 ⟨P.other, t', i'⟩ = true
                · simp only [htriv, ↓reduceIte, commitE_hooksSlotBucketAt_run, StateT.run_bind,
                    StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
                · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                  by_cases hfull : (bucketAuthCfg (Msg := M) 1 tL par).injectFull t' = true <;>
                    simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
                      StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
          exact ⟨fun _ st hi => by simpa only [hEqRun] using hF () st hi,
                 fun _ st hi v => by simpa only [hEqRun] using hT () st hi v⟩

private theorem probComp_bind_congr_support {α β : Type} (oa : ProbComp α)
    (f g : α → ProbComp β) (h : ∀ x ∈ support oa, f x = g x) :
    (oa >>= f) = (oa >>= g) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp only [pure_bind]
    exact h a (by simp)
  | query_bind t r ih =>
    simp only [bind_assoc]
    exact bind_congr fun u => ih u fun x hx =>
      h x (by rw [mem_support_bind_iff]; exact ⟨u, by simp, hx⟩)

private theorem lookupSlotBucketAt_cache_eq {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (q m' : ℕ) (ks' : ℕ → K) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (s : LocalSlotBucketState T Sig K I) :
    ∀ z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((lookupSlotBucketAt q m' ks' tL t0 ik).run s)), z.2.cache = s.cache := by
  intro z hz
  unfold lookupSlotBucketAt at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hlk : (s.fTable t0).lookup ik with _ | k
  · simp only [hlk, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
      simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, rfl⟩ := hz; rfl
  · simp only [hlk, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl

private theorem startRecv_hooksSlotBucketOptAt_cache_eq
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m' : ℕ) (ks' : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (t0 : ℕ) (γ0 : Γ) (σ0 : Sig) (tn0 : T)
    (s : LocalSlotBucketState T Sig K I) :
    ∀ z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (((hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par).startRecv
        ctx P t0 γ0 σ0 tn0).run s)), z.2.cache = s.cache := by
  intro z hz
  dsimp only [hooksSlotBucketOptAt] at hz
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  rcases hhon : (match s.cache t0 with
    | some (tCached, σc, kVal) => if tCached = tn0 then some (σc, kVal) else none
    | none => none) with _ | ⟨σc, kVal⟩
  · simp only [hhon] at hz
    split_ifs at hz
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨_, s1⟩, hs1, rfl⟩ := hz
      exact lookupSlotBucketAt_cache_eq q m' ks' tL t0 _ s _ hs1
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
  · simp only [hhon, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl

private theorem vRecv_hooksSlotBucketOptAt_cache_eq
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m' : ℕ) (ks' : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (c : Header T × E) (rec : Option (Record M (Header T × E)))
    (s : LocalSlotBucketState T Sig K I) :
    ∀ z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((vRecv (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
        ctx P vp c rec).run s)), z.2.cache = s.cache := by
  intro z hz
  rcases c with ⟨⟨t_hdr, optTn⟩, e_ct⟩
  unfold vRecv at hz
  dsimp only at hz
  by_cases hg : (vp.id.sendsIn t_hdr || decide (vp.tcur + 1 < t_hdr)) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases ht : t_hdr = vp.tcur + 1
    · subst ht
      simp only [↓reduceIte] at hz
      rcases optTn with _ | Tn
      · simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz; rfl
      · simp only [StateT.run_bind, pure_bind, simulateQ_bind,
          mem_support_bind_iff] at hz
        obtain ⟨⟨out, s1⟩, hs1, hz2⟩ := hz
        have hc1 := startRecv_hooksSlotBucketOptAt_cache_eq mode q m' ks' cka prng fs qep tL par
          ctx P (vp.tcur + 1) vp.γ vp.root Tn s _ hs1
        rcases out with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
          subst hz2; exact hc1
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
          subst hz2; exact hc1
        · dsimp only [hooksSlotBucketOptAt] at hz2
          simp only [Function.update_self, pure_bind] at hz2
          rcases hrec : fs.receive rs (vp.tcur + 1, some Tn) e_ct with _ | ⟨rs', i', m'⟩ <;>
            (simp only [hrec, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2;
             subst hz2; exact hc1)
    · simp only [ht, ↓reduceIte, pure_bind] at hz
      rcases hvr : vp.vR t_hdr with _ | rs
      · simp only [hvr, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
      · simp only [hvr] at hz
        dsimp only [hooksSlotBucketOptAt] at hz
        simp only [pure_bind] at hz
        rcases hrec : fs.receive rs (t_hdr, optTn) e_ct with _ | ⟨rs', i', m'⟩ <;>
          (simp only [hrec, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz;
           subst hz; rfl)

private theorem injectE_hooksSlotBucketOptAt_cache_eq
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (q m' : ℕ) (ks' : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (P : Party) (c : Header T × E)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) (LocalSlotBucketState T Sig K I)) :
    ∀ z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
        3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (.inr (.inl (.inl (.inr (P, c)))))).run es)),
      z.2.h.cache = es.h.cache := by
  intro z hz
  simp only [implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    injectE, StateT.run_bind, StateT.run_get, pure_bind] at hz
  split_ifs at hz
  · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  · rw [StateT.run_bind, liftH_run_eq] at hz
    simp only [simulateQ_bind, bind_assoc, pure_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨out, s1⟩, hs1, hz2⟩ := hz
    have hc1 := vRecv_hooksSlotBucketOptAt_cache_eq mode q m' ks' cka prng fs qep tL par
      es.g P (es.g.st P) c none es.h _ hs1
    rcases out with _ | (_ | ⟨vp', t', i', m'⟩)
    · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
      subst hz2; exact hc1
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
      subst hz2; exact hc1
    · dsimp only at hz2
      split_ifs at hz2
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
        subst hz2; exact hc1
      · rw [StateT.run_bind, commitE_hooksSlotBucketAt_run] at hz2
        simp only [pure_bind, pure_bind] at hz2
        subst hz2; exact hc1
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
        subst hz2; exact hc1
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz2
        subst hz2; exact hc1

private def forgedWinEpStep {Γ T Sig SS RS M CCoins E K I : Type} [DecidableEq T]
    (qdf : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (g0 g1 : Ctx Γ T Sig SS RS M E) (st1 : LocalSlotBucketState T Sig K I)
    (winEp0 : Option ℕ) : Option ℕ :=
  if !g0.win && g1.win then
    match qdf with
    | .inl (.inl (.inr (P, c))) =>
      if decide (c.1.1 = (g0.st P).tcur + 1) && !isHonestHdrSlotBucket st1 c.1 then
        some c.1.1
      else winEp0
    | _ => winEp0
  else winEp0

private theorem ShiftEM_simulateQ {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {q m : ℕ} (hq0 : 0 < q)
    (mode : Option Bool)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) Bool)
    {rem : ℕ}
    (hoa : oa.IsQueryBoundP (· matches .inr _) rem)
    (g0 : Ctx Γ T Sig SS RS M E) (ab0 : Bool) (winEp0 : Option ℕ)
    (ks : ℕ → K) :
    ShiftCont (α := Unit) q m rem tL ks (fun ⟨_, st⟩ m' ks' =>
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) oa).run
          ({ g := g0, h := st, abort := ab0 }, winEp0)) >>=
        fun ⟨bOut, (esOut, winEpOut)⟩ =>
          pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))) := by
  induction oa using OracleComp.inductionOn generalizing rem g0 ab0 winEp0 with
  | pure a =>
    refine ⟨fun _ st _ => ?_, fun _ st _ _ => ?_⟩
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact OracleComp.evalDist_bind_const ($ᵗ K : ProbComp K) _
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    rcases t with n | qdf
    · have hcont : ∀ u, (cont u).IsQueryBoundP (· matches .inr _) rem :=
        fun u => by simpa using hoa.2 u
      have hEq : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket)
              (liftM (OracleSpec.query (spec := unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
                (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) (.inl n)) >>= cont)).run
              ({ g := g0, h := st, abort := ab0 }, winEp0)) >>=
            (fun ⟨bOut, (esOut, winEpOut)⟩ =>
              pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))) =
          (query (spec := unifSpec) n : ProbComp _) >>= fun u =>
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) (cont u)).run
                ({ g := g0, h := st, abort := ab0 }, winEp0)) >>=
              fun ⟨bOut, (esOut, winEpOut)⟩ =>
                pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut)))) := by
        intro m' ks' st
        have hnot : (!g0.win && g0.win) = false := by cases g0.win <;> rfl
        rcases mode with _ | (_ | _) <;>
          simp [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, StateT.run_mk, implEDFPaperBucketMode, withWinEpDFMode,
            withWinEpDF, implEDFPaperBucketRaw, coinsE, StateT.run_lift, bind_map_left,
            _root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch,
            _root_.CryptoGames.SM.Construction.AuthL11.lImpl]
      refine ⟨fun _ st hi => ?_, fun _ st hi v => ?_⟩
      · simp_rw [hEq]
        rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K)
          (query (spec := unifSpec) n : ProbComp _) _).evalDist_eq]
        exact evalDist_bind_congr (query (spec := unifSpec) n : ProbComp _) _ _ fun u =>
          (ih u (hcont u) g0 ab0 winEp0).1 () st hi
      · simp_rw [hEq]
        exact evalDist_bind_congr (query (spec := unifSpec) n : ProbComp _) _ _ fun u =>
          (ih u (hcont u) g0 ab0 winEp0).2 () st hi v
    · rcases rem with _ | rem'
      · exact absurd (hoa.1.resolve_left (by simp)) (Nat.not_lt_zero _)
      have hcont : ∀ u, (cont u).IsQueryBoundP (· matches .inr _) rem' :=
        fun u => by simpa using hoa.2 u
      let K_step : (((_root_.CryptoGames.SM.Construction.DeliverForge.specDF
          (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range qdf ×
            Ctx Γ T Sig SS RS M E × Bool) × LocalSlotBucketState T Sig K I) →
          ℕ → (ℕ → K) → ProbComp Bool := fun ⟨(u, g1, ab1), st1⟩ m' ks' =>
        let winEp1 :=
          if mode != some false then
            if !g0.win && g1.win then
              _root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch
                (St := PartyState Γ T Sig SS RS) (fun c => c.1.1) (.inr qdf)
            else winEp0
          else
            forgedWinEpStep qdf g0 g1 st1 winEp0
        simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
            3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) (cont u)).run
            ({ g := g1, h := st1, abort := ab1 }, winEp1)) >>=
          fun ⟨bOut, (esOut, winEpOut)⟩ =>
            pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))
      have hC_step : ShiftCont q m rem' tL ks K_step :=
        ⟨fun ⟨u, g1, ab1⟩ st1 => (ih u (hcont u) g1 ab1 _).1 () st1,
         fun ⟨u, g1, ab1⟩ st1 => (ih u (hcont u) g1 ab1 _).2 () st1⟩
      obtain ⟨hF, hT⟩ := ShiftEM_raw_step hq0 mode cka prng fs qep tL par qdf g0 ab0 ks K_step hC_step
      have hEq : ∀ m' ks' (st : LocalSlotBucketState T Sig K I),
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket)
              (liftM (OracleSpec.query (spec := unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
                (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) (.inr qdf)) >>= cont)).run
              ({ g := g0, h := st, abort := ab0 }, winEp0)) >>=
            (fun ⟨bOut, (esOut, winEpOut)⟩ =>
              pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))) =
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((implEDFPaperBucketRaw (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
              3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (.inr qdf)).run
              { g := g0, h := st, abort := ab0 }) >>=
            fun ⟨r, es'⟩ => K_step ((r, es'.g, es'.abort), es'.h) m' ks' := by
        intro m' ks' st
        by_cases hmf : (mode != some false) = true
        · simp [hmf, simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_map, StateT.run_bind, StateT.run_mk, implEDFPaperBucketMode, withWinEpDFMode,
            withWinEpDF, K_step]
        · simp only [Bool.not_eq_true] at hmf
          simp only [hmf, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_query,
            OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, StateT.run_mk,
            implEDFPaperBucketMode, withWinEpDFMode, bind_assoc, pure_bind, K_step]
          refine probComp_bind_congr_support _ _ _ fun ⟨r, es'⟩ hmem => ?_
          rcases qdf with (((( _ | _ ) | _ ) | ⟨P, c⟩) | _) | _
          · rfl
          · rfl
          · rfl
          · have hc := injectE_hooksSlotBucketOptAt_cache_eq mode q m' ks' cka prng fs qep tL par
              P c { g := g0, h := st, abort := ab0 } (r, es') hmem
            have hhon : isHonestHdrSlotBucket st c.1 = isHonestHdrSlotBucket es'.h c.1 := by
              dsimp only [isHonestHdrSlotBucket, isHonestHdrLocalBucket, toLocalBucketState]
              rw [hc]
            dsimp only [forgedWinEpStep]
            rw [hhon]
          · rfl
          · rfl
      exact ⟨fun _ st hi => by simpa only [hEq] using hF () st hi,
             fun _ st hi v => by simpa only [hEq] using hT () st hi v⟩

private theorem localSlotBucketOptAt_step_evalDist_eq {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q m : ℕ} (hq0 : 0 < q) (mode : Option Bool) (ks : ℕ → K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    𝒟[($ᵗ K : ProbComp K) >>= fun v =>
        localSlotBucketOptAt mode q (m + 1) (Function.update ks m v) cka prng fs lam qep tL par A] =
      𝒟[localSlotBucketOptAt mode q m ks cka prng fs lam qep tL par A] := by
  unfold MakesAtMostQueriesDF at hq
  have hUnfold : ∀ m' ks',
      localSlotBucketOptAt mode q m' ks' cka prng fs lam qep tL par A =
        (($ᵗ KR : ProbComp KR) >>= fun kr => ($ᵗ KC : ProbComp KC) >>= fun kc =>
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((rootSlotBucketAt q m' ks' prng qep tL par 0 false lam (prng.init kr)).run {}) >>=
            fun ⟨⟨σ, kVal⟩, s0⟩ =>
              let parties := mkParties (cka.initA kc) (cka.initB kc) σ
                (fs.initSender kVal) (fs.initReceiver kVal)
              let g0 : Ctx Γ T Sig SS RS M E :=
                { st := fun P => match P with | .A => parties.1 | .B => parties.2, b := false }
              simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
                  3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) A).run
                  ({ g := g0, h := s0, abort := false }, none)) >>=
                fun ⟨bOut, (esOut, winEpOut)⟩ =>
                  pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))) := by
    intro m' ks'
    unfold localSlotBucketOptAt engRunDFPaperBucketMode initSlotBucketAt
    rw [map_eq_bind_pure_comp]
    simp only [StateT.run_bind, _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
      StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind, Function.comp_def]
    rfl
  simp_rw [hUnfold]
  rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ KR : ProbComp KR) _).evalDist_eq]
  refine evalDist_bind_congr ($ᵗ KR : ProbComp KR) _ _ fun kr => ?_
  rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ KC : ProbComp KC) _).evalDist_eq]
  refine evalDist_bind_congr ($ᵗ KC : ProbComp KC) _ _ fun kc => ?_
  let K_init : ((Sig × K) × LocalSlotBucketState T Sig K I) → ℕ → (ℕ → K) → ProbComp Bool :=
    fun ⟨⟨σ, kVal⟩, s0⟩ m' ks' =>
      let parties := mkParties (cka.initA kc) (cka.initB kc) σ
        (fs.initSender kVal) (fs.initReceiver kVal)
      let g0 : Ctx Γ T Sig SS RS M E :=
        { st := fun P => match P with | .A => parties.1 | .B => parties.2, b := false }
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((simulateQ (implEDFPaperBucketMode (hooksSlotBucketOptAt mode q m' ks' cka prng fs qep tL par)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrSlotBucket) A).run
          ({ g := g0, h := s0, abort := false }, none)) >>=
        fun ⟨bOut, (esOut, winEpOut)⟩ =>
          pure (bucketRawOut 3 tL (some (bOut, (esOut, winEpOut))))
  have hSim : ∀ (σ : Sig) (kVal : K),
      ShiftCont (α := Unit) q m q tL ks (fun ⟨_, s0⟩ m' ks' => K_init ((σ, kVal), s0) m' ks') := by
    intro σ kVal
    exact ShiftEM_simulateQ hq0 mode cka prng fs qep tL par A
      (rem := q) (by convert hq using 1; funext x; rcases x with _ | _ <;> rfl) _ false none ks
  have hInvEmpty : SlotInv q m q tL false ({} : LocalSlotBucketState T Sig K I) := by
    refine ⟨by simp, fun _ _ => by simp, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t0, i, _, hi, _⟩
    simp at hi
  unfold rootSlotBucketAt
  dsimp only
  split_ifs with h1 h2 h3
  · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
    exact (hSim _ _).1 () {} hInvEmpty
  · simp only [StateT.run_bind, _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
      StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
    rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ I : ProbComp I) _).evalDist_eq]
    refine evalDist_bind_congr ($ᵗ I : ProbComp I) _ _ fun ir => ?_
    rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ K : ProbComp K) _).evalDist_eq]
    refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun kS => ?_
    exact (hSim _ _).1 () {} hInvEmpty
  · have htH0 : healEpoch tL ≤ 0 := healEpoch_le_of_inStage2Bucket h3
    have hsub0 : 0 - healEpoch tL = 0 := by omega
    let mkSt0 : K → LocalSlotBucketState T Sig K I := fun kUse =>
      { fTable := Function.update (fun _ => []) 0 [(lam, kUse)]
        sessions := Function.update (fun _ => []) 0 [lam] }
    have hRunLk : ∀ m' (ks' : ℕ → K),
        simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          ((do
            let kLookup ← lookupSlotBucketAt (T := T) (Sig := Sig) q m' ks' tL 0 lam
            pure ((prng.up (prng.init kr) lam).1, kLookup)).run {}) =
        (($ᵗ K : ProbComp K) >>= fun kDrawn =>
          let kUse := if 0 < m' then ks' 0 else kDrawn
          pure (((prng.up (prng.init kr) lam).1, kUse), mkSt0 kUse)) := by
      intro m' ks'
      unfold lookupSlotBucketAt
      have h0ft : ({} : LocalSlotBucketState T Sig K I).fTable 0 = [] := rfl
      have h0ses : ({} : LocalSlotBucketState T Sig K I).sessions 0 = [] := rfl
      simp only [StateT.run_bind, StateT.run_get, pure_bind, List.lookup,
        StateT.run_modify, StateT.run_pure,
        _root_.CryptoGames.SM.Construction.AuthL11.simulateQ_lImpl_run_lift_sampleT,
        simulateQ_bind, simulateQ_pure, bind_assoc, List.length_nil, List.nil_append,
        hsub0, mul_zero, add_zero]
      rfl
    simp_rw [hRunLk]
    simp only [bind_assoc, pure_bind]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte, Function.update_self]
      trans 𝒟[($ᵗ K : ProbComp K) >>= fun v =>
          K_init (((prng.up (prng.init kr) lam).1, v), mkSt0 v) 1 (Function.update ks 0 v)]
      · refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun v => ?_
        exact OracleComp.evalDist_bind_const ($ᵗ K : ProbComp K) _
      · refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun w => ?_
        have hInv0 : SlotInv q 0 q tL true (mkSt0 w) := by
          refine ⟨by simp [mkSt0], fun t' ht' => ?_, ?_⟩
          · have hne : t' ≠ 0 := by omega
            simp [mkSt0, Function.update_of_ne hne]
          · simp only [true_iff]
            exact ⟨0, 0, htH0, by simp [mkSt0], by simp [hsub0]⟩
        exact (hSim _ w).2 () (mkSt0 w) hInv0 w
    · have h0_ne : (0 : ℕ) ≠ m := Ne.symm hm0
      have h0_lt : 0 < m := by omega
      have h0_lt1 : 0 < m + 1 := by omega
      simp only [h0_lt, h0_lt1, ↓reduceIte, Function.update_of_ne h0_ne]
      rw [(_root_.CryptoGames.Lazy.DEq.swap ($ᵗ K : ProbComp K) ($ᵗ K : ProbComp K) _).evalDist_eq]
      refine evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun _ => ?_
      have hInv0 : SlotInv q m q tL false (mkSt0 (ks 0)) := by
        refine ⟨by simp [mkSt0], fun t' ht' => ?_, ?_⟩
        · have hne : t' ≠ 0 := by omega
          simp [mkSt0, Function.update_of_ne hne]
        · simp only [Bool.false_eq_true, false_iff]
          rintro ⟨t1, i1, _, hi1, heq1⟩
          by_cases ht1 : t1 = 0
          · subst ht1
            simp only [mkSt0, Function.update_self, List.length_singleton] at hi1
            have hi0 : i1 = 0 := by omega
            subst hi0; simp [hsub0] at heq1; exact h0_ne heq1
          · simp [mkSt0, Function.update_of_ne ht1] at hi1
      exact (hSim _ (ks 0)).1 () (mkSt0 (ks 0)) hInv0
  · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
    exact (hSim _ _).1 () {} hInvEmpty

private theorem localAuthDFPaperBucketOpt_evalDist_eq_sampleVec
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    {q : ℕ} (hq0 : 0 < q) (mode : Option Bool) (k0 : K)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) (M_sess : ℕ) :
    𝒟[sampleVec ($ᵗ K : ProbComp K) k0 M_sess >>= fun ks =>
        localSlotBucketOptAt mode q M_sess ks cka prng fs lam qep tL par A] =
      𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] := by
  induction M_sess with
  | zero =>
    simp [sampleVec, localSlotBucketOptAt_zero_eq mode q (fun _ => k0) cka prng fs lam qep tL par A hq]
  | succ m ih =>
    simp only [sampleVec, bind_assoc, pure_bind]
    rw [evalDist_bind_congr (sampleVec ($ᵗ K : ProbComp K) k0 m) _ _ fun ks =>
      localSlotBucketOptAt_step_evalDist_eq hq0 mode ks cka prng fs lam qep tL par A hq]
    exact ih

end SeedAlignment

private theorem le_multiSessRealWinProb_of_perKey_local {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Adv : Bool → Computational.Proofs.E2E.SessionAuthBridge.MultiSessFsAdv Pt ℓ)
    (LOCAL : ProbComp Bool) (LOCALks : (ℕ → BitVec 256) → ProbComp Bool)
    (M : ℕ) (k0 : BitVec 256)
    (hH1 : 𝒟[LOCAL] {true} ≤
      𝒟[sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M >>= LOCALks] {true})
    (hH3 : ∀ la, (Adv la).IsQueryBoundP (fun t => sessOffRange M t = true) 0)
    (hK : ∀ (ks : ℕ → BitVec 256) (bs : ℕ → Bool), LeAdd (LOCALks ks)
      (Prod.fst <$> (simulateQ (sessLift (fsImpl
          (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hp 0 0 false)))
          (Adv false)).run (fun i => hInit (bs i) (.seed (ks i))))
      (Prod.fst <$> (simulateQ (sessLift (fsImpl
          (lIdeal C protoSignalCodec ℓ encT)
          (lAeadR C protoSignalCodec ℓ encT idOf)
          (lChainPRG C.F) maxForwardJumps (hp 0 0 true)))
          (Adv true)).run (fun i => hInit (bs i) (.seed (ks i))))) :
    𝒟[LOCAL] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  refine hH1.trans ?_
  have hStep : LeAdd
      (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M >>= LOCALks)
      (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M >>= fun ks =>
        sampleVec ($ᵗ Bool : ProbComp Bool) false M >>= fun bs =>
          Prod.fst <$> (simulateQ (sessLift (fsImpl
            (lIdeal C protoSignalCodec ℓ encT)
            (lAeadR C protoSignalCodec ℓ encT idOf)
            (lChainPRG C.F) maxForwardJumps (hp 0 0 false)))
            (Adv false)).run (fun i => hInit (bs i) (.seed (ks i))))
      (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) k0 M >>= fun ks =>
        sampleVec ($ᵗ Bool : ProbComp Bool) false M >>= fun bs =>
          Prod.fst <$> (simulateQ (sessLift (fsImpl
            (lIdeal C protoSignalCodec ℓ encT)
            (lAeadR C protoSignalCodec ℓ encT idOf)
            (lChainPRG C.F) maxForwardJumps (hp 0 0 true)))
            (Adv true)).run (fun i => hInit (bs i) (.seed (ks i)))) :=
    leAdd_bind _ fun ks _ =>
      leAdd_bind_dummy_loc _ fun bs _ => hK ks bs
  unfold LeAdd at hStep
  exact hStep.trans (add_le_add
    (multiFsEager_le_real
      (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps M k0 false (Adv false) (hH3 false))
    (multiFsEager_le_real
      (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps M k0 true (Adv true) (hH3 true)))

private theorem redFSAuthDFPaperMultiBucket_offRange_raw
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 := by
  apply isQueryBoundP_sessOffRange_of_ge_zero
  intro idx hidx
  convert
    Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti.redFSAuthDFPaperMultiBucket_inactive_isQueryBoundP_zero
      ℓ Pt C Dh encPt encT idOf lam q 1 4 qep (by decide) tL par la A hq idx (Or.inr (Or.inl hidx))
    using 1
  funext x; rcases x with _ | ⟨_, _⟩ <;> rfl

/-! ### Independent Sub-Lemmas -/

/-- Sub-lemma 1 (Lazy-to-eager slot key pre-sampling): When `0 < q` and `MakesAtMostQueriesDF A q`,
pre-sampling `m` uniform session keys `ks ← sampleVec ($ᵗ K) k0 m` and feeding active bucket slots
`< m` from `ks` upper-bounds `localAuthDFPaperBucketOpt`. -/
private theorem localAuthBucketOpt_le_sampleVec
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (k0 : K)
    (q m qep : ℕ) (hq_pos : 0 < q) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFPaperBucketOpt mode cka prng fs lam 1 qep tL par A] {true} ≤
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 m >>= fun ks =>
          localSlotBucketOptAt mode q m ks cka prng fs lam qep tL par A] {true} := by
  exact le_of_eq (congrArg (fun μ => μ {true})
    (localAuthDFPaperBucketOpt_evalDist_eq_sampleVec hq_pos mode k0 cka prng fs lam qep tL par A hq m).symm)

/-- Sub-lemma 2 (Mode-split multi-session `sessOffRange` `0`-query bound): Under
`0 < q` and `MakesAtMostQueriesDF A q`, `redFSAuthDFPaperMultiBucketMode` never queries session index
`≥ ((qep + 2) - healEpoch tL) * q`. -/
private theorem redFSAuthDFPaperMultiBucketMode_offRange
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q qep : ℕ) (hq_pos : 0 < q) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep gMain la tL par A).IsQueryBoundP
      (fun u => sessOffRange (((qep + 2) - healEpoch tL) * q) u = true) 0 :=
  redFSAuthDFPaperMultiBucketMode_sessOffRange_zero_gen hq_pos
    (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep gMain tL par la A hq

section W7PerKeyCoupling

open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames.FSAEAD (withPub RatchetSenderState RatchetReceiverState fromAEADPRG
  ReceiveResult transmitImpl corruptSenderImpl deliverImpl injectImpl)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt HState DG transmitHWith corruptSenderH deliverH
  injectH SpecialOps)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (WFSeed SyncRM SyncRML syncRML_init mkRState keyAt
  inject_syncRML_of_not_lookahead)
open _root_.CryptoGames.FSAEAD.Thm5On (InTransitOk inTransitOk_of_injectH_not_lookahead
  inTransitOk_of_injectH_lookahead_none pure_eq_iff)
open _root_.CryptoGames.SM.Construction (FSMultiSpec liftFSMultiDFBucket)
open _root_.CryptoGames.LibsignalSession (SignalRoundTripShort rustLenBound)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (LeOne
  leOne_of_lhs_zero leOne_bind leOne_bind_dummy_loc
  leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one
  lFS_initSender_eq lFS_initReceiver_eq lFS_send_eq lFS_receive_eq
  pubFsMultiImpl_inl_run pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run
  injectL_lookahead_some_accepted)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (ActiveSessInv
  authLosingConditionsAvoided_congr
  activeSessInv_init activeSessInv_to_phase2 activeSessInv_matched_iff
  activeSessInv_corruptSender activeSessInv_transmit activeSessInv_deliver
  activeSessInv_inject_phase2 activeSessInv_inject_phase1)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedAux (CompUnhealed
  compUnhealed_init compUnhealed_epMgmt compUnhealed_record compUnhealed_accept
  compUnhealed_afterCorr trivial_eq_false_of_healed)

private def w7SendMsgsOkDF {St Msg Coins C α : Type} (ok : Msg → Bool)
    (A : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF St Msg Coins C) α) : Prop :=
  A.IsQueryBoundP (fun t => badSendMsgDF (St := St) (Coins := Coins) (C := C) ok t = true) 0

private def hooksFSMultiDFBucketOpt
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (tL : Option ℕ) (par la : Bool) :
    Hooks (FSMultiSpec SS RS T M E) (FSMultiDFBucketState T RSt K I E)
      Γ T RSt SS RS M E CCoins Γ RSt (SS ⊕ ℕ) (RS ⊕ ℕ) :=
  match mode with
  | none => hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la
  | some gMain => hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la

private theorem evalDist_bool_eq_zero_of_true_not_mem {c : ProbComp Bool}
    (hnot : true ∉ support c) : 𝒟[c] {true} = 0 := by
  rw [← bind_pure c]
  exact _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero c pure fun b hb => by
    cases b
    · simp
    · exact False.elim (hnot hb)

private def dfHaltedRet {Γ T Sig SS RS M CCoins E : Type} :
    (qr : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) →
    (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range (.inr qr)
  | .inl (.inl (.inl (.inl (.inl _)))) => none
  | .inl (.inl (.inl (.inl (.inr _)))) => none
  | .inl (.inl (.inl (.inr _))) => none
  | .inl (.inl (.inr _)) => none
  | .inl (.inr _) => none
  | .inr _ => none

private theorem implEDFPaperBucketRaw_halted_inr_run
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (qr : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg)
      (.inr qr)).run es = pure (dfHaltedRet qr, es) := by
  rcases qr with ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · simp only [implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, challEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, deliverE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, Bool.true_or, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind,
      hhalt, Bool.true_or, ↓reduceIte, StateT.run_pure]
  · simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr,
      dfHaltedRet, StateT.run_bind, StateT.run_get, pure_bind, hhalt, ↓reduceIte, StateT.run_pure]

private theorem implEDFPaperBucketMode_inl_run
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (n : unifSpec.Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inl n)).run (es, we) =
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl n)) :
          OracleComp (unifSpec + tspec) (Fin (n + 1))) >>=
        fun u => pure (u, (es, we))) := by
  have hnot : ∀ b : Bool, (!b && b) = false := fun b => by cases b <;> rfl
  cases gMain <;>
    (simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, implEDFPaperBucketRaw,
      coinsE, QueryImpl.add_apply_inl, StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind,
      ↓reduceIte, Bool.false_eq_true, hnot]; rfl)

private theorem implEDFPaperBucketMode_halted_inr_run
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (we : Option ℕ)
    (hhalt : (es.abort || es.g.win) = true) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, we) =
      pure (dfHaltedRet qr, (es, we)) := by
  have hraw := implEDFPaperBucketRaw_halted_inr_run hk Δ qep maxSkip cfg qr es hhalt
  have hnot : ∀ b : Bool, (!b && b) = false := fun b => by cases b <;> rfl
  cases gMain <;>
    simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, StateT.run_mk, hraw,
      pure_bind, ↓reduceIte, Bool.false_eq_true, hnot]

private theorem df_halted_leOne
    {Γ CCoins T Sig SS RS M E HSLoc HSM σM : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hkM : _root_.CryptoGames.SM.Engine.Hooks
      (_root_.CryptoGames.SM.Construction.FSMultiSpec SS RS T M E) HSM
      Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (tL : Option ℕ)
    (isHonestLoc : HSLoc → Header T → Bool) (isHonestM : HSM → Header T → Bool)
    (implM : QueryImpl (unifSpec + _root_.CryptoGames.SM.Construction.FSMultiSpec SS RS T M E)
      (StateT σM ProbComp))
    (hImplM_inl : ∀ (n : ℕ) (s : σM), (implM (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc)
    (esM : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) HSM)
    (winEp : Option ℕ) (sM : σM)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort)
    (hwin : esM.g.win = esLoc.g.win)
    (hleaks : esM.g.leaks = esLoc.g.leaks)
    (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc Δ qep maxSkip cfg gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket Δ tL (es, we))
      (Prod.fst <$> (simulateQ implM do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkM Δ qep maxSkip cfg gMain isHonestM) oa).run (esM, winEp)
        return authOutBucket Δ tL (es, we)).run sM) := by
  have hhaltM : (esM.abort || esM.g.win) = true := by rw [habort, hwin]; exact hhalt
  induction oa using OracleComp.inductionOn generalizing sM with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, LeOne]
    have hout : authOutBucket Δ tL (esLoc, winEp) = authOutBucket Δ tL (esM, winEp) := by
      cases winEp with
      | none => rfl
      | some tWin =>
        simp only [authOutBucket, _root_.CryptoGames.SM.Engine.authOut]
        rw [habort, hwin, authLosingConditionsAvoided_congr Δ tL tWin esLoc.g esM.g
          hleaks.symm hcorrs.symm]
    rw [hout]
  | query_bind q k ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc,
      simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc n esLoc winEp,
        implEDFPaperBucketMode_inl_run hkM Δ qep maxSkip cfg gMain isHonestM n esM winEp,
        simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind, StateT.run_pure, hImplM_inl,
        bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ => ih u sM
    · rw [implEDFPaperBucketMode_halted_inr_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc qr esLoc winEp hhalt,
        implEDFPaperBucketMode_halted_inr_run hkM Δ qep maxSkip cfg gMain isHonestM qr esM winEp hhaltM]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (dfHaltedRet qr) sM

private theorem df_halted_cLoc_zero
    {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (tL : Option ℕ)
    (isHonestLoc : HSLoc → Header T → Bool)
    {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc) (winEp : Option ℕ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (hout : authOutBucket Δ tL (esLoc, winEp) = false) :
    𝒟[simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl do
        let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
          hkLoc Δ qep maxSkip cfg gMain isHonestLoc) oa).run (esLoc, winEp)
        return authOutBucket Δ tL (es, we)] {true} = 0 := by
  apply evalDist_bool_eq_zero_of_true_not_mem
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    simp [simulateQ_pure, StateT.run_pure, hout]
  | query_bind q k ih =>
    intro hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind] at hsup
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc n esLoc winEp,
        simulateQ_query_bind] at hsup
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, bind_assoc, pure_bind, mem_support_bind_iff] at hsup
      obtain ⟨u, _, hu⟩ := hsup
      exact ih u hu
    · rw [implEDFPaperBucketMode_halted_inr_run hkLoc Δ qep maxSkip cfg gMain isHonestLoc qr esLoc winEp hhalt] at hsup
      simp only [simulateQ_pure, pure_bind] at hsup
      exact ih (dfHaltedRet qr) hsup

private theorem df_lfWin_aborted_eq_one
    {Γ CCoins T I K Sig SS RS M E σL : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkL : _root_.CryptoGames.SM.Engine.Hooks
      (_root_.CryptoGames.SM.Construction.FSMultiSpec SS RS T M E)
      (FSMultiDFBucketState T Sig K I E) Γ T Sig SS RS M E CCoins Γ Sig (SS ⊕ ℕ) (RS ⊕ ℕ))
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonestL : FSMultiDFBucketState T Sig K I E → Header T → Bool)
    (implL : QueryImpl (unifSpec + _root_.CryptoGames.SM.Construction.FSMultiSpec SS RS T M E)
      (StateT σL ProbComp))
    (hImplL_inl : ∀ (n : ℕ) (s : σL), (implL (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esL : EState (VP Γ T Sig (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T Sig K I E))
    (winEpL : Option ℕ) (sL : σL) (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    𝒟[Prod.fst <$> (simulateQ implL do
        let (_, es, _) ← (simulateQ (implEDFPaperBucketMode
          hkL Δ qep maxSkip cfg gMain isHonestL) oa).run (esL, winEpL)
        return es.h.lfWin).run sL] {true} = 1 := by
  have hhaltL : (esL.abort || esL.g.win) = true := by simp [habort]
  induction oa using OracleComp.inductionOn generalizing sL with
  | pure _ => simp [simulateQ_pure, StateT.run_pure, hlf]
  | query_bind q k ih =>
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases q with n | qr
    · rw [implEDFPaperBucketMode_inl_run hkL Δ qep maxSkip cfg gMain isHonestL n esL winEpL,
        simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, hImplL_inl, bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete
        Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), (1 : ℝ≥0∞) ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => ih u sL
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    · rw [implEDFPaperBucketMode_halted_inr_run hkL Δ qep maxSkip cfg gMain isHonestL qr esL winEpL hhaltL]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact ih (dfHaltedRet qr) sL

private theorem liftH_mem_support_g_eq
    {Γv T Sv SSv RSv M E HS α : Type}
    (hm : _root_.CryptoGames.SM.Engine.HM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec HS α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    {z : α × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS}
    (hz : z ∈ support (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((_root_.CryptoGames.SM.Engine.liftH hm).run es))) :
    z.2.g = es.g ∧ z.2.abort = es.abort := by
  dsimp only [_root_.CryptoGames.SM.Engine.liftH, StateT.run] at hz
  simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  rcases hz with ⟨⟨_, _⟩, _, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem vRecv_mem_support_epoch_eq
    {Γ T Sig SS RS M E CCoins HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (ctx : Ctx Γ T Sig SS RS M E) (P : Party) (vp : VP Γ T Sig SS RS)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (h0 : HSLoc)
    {st' : VP Γ T Sig SS RS} {t' i' : ℕ} {m' : M} {h1 : HSLoc}
    (hz : (some (some (st', t', i', m')), h1) ∈ support
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((vRecv hkLoc ctx P vp c rec).run h0))) :
    t' = c.1.1 := by
  unfold vRecv at hz
  by_cases hcond : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp [hcond] at hz
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hz
    by_cases hc1 : c.1.1 = vp.tcur + 1
    · rw [← hc1] at hz
      simp only [↓reduceIte] at hz
      cases htn : c.1.2 with
      | none => simp [htn] at hz
      | some Tn =>
        simp only [htn, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨sr, h_mid1⟩, _, hz1⟩
        rcases sr with _ | (_ | ⟨γ', σ', rs⟩)
        · simp at hz1
        · simp at hz1
        · simp only [StateT.run_bind, pure_bind, Function.update_self,
            simulateQ_bind, mem_support_bind_iff] at hz1
          rcases hz1 with ⟨⟨fso, _⟩, _, hz3⟩
          rcases fso with _ | (_ | ⟨_, _, _⟩)
          · simp at hz3
          · simp at hz3
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
              Prod.mk.injEq, Option.some.injEq] at hz3
            exact hz3.1.2.1
    · simp only [hc1, ↓reduceIte, pure_bind] at hz
      cases hs1 : vp.vR c.1.1 with
      | none => simp [hs1] at hz
      | some v =>
        simp only [hs1, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
        rcases hz with ⟨⟨fso, _⟩, _, hz3⟩
        rcases fso with _ | (_ | ⟨_, _, _⟩)
        · simp at hz3
        · simp at hz3
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq, Option.some.injEq] at hz3
          exact hz3.1.2.1

private theorem implEDFPaperBucketRaw_step_corrs_and_win
    {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ s₁ P old new, hkLoc.commit s₁ P old new = pure (some new))
    (qep maxSkip : ℕ) (tL : Option ℕ) (par : Bool)
    (q : (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esLoc es1 : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc)
    (out : (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range q)
    (hraw : (out, es1) ∈ support
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((implEDFPaperBucketRaw hkLoc 3 qep maxSkip (bucketAuthCfg 1 tL par) q).run esLoc))) :
    (∀ pe ∈ esLoc.g.corrs, pe ∈ es1.g.corrs) ∧
    (es1.g.win = true → esLoc.g.win = true ∨
      ∃ tNew, _root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch
        (fun c : Header T × E => c.1.1) q = some tNew ∧
        inStage2Bucket 1 tL par tNew = true) := by
  rcases q with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · simp only [implEDFPaperBucketRaw, coinsE, QueryImpl.add_apply_inl, StateT.run_lift,
      simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hraw
    rcases hraw with ⟨_, _, hpair⟩
    rcases Prod.mk.inj hpair with ⟨_, hEs⟩; subst hEs
    exact ⟨fun _ h => h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
      rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
      exact ⟨fun _ h => h, Or.inl⟩
    · cases hep : esLoc.g.epMgmt 3 qep P r.isSome with
      | none =>
        simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
        rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => h, Or.inl⟩
      | some s1 =>
        simp only [hep, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
        rcases hraw with ⟨⟨res, es_m⟩, hv, hraw2⟩
        have hgm := (liftH_mem_support_g_eq _ _ hv).1
        cases res with
        | none =>
          simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          refine ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
        | some o =>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff, GameState.record] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          have hwin_s1 : s1.win = esLoc.g.win := by
            unfold GameState.epMgmt GameState.leak at hep
            by_cases hcap : qep < esLoc.g.epoch P + 1
            · by_cases hsends : P.sendsIn (esLoc.g.epoch P + 1) = true
              · simp [hsends, hcap] at hep
              · by_cases hcap0 : qep < esLoc.g.epoch P
                · simp [hsends, hcap0] at hep
                · simp only [hsends, hcap0, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hep
                  subst hep; rfl
            · by_cases hsends : P.sendsIn (esLoc.g.epoch P + 1) = true
              · simp only [hcap, hsends, ↓reduceIte, Option.some.injEq] at hep
                subst hep; dsimp only; split <;> rfl
              · by_cases hcap0 : qep < esLoc.g.epoch P
                · simp [hsends, hcap0] at hep
                · simp only [hsends, hcap0, Bool.false_eq_true, ↓reduceIte,
                    Option.some.injEq] at hep
                  subst hep; rfl
          refine ⟨fun pe h => Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt.corrs_sub_epMgmt
              esLoc.g s1 3 qep P r.isSome hep pe h,
            fun hw => Or.inl (by dsimp only at hw; rwa [hwin_s1] at hw)⟩
  · simp only [implEDFPaperBucketRaw, challEBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff] at hraw
    rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
    exact ⟨fun _ h => h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, deliverE, bucketAuthCfg, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
      rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
      exact ⟨fun _ h => h, Or.inl⟩
    · split at hraw
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
        rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => h, Or.inl⟩
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind,
          mem_support_bind_iff] at hraw
        rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
        have hgm := (liftH_mem_support_g_eq _ _ hv).1
        rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
        · simp only [commitE, hcommit, StateT.run_bind,
            GameState.accept, GameState.delete] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          exact ⟨fun _ h => h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, injectE, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
      rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
      exact ⟨fun _ h => h, Or.inl⟩
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
      rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
      have hgm := (liftH_mem_support_g_eq _ _ hv).1
      rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
        rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
        rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
      · have ht'_eq : t' = c.1.1 := by
          dsimp only [_root_.CryptoGames.SM.Engine.liftH, StateT.run] at hv
          simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
            Set.mem_singleton_iff] at hv
          rcases hv with ⟨⟨rv0, h1⟩, hv0, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, _⟩
          exact vRecv_mem_support_epoch_eq hkLoc esLoc.g P (esLoc.g.st P) c none esLoc.h hv0
        subst ht'_eq
        dsimp only at hraw2; split at hraw2
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
          rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
          exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
        · split at hraw2
          · simp only [commitE, hcommit, StateT.run_bind,
              GameState.accept, GameState.delete] at hraw2
            rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
            exact ⟨fun _ h => h, Or.inl⟩
          · by_cases hinj : (bucketAuthCfg (Msg := M) 1 tL par).injectFull c.1.1 = true
            · simp only [hinj, ↓reduceIte,
                StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
              rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
              exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h,
                fun _ => Or.inr ⟨c.1.1, rfl, by simpa [bucketAuthCfg] using hinj⟩⟩
            · simp only [hinj, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
              rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
              exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
  · simp only [implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr,
      QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
      rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
      exact ⟨fun _ h => h, Or.inl⟩
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
      rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
      have hgm := (liftH_mem_support_g_eq _ _ hv).1
      cases rv with
      | none =>
        simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
        rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
      | some o =>
        simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff, GameState.afterCorr,
          GameState.leak] at hraw2
        rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, Or.inl⟩
  · simp only [implEDFPaperBucketRaw, deliverForgeE, QueryImpl.add_apply_inr,
      StateT.run_bind, StateT.run_get, pure_bind] at hraw
    split at hraw
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
      rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
      exact ⟨fun _ h => h, Or.inl⟩
    · split at hraw
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
        rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
        exact ⟨fun _ h => h, Or.inl⟩
      · split at hraw
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw
          rcases Prod.mk.inj hraw with ⟨_, hEs⟩; subst hEs
          exact ⟨fun _ h => h, Or.inl⟩
        · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hraw
          rcases hraw with ⟨⟨rv, es_m⟩, hv, hraw2⟩
          have hgm := (liftH_mem_support_g_eq _ _ hv).1
          rcases rv with _ | (_ | ⟨st', t', i', m'⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
            rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
            exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h, fun hw => Or.inl (by dsimp only at hw; rwa [hgm] at hw)⟩
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
            rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
            exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
          · have ht'_eq : t' = c'.1.1 := by
              dsimp only [_root_.CryptoGames.SM.Engine.liftH, StateT.run] at hv
              simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
                Set.mem_singleton_iff] at hv
              rcases hv with ⟨⟨rv0, h1⟩, hv0, hEq⟩
              rcases Prod.mk.inj hEq with ⟨rfl, _⟩
              exact vRecv_mem_support_epoch_eq hkLoc esLoc.g P (esLoc.g.st P) c' none esLoc.h hv0
            subst ht'_eq
            dsimp only at hraw2; split at hraw2
            · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
              rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
              exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩
            · split at hraw2
              · simp only [commitE, hcommit, StateT.run_bind,
                  GameState.accept, GameState.delete] at hraw2
                rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
                exact ⟨fun _ h => h, Or.inl⟩
              · by_cases hinj : (bucketAuthCfg (Msg := M) 1 tL par).injectFull c'.1.1 = true
                · simp only [hinj, ↓reduceIte,
                    StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
                    simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
                  rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
                  exact ⟨fun _ h => by dsimp only; rw [hgm]; exact h,
                    fun _ => Or.inr ⟨c'.1.1, rfl, by simpa [bucketAuthCfg] using hinj⟩⟩
                · simp only [hinj, Bool.false_eq_true, ↓reduceIte, StateT.run_pure,
                    simulateQ_pure, support_pure, Set.mem_singleton_iff] at hraw2
                  rcases Prod.mk.inj hraw2 with ⟨_, hEs⟩; subst hEs
                  exact ⟨fun _ h => by rwa [hgm], fun hw => Or.inl (by rwa [hgm] at hw)⟩

private theorem df_cLoc_zero_of_receiver_corr
    {Γ CCoins T Sig SS RS M E HSLoc : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hkLoc : _root_.CryptoGames.SM.Engine.Hooks _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
      HSLoc Γ T Sig SS RS M E CCoins Γ Sig SS RS)
    (hcommit : ∀ s₁ P old new, hkLoc.commit s₁ P old new = pure (some new))
    (qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (isHonestLoc : HSLoc → Header T → Bool)
    {t0 ep_bad : ℕ}
    (ht0 : inStage2BucketGen 4 tL par t0 = true)
    (hlt : ltOpt tL ep_bad = true)
    {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (esLoc : EState (VP Γ T Sig SS RS) M (Header T × E) HSLoc) (winEp : Option ℕ)
    (hmem : (Party.receiverOf t0, ep_bad) ∈ esLoc.g.corrs)
    (hwe : ∀ tWin, winEp = some tWin → inStage2Bucket 1 tL par tWin = true) :
    𝒟[simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl do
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
      have hw := hwe tWin rfl
      have hpar : Party.senderOf tWin = Party.senderOf t0 := by
        simp only [inStage2BucketGen, inStage2Bucket, Bool.and_eq_true, beq_iff_eq] at ht0 hw
        cases hs1 : Party.senderOf tWin <;> cases hs0 : Party.senderOf t0 <;> simp_all [partyPar]
      have hrec : Party.receiverOf tWin = Party.receiverOf t0 := by
        unfold Party.receiverOf; rw [hpar]
      have hall_false :
          esLoc.g.corrs.all (fun pe => !(pe.1 == Party.receiverOf tWin && ltOpt tL pe.2)) = false := by
        rw [List.all_eq_false]
        exact ⟨(Party.receiverOf t0, ep_bad), hmem, by simp [hrec, hlt]⟩
      simp only [authOutBucket, _root_.CryptoGames.SM.Engine.authOut,
        authLosingConditionsAvoided, hall_false, Bool.and_false] at hsup
      exact Bool.false_ne_true hsup.symm
  | query_bind q k ih =>
    intro hsup
    rw [simulateQ_query_bind] at hsup
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift] at hsup
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, mem_support_bind_iff] at hsup
    rcases hsup with ⟨⟨out, es1, we1⟩, hstep, hu⟩
    cases gMain
    · simp only [implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
        StateT.run_mk, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hstep
      rcases hstep with ⟨⟨out', es'⟩, hraw, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hwe_eq⟩
      obtain ⟨hcorrs_sub, hwin_step⟩ :=
        implEDFPaperBucketRaw_step_corrs_and_win hkLoc hcommit qep maxSkip tL par q esLoc es1 out hraw
      have hwe1 : ∀ tWin, we1 = some tWin → inStage2Bucket 1 tL par tWin = true := by
        by_cases hnw : (!esLoc.g.win && es1.g.win) = true
        · simp only [hnw, ↓reduceIte] at hwe_eq
          obtain ⟨hnotw, hw'⟩ := (Bool.and_eq_true _ _).mp hnw
          have hnotw' : esLoc.g.win = false := by simpa using hnotw
          obtain ⟨tNew, htNew, hbkNew⟩ := (hwin_step hw').resolve_left (by simp [hnotw'])
          rcases q with n | ((((q1 | q2) | q3) | ⟨P, c⟩) | q5) | q6
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · simp only [_root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch,
              Option.some.injEq] at htNew
            subst htNew
            by_cases hfg : (decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestLoc esLoc.h c.1) = true
            · simp only [hfg, ↓reduceIte] at hwe_eq
              rw [hwe_eq]; intro tWin ht; injection ht with htw; subst htw; exact hbkNew
            · simp only [hfg, Bool.false_eq_true, ↓reduceIte] at hwe_eq
              rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
          · rw [hwe_eq]; exact hwe
        · simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hwe_eq
          rw [hwe_eq]; exact hwe
      exact ih out es1 we1 (hcorrs_sub _ hmem) hwe1 hu
    · simp only [implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF,
        StateT.run_mk, simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hstep
      rcases hstep with ⟨⟨out', es'⟩, hraw, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, hwe_eq⟩
      obtain ⟨hcorrs_sub, hwin_step⟩ :=
        implEDFPaperBucketRaw_step_corrs_and_win hkLoc hcommit qep maxSkip tL par q esLoc es1 out hraw
      have hwe1 : ∀ tWin, we1 = some tWin → inStage2Bucket 1 tL par tWin = true := by
        by_cases hnw : (!esLoc.g.win && es1.g.win) = true
        · simp only [hnw, ↓reduceIte] at hwe_eq
          obtain ⟨hnotw, hw'⟩ := (Bool.and_eq_true _ _).mp hnw
          have hnotw' : esLoc.g.win = false := by simpa using hnotw
          obtain ⟨tNew, htNew, hbkNew⟩ := (hwin_step hw').resolve_left (by simp [hnotw'])
          rw [hwe_eq, htNew]
          intro tWin ht; injection ht with htw; subst htw; exact hbkNew
        · simp only [hnw, Bool.false_eq_true, ↓reduceIte] at hwe_eq
          rw [hwe_eq]; exact hwe
      exact ih out es1 we1 (hcorrs_sub _ hmem) hwe1 hu


private theorem hrt_and_len_check (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    SignalRoundTripShort protoSignalCodec ∧ ℓ + 16 < rustLenBound :=
  ⟨signalRoundTripShort_proto, by unfold rustLenBound; omega⟩

private theorem ct_instBEq_eq (c1 c2 : ℕ × LibsignalCiphertextWithSalt32) :
    @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
      instBEqOfDecidableEq instBEqOfDecidableEq) c1 c2 =
    @BEq.beq _ instBEqOfDecidableEq c1 c2 := by
  rcases c1 with ⟨n1, x1⟩; rcases c2 with ⟨n2, x2⟩; simp [BEq.beq, Prod.mk.injEq]

private theorem activeSessInv_inject_receive_none {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RatchetSenderState (BitVec 256)}
    {rsLoc : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {bk : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32)} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hmatch_none : bk.fsTrans.find? (fun x => x.2 == (h, e)) = none)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p)
    (hrecv_none : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rsLoc h e = none) :
    ∃ sM' sL',
      (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), e)).run sM = pure (some .rejected, sM') ∧
      ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM' sL' := by
  let ae := lAeadR C protoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  have hiff := activeSessInv_matched_iff C ℓ encT idOf hinv h e
  rcases hinv with ⟨stR, hinv⟩; have hsyncL := hinv.syncRML rfl
  rw [hmatch_none, hpub] at hiff; dsimp only at hiff
  have hfind_none : sM.1.inTransit.find? (fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = none := by
    cases hf : sM.1.inTransit.find? _ with | none => rfl | some _ => rw [hf] at hiff; cases hiff
  have hany_impl : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = false :=
    List.any_eq_false.mpr (List.find?_eq_none.mp hfind_none)
  have hany_false : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32 instBEqOfDecidableEq instBEqOfDecidableEq)
        r.ct (e.1, e.2)) = false := by simp only [ct_instBEq_eq]; exact hany_impl
  have hbk_uncorr : bk.sCorr = false := by rw [hinv.bk_corr, hsyncL.uncorr]; rfl
  have hstR_mk : stR = mkRState G k sM.1 := hinv.syncRM.stR_eq
  have hrecv_lFS : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rsLoc h e =
      ((fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e).map
        (fun o => (o.1, o.2.1, (p, o.2.2))) := by rw [hinv.rs_eq, lFS_receive_eq, hpub]
  have hrec_none : (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e = none := by
    rw [hrecv_lFS] at hrecv_none; exact Option.map_eq_none_iff.mp hrecv_none
  by_cases hlook_case : e.1 ∉ sM.1.skipped ∧
      ¬ (e.1 ≤ sM.1.receiverIdx ∨ maxForwardJumps < e.1 - sM.1.receiverIdx - 1) ∧
      sM.1.lastSentIdx < e.1
  · rcases hlook_case with ⟨hcont, hout, hlt⟩
    have hdec : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 = none := by
      have hr := hrec_none
      rw [hstR_mk] at hr
      erw [CryptoGames.FSAEAD.Thm5.Ends.receive_real_of_in_window ae G maxForwardJumps k
        sM.1.receiverIdx sM.1.skipped (h, p) e.1 e.2 hcont hout] at hr
      cases hd : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 with
      | none => rfl
      | some msg => simp [hd] at hr
    rcases CryptoGames.FSAEAD.Thm5.Ends.inject_syncRML_of_lookahead_none ae G maxForwardJumps
      hsyncL (h, p) e.1 e.2 hinv.not_ended hany_false hcont hout hlt hdec with
      ⟨u, stR', sM', sL', hR, hM, _, hsyncL'⟩
    have hok' := inTransitOk_of_injectH_lookahead_none ae G maxForwardJumps (h, p) e.1 e.2
      hinv.ok_inTransit hinv.not_ended hany_false hcont hout hlt hsyncL.uncorr hM
    have hstR'_mk := hsyncL'.syncRM.stR_eq
    have hR_unf := hR; rw [hstR_mk] at hR_unf
    simp only [injectImpl, CryptoGames.FSAEAD.Thm5.Ends.modifyGet_run, CryptoGames.FSAEAD.inject,
      mkRState, hinv.not_ended, hany_impl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hR_unf
    have hrec_mk : (fromAEADPRG ae G maxForwardJumps).receive
        (mkRState G k sM.1).receiverState (h, p) e = none := by rw [← hstR_mk]; exact hrec_none
    dsimp only [ae, G, mkRState] at hrec_mk hR_unf; rw [hrec_mk] at hR_unf; dsimp only at hR_unf
    rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨hu, hstR'⟩; subst hu; symm at hstR'
    have hinT' : sM'.1.inTransit = sM.1.inTransit := by
      have h1 : stR'.inTransit = sM'.1.inTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']
    refine ⟨sM', sL', hM,
      ⟨stR', hsyncL'.syncRM, fun _ => hsyncL', by rw [hinv.ss_eq, hstR', hstR_mk]; rfl,
        by rw [hinv.rs_eq, hstR', hstR_mk]; rfl, hsyncL'.not_ended, ?_, hok',
        by rw [hinT']; exact hinv.pub_inTransit, ?_, by rw [hbk_uncorr, hsyncL'.uncorr]; rfl,
        by rw [hinv.bk_trans, hinT']⟩⟩
    · have h1 : stR'.challengesInTransit = sM'.1.challengesInTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']; exact hinv.chal_nil
    · have h1 : stR'.lastSentIdx = sM'.1.lastSentIdx := by rw [hstR'_mk]; rfl
      rw [hinv.bk_count, ← h1, hstR']
  · rcases inject_syncRML_of_not_lookahead ae G maxForwardJumps hsyncL ((h, p), e)
      (by intro _ _ hc ho _; by_contra hgt; exact hlook_case ⟨hc, ho, Nat.lt_of_not_ge hgt⟩)
      with ⟨u, stR', sM', sL', hR, hM, _, hsyncL'⟩
    have hok' := inTransitOk_of_injectH_not_lookahead ae G maxForwardJumps hinv.syncRM
      hinv.ok_inTransit
      (by intro _ _ hc ho _; by_contra hgt; exact hlook_case ⟨hc, ho, Nat.lt_of_not_ge hgt⟩) hM
    have hstR'_mk := hsyncL'.syncRM.stR_eq
    have hR_unf := hR; rw [hstR_mk] at hR_unf
    simp only [injectImpl, CryptoGames.FSAEAD.Thm5.Ends.modifyGet_run, CryptoGames.FSAEAD.inject,
      mkRState, hinv.not_ended, hany_impl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hR_unf
    have hrec_mk : (fromAEADPRG ae G maxForwardJumps).receive
        (mkRState G k sM.1).receiverState (h, p) e = none := by rw [← hstR_mk]; exact hrec_none
    dsimp only [ae, G, mkRState] at hrec_mk hR_unf; rw [hrec_mk] at hR_unf; dsimp only at hR_unf
    rcases Prod.mk.inj (pure_eq_iff.mp hR_unf) with ⟨hu, hstR'⟩; subst hu; symm at hstR'
    have hinT' : sM'.1.inTransit = sM.1.inTransit := by
      have h1 : stR'.inTransit = sM'.1.inTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']
    refine ⟨sM', sL', hM,
      ⟨stR', hsyncL'.syncRM, fun _ => hsyncL', by rw [hinv.ss_eq, hstR', hstR_mk]; rfl,
        by rw [hinv.rs_eq, hstR', hstR_mk]; rfl, hsyncL'.not_ended, ?_, hok',
        by rw [hinT']; exact hinv.pub_inTransit, ?_, by rw [hbk_uncorr, hsyncL'.uncorr]; rfl,
        by rw [hinv.bk_trans, hinT']⟩⟩
    · have h1 : stR'.challengesInTransit = sM'.1.challengesInTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']; exact hinv.chal_nil
    · have h1 : stR'.lastSentIdx = sM'.1.lastSentIdx := by rw [hstR'_mk]; rfl
      rw [hinv.bk_count, ← h1, hstR']


section PerKeyCoupling

private theorem accept_epoch_eq {St Msg C : Type} (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    (s.accept P st' pos).epoch P = max (s.epoch P) pos.epoch ∧
    (∀ Q, Q ≠ P → (s.accept P st' pos).epoch Q = s.epoch Q) ∧
    (s.accept P st' pos).tL = s.tL ∧
    (s.accept P st' pos).leaks = s.leaks := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [GameState.accept, GameState.delete, Function.update_self]
  · intro Q hQ; simp [GameState.accept, GameState.delete, Function.update_of_ne hQ]
  · simp [GameState.accept, GameState.delete]
  · simp [GameState.accept, GameState.delete]

private theorem leak_props {St Msg C : Type} (s : GameState St Msg C) (l : ℕ) :
    (s.leak l).tL = some (maxOpt s.tL l) ∧
    maxOpt s.tL l ∈ (s.leak l).leaks ∧
    (∀ x ∈ s.leaks, x ∈ (s.leak l).leaks) ∧
    l ≤ maxOpt s.tL l ∧
    (∀ c0, s.tL = some c0 → c0 ≤ maxOpt s.tL l) := by
  refine ⟨rfl, by simp [GameState.leak], fun x hx => by simp [GameState.leak, hx], ?_, ?_⟩
  · cases s.tL <;> simp [maxOpt]
  · intro c0 hc0; rw [hc0]; simp [maxOpt]

private theorem authLosing_false_of_leak_lt_tWin {St Msg C : Type}
    {tL : Option ℕ} {lk tWin : ℕ} {s : GameState St Msg C}
    (hlk_mem : lk ∈ s.leaks) (hlt : ltOpt tL lk = true) (hlt_win : lk < tWin) :
    authLosingConditionsAvoided 3 tL tWin s = false := by
  unfold authLosingConditionsAvoided canon
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
  rcases h.1.2 lk hlk_mem with h1 | h2
  · rw [hlt] at h1; cases h1
  · omega

private theorem healedBy_leak_imp {St Msg C : Type} (s : GameState St Msg C) (e Δ t0 : ℕ)
    (h : healedBy (s.leak e).tL Δ t0 = true) :
    healedBy s.tL Δ t0 = true ∧ e + Δ ≤ t0 := by
  unfold GameState.leak at h
  cases htL : s.tL with
  | none =>
    simp only [htL, maxOpt, healedBy, decide_eq_true_eq] at h ⊢
    exact ⟨trivial, h⟩
  | some c0 =>
    simp only [htL, maxOpt, healedBy, decide_eq_true_eq] at h ⊢
    omega

private theorem sendsIn_iff_senderOf (P : Party) (t : ℕ) :
    P.sendsIn t = true ↔ P = Party.senderOf t := by
  cases P <;> cases hs : Party.senderOf t <;> simp_all [Party.sendsIn, Party.senderOf]

private theorem not_sendsIn_iff_receiverOf (P : Party) (t : ℕ) :
    P.sendsIn t = false ↔ P = Party.receiverOf t := by
  cases P <;> cases hs : Party.senderOf t <;> simp_all [Party.sendsIn, Party.senderOf, Party.receiverOf, Party.other]

private theorem sendsIn_of_not_sendsIn_succ (P : Party) (t : ℕ)
    (h : P.sendsIn (t + 1) = false) :
    P.sendsIn t = true ∧ P = Party.senderOf t := by
  have h1 : P.sendsIn t = true := by
    cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega
  exact ⟨h1, (sendsIn_iff_senderOf P t).mp h1⟩

private theorem postLeakDFBucket_eq_postLeak {St₁ St₂ Msg C : Type}
    (tL : Option ℕ) (g₁ : GameState St₁ Msg C) (g₂ : GameState St₂ Msg C)
    (htL : g₁.tL = g₂.tL) :
    postLeakDFBucket tL g₁ = postLeak tL g₂ := by
  unfold postLeakDFBucket postLeak
  rw [htL]
  cases g₂.tL <;> rfl

private abbrev LocVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))

private abbrev MultiVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ)
    (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)

private abbrev LocHS (Pt : Type) :=
  LocalSlotBucketState Pt (BitVec 256) (BitVec 256) Pt

private abbrev MultiHS (Pt : Type) :=
  FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt (ℕ × LibsignalCiphertextWithSalt32)

private abbrev LocES (Pt : Type) (ℓ : ℕ) :=
  EState (LocVP Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (LocHS Pt)

private abbrev MultiES (Pt : Type) (ℓ : ℕ) :=
  EState (MultiVP Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (Header Pt × (ℕ × LibsignalCiphertextWithSalt32)) (MultiHS Pt)

private structure GSync {Pt : Type} {ℓ : ℕ}
    (gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) : Prop where
  epoch_eq : gLoc.epoch = gM.epoch
  idx_eq : gLoc.idx = gM.idx
  tL_eq : gLoc.tL = gM.tL
  trans_eq : gLoc.trans = gM.trans
  chall_eq : gLoc.chall = gM.chall
  comp_eq : gLoc.comp = gM.comp
  maxAcc_eq : gLoc.maxAcc = gM.maxAcc
  b_eq : gLoc.b = gM.b
  win_eq : gLoc.win = gM.win
  leaks_eq : gLoc.leaks = gM.leaks
  corrs_eq : gLoc.corrs = gM.corrs

private structure BucketSimInv {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256)
    (phase1 : Bool) (rem : ℕ)
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ)
    (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  gsync : GSync esLoc.g esM.g
  abort_loc : esLoc.abort = false
  abort_M : esM.abort = false
  win_false : esLoc.g.win = false
  lfWin_M : esM.h.lfWin = false
  comp_unhealed : CompUnhealed esLoc.g
  tL_mem_leaks : ∀ cur, esLoc.g.tL = some cur → cur ∈ esLoc.g.leaks
  phase1_props : phase1 = true →
    postLeak tL esLoc.g = false ∧ esL = esM ∧
    ∀ sIdx, ((esM.h.book sIdx).getD {}).sCorr = false
  phase2_props : phase1 = false →
    postLeak tL esLoc.g = true
  -- Hook state sync
  sess_eq : esLoc.h.sessions = esM.h.sessions
  sess_nodup : ∀ t0, (esM.h.sessions t0).Nodup
  sess_zero_le : (esM.h.sessions 0).length ≤ q
  sess_pos_bound : ∀ t0, 1 ≤ t0 → (esM.h.sessions t0).length + rem ≤ q
  sess_epoch_ok : ∀ t0, esM.h.sessions t0 ≠ [] →
    !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
    !(tL.isSome && (t0 == healEpoch tL)) = true
  fTable_M_iff : ∀ t0 ik, ((esM.h.fTable t0).lookup ik).isSome = decide (ik ∈ esM.h.sessions t0)
  fTable_loc_eq : ∀ t0 ik, (esLoc.h.fTable t0).lookup ik =
    if ik ∈ esM.h.sessions t0 then
      some (ks (q * (t0 - healEpoch tL) + (esM.h.sessions t0).idxOf ik))
    else none
  cache_sync : ∀ t0,
    (esLoc.h.cache t0 = none ∧ esM.h.cache t0 = none) ∨
    (∃ Tc σc kVal, 1 ≤ t0 ∧ esLoc.h.cache t0 = some (Tc, σc, kVal) ∧
      esM.h.cache t0 = some (Tc, σc, kVal, none)) ∨
    (∃ Tc σc kMulti j, 1 ≤ t0 ∧ j < (esM.h.sessions t0).length ∧
      !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
      !(tL.isSome && (t0 == healEpoch tL)) = true ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      esLoc.h.cache t0 = some (Tc, σc, ks sIdx) ∧
      esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))
  -- Party state sync
  vp_id : ∀ P, (esLoc.g.st P).id = P ∧ (esM.g.st P).id = P
  vp_tcur_eq : ∀ P, (esLoc.g.st P).tcur = esLoc.g.epoch P ∧ (esM.g.st P).tcur = esLoc.g.epoch P
  vp_γ_eq : ∀ P, (esLoc.g.st P).γ = (esM.g.st P).γ
  vp_root_eq : ∀ P, (esLoc.g.st P).root = (esM.g.st P).root
  vp_cka_eq : ∀ P, (esLoc.g.st P).curCkaMsg = (esM.g.st P).curCkaMsg
  vp_cka_cache : ∀ P,
    P.sendsIn (esLoc.g.epoch P) = true →
    ((esLoc.g.epoch P = 0 ∧ (esLoc.g.st P).curCkaMsg = none ∧
      ((inStage2BucketGen 4 tL par 0 = false ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
       (inStage2BucketGen 4 tL par 0 = true ∧ (esM.g.st P).vS = some (.inr 0)))) ∨
     (1 ≤ esLoc.g.epoch P ∧ ∃ Tc σc kMulti optIdx,
       (esLoc.g.st P).curCkaMsg = some Tc ∧
       esM.h.cache (esLoc.g.epoch P) = some (Tc, σc, kMulti, optIdx) ∧
       ((optIdx = none ∧ ∃ ss, (esM.g.st P).vS = some (.inl ss)) ∨
        (∃ sIdx, optIdx = some sIdx ∧ (esM.g.st P).vS = some (.inr sIdx)))))
  epoch_bound : ∀ P, esLoc.g.epoch P + rem ≤ q
  vS_sync : ∀ P,
    ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
    (∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss)) ∨
    (∃ t0 j, t0 ≤ esLoc.g.epoch P ∧ (P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P) ∧
      P = Party.senderOf t0 ∧ !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
      !(tL.isSome && (t0 == healEpoch tL)) = true ∧ j < (esM.h.sessions t0).length ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      (esLoc.g.st P).vS = some (ssLoc sIdx) ∧ (esM.g.st P).vS = some (.inr sIdx))
  vR_dom : ∀ P t0, ((esM.g.st P).vR t0).isSome = true → t0 ≤ esLoc.g.epoch P ∧ P = Party.receiverOf t0
  vR_sync : ∀ P t0,
    ((esLoc.g.st P).vR t0 = none ∧ (esM.g.st P).vR t0 = none) ∨
    (∃ rs, (esLoc.g.st P).vR t0 = some rs ∧ (esM.g.st P).vR t0 = some (.inl rs)) ∨
    (∃ j, P = Party.receiverOf t0 ∧ !(qep + 1 < t0) = true ∧
      inStage2BucketGen 4 tL par t0 = true ∧ !(tL.isSome && (t0 == healEpoch tL)) = true ∧
      j < (esM.h.sessions t0).length ∧
      let sIdx := q * (t0 - healEpoch tL) + j
      (esLoc.g.st P).vR t0 = some (rsLoc sIdx) ∧ (esM.g.st P).vR t0 = some (.inr sIdx))
  -- Per-session FS-AEAD invariant & freshness
  sess_inv : ∀ sIdx,
    ActiveSessInv C ℓ encT idOf (!((esM.h.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((esM.h.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)
  ss_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 →
    ssLoc (q * (t0 - healEpoch tL) + j) =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender (ks (q * (t0 - healEpoch tL) + j))
  rs_fresh : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.receiverOf t0) < t0 →
    rsLoc (q * (t0 - healEpoch tL) + j) =
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks (q * (t0 - healEpoch tL) + j))
  book_fresh_before_send : ∀ t0 j, 1 ≤ t0 → healEpoch tL ≤ t0 → j < q →
    esLoc.g.epoch (Party.senderOf t0) < t0 → healedBy esLoc.g.tL 3 t0 = true →
    esM.h.book (q * (t0 - healEpoch tL) + j) = none
  -- Healed in-transit & honest-session pin (for `deliverE` & `deliverForgeE`)
  trans_meta : ∀ r ∈ esLoc.g.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
    (r.pos.epoch = 0 → r.ct.1 = (0, none)) ∧
    (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx))
  cache_empty_gt : ∀ t0, esLoc.g.epoch (Party.senderOf t0) < t0 → esM.h.cache t0 = none
  healed_sender_pin : ∀ P t0 j,
    P.sendsIn (esLoc.g.epoch P) = true → t0 = esLoc.g.epoch P →
    (esM.g.st P).vS = some (.inr (q * (t0 - healEpoch tL) + j)) →
    healedBy esLoc.g.tL 3 t0 = true →
    let sIdx := q * (t0 - healEpoch tL) + j
    esLoc.g.idx P = ((esM.h.book sIdx).getD {}).fsCount ∧
    ((t0 = 0 ∧ j = 0 ∧ (esM.g.st P).curCkaMsg = none) ∨
     (1 ≤ t0 ∧ ∃ Tc σc kMulti, (esM.g.st P).curCkaMsg = some Tc ∧
       esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx)))
  healed_vR_pin : ∀ P t0 sIdx,
    (esM.g.st P).vR t0 = some (.inr sIdx) → healedBy esLoc.g.tL 3 t0 = true →
    (t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
    (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))
  healed_book_trans : ∀ t0 sIdx,
    healedBy esLoc.g.tL 3 t0 = true →
    (esLoc.g.epoch (Party.receiverOf t0) < t0 ∨
      (esM.g.st (Party.receiverOf t0)).vR t0 = some (.inr sIdx)) →
    ((t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
     (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))) →
    ((esM.h.book sIdx).getD {}).fsTrans =
      (esLoc.g.trans.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))

private theorem BucketSimInv.mono_rem {Pt : Type} [DecidableEq Pt]
    {C : Crypto} {ℓ : ℕ} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
    {q qep : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}
    {phase1 : Bool} {rem rem' : ℕ} (hle : rem' ≤ rem)
    {ssLoc : ℕ → RatchetSenderState (BitVec 256)}
    {rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256)}
    {esLoc : LocES Pt ℓ} {esM esL : MultiES Pt ℓ}
    {tblM tblL : ℕ → SessHSt Pt ℓ}
    (h : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL) :
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem' ssLoc rsLoc esLoc esM esL tblM tblL :=
  { h with
    sess_pos_bound := fun t0 ht0 => le_trans (Nat.add_le_add_left hle _) (h.sess_pos_bound t0 ht0)
    epoch_bound := fun P => le_trans (Nat.add_le_add_left hle _) (h.epoch_bound P) }



private theorem sim_sampleT_lImpl {α : Type} [SampleableType α] :
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (_root_.CryptoGames.SM.Construction.sampleT
        (tspec := _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α) =
    ($ᵗ α : ProbComp α) := by
  suffices h : ∀ oa : ProbComp α,
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        (liftM oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α) = oa from
    h ($ᵗ α : ProbComp α)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    change simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((liftM (OracleSpec.query (spec := unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) (.inl t)) :
        OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) _) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α)) = _
    rw [simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
      _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
    congr 1; funext u; exact ih u

private theorem sim_sampleT_state_of_inl {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {σ' α : Type} [SampleableType α]
    (impl_all : QueryImpl (unifSpec + tspec) (StateT σ' ProbComp))
    (hinl : ∀ n (s : σ'), (impl_all (.inl n)).run s =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    (st : σ') :
    (simulateQ impl_all (_root_.CryptoGames.SM.Construction.sampleT (tspec := tspec) α)).run st =
      (($ᵗ α : ProbComp α) >>= fun x => pure (x, st)) := by
  suffices h : ∀ oa : ProbComp α,
      (simulateQ impl_all (liftM oa : OracleComp (unifSpec + tspec) α)).run st =
        (oa >>= fun x => pure (x, st)) from
    h ($ᵗ α : ProbComp α)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    change (pure a : StateT σ' ProbComp α).run st = (pure a >>= fun x => pure (x, st))
    simp [StateT.run_pure]
  | query_bind t k ih =>
    change (simulateQ impl_all
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : OracleComp (unifSpec + tspec) _) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + tspec) α))).run st = _
    rw [simulateQ_query_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [hinl t st]
    simp only [bind_assoc, pure_bind]
    congr 1; funext u; exact ih u

private theorem sim_sampleT_pubImpl {Pt : Type} {ℓ : ℕ} {σ α : Type} [SampleableType α]
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      (_root_.CryptoGames.SM.Construction.sampleT
        (tspec := FSMultiSpec (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256))
          Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) α)).run st =
    (($ᵗ α : ProbComp α) >>= fun x => pure (x, st)) :=
  sim_sampleT_state_of_inl (pubFsMultiImpl impl) (pubFsMultiImpl_inl_run impl) st

private theorem sim_liftFS_transmit_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (pm : LibsignalMsgPublicPart × Plain ℓ)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ℕ × LibsignalCiphertextWithSalt32)} {s' : SessHSt Pt ℓ}
    (hstep : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, pm.1), pm.2)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)))
      ((liftFSMultiDFBucket sIdx
        (_root_.CryptoGames.FSAEAD.transmitQuery
          (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) h pm)).run hM)).run
      (fun _ => false, tbl) =
    pure ((u, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  have hq : ((liftFSMultiDFBucket sIdx
      (_root_.CryptoGames.FSAEAD.transmitQuery
        (SenderState := RatchetSenderState (BitVec 256))
        (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256)) h pm)).run hM) =
      (do
        let x ← (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
          (.inr ⟨sIdx, .inl (.inl (.inl (.inl (.inl (h, pm)))))⟩) :
          ) : OracleComp (unifSpec + FSMultiSpec _ _ _ _ _) _)
        pure (x, hM)) := by
    simp [liftFSMultiDFBucket, _root_.CryptoGames.FSAEAD.transmitQuery]
  rw [hq, simulateQ_bind, simulateQ_query, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx h pm tbl hstep]
  simp [StateT.run_pure]

private theorem sim_liftFS_corruptSender_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (sIdx : ℕ) (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (RatchetSenderState (BitVec 256))} {s' : SessHSt Pt ℓ}
    (hstep : ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () :
        StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)))
      ((liftFSMultiDFBucket sIdx
        (_root_.CryptoGames.FSAEAD.corruptSenderQuery
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (AssocData := Header Pt) (Message := LibsignalMsgPublicPart × Plain ℓ)
          (Ciphertext := ℕ × LibsignalCiphertextWithSalt32))).run hM)).run
      (fun _ => false, tbl) =
    pure ((u, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  have hq : ((liftFSMultiDFBucket sIdx
      (_root_.CryptoGames.FSAEAD.corruptSenderQuery
        (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AssocData := Header Pt) (Message := LibsignalMsgPublicPart × Plain ℓ)
        (Ciphertext := ℕ × LibsignalCiphertextWithSalt32))).run hM) =
      (do
        let x ← (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
          (.inr ⟨sIdx, .inl (.inl (.inl (.inr ())))⟩) :
          ) : OracleComp (unifSpec + FSMultiSpec _ _ _ _ _) _)
        pure (x, hM)) := by
    simp [liftFSMultiDFBucket, _root_.CryptoGames.FSAEAD.corruptSenderQuery]
  rw [hq, simulateQ_bind, simulateQ_query, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tbl hstep]
  simp [StateT.run_pure]

private theorem sim_liftFS_deliver_some_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (i : ℕ) (ct : LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hp_pub : lPubOf protoSignalCodec ct = some p)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), (i, ct))).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)))
      ((liftFSMultiDFBucket sIdx
        (_root_.CryptoGames.FSAEAD.deliverQuery
          (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM)).run
      (fun _ => false, tbl) =
    pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  have hq : ((liftFSMultiDFBucket sIdx
      (_root_.CryptoGames.FSAEAD.deliverQuery
        (SenderState := RatchetSenderState (BitVec 256))
        (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
        (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM) =
      (do
        let x ← (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
          (.inr ⟨sIdx, .inl (.inr (h, (i, ct)))⟩) :
          ) : OracleComp (unifSpec + FSMultiSpec _ _ _ _ _) _)
        pure (x, hM)) := by
    simp [liftFSMultiDFBucket, _root_.CryptoGames.FSAEAD.deliverQuery]
  rw [hq, simulateQ_bind, simulateQ_query, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx h i ct p hp_pub tbl hstep]
  simp [StateT.run_pure]

private theorem sim_liftFS_inject_none_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (i : ℕ) (ct : LibsignalCiphertextWithSalt32)
    (hp_none : lPubOf protoSignalCodec ct = none)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)))
      ((liftFSMultiDFBucket sIdx
        (_root_.CryptoGames.FSAEAD.injectQuery
          (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM)).run
      (fun _ => false, tbl) =
    pure ((some .rejected, hM), (fun _ => false, tbl)) := by
  have hq : ((liftFSMultiDFBucket sIdx
      (_root_.CryptoGames.FSAEAD.injectQuery
        (SenderState := RatchetSenderState (BitVec 256))
        (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
        (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM) =
      (do
        let x ← (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
          (.inr ⟨sIdx, .inr (h, (i, ct))⟩) :
          ) : OracleComp (unifSpec + FSMultiSpec _ _ _ _ _) _)
        pure (x, hM)) := by
    simp [liftFSMultiDFBucket, _root_.CryptoGames.FSAEAD.injectQuery]
  rw [hq, simulateQ_bind, simulateQ_query, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx h i ct hp_none tbl]
  simp [StateT.run_pure]

private theorem sim_liftFS_inject_some_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (i : ℕ) (ct : LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hp_pub : lPubOf protoSignalCodec ct = some p)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    {u : Option (ReceiveResult (Plain ℓ))} {s' : SessHSt Pt ℓ}
    (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), (i, ct))).run (tbl sIdx) = pure (u, s')) :
    (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)))
      ((liftFSMultiDFBucket sIdx
        (_root_.CryptoGames.FSAEAD.injectQuery
          (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM)).run
      (fun _ => false, tbl) =
    pure ((u.map (withPub p), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  have hq : ((liftFSMultiDFBucket sIdx
      (_root_.CryptoGames.FSAEAD.injectQuery
        (SenderState := RatchetSenderState (BitVec 256))
        (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
        (Message := LibsignalMsgPublicPart × Plain ℓ) h (i, ct))).run hM) =
      (do
        let x ← (liftM (OracleSpec.query
          (spec := unifSpec + FSMultiSpec (RatchetSenderState (BitVec 256))
            (RatchetReceiverState (BitVec 256) (BitVec 256))
            Pt (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
          (.inr ⟨sIdx, .inr (h, (i, ct))⟩) :
          ) : OracleComp (unifSpec + FSMultiSpec _ _ _ _ _) _)
        pure (x, hM)) := by
    simp [liftFSMultiDFBucket, _root_.CryptoGames.FSAEAD.injectQuery]
  rw [hq, simulateQ_bind, simulateQ_query, StateT.run_bind]
  simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
  rw [pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx h i ct p hp_pub tbl hstep]
  simp [StateT.run_pure]

private theorem idxOf_append_singleton_of_not_mem {α : Type} [DecidableEq α]
    (l : List α) (x y : α) (hx : x ∉ l) :
    (l ++ [x]).idxOf y =
      if y = x then l.length else if y ∈ l then l.idxOf y else l.length + 1 := by
  induction l with
  | nil =>
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy]
  | cons a tl ih =>
    have hax : a ≠ x := fun h => hx (by simp [h])
    have hx_tl : x ∉ tl := fun h => hx (by simp [h])
    by_cases hya : y = a
    · subst hya
      have hyx : y ≠ x := hax
      simp [hyx]
    · have hba : (a == y) = false := beq_false_of_ne (Ne.symm hya)
      have hmem_iff : (y ∈ a :: tl) ↔ (y ∈ tl) := by simp [hya]
      simp only [List.cons_append, List.idxOf_cons, hba, ih hx_tl,
        List.length_cons, hmem_iff]
      by_cases hyx : y = x <;> by_cases hytl : y ∈ tl <;> simp [hyx, hytl]

private abbrev hkLocOpt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) :=
  hooksSlotBucketOptAt mode q (((qep + 2) - healEpoch tL) * q) ks
    (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) qep tL par

private abbrev hkMultiOpt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :=
  hooksFSMultiDFBucketOpt mode (q + 1)
    (dhScheme Dh) (rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la

private abbrev pubFsImplOpt {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
    (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la))

private abbrev runLocCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (esLoc : LocES Pt ℓ) (winEp : Option ℕ) : ProbComp Bool :=
  simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl do
    let (_, es, we) ← (simulateQ (implEDFPaperBucketMode
      (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrSlotBucket) oa).run (esLoc, winEp)
    return authOutBucket 3 tL (es, we)

private abbrev runMultiCont {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (es : MultiES Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
    let (_, es', we) ← (simulateQ (implEDFPaperBucketMode
      (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrFSMultiDFBucket) oa).run (es, winEp)
    return if la then es'.h.lfWin else authOutBucket 3 tL (es', we)).run (fun _ => false, tbl)

private theorem redFSAuthDFPaperMultiBucketOpt_eq
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (mode : Option Bool) (L : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    redFSAuthDFPaperMultiBucketOpt mode L cka prng fs lam 1 4 qep la tL par A =
      (do
        let r ← engRunDFPaperBucketMode
          (hooksFSMultiDFBucketOpt mode L cka prng fs 1 4 qep tL par la)
          3 qep fs.maxSkip (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrFSMultiDFBucket
          (initFSMultiDFBucketPaper L cka prng fs lam 4 qep tL par) {} false A
        return match r with
          | none => false
          | some (_, st) => if la then st.1.h.lfWin else authOutBucket 3 tL st) := by
  cases mode with
  | none => rfl
  | some gMain => cases gMain <;> rfl

private theorem GSync.safeCh_eq {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (Δ : ℕ) (P : Party) :
    gLoc.safeCh Δ P = gM.safeCh Δ P := by
  simp [GameState.safeCh, h.tL_eq, h.epoch_eq]

private theorem GSync.trivial_eq {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) (RatchetSenderState (BitVec 256) ⊕ ℕ)
      (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (Δ : ℕ) (pos : Pos) :
    gLoc.trivial Δ pos = gM.trivial Δ pos := by
  simp [GameState.trivial, h.tL_eq, h.comp_eq, h.trans_eq]

private theorem healedBy_of_inStage2BucketGen_phase1 {St Msg C : Type}
    {tL : Option ℕ} {par : Bool} {t0 : ℕ} {g : GameState St Msg C}
    (hpl : postLeak tL g = false) (hbk : inStage2BucketGen 4 tL par t0 = true) :
    healedBy g.tL 3 t0 = true := by
  apply Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow.healedBy_of_not_postLeak tL g t0 hpl
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, Bool.and_eq_true] at hbk
  cases tL with
  | none => rfl
  | some l =>
    simp only [healedBy, decide_eq_true_eq] at hbk ⊢
    omega

private theorem inStage2Bucket_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) :
    inStage2Bucket 1 tL par t0 = true := hbk

private theorem healEpoch_le_of_gen4 {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hbk : inStage2BucketGen 4 tL par t0 = true) :
    healEpoch tL ≤ t0 := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at hbk
  cases tL with
  | none => simp [healEpoch]
  | some l =>
    simp only [decide_eq_true_eq] at hbk
    simp only [healEpoch]; omega

private theorem zero_eq_healEpoch_false (tL : Option ℕ) :
    (tL.isSome && decide (0 = healEpoch tL)) = false ∧
    (tL.isSome && (0 == healEpoch tL)) = false := by
  cases tL with
  | none => simp
  | some l => simp [healEpoch]

private theorem tL_none_of_gen4_zero {tL : Option ℕ} {par : Bool}
    (hbk : inStage2BucketGen 4 tL par 0 = true) :
    tL = none := by
  cases tL with
  | none => rfl
  | some l =>
    simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true,
      decide_eq_true_eq] at hbk
    omega

private theorem bucketSimInv_init_off {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hbk : inStage2BucketGen 4 tL par 0 = false)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (kr : BitVec 256) (kc : BitVec 256) :
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let p0 := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
    let (vA_loc, vB_loc) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (fs.initSender p0.2) (fs.initReceiver p0.2)
    let (vA_M, vB_M) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (.inl (fs.initSender p0.2)) (.inl (fs.initReceiver p0.2))
    let gLoc : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_loc | .B => vB_loc, b := false }
    let gM : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_M | .B => vB_M, b := false }
    let ssLoc := fun i => fs.initSender (ks i)
    let rsLoc := fun i => fs.initReceiver (ks i)
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc
      { g := gLoc, h := {} } { g := gM, h := {} } { g := gM, h := {} } tbl0 tbl0 := by
  intro fs p0
  dsimp only [mkParties]
  refine
    { gsync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      abort_loc := rfl
      abort_M := rfl
      win_false := rfl
      lfWin_M := rfl
      comp_unhealed := compUnhealed_init _ false
      tL_mem_leaks := fun _ h => by cases h
      phase1_props := fun _ => ⟨rfl, rfl, fun _ => rfl⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := rfl
      sess_nodup := fun _ => List.nodup_nil
      sess_zero_le := Nat.zero_le q
      sess_pos_bound := fun _ _ => by simp
      sess_epoch_ok := fun _ hne => absurd rfl hne
      fTable_M_iff := fun _ _ => rfl
      fTable_loc_eq := fun _ _ => rfl
      cache_sync := fun _ => Or.inl ⟨rfl, rfl⟩
      vp_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_tcur_eq := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_γ_eq := fun P => by cases P <;> rfl
      vp_root_eq := fun P => by cases P <;> rfl
      vp_cka_eq := fun P => by cases P <;> rfl
      epoch_bound := fun _ => by simp
      vS_sync := fun P => by
        cases P with
        | A => exact Or.inl ⟨rfl, rfl⟩
        | B => exact Or.inr (Or.inl ⟨_, rfl, rfl⟩)
      vR_dom := fun P t0 h => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; exact ⟨Nat.zero_le _, rfl⟩
          · simp [ht0] at h
        | B => simp at h
      vR_sync := fun P t0 => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; simp
          · simp [ht0]
        | B => exact Or.inl ⟨rfl, rfl⟩
      vp_cka_cache := fun P hP => by
        cases P
        · cases hP
        · exact Or.inl ⟨rfl, rfl, Or.inl ⟨hbk, _, rfl⟩⟩
      sess_inv := fun sIdx => activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
      ss_fresh := fun _ _ _ _ _ _ => rfl
      rs_fresh := fun _ _ _ _ _ _ => rfl
      book_fresh_before_send := fun _ _ _ _ _ _ _ => rfl
      trans_meta := fun _ hr => by cases hr
      cache_empty_gt := fun _ _ => rfl
      healed_sender_pin := fun P _ _ _ _ hv _ => by cases P <;> simp at hv
      healed_vR_pin := fun P t0 _ hv _ => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; simp at hv
          · simp [ht0] at hv
        | B => simp at hv
      healed_book_trans := fun _ _ _ _ hp => by
        rcases hp with ⟨_, _, hbk0, _⟩ | ⟨_, _, _, _, hc⟩
        · rw [hbk] at hbk0; cases hbk0
        · cases hc }

private theorem bucketSimInv_init_on {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (hq0 : 0 < q) (tL : Option ℕ) (par : Bool)
    (hbk : inStage2BucketGen 4 tL par 0 = true)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (kr kMulti : BitVec 256) (kc : BitVec 256) :
    let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let p0 := (rootPRNG C.F encPt).up ((rootPRNG C.F encPt).init kr) lam
    let (vA_loc, vB_loc) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (fs.initSender (ks 0)) (fs.initReceiver (ks 0))
    let (vA_M, vB_M) := mkParties ((dhScheme Dh).initA kc) ((dhScheme Dh).initB kc)
      p0.1 (.inr 0) (.inr 0)
    let gLoc : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_loc | .B => vB_loc, b := false }
    let gM : Ctx _ _ _ _ _ _ _ := { st := fun P => match P with | .A => vA_M | .B => vB_M, b := false }
    let hLoc : LocHS Pt :=
      { fTable := Function.update (fun _ => []) 0 [(lam, ks 0)]
        sessions := Function.update (fun _ => []) 0 [lam] }
    let hM : MultiHS Pt :=
      { fTable := Function.update (fun _ => []) 0 [(lam, kMulti)]
        sessions := Function.update (fun _ => []) 0 [lam] }
    let ssLoc := fun i => fs.initSender (ks i)
    let rsLoc := fun i => fs.initReceiver (ks i)
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc
      { g := gLoc, h := hLoc } { g := gM, h := hM } { g := gM, h := hM } tbl0 tbl0 := by
  have htL_none : tL = none := tL_none_of_gen4_zero hbk
  subst htL_none
  intro fs p0
  dsimp only [mkParties]
  refine
    { gsync := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      abort_loc := rfl
      abort_M := rfl
      win_false := rfl
      lfWin_M := rfl
      comp_unhealed := compUnhealed_init _ false
      tL_mem_leaks := fun _ h => by cases h
      phase1_props := fun _ => ⟨rfl, rfl, fun _ => rfl⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := rfl
      sess_nodup := fun t0 => by
        by_cases ht0 : t0 = 0
        · subst ht0; simp [Function.update_self]
        · simp [Function.update_of_ne ht0]
      sess_zero_le := by simp [Function.update_self]; exact hq0
      sess_pos_bound := fun t0 ht0 => by
        have hne : t0 ≠ 0 := by omega
        simp [Function.update_of_ne hne]
      sess_epoch_ok := fun t0 hne => by
        by_cases ht0 : t0 = 0
        · subst ht0; exact ⟨by simp, hbk, rfl⟩
        · simp [Function.update_of_ne ht0] at hne
      fTable_M_iff := fun t0 ik => by
        by_cases ht0 : t0 = 0
        · subst ht0
          by_cases hik : ik = lam
          · subst hik; simp [Function.update_self]
          · have hb : (ik == lam) = false := beq_false_of_ne hik
            simp [Function.update_self, List.lookup, hb, hik]
        · simp [Function.update_of_ne ht0]
      fTable_loc_eq := fun t0 ik => by
        by_cases ht0 : t0 = 0
        · subst ht0
          by_cases hik : ik = lam
          · subst hik; simp [Function.update_self, healEpoch]
          · have hb : (ik == lam) = false := beq_false_of_ne hik
            simp [Function.update_self, List.lookup, hb, hik]
        · simp [Function.update_of_ne ht0]
      cache_sync := fun _ => Or.inl ⟨rfl, rfl⟩
      vp_id := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_tcur_eq := fun P => by cases P <;> exact ⟨rfl, rfl⟩
      vp_γ_eq := fun P => by cases P <;> rfl
      vp_root_eq := fun P => by cases P <;> rfl
      vp_cka_eq := fun P => by cases P <;> rfl
      epoch_bound := fun _ => by simp
      vS_sync := fun P => by
        cases P with
        | A => exact Or.inl ⟨rfl, rfl⟩
        | B =>
          refine Or.inr (Or.inr ⟨0, 0, le_rfl, fun _ => rfl, rfl, by simp, hbk, rfl, ?_, ?_⟩)
          · simp [Function.update_self]
          · simp [healEpoch]
      vR_dom := fun P t0 h => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0; exact ⟨Nat.zero_le _, rfl⟩
          · simp [ht0] at h
        | B => simp at h
      vR_sync := fun P t0 => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0
            refine Or.inr (Or.inr ⟨0, rfl, by simp, hbk, rfl, ?_, ?_⟩)
            · simp [Function.update_self]
            · simp [healEpoch]
          · simp [ht0]
        | B => exact Or.inl ⟨rfl, rfl⟩
      vp_cka_cache := fun P hP => by
        cases P
        · cases hP
        · exact Or.inl ⟨rfl, rfl, Or.inr ⟨hbk, rfl⟩⟩
      sess_inv := fun sIdx => activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
      ss_fresh := fun _ _ _ _ _ _ => rfl
      rs_fresh := fun _ _ _ _ _ _ => rfl
      book_fresh_before_send := fun _ _ _ _ _ _ _ => rfl
      trans_meta := fun _ hr => by cases hr
      cache_empty_gt := fun _ _ => rfl
      healed_sender_pin := fun P t0 j _ ht0 hv _ => by
        cases P with
        | A => simp at hv
        | B =>
          have ht0' : t0 = 0 := ht0
          subst ht0'
          have hj : j = 0 := by
            dsimp only [healEpoch] at hv
            injection hv with hv'
            injection hv' with hj'
            omega
          exact ⟨rfl, Or.inl ⟨rfl, hj, rfl⟩⟩
      healed_vR_pin := fun P t0 sIdx hv _ => by
        cases P with
        | A =>
          by_cases ht0 : t0 = 0
          · subst ht0
            dsimp only [↓reduceIte] at hv
            injection hv with hv'
            injection hv' with hs'
            exact Or.inl ⟨rfl, hs'.symm, hbk, rfl⟩
          · simp [ht0] at hv
        | B => simp at hv
      healed_book_trans := fun _ _ _ _ _ => rfl }

private theorem sim_lookupSlotBucketAt {Pt : Type} [DecidableEq Pt]
    (q M_sess : ℕ) (ks : ℕ → BitVec 256) (tL : Option ℕ) (t0 : ℕ) (ik : Pt)
    (hLoc : LocHS Pt) :
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((lookupSlotBucketAt q M_sess ks tL t0 ik).run hLoc) =
    match (hLoc.fTable t0).lookup ik with
    | some k => pure (k, hLoc)
    | none =>
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kDrawn =>
        let sIdx := q * (t0 - healEpoch tL) + (hLoc.sessions t0).length
        let kUse := if sIdx < M_sess then ks sIdx else kDrawn
        pure (kUse,
          { hLoc with
            fTable := Function.update hLoc.fTable t0 ((ik, kUse) :: hLoc.fTable t0)
            sessions := Function.update hLoc.sessions t0 (hLoc.sessions t0 ++ [ik]) })) := by
  unfold lookupSlotBucketAt
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hlk : (hLoc.fTable t0).lookup ik with _ | k
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_modify, StateT.run_pure,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
  · simp only [StateT.run_pure, simulateQ_pure]

private theorem sim_lookupMultiDFBucketF {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {σ : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (t0 : ℕ) (ik : Pt) (hM : MultiHS Pt) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      ((lookupMultiDFBucketF
        (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) t0 ik).run hM)).run st =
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

private theorem lookup_cons_fTable_M_iff {I K : Type} [DecidableEq I]
    (tb : List (I × K)) (ses : List I) (ik : I) (k : K)
    (hiff : ∀ ik', (tb.lookup ik').isSome = decide (ik' ∈ ses)) :
    ∀ ik', (((ik, k) :: tb).lookup ik').isSome = decide (ik' ∈ ses ++ [ik]) := by
  intro ik'
  by_cases heq : ik' = ik
  · subst heq; simp [List.lookup]
  · have hb : (ik' == ik) = false := beq_false_of_ne heq
    simp [List.lookup, hb, hiff ik', heq]

private theorem lookup_cons_fTable_loc_eq {I K : Type} [DecidableEq I]
    (tb : List (I × K)) (ses : List I) (ik : I) (base : ℕ) (ks : ℕ → K)
    (hnotmem : ik ∉ ses)
    (heq_tb : ∀ ik', tb.lookup ik' =
      if ik' ∈ ses then some (ks (base + ses.idxOf ik')) else none) :
    ∀ ik', (((ik, ks (base + ses.length)) :: tb).lookup ik') =
      if ik' ∈ ses ++ [ik] then some (ks (base + (ses ++ [ik]).idxOf ik')) else none := by
  intro ik'
  have hidx := idxOf_append_singleton_of_not_mem ses ik ik' hnotmem
  by_cases hik : ik' = ik
  · subst hik; simp [hidx]
  · have hb : (ik' == ik) = false := beq_false_of_ne hik
    rw [List.lookup_cons, hb]
    dsimp only [Bool.cond_false]
    rw [heq_tb ik']
    by_cases hmem : ik' ∈ ses
    · have hmem' : ik' ∈ ses ++ [ik] := List.mem_append_left [ik] hmem
      simp [hmem, hmem', hik, hidx]
    · have hmem' : ik' ∉ ses ++ [ik] := by simp [hmem, hik]
      simp [hmem, hmem']

private theorem inStage2BucketGen_false_of_tH {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (htH : (tL.isSome && decide (t0 = healEpoch tL)) = true) :
    inStage2BucketGen 4 tL par t0 = false := by
  rcases tL with _ | l
  · simp at htH
  · simp only [Option.isSome_some, Bool.true_and, decide_eq_true_eq] at htH
    cases hbk : inStage2BucketGen 4 (some l) par t0
    · rfl
    · exact absurd htH (not_tH_of_inStage2BucketGen_some hbk)

private theorem sim_rootSlotBucketAt {Pt : Type} [DecidableEq Pt] [SampleableType Pt] {KR : Type}
    (q M_sess : ℕ) (ks : ℕ → BitVec 256)
    (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hLoc : LocHS Pt) :
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((rootSlotBucketAt q M_sess ks prng qep tL par t0 pl ik0 σ0).run hLoc) =
    if pl || decide (qep + 1 < t0) then
      pure ((prng.up σ0 ik0), hLoc)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure (((prng.up σ0 ir).1, kSample), hLoc))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((lookupSlotBucketAt q M_sess ks tL t0 ik0).run hLoc)) >>= fun p =>
        pure (((prng.up σ0 ik0).1, p.1), p.2)
    else
      pure ((prng.up σ0 ik0), hLoc) := by
  unfold rootSlotBucketAt
  dsimp only
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · simp only [h2, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure,
          simulateQ_bind, simulateQ_pure]
      · simp [h3]

private theorem sim_rootFSMultiDFBucketPaper {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    {ℓ : ℕ} {σ KR : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (prng : PRFPRNG KR (BitVec 256) Pt (BitVec 256))
    (qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hM : MultiHS Pt) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      ((rootFSMultiDFBucketPaper
        (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) prng 4 qep tL par t0 pl ik0 σ0).run hM)).run st =
    if pl || decide (qep + 1 < t0) then
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st)
    else if tL.isSome && decide (t0 = healEpoch tL) then
      (($ᵗ Pt : ProbComp Pt) >>= fun ir =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
          pure ((((prng.up σ0 ir).1, kSample, none), hM), st))
    else if inStage2BucketGen 4 tL par t0 then
      (simulateQ (pubFsMultiImpl impl)
        ((lookupMultiDFBucketF
          (SS := RatchetSenderState (BitVec 256))
          (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
          (M := LibsignalMsgPublicPart × Plain ℓ) t0 ik0).run hM)).run st >>= fun p =>
        pure ((((prng.up σ0 ik0).1, p.1.1, some ik0), p.1.2), p.2)
    else
      pure ((((prng.up σ0 ik0).1, (prng.up σ0 ik0).2, none), hM), st) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  have hbeq : (t0 == healEpoch tL) = decide (t0 = healEpoch tL) := by
    by_cases h : t0 = healEpoch tL <;> simp [h]
  rw [hbeq]
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (tL.isSome && decide (t0 = healEpoch tL)) = true
    · have hbk : inStage2BucketGen 4 tL par t0 = false := inStage2BucketGen_false_of_tH h2
      simp only [hbk, h2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
        StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_pubImpl]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : inStage2BucketGen 4 tL par t0 = true
      · simp only [h3, ↓reduceIte, StateT.run_bind, StateT.run_pure,
          simulateQ_bind, simulateQ_pure]
      · simp [h3]

private theorem bucketRawOut_some_eq {VP M C HS : Type} [DecidableEq M] (Δ : ℕ) (tL : Option ℕ)
    (a : Bool × EState VP M C HS × Option ℕ) :
    bucketRawOut Δ tL (some a) = authOutBucket Δ tL a.2 := by
  rcases a with ⟨_, _, _ | _⟩ <;> rfl

private theorem runLocCont_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (esLoc : LocES Pt ℓ) (winEp : Option ℕ) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc winEp =
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((simulateQ (implEDFPaperBucketMode
          (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrSlotBucket) oa).run (esLoc, winEp)) >>= fun a =>
        pure (authOutBucket 3 tL a.2)) := by
  simp [runLocCont]

private theorem runMultiCont_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) α)
    (es : MultiES Pt ℓ) (winEp : Option ℕ) (tbl : ℕ → SessHSt Pt ℓ) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la oa es winEp tbl =
      ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
        ((simulateQ (implEDFPaperBucketMode
          (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
          isHonestHdrFSMultiDFBucket) oa).run (es, winEp))).run (fun _ => false, tbl) >>= fun a =>
        pure (if la then a.1.2.1.h.lfWin else authOutBucket 3 tL a.1.2)) := by
  simp [runMultiCont]

private abbrev Fig8SpecDF (Pt : Type) (ℓ : ℕ) :=
  _root_.CryptoGames.SM.Construction.DeliverForge.specDF
    (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private theorem init_coupled_leAdd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (lam : Pt) (ℓ q qep : ℕ) (hq0 : 0 < q) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hPhase1 : ∀ ssLoc rsLoc esLoc esM esL tblM tblL,
      BucketSimInv C ℓ encT idOf q qep tL par ks true q ssLoc rsLoc esLoc esM esL tblM tblL →
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks A esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false A esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true A esL none tblL)) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    let tbl0 := fun i => hInit (bs i) (.seed (ks i))
    LeAdd
      (localSlotBucketOptAt mode q M_sess ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep false tL par A)).run
        (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep true tL par A)).run
        (fun _ => false, tbl0)) := by
  intro M_sess tbl0
  rw [redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1),
      redFSAuthDFPaperMultiBucketOpt_eq mode (q + 1)]
  unfold localSlotBucketOptAt engRunDFPaperBucketMode initSlotBucketAt initFSMultiDFBucketPaper
  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
    bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, map_bind, map_pure,
    sim_sampleT_lImpl, bucketRawOut_some_eq]
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kr _ => ?_
  rw [sim_sampleT_pubImpl _ (fun _ => false, tbl0),
      sim_sampleT_pubImpl _ (fun _ => false, tbl0)]
  simp only [bind_assoc, pure_bind]
  refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kc _ => ?_
  rw [sim_rootSlotBucketAt, sim_rootFSMultiDFBucketPaper, sim_rootFSMultiDFBucketPaper]
  have h1 : (false || decide (qep + 1 < 0)) = false := by simp
  have h2 : (tL.isSome && decide (0 = healEpoch tL)) = false := (zero_eq_healEpoch_false tL).1
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  cases hbk : inStage2BucketGen 4 tL par 0
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
    have h := hPhase1 _ _ _ _ _ _ _
      (bucketSimInv_init_off C Dh encPt encT idOf lam ℓ q qep tL par hbk ks bs kr kc)
    rwa [runLocCont_eq, runMultiCont_eq, runMultiCont_eq] at h
  · have htL_none : tL = none := tL_none_of_gen4_zero hbk
    subst htL_none
    have h0_lt : 0 < M_sess := by
      dsimp only [M_sess, healEpoch]
      exact Nat.mul_pos (by omega) hq0
    simp only [↓reduceIte]
    rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
    have hlkL : (({} : LocHS Pt).fTable 0).lookup lam = none := rfl
    have hlenL : (({} : LocHS Pt).sessions 0).length = 0 := rfl
    have hnotmem : lam ∉ (({} : MultiHS Pt).sessions 0) := by intro h; cases h
    simp only [hlkL, hlenL, healEpoch, Nat.sub_zero, mul_zero, zero_add, h0_lt, ↓reduceIte,
      bind_assoc, pure_bind, regSessOptMultiDFBucket, regSessMultiDFBucket,
      hnotmem, List.nil_append]
    refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ => ?_
    have h := hPhase1 _ _ _ _ _ _ _
      (bucketSimInv_init_on C Dh encPt encT idOf lam ℓ q qep hq0 none par hbk ks bs kr kSample kc)
    rwa [runLocCont_eq, runMultiCont_eq, runMultiCont_eq] at h

private theorem phase2_opt_leOne {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (hStep : ∀ (rem : ℕ)
      (qr : (Fig8SpecDF Pt ℓ).Domain)
      (_hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
      {α : Type}
      (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (_hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
        BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
        LeOne
          (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL),
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)) :
    ∀ {α : Type}
      (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (rem : ℕ) (_hq : MakesAtMostQueriesDF oa rem)
      (_hsh : w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) oa)
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc rsLoc esLoc esM esL tblM tblL),
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM none tblM) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rem _ _ _ _ esLoc esM _ tblM _ _
    simp [runLocCont, runMultiCont, authOutBucket, LeOne]
  | query_bind t r ih =>
    intro rem hq hsh ssLoc rsLoc esLoc esM esL tblM tblL hinv
    dsimp only [MakesAtMostQueriesDF, w7SendMsgsOkDF] at hq hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    rcases t with n | qr
    · have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem := fun u => by
        simpa [MakesAtMostQueriesDF] using hq.2 u
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, badSendMsgDF] using hsh.2 u
      dsimp only [runLocCont, runMultiCont]
      rw [simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, StateT.run_bind, bind_assoc, bind_assoc,
        simulateQ_bind, simulateQ_bind, StateT.run_bind, map_bind]
      rw [implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esLoc none,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esM none,
          simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
      exact leOne_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
        ih u rem (hq' u) (hsh' u) ssLoc rsLoc esLoc esM esL tblM tblL hinv
    · have hpos : 0 < rem := by
        rcases hq.1 with hfalse | hpos
        · simp at hfalse
        · exact hpos
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem' := fun u => by
        have := hq.2 u; simpa [MakesAtMostQueriesDF, Nat.add_sub_cancel] using this
      have hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
          (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false := by
        rcases hsh.1 with h0 | hpos0
        · simpa using h0
        · omega
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, hbad] using hsh.2 u
      exact hStep rem' qr hbad r
        (fun u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv' =>
          ih u rem' (hq' u) (hsh' u) ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv')
        ssLoc rsLoc esLoc esM esL tblM tblL hinv

private theorem phase1_opt_leAdd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (hPhase2 : ∀ {α : Type}
      (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (rem : ℕ), MakesAtMostQueriesDF oa rem →
      w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) oa →
      ∀ ssLoc rsLoc esLoc esM esL tblM tblL,
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc rsLoc esLoc esM esL tblM tblL →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM none tblM))
    (hStep1 : ∀ (rem : ℕ)
      (qr : (Fig8SpecDF Pt ℓ).Domain)
      (_hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
        (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
      {α : Type}
      (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (_hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
        BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
        LeAdd
          (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
      (_hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
        BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
        LeOne
          (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
      (_hq_r : ∀ u, MakesAtMostQueriesDF (r u) rem)
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL),
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL)) :
    ∀ {α : Type}
      (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
      (rem : ℕ) (_hq : MakesAtMostQueriesDF oa rem)
      (_hsh : w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) oa)
      (ssLoc : ℕ → RatchetSenderState (BitVec 256))
      (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
      (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
      (_hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc rsLoc esLoc esM esL tblM tblL),
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM none tblM)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true oa esL none tblL) := by
  intro α oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rem _ _ _ _ esLoc esM esL tblM tblL hinv
    have hlfL : esL.h.lfWin = false := by rw [(hinv.phase1_props rfl).2.1]; exact hinv.lfWin_M
    simp [runLocCont, runMultiCont, authOutBucket, hlfL, LeAdd]
  | query_bind t r ih =>
    intro rem hq hsh ssLoc rsLoc esLoc esM esL tblM tblL hinv
    dsimp only [MakesAtMostQueriesDF, w7SendMsgsOkDF] at hq hsh
    rw [isQueryBoundP_query_bind_iff] at hq hsh
    rcases t with n | qr
    · have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem := fun u => by
        simpa [MakesAtMostQueriesDF] using hq.2 u
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, badSendMsgDF] using hsh.2 u
      dsimp only [runLocCont, runMultiCont]
      rw [simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
      dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
      rw [StateT.run_bind, StateT.run_bind, StateT.run_bind,
        bind_assoc, bind_assoc, bind_assoc,
        simulateQ_bind, simulateQ_bind, simulateQ_bind,
        StateT.run_bind, StateT.run_bind, map_bind, map_bind]
      rw [implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esLoc none,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esM none,
          implEDFPaperBucketMode_inl_run _ _ _ _ _ _ _ n esL none,
          simulateQ_query_bind, simulateQ_query_bind, simulateQ_query_bind]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift,
        _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl,
        QueryImpl.ofLift_apply, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        pubFsMultiImpl_inl_run, bind_assoc, pure_bind]
      exact leAdd_bind (liftM (OracleSpec.query (spec := unifSpec) n)) fun u _ =>
        ih u rem (hq' u) (hsh' u) ssLoc rsLoc esLoc esM esL tblM tblL hinv
    · have hpos : 0 < rem := by
        rcases hq.1 with hfalse | hpos
        · simp at hfalse
        · exact hpos
      obtain ⟨rem', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hq' : ∀ u, MakesAtMostQueriesDF (r u) rem' := fun u => by
        have := hq.2 u; simpa [MakesAtMostQueriesDF, Nat.add_sub_cancel] using this
      have hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
          (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false := by
        rcases hsh.1 with h0 | hpos0
        · simpa using h0
        · omega
      have hsh' : ∀ u, w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (r u) :=
        fun u => by simpa [w7SendMsgsOkDF, hbad] using hsh.2 u
      exact hStep1 rem' qr hbad r
        (fun u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv' =>
          ih u rem' (hq' u) (hsh' u) ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv')
        (fun u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv' =>
          hPhase2 (r u) rem' (hq' u) (hsh' u) ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' hinv')
        hq' ssLoc rsLoc esLoc esM esL tblM tblL hinv

private theorem hkMultiOpt_startSend {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startSend =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).startSend := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_fsSend {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsSend =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsSend := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_fsRecv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv =
      (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsRecv := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_commit {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).commit =
      fun _ _ _ new => pure (some new) := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_reveal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (vp : MultiVP Pt) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).reveal ctx P vp =
      if mode == some false &&
          (!(vp.tcur < healEpoch tL) || !(max (ctx.epoch .A) (ctx.epoch .B) < healEpoch tL)) then
        pure none
      else
        (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).reveal ctx P vp := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem hkMultiOpt_startRecv {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (tn0 : Pt) :
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv ctx P t0 γ0 σ0 tn0 =
      if mode == some true then
        (hooksFSMultiDFBucketPaperMode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep true tL par la).startRecv
          ctx P t0 γ0 σ0 tn0
      else
        (hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).startRecv
          ctx P t0 γ0 σ0 tn0 := by
  cases mode with
  | none => rfl
  | some g => cases g <;> rfl

private theorem run_liftH_eq {ι : Type} {tspec : OracleSpec ι} {Γ T Sig SS RS M E HS α : Type}
    (x : _root_.CryptoGames.SM.Engine.HM tspec HS α)
    (es : EState (VP Γ T Sig SS RS) M (Header T × E) HS) :
    (_root_.CryptoGames.SM.Engine.liftH x).run es =
      (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private theorem isHonestHdr_eq_of_cache_sync {Pt : Type} [DecidableEq Pt]
    {hLoc : LocHS Pt} {hM : MultiHS Pt} {q : ℕ} {tL : Option ℕ} {par : Bool} {qep : ℕ}
    {ks : ℕ → BitVec 256}
    (hcache : ∀ t0,
      (hLoc.cache t0 = none ∧ hM.cache t0 = none) ∨
      (∃ Tc σc kVal, 1 ≤ t0 ∧ hLoc.cache t0 = some (Tc, σc, kVal) ∧
        hM.cache t0 = some (Tc, σc, kVal, none)) ∨
      (∃ Tc σc kMulti j, 1 ≤ t0 ∧ j < (hM.sessions t0).length ∧
        !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
        !(tL.isSome && (t0 == healEpoch tL)) = true ∧
        let sIdx := q * (t0 - healEpoch tL) + j
        hLoc.cache t0 = some (Tc, σc, ks sIdx) ∧
        hM.cache t0 = some (Tc, σc, kMulti, some sIdx)))
    (hdr : Header Pt) :
    isHonestHdrSlotBucket hLoc hdr = isHonestHdrFSMultiDFBucket hM hdr := by
  rcases hdr with ⟨t0, o⟩
  rcases hcache t0 with ⟨h1, h2⟩ | ⟨Tc, σc, kVal, _, h1, h2⟩ |
      ⟨Tc, σc, kMulti, j, _, _, _, _, _, h1, h2⟩ <;>
    (cases o <;>
      simp [isHonestHdrSlotBucket, toLocalBucketState, isHonestHdrLocalBucket,
        isHonestHdrFSMultiDFBucket, h1, h2])

private theorem GSync.corrAllowedPaper_eq {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (P : Party) :
    gLoc.corrAllowedPaper P = gM.corrAllowedPaper P := by
  unfold GameState.corrAllowedPaper
  rw [h.chall_eq]

private theorem GSync.afterCorr_sync {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (P : Party) :
    GSync (gLoc.afterCorr P) (gM.afterCorr P) := by
  unfold GameState.afterCorr GameState.leak
  exact
    { epoch_eq := h.epoch_eq
      idx_eq := h.idx_eq
      tL_eq := by dsimp only; rw [h.tL_eq, h.epoch_eq]
      trans_eq := h.trans_eq
      chall_eq := h.chall_eq
      comp_eq := by dsimp only; rw [h.trans_eq, h.comp_eq]
      maxAcc_eq := h.maxAcc_eq
      b_eq := h.b_eq
      win_eq := h.win_eq
      leaks_eq := by dsimp only; rw [h.tL_eq, h.epoch_eq, h.leaks_eq]
      corrs_eq := by dsimp only; rw [h.epoch_eq, h.corrs_eq] }

private theorem postLeak_afterCorr_of_postLeak {St Msg C : Type}
    {tL : Option ℕ} {g : GameState St Msg C} (P : Party)
    (hpl : postLeak tL g = true) :
    postLeak tL (g.afterCorr P) = true := by
  unfold postLeak at hpl ⊢
  cases htL : g.tL with
  | none => rw [htL] at hpl; cases hpl
  | some cur =>
    rw [htL] at hpl
    have hl := leak_props g (max (g.epoch .A) (g.epoch .B))
    have htL' : (g.afterCorr P).tL = some (maxOpt g.tL (max (g.epoch .A) (g.epoch .B))) := rfl
    rw [htL']
    have hle := hl.2.2.2.2 cur htL
    cases tL with
    | none => rfl
    | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega

private def calcWinEp {St Msg Coins T' E' : Type}
    (gMain : Bool) (isHonest : Header T' → Bool) (epOf : Party → ℕ)
    (qr : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF St Msg Coins (Header T' × E')).Domain)
    (nowWin : Bool) : Option ℕ :=
  if nowWin then
    if gMain then
      @_root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch St Msg Coins
        (Header T' × E') (fun c => c.1.1) (.inr qr)
    else
      match qr with
      | .inl (.inl (.inr (P, c))) =>
        if decide (c.1.1 = epOf P + 1) && !isHonest c.1 then some c.1.1 else none
      | _ => none
  else
    none

private theorem implEDFPaperBucketMode_inr_run_of_not_win
    {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool) (isHonest : HS → Header T → Bool)
    (qr : (_root_.CryptoGames.SM.Construction.DeliverForge.specDF
      (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (hwin : es.g.win = false) :
    ((implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) (.inr qr)).run (es, none) =
      (((implEDFPaperBucketRaw hk Δ qep maxSkip cfg) (.inr qr)).run es >>= fun p =>
        pure (p.1, (p.2, calcWinEp gMain (isHonest es.h) (fun P => (es.g.st P).tcur) qr p.2.g.win))) := by
  cases gMain
  · cases qr with
    | inl q1 =>
      cases q1 with
      | inl q2 =>
        cases q2 with
        | inl _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
        | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, hwin, StateT.run_mk]
      | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
    | inr _ => simp [implEDFPaperBucketMode, withWinEpDFMode, calcWinEp, StateT.run_mk]
  · simp [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, calcWinEp, hwin, StateT.run_mk]

private theorem runLocCont_inr_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (hwin : esLoc.g.win = false) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
    (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) >>= fun p =>
      runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r p.1) p.2
        (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h)
          (fun P => (esLoc.g.st P).tcur) qr p.2.g.win)) := by
  dsimp only [runLocCont]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr esLoc hwin]
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]

private theorem runMultiCont_inr_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es : MultiES Pt ℓ) (tbl : ℕ → SessHSt Pt ℓ) (hwin : es.g.win = false) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) es none tbl =
    ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run es)).run (fun _ => false, tbl) >>=
      fun p =>
        Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
          let (_, es', we) ← (simulateQ (implEDFPaperBucketMode
            (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
            isHonestHdrFSMultiDFBucket) (r p.1.1)).run
            (p.1.2, calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket es.h)
              (fun P => (es.g.st P).tcur) qr p.1.2.g.win)
          return if la then es'.h.lfWin else authOutBucket 3 tL (es', we)).run p.2) := by
  dsimp only [runMultiCont]
  rw [simulateQ_query_bind]
  dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
  rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind,
    implEDFPaperBucketMode_inr_run_of_not_win _ _ _ _ _ _ _ qr es hwin]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind]

private theorem runLocCont_inr_of_step {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc esLoc' : LocES Pt ℓ) (u : (Fig8SpecDF Pt ℓ).Range qr)
    (hwin : esLoc.g.win = false)
    (hstep : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
      pure (u, esLoc')) :
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
    runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc'
      (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h)
        (fun P => (esLoc.g.st P).tcur) qr esLoc'.g.win) := by
  rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hwin, hstep, pure_bind]

private theorem runMultiCont_inr_of_step {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool)
    (qr : (Fig8SpecDF Pt ℓ).Domain) {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es es' : MultiES Pt ℓ) (tbl tbl' : ℕ → SessHSt Pt ℓ) (u : (Fig8SpecDF Pt ℓ).Range qr)
    (hwin : es.g.win = false)
    (hstep : (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run es)).run (fun _ => false, tbl) =
      pure ((u, es'), (fun _ => false, tbl'))) :
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
      (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) es none tbl =
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la (r u) es'
      (calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket es.h)
        (fun P => (es.g.st P).tcur) qr es'.g.win) tbl' := by
  rw [runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r es tbl hwin, hstep, pure_bind]

private theorem exit_halted_leOne {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (esM : MultiES Pt ℓ) (we : Option ℕ) (tblM : ℕ → SessHSt Pt ℓ)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (habort : esM.abort = esLoc.abort) (hwin : esM.g.win = esLoc.g.win)
    (hleaks : esM.g.leaks = esLoc.g.leaks) (hcorrs : esM.g.corrs = esLoc.g.corrs) :
    LeOne
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa esM we tblM) :=
  df_halted_leOne _ _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) tL
    isHonestHdrSlotBucket isHonestHdrFSMultiDFBucket (pubFsImplOpt C ℓ encT idOf false)
    (fun n s => pubFsMultiImpl_inl_run _ n s) oa esLoc esM we (fun _ => false, tblM)
    hhalt habort hwin hleaks hcorrs

private theorem exit_cLoc_zero_leOne {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esLoc : LocES Pt ℓ) (we : Option ℕ) (cM : ProbComp Bool)
    (hhalt : (esLoc.abort || esLoc.g.win) = true)
    (hout : authOutBucket 3 tL (esLoc, we) = false) :
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa esLoc we) cM :=
  leOne_of_lhs_zero (df_halted_cLoc_zero _ 3 qep maxForwardJumps (bucketAuthCfg 1 tL par)
    (mode != some false) tL isHonestHdrSlotBucket oa esLoc we hhalt hout)

private theorem exit_lfWin_leAdd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par : Bool) {α : Type}
    (cLoc cM : ProbComp Bool)
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (esL : MultiES Pt ℓ) (weL : Option ℕ) (tblL : ℕ → SessHSt Pt ℓ)
    (habort : esL.abort = true) (hlf : esL.h.lfWin = true) :
    LeAdd cLoc cM (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true oa esL weL tblL) := by
  apply leAdd_of_la_one
  simpa [runMultiCont] using df_lfWin_aborted_eq_one
    (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true) 3 qep maxForwardJumps
    (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket
    (pubFsImplOpt C ℓ encT idOf true) (fun n s => pubFsMultiImpl_inl_run _ n s)
    oa esL weL (fun _ => false, tblL) habort hlf

private theorem ct_beq_iff_local :
    ∀ (c1 c2 : ℕ × _root_.CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32),
      (c1 == c2) = true ↔ c1 = c2
  | ⟨n1, s1, b1⟩, ⟨n2, s2, b2⟩ => by
    change (n1 == n2 && (s1 == s2 && b1 == b2)) = true ↔ _
    simp [Bool.and_eq_true, beq_iff_eq]

private theorem hdr_beq_iff_local {Pt : Type} [DecidableEq Pt] :
    ∀ (h1 h2 : Header Pt), (h1 == h2) = true ↔ h1 = h2
  | ⟨t1, o1⟩, ⟨t2, o2⟩ => by
    cases o1 <;> cases o2 <;>
      (change (t1 == t2 && _) = true ↔ _; dsimp only [BEq.beq, Option.instBEq, Option.instBEq.beq];
       simp [Bool.and_eq_true])

private theorem find_filter_map_trans {Pt M : Type} [DecidableEq Pt]
    (L : List (Record M (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (P : Party)
    (c : Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
    (hP : P.other = Party.senderOf c.1.1)
    (htr : ∀ r ∈ L, r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch) :
    ((L.filter (fun r => r.pos.epoch == c.1.1)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))).find?
      (fun x => x.2 == c) =
    (L.find? (fun r => r.pos.sender == P.other && decide (r.ct = c))).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
  induction L with
  | nil => rfl
  | cons r rs ih =>
    rcases htr r List.mem_cons_self with ⟨hep, hsend⟩
    have ih' := ih (fun r' hr' => htr r' (List.mem_cons_of_mem _ hr'))
    by_cases hct : r.ct = c
    · subst hct
      have h1 : (r.pos.epoch == r.ct.1.1) = true := by simp [hep]
      have h2 : (r.pos.sender == P.other) = true := by simp [hsend, hP, hep]
      simp [h1, h2]
    · by_cases he : (r.pos.epoch == c.1.1) = true
      · have hne2 : ((r.ct.1, r.ct.2) == c) = false := by
          change (r.ct.1 == c.1 && r.ct.2 == c.2) = false
          cases hbeq : (r.ct.1 == c.1 && r.ct.2 == c.2) with
          | false => rfl
          | true =>
            simp only [Bool.and_eq_true, hdr_beq_iff_local, ct_beq_iff_local] at hbeq
            exact False.elim (hct (Prod.ext hbeq.1 hbeq.2))
        simp [he, hct, hne2, ih']
      · simp only [Bool.not_eq_true] at he
        simp [he, hct, ih']

private theorem accept_update_idem {St Msg C : Type}
    (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := Function.update (s.accept P st' pos).st P st' } =
      s.accept P st' pos := by
  have h : Function.update (Function.update s.st P st') P st' = Function.update s.st P st' := by
    funext Q; by_cases hQ : Q = P <;> simp [hQ]
  cases s; simp [GameState.accept, GameState.delete, h]

private theorem runMultiCont_fold {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es' : MultiES Pt ℓ) (we' : Option ℕ) (tbl' : ℕ → SessHSt Pt ℓ) :
    (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
      let (_, es'', we) ← (simulateQ (implEDFPaperBucketMode
        (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
        isHonestHdrFSMultiDFBucket) oa).run (es', we')
      return if la then es''.h.lfWin else authOutBucket 3 tL (es'', we)).run (fun _ => false, tbl')) =
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la oa es' we' tbl' := rfl

private theorem GSync.record_sync {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (P : Party)
    (stLoc' : LocVP Pt) (stM' : MultiVP Pt)
    (rec : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) (isChall : Bool) :
    GSync (gLoc.record 3 P stLoc' rec isChall) (gM.record 3 P stM' rec isChall) := by
  have hsc := h.safeCh_eq 3 P
  unfold GameState.record
  exact ⟨h.epoch_eq, by dsimp only; rw [h.idx_eq], h.tL_eq, by dsimp only; rw [h.trans_eq],
    by dsimp only; rw [h.chall_eq], by dsimp only; rw [hsc, h.comp_eq], h.maxAcc_eq, h.b_eq, h.win_eq, h.leaks_eq, h.corrs_eq⟩

private theorem GSync.accept_sync {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (P : Party)
    (stLoc' : LocVP Pt) (stM' : MultiVP Pt) (pos : Pos) :
    GSync (gLoc.accept P stLoc' pos) (gM.accept P stM' pos) := by
  unfold GameState.accept GameState.delete
  exact ⟨by dsimp only; rw [h.epoch_eq], h.idx_eq, h.tL_eq, by dsimp only; rw [h.trans_eq],
    by dsimp only; rw [h.chall_eq], by dsimp only; rw [h.comp_eq], by dsimp only; rw [h.maxAcc_eq],
    h.b_eq, h.win_eq, h.leaks_eq, h.corrs_eq⟩

private theorem GSync.epMgmt_sync {Pt : Type} {ℓ : ℕ}
    {gLoc : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    {gM : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)}
    (h : GSync gLoc gM) (qep : ℕ) (P : Party) (bad : Bool) :
    (gLoc.epMgmt 3 qep P bad = none ∧ gM.epMgmt 3 qep P bad = none) ∨
    (∃ s1Loc s1M, gLoc.epMgmt 3 qep P bad = some s1Loc ∧
      gM.epMgmt 3 qep P bad = some s1M ∧ GSync s1Loc s1M) := by
  have hsc : gLoc.safeCh 3 P = gM.safeCh 3 P := h.safeCh_eq 3 P
  unfold GameState.epMgmt
  by_cases hs : P.sendsIn (gLoc.epoch P + 1) = true
  · have hsM : P.sendsIn (gM.epoch P + 1) = true := by rw [← h.epoch_eq]; exact hs
    simp only [hs, hsM, ↓reduceIte]
    by_cases hq : qep < gLoc.epoch P + 1
    · have hqM : qep < gM.epoch P + 1 := by rw [← h.epoch_eq]; exact hq
      simp [hq, hqM]
    · have hqM : ¬ qep < gM.epoch P + 1 := by rw [← h.epoch_eq]; exact hq
      simp only [hq, hqM, ↓reduceIte]
      refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
      by_cases hb : (bad && !(gLoc.safeCh 3 P)) = true
      · have hbM : (bad && !(gM.safeCh 3 P)) = true := by rw [← hsc]; exact hb
        simp only [hb, hbM, ↓reduceIte, GameState.leak]
        exact { h with
          epoch_eq := by dsimp only; rw [h.epoch_eq]
          idx_eq := by dsimp only; rw [h.idx_eq]
          tL_eq := by dsimp only; rw [h.tL_eq, h.epoch_eq]
          leaks_eq := by dsimp only; rw [h.tL_eq, h.epoch_eq, h.leaks_eq] }
      · have hbM : (bad && !(gM.safeCh 3 P)) = false := by rw [← hsc]; exact Bool.eq_false_iff.mpr hb
        simp only [Bool.eq_false_iff.mpr hb, hbM, Bool.false_eq_true, ↓reduceIte]
        exact { h with
          epoch_eq := by dsimp only; rw [h.epoch_eq]
          idx_eq := by dsimp only; rw [h.idx_eq] }
  · have hs' : P.sendsIn (gLoc.epoch P + 1) = false := Bool.eq_false_iff.mpr hs
    have hsM' : P.sendsIn (gM.epoch P + 1) = false := by rw [← h.epoch_eq]; exact hs'
    simp only [hs', hsM', Bool.false_eq_true, ↓reduceIte]
    by_cases hq : qep < gLoc.epoch P
    · have hqM : qep < gM.epoch P := by rw [← h.epoch_eq]; exact hq
      simp [hq, hqM]
    · have hqM : ¬ qep < gM.epoch P := by rw [← h.epoch_eq]; exact hq
      simp only [hq, hqM, ↓reduceIte]
      exact Or.inr ⟨_, _, rfl, rfl, h⟩

private theorem postLeak_epMgmt_of_postLeak {St Msg C : Type}
    {tL : Option ℕ} {g s1 : GameState St Msg C} {qep : ℕ} {P : Party} {bad : Bool}
    (hpl : postLeak tL g = true) (hep : g.epMgmt 3 qep P bad = some s1) :
    postLeak tL s1 = true := by
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep
    split at hep
    · cases hep
    · cases hep
      by_cases hb : (bad && !(g.safeCh 3 P)) = true
      · simp only [hb, ↓reduceIte]
        unfold postLeak at hpl ⊢
        cases htL : g.tL with
        | none => rw [htL] at hpl; cases hpl
        | some cur =>
          rw [htL] at hpl
          have hle := (leak_props g (g.epoch P + 1)).2.2.2.2 cur htL
          change ltOpt tL (maxOpt g.tL (g.epoch P + 1)) = true
          cases tL with
          | none => rfl
          | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]; exact hpl
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep
    · cases hep
    · cases hep; exact hpl

private theorem epMgmt_some_props {St Msg C : Type}
    {g s1 : GameState St Msg C} {qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt 3 qep P bad = some s1)
    (hcu : CompUnhealed g)
    (htL_mem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) :
    s1.st = g.st ∧ s1.trans = g.trans ∧ s1.win = g.win ∧
    s1.chall = g.chall ∧ s1.comp = g.comp ∧ s1.corrs = g.corrs ∧
    CompUnhealed s1 ∧
    (∀ cur, s1.tL = some cur → cur ∈ s1.leaks) ∧
    (∀ t0, healedBy s1.tL 3 t0 = true → healedBy g.tL 3 t0 = true) ∧
    (∀ Q, g.epoch Q ≤ s1.epoch Q) := by
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep
    split at hep
    · cases hep
    · by_cases hb : (bad && !(g.safeCh 3 P)) = true
      · simp only [hb, ↓reduceIte, Option.some.injEq] at hep; subst hep
        have hl := leak_props g (g.epoch P + 1)
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
          fun t0 hh => (healedBy_leak_imp g (g.epoch P + 1) 3 t0 hh).1, ?_⟩
        · refine ⟨fun r hr => ?_, fun pos hpos => Bool.eq_false_iff.mpr fun hh =>
            Bool.eq_false_iff.mp (hcu.2 pos hpos) (healedBy_leak_imp g (g.epoch P + 1) 3 pos.epoch hh).1⟩
          dsimp only [GameState.leak] at hr ⊢
          rcases eq_or_ne r.pos.sender P with hP | hP
          · have := hcu.1 r hr; rw [hP] at this ⊢; simp; omega
          · simp [Function.update_of_ne hP]; exact hcu.1 r hr
        · intro cur hcur
          change (g.leak (g.epoch P + 1)).tL = some cur at hcur
          rw [hl.1, Option.some.injEq] at hcur; subst hcur; exact hl.2.1
        · intro Q; dsimp only [GameState.leak]
          rcases eq_or_ne Q P with rfl | hQ
          · simp
          · simp [Function.update_of_ne hQ]
      · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
        subst hep
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun r hr => ?_, hcu.2⟩, htL_mem, fun _ hh => hh, ?_⟩
        · dsimp only at hr ⊢
          rcases eq_or_ne r.pos.sender P with hP | hP
          · have := hcu.1 r hr; rw [hP] at this ⊢; simp; omega
          · simp [Function.update_of_ne hP]; exact hcu.1 r hr
        · intro Q; dsimp only
          rcases eq_or_ne Q P with rfl | hQ
          · simp
          · simp [Function.update_of_ne hQ]
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep
    · cases hep
    · simp only [Option.some.injEq] at hep; subst hep
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcu, htL_mem, fun _ hh => hh, fun _ => le_rfl⟩

private theorem record_win_false {St Msg C : Type}
    (s1 : GameState St Msg C) (Δ : ℕ) (P : Party) (st' : St) (r : Record Msg C) :
    (s1.record Δ P st' r false).win = s1.win := rfl

private theorem record_preserve_props {St Msg C : Type}
    (s1 : GameState St Msg C) (P : Party) (st' : St) (r : Record Msg C)
    (hsend_r : r.pos.sender = P) (hep_r : r.pos.epoch = s1.epoch P)
    (hcu : CompUnhealed s1) (htL_mem : ∀ cur, s1.tL = some cur → cur ∈ s1.leaks) :
    CompUnhealed (s1.record 3 P st' r false) ∧
    (∀ cur, (s1.record 3 P st' r false).tL = some cur → cur ∈ (s1.record 3 P st' r false).leaks) ∧
    (s1.record 3 P st' r false).tL = s1.tL ∧
    (s1.record 3 P st' r false).win = s1.win := by
  refine ⟨⟨fun r' hr' => ?_, fun pos hpos => ?_⟩, htL_mem, rfl, rfl⟩
  · rcases List.mem_cons.mp hr' with rfl | hr_old
    · dsimp only [GameState.record]; rw [hep_r, hsend_r]
    · exact hcu.1 r' hr_old
  · dsimp only [GameState.record] at hpos ⊢
    by_cases hsc : s1.safeCh 3 P = true
    · simp only [hsc, ↓reduceIte] at hpos; exact hcu.2 pos hpos
    · simp only [Bool.eq_false_iff.mpr hsc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpos
      rcases hpos with rfl | hpos'
      · rw [hep_r]; exact Bool.eq_false_iff.mpr hsc
      · exact hcu.2 pos hpos'

private theorem w7_epMgmt_st_eq {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) : s1.st = g.st := by
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep
    split at hep
    · cases hep
    · cases hep
      by_cases hb : (bad && !(g.safeCh Δ P)) = true <;> simp [hb, GameState.leak]
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep
    · cases hep
    · cases hep; rfl

private theorem epMgmt_some_sendsIn {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) (hs : P.sendsIn (g.epoch P + 1) = true) :
    ¬ (qep < g.epoch P + 1) ∧
    s1.epoch = Function.update g.epoch P (g.epoch P + 1) ∧
    s1.idx = Function.update g.idx P 0 := by
  unfold GameState.epMgmt at hep; simp only [hs, ↓reduceIte] at hep
  by_cases hq : qep < g.epoch P + 1
  · simp [hq] at hep
  · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
    by_cases hb : (bad && !(g.safeCh Δ P)) = true <;> simp [hq, hb, GameState.leak]

private theorem epMgmt_some_not_sendsIn {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) (hs : P.sendsIn (g.epoch P + 1) = false) :
    ¬ (qep < g.epoch P) ∧ s1 = g := by
  unfold GameState.epMgmt at hep; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
  by_cases hq : qep < g.epoch P
  · simp [hq] at hep
  · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; exact ⟨hq, hep.symm⟩

private theorem regSessOpt_some_mem {Pt : Type} [DecidableEq Pt]
    (q : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : Pt) (s : MultiHS Pt) (hmem : ik ∈ s.sessions t0) :
    regSessOptMultiDFBucket (q + 1) tL t0 (some ik) s =
      (some (q * (t0 - healEpoch tL) + (s.sessions t0).idxOf ik), s) := by
  simp [regSessOptMultiDFBucket, regSessMultiDFBucket, hmem]

private theorem regSessOpt_some_not_mem {Pt : Type} [DecidableEq Pt]
    (q : ℕ) (tL : Option ℕ) (t0 : ℕ) (ik : Pt) (s : MultiHS Pt) (hnotmem : ik ∉ s.sessions t0) :
    regSessOptMultiDFBucket (q + 1) tL t0 (some ik) s =
      (some (q * (t0 - healEpoch tL) + (s.sessions t0).length),
        { s with sessions := Function.update s.sessions t0 (s.sessions t0 ++ [ik]) }) := by
  simp [regSessOptMultiDFBucket, regSessMultiDFBucket, hnotmem]

private theorem realParty_eq_of_vp_sync {Pt : Type}
    {vpLoc : LocVP Pt} {vpM : MultiVP Pt}
    (hid : vpLoc.id = vpM.id) (htcur : vpLoc.tcur = vpM.tcur)
    (hγ : vpLoc.γ = vpM.γ) (hroot : vpLoc.root = vpM.root) (hcka : vpLoc.curCkaMsg = vpM.curCkaMsg)
    {vSM vSLoc : Option (RatchetSenderState (BitVec 256))}
    {vRM vRLoc : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hvS : vSM = vSLoc) (hvR : vRM = vRLoc) :
    realParty vpM vpM.γ vpM.root vSM vRM = realParty vpLoc vpLoc.γ vpLoc.root vSLoc vRLoc := by
  subst hvS; subst hvR; simp [realParty, hid, htcur, hγ, hroot, hcka]

private theorem ite_false_eq {α : Type _} {c : Prop} [Decidable c] (a b : α) (hc : ¬ c) :
    (if c then a else b) = b := by
  by_cases h : c
  · exact False.elim (hc h)
  · simp [h]

private def LePhase (phase1 : Bool) (cLoc cM cL : ProbComp Bool) : Prop :=
  if phase1 then LeAdd cLoc cM cL else LeOne cLoc cM

private theorem lePhase_of_leOne {phase1 : Bool} {cLoc cM cL : ProbComp Bool}
    (h : LeOne cLoc cM) : LePhase phase1 cLoc cM cL := by
  cases phase1
  · exact h
  · exact leAdd_of_le_main h

section PerKeyDecEq
variable {Pt : Type} [DecidableEq Pt]
variable {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

private theorem BucketSimInv.j_lt_q {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {τ j : ℕ} (hj : j < (esM.h.sessions τ).length) : j < q := by
  by_cases hτ0 : τ = 0
  · subst hτ0; exact lt_of_lt_of_le hj hinv.sess_zero_le
  · have := hinv.sess_pos_bound τ (by omega); omega

private theorem BucketSimInv.pin_slot_ne {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {t0 j τ sIdx' : ℕ} (htH_le : healEpoch tL ≤ t0)
    (hj_q : j < q) (hne : τ ≠ t0)
    (hp : (τ = 0 ∧ sIdx' = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
      (1 ≤ τ ∧ ∃ Tc σc kMulti, esM.h.cache τ = some (Tc, σc, kMulti, some sIdx'))) :
    sIdx' ≠ q * (t0 - healEpoch tL) + j := by
  intro heq; subst heq
  rcases hp with ⟨h0, hs0, _, htL_n⟩ | ⟨h1, Tc, σc, kMulti, hc⟩
  · subst h0
    have ht0_pos : 1 ≤ t0 := by omega
    have hq_pos : 0 < q := by omega
    have hmul_pos : 0 < q * t0 := Nat.mul_pos hq_pos ht0_pos
    have hsub : t0 - healEpoch tL = t0 := by subst htL_n; simp [healEpoch]
    rw [hsub] at hs0; omega
  · rcases hinv.cache_sync τ with ⟨_, hcn⟩ | ⟨_, _, _, _, _, hcn⟩ |
        ⟨_, _, _, j', _, hj', _, hbk', _, _, hcs⟩
    · rw [hcn] at hc; cases hc
    · rw [hcn] at hc; cases hc
    · rw [hcs] at hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      exact hne (bucketSlot_inj (healEpoch_le_of_gen4 hbk') htH_le
        (hinv.j_lt_q hj') hj_q hc.2.2.2).1

end PerKeyDecEq

section PerKeyPass1

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

private theorem runMultiCont_fold_false {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es' : MultiES Pt ℓ) (we' : Option ℕ) (tbl' : ℕ → SessHSt Pt ℓ) :
    (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      ((simulateQ (implEDFPaperBucketMode (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) oa).run (es', we') >>= fun x =>
      pure (authOutBucket 3 tL (x.2.1, x.2.2)))).run (fun _ => false, tbl')) =
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false oa es' we' tbl' := rfl

private theorem runMultiCont_fold_true {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es' : MultiES Pt ℓ) (we' : Option ℕ) (tbl' : ℕ → SessHSt Pt ℓ) :
    (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true)
      ((simulateQ (implEDFPaperBucketMode (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) oa).run (es', we') >>= fun x =>
      pure x.2.1.h.lfWin)).run (fun _ => false, tbl')) =
    runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true oa es' we' tbl' := rfl

private theorem BucketSimInv.reveal_vR_at {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) (t : ℕ) :
    (t < q + 1 → ((esLoc.g.st P).vR t = none ∧ (esM.g.st P).vR t = none) ∨
      ∃ rs, (esLoc.g.st P).vR t = some rs ∧ (esM.g.st P).vR t = some (.inl rs)) ∧
    (¬ t < q + 1 → (esLoc.g.st P).vR t = none) := by
  refine ⟨fun ht => ?_, fun hnt => ?_⟩
  · rcases hinv.vR_sync P t with h0 | h1 | ⟨_, _, _, _, _, _, _, h2⟩
    · exact Or.inl h0
    · exact Or.inr h1
    · exact False.elim (hvR_no_inr t _ ht h2)
  · cases hvM : (esM.g.st P).vR t with
    | none =>
      rcases hinv.vR_sync P t with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, _, _, _, _, h2⟩
      · exact h1
      · rw [hvM] at h2; cases h2
      · rw [hvM] at h2; cases h2
    | some _ =>
      have := (hinv.vR_dom P t (by simp [hvM])).1; have := hinv.epoch_bound P; omega

private theorem sim_reveal_multi_inl_v {phase1 la : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL tbl}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party)
    (hvS : ((esLoc.g.st P).vS = none ∧ (esM.g.st P).vS = none) ∨
      ∃ ss, (esLoc.g.st P).vS = some ss ∧ (esM.g.st P).vS = some (.inl ss))
    (hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx)) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).reveal
        esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tbl) =
    pure ((some (realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
      (esLoc.g.st P).vS (esLoc.g.st P).vR), esM.h), (fun _ => false, tbl)) := by
  have htcur_eq := (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm
  rcases hvS with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ <;>
    (dsimp only [hooksFSMultiDFBucketPaper]; rw [hv2]; dsimp only; simp only [pure_bind]
     rw [ite_false_eq _ _ ?_]
     · simp only [StateT.run_pure, simulateQ_pure]; congr 4
       refine realParty_eq_of_vp_sync ((hinv.vp_id P).1.trans (hinv.vp_id P).2.symm)
         htcur_eq (hinv.vp_γ_eq P) (hinv.vp_root_eq P) (hinv.vp_cka_eq P) hv1.symm ?_
       funext t; by_cases ht : t < q + 1
       · simp only [ht, ↓reduceIte]
         rcases (hinv.reveal_vR_at P hvR_no_inr t).1 ht with ⟨h1, h2⟩ | ⟨rs, h1, h2⟩ <;> simp [h1, h2]
       · simp only [ht, ↓reduceIte]; exact ((hinv.reveal_vR_at P hvR_no_inr t).2 ht).symm
     · intro hany; obtain ⟨t, ht_mem, ht_m⟩ := List.any_eq_true.mp hany
       cases hv : (esM.g.st P).vR t with
       | none => rw [hv] at ht_m; cases ht_m
       | some v => cases v with
         | inl _ => rw [hv] at ht_m; cases ht_m
         | inr sIdx => exact hvR_no_inr t sIdx (List.mem_range.mp ht_mem) hv)

private theorem sim_reveal_multi_inr_v {phase1 : Bool} {ssLoc rsLoc esLoc esM esL tblM tblL} {sM' : SessHSt Pt ℓ}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (sIdx : ℕ)
    (hv1 : (esLoc.g.st P).vS = some (ssLoc sIdx))
    (hv2 : (esM.g.st P).vS = some (.inr sIdx))
    (hpub : (simulateQ (pubFsMultiImpl (fsImpl (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 false)))
        ((liftFSMultiDFBucket sIdx CryptoGames.FSAEAD.corruptSenderQuery).run esM.h)).run
        (fun _ => false, tblM) =
      pure ((some (ssLoc sIdx), esM.h), (fun _ => false, Function.update tblM sIdx sM')))
    (hvR_no_inr : ∀ t sIdx0, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx0)) :
    let bk0 := (esM.h.book sIdx).getD {}
    let hM1 : MultiHS Pt :=
      { esM.h with book := Function.update esM.h.book sIdx (some { bk0 with sCorr := true }) }
    (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par false).reveal
        esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tblM) =
    pure ((some (realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root
      (esLoc.g.st P).vS (esLoc.g.st P).vR), hM1), (fun _ => false, Function.update tblM sIdx sM')) := by
  intro bk0 hM1
  have htcur_eq := (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm
  dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
  rw [hv2]; dsimp only
  rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hpub, pure_bind]
  dsimp only; simp only [StateT.run_bind, StateT.run_modify, pure_bind]
  rw [ite_false_eq _ _ ?_]
  · simp only [StateT.run_pure, simulateQ_pure, bk0, hM1]; congr 4
    refine realParty_eq_of_vp_sync ((hinv.vp_id P).1.trans (hinv.vp_id P).2.symm)
      htcur_eq (hinv.vp_γ_eq P) (hinv.vp_root_eq P) (hinv.vp_cka_eq P) hv1.symm ?_
    funext t; by_cases ht : t < q + 1
    · simp only [ht, ↓reduceIte]
      rcases (hinv.reveal_vR_at P hvR_no_inr t).1 ht with ⟨h1, h2⟩ | ⟨rs, h1, h2⟩ <;> simp [h1, h2]
    · simp only [ht, ↓reduceIte]; exact ((hinv.reveal_vR_at P hvR_no_inr t).2 ht).symm
  · intro hany; obtain ⟨t, ht_mem, ht_m⟩ := List.any_eq_true.mp hany
    cases hv : (esM.g.st P).vR t with
    | none => rw [hv] at ht_m; cases ht_m
    | some v => cases v with
      | inl _ => rw [hv] at ht_m; cases ht_m
      | inr sIdx0 => exact hvR_no_inr t sIdx0 (List.mem_range.mp ht_mem) hv

private theorem BucketSimInv.afterCorr_step {phase1 phase1' : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL tblM1} {hLoc1 : LocHS Pt} {hM1 : MultiHS Pt}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party)
    (hp1 : phase1' = true → postLeak tL (esLoc.g.afterCorr P) = false ∧
      ∀ sIdx, ((hM1.book sIdx).getD {}).sCorr = false)
    (hp2 : phase1' = false → postLeak tL (esLoc.g.afterCorr P) = true)
    (hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions)
    (hhM1 : hM1.lfWin = esM.h.lfWin ∧ hM1.cache = esM.h.cache ∧
      hM1.fTable = esM.h.fTable ∧ hM1.sessions = esM.h.sessions)
    (hsinv1 : ∀ sIdx, ActiveSessInv C ℓ encT idOf (!((hM1.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx))
    (hbk_eq1 : ∀ sIdx, ((hM1.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      ((hM1.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans)
    (hbf1 : ∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
      esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
      hM1.book (q * (t1 - healEpoch tL) + j1) = none) :
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.afterCorr P, h := hM1 }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1' rem ssLoc rsLoc
      { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 } esM' (if phase1' then esM' else esL) tblM1 tblL := by
  intro esM'
  have hhealed_imp : ∀ t0, healedBy (esLoc.g.afterCorr P).tL 3 t0 = true → healedBy esLoc.g.tL 3 t0 = true :=
    fun t0 hh => (healedBy_leak_imp esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B)) 3 t0 hh).1
  have htL_mem' : ∀ cur, (esLoc.g.afterCorr P).tL = some cur → cur ∈ (esLoc.g.afterCorr P).leaks := by
    intro cur hcur
    have hl := leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))
    have : (esLoc.g.afterCorr P).tL = (esLoc.g.leak (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))).tL := rfl
    rw [this, hl.1, Option.some.injEq] at hcur; subst hcur; exact hl.2.1
  exact
    { gsync := hinv.gsync.afterCorr_sync P
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM1.1]; exact hinv.lfWin_M
      comp_unhealed := compUnhealed_afterCorr hinv.comp_unhealed
      tL_mem_leaks := htL_mem'
      phase1_props := fun h => by
        obtain ⟨hpl, hsc⟩ := hp1 h
        exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := hp2
      sess_eq := by dsimp only [esM']; rw [hhLoc1.2.2, hhM1.2.2.2]; exact hinv.sess_eq
      sess_nodup := by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.sess_nodup
      sess_zero_le := by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun t0 ht0 => by
        dsimp only [esM']; rw [hhM1.2.2.2]
        exact le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound t0 ht0)
      sess_epoch_ok := fun t0 hne => by dsimp only [esM'] at hne; rw [hhM1.2.2.2] at hne; exact hinv.sess_epoch_ok t0 hne
      fTable_M_iff := fun t0 ik => by dsimp only [esM']; rw [hhM1.2.2.1, hhM1.2.2.2]; exact hinv.fTable_M_iff t0 ik
      fTable_loc_eq := fun t0 ik => by dsimp only [esM']; rw [hhLoc1.2.1, hhM1.2.2.2]; exact hinv.fTable_loc_eq t0 ik
      cache_sync := fun t0 => by dsimp only [esM']; rw [hhLoc1.1, hhM1.2.1, hhM1.2.2.2]; exact hinv.cache_sync t0
      vp_id := hinv.vp_id
      vp_tcur_eq := hinv.vp_tcur_eq
      vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq
      vp_cka_eq := hinv.vp_cka_eq
      vp_cka_cache := fun Q hQ => by dsimp only [esM']; rw [hhM1.2.1]; exact hinv.vp_cka_cache Q hQ
      epoch_bound := fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q)
      vS_sync := fun Q => by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.vS_sync Q
      vR_dom := hinv.vR_dom
      vR_sync := fun Q t0 => by dsimp only [esM']; rw [hhM1.2.2.2]; exact hinv.vR_sync Q t0
      sess_inv := hsinv1
      ss_fresh := hinv.ss_fresh
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := fun t0 j h1 h2 h3 h4 h5 => hbf1 t0 j h1 h2 h3 h4 (hhealed_imp t0 h5)
      trans_meta := fun rec hr => by
        rcases hinv.trans_meta rec hr with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, fun ht => by dsimp only [esM']; rw [hhM1.2.1]; exact h5 ht⟩
      cache_empty_gt := fun t0 hlt => by dsimp only [esM']; rw [hhM1.2.1]; exact hinv.cache_empty_gt t0 hlt
      healed_sender_pin := fun Q t0 j hs ht hv hh => by
        dsimp only [esM'] at hs ht hv hh ⊢
        rw [(hbk_eq1 _).1, hhM1.2.1]; exact hinv.healed_sender_pin Q t0 j hs ht hv (hhealed_imp t0 hh)
      healed_vR_pin := fun Q t0 sIdx hv hh => by
        dsimp only [esM'] at hv hh ⊢; rw [hhM1.2.1]; exact hinv.healed_vR_pin Q t0 sIdx hv (hhealed_imp t0 hh)
      healed_book_trans := fun t0 sIdx hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢
        rw [(hbk_eq1 sIdx).2]; rw [hhM1.2.1] at hp
        exact hinv.healed_book_trans t0 sIdx (hhealed_imp t0 hh) hro hp }

private theorem step_corr_postLeak_leOne_v {phase1 : Bool} {α : Type}
    (P : Party) (r : Option (Fig8St Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (hallow : esLoc.g.corrAllowedPaper P = true)
    (hpl_after : postLeak tL (esLoc.g.afterCorr P) = true) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inr P)
    LeOne
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hallowM : esM.g.corrAllowedPaper P = true := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow
  have htcur_loc := (hinv.vp_tcur_eq P).1
  have htcur_M := (hinv.vp_tcur_eq P).2
  have hepA : esLoc.g.epoch .A = esM.g.epoch .A := congrFun hinv.gsync.epoch_eq .A
  have hepB : esLoc.g.epoch .B = esM.g.epoch .B := congrFun hinv.gsync.epoch_eq .B
  by_cases hguard : (mode == some false &&
      (!(esLoc.g.epoch P < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true
  · have hguardL : (mode == some false &&
        (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true := by
      rwa [htcur_loc]
    have hguardM : (mode == some false &&
        (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = true := by
      rwa [htcur_M, ← hepA, ← hepB]
    have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
        pure (none, { esLoc with abort := true }) := by
      simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
      dsimp only [hkLocOpt, hooksSlotBucketOptAt]
      simp only [hguardL, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
    have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
        pure ((none, { esM with abort := true }), (fun _ => false, tblM)) := by
      simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
      rw [hkMultiOpt_reveal]
      simp only [hguardM, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ none hinv.win_false hstepLoc,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM none hwinM hstepM]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks (r none)
      { esLoc with abort := true } { esM with abort := true } none tblM
      (by simp) rfl hinv.gsync.win_eq.symm hinv.gsync.leaks_eq.symm hinv.gsync.corrs_eq.symm
  · have hguardL : (mode == some false &&
        (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = false := by
      rw [htcur_loc]; exact Bool.eq_false_iff.mpr hguard
    have hguardM : (mode == some false &&
        (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = false := by
      rw [htcur_M, ← hepA, ← hepB]; exact Bool.eq_false_iff.mpr hguard
    let hLoc1 : LocHS Pt :=
      if !postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL) then
        { esLoc.h with lc := some (esLoc.g.st P).tcur }
      else esLoc.h
    have hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions := by
      dsimp only [hLoc1]; split <;> exact ⟨rfl, rfl, rfl⟩
    let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
    have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
        pure (some stOut, { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 }) := by
      simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
      dsimp only [hkLocOpt, hooksSlotBucketOptAt]; simp only [hguardL, Bool.false_eq_true, ↓reduceIte]
      by_cases hcond : (!postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL)) = true <;>
        simp only [StateT.run_bind, StateT.run_get, hcond, Bool.false_eq_true, ↓reduceIte,
          StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, hLoc1, stOut]
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ (some stOut) hinv.win_false hstepLoc]
    simp only [show (esLoc.g.afterCorr P).win = false from hinv.win_false, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    let pInr : ℕ → Bool := fun t => match (esM.g.st P).vR t with | some (.inr _) => true | _ => false
    by_cases hany : ((List.range (q + 1)).any pInr) = true
    · obtain ⟨t0, _, ht_inr⟩ := List.any_eq_true.mp hany
      dsimp only [pInr] at ht_inr
      cases hvRt : (esM.g.st P).vR t0 with
      | none => rw [hvRt] at ht_inr; cases ht_inr
      | some v =>
        cases v with
        | inl _ => rw [hvRt] at ht_inr; cases ht_inr
        | inr sIdx0 =>
          have hdom := hinv.vR_dom P t0 (by simp [hvRt])
          have hsyncR := hinv.vR_sync P t0; rw [hvRt] at hsyncR
          rcases hsyncR with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨j, _, _, hbk0, _, _, _, _⟩
          · cases h0
          · cases h0
          · have hlt_ep := ltOpt_of_inStage2BucketGen_le hbk0 hdom.1
            have hmem_corr : (Party.receiverOf t0, esLoc.g.epoch P) ∈ (esLoc.g.afterCorr P).corrs := by
              rw [← hdom.2]; simp [GameState.afterCorr, GameState.leak]
            exact leOne_of_lhs_zero (df_cLoc_zero_of_receiver_corr
              (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              (fun _ _ _ new => rfl) qep maxForwardJumps (mode != some false) tL par
              isHonestHdrSlotBucket hbk0 hlt_ep
              (r (some stOut)) { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 } none
              hmem_corr (fun _ h => nomatch h))
    · have hvR_no_inr : ∀ t sIdx, t < q + 1 → (esM.g.st P).vR t ≠ some (.inr sIdx) := fun t sIdx ht hv =>
        hany (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [pInr, hv]⟩)
      have hvS_step : ∃ (hM1 : MultiHS Pt) (tblM1 : ℕ → SessHSt Pt ℓ),
          (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
              (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par false).reveal
              esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tblM) =
          pure ((some stOut, hM1), (fun _ => false, tblM1)) ∧
          (hM1.lfWin = esM.h.lfWin ∧ hM1.cache = esM.h.cache ∧ hM1.fTable = esM.h.fTable ∧ hM1.sessions = esM.h.sessions) ∧
          (∀ sIdx, ActiveSessInv C ℓ encT idOf (!((hM1.book sIdx).getD {}).sCorr) (ks sIdx)
            (ssLoc sIdx) (rsLoc sIdx) ((hM1.book sIdx).getD {}) (tblM1 sIdx) (tblL sIdx)) ∧
          (∀ sIdx, ((hM1.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
            ((hM1.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) ∧
          (∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
            esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
            hM1.book (q * (t1 - healEpoch tL) + j1) = none) := by
        rcases hinv.vS_sync P with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ |
            ⟨t0, j, _, _, hP_send, _, hbk0, _, hj_len, hv1, hv2⟩
        · exact ⟨esM.h, tblM, sim_reveal_multi_inl_v hinv P (.inl ⟨hv1, hv2⟩) hvR_no_inr,
            ⟨rfl, rfl, rfl, rfl⟩, hinv.sess_inv, fun _ => ⟨rfl, rfl⟩, hinv.book_fresh_before_send⟩
        · exact ⟨esM.h, tblM, sim_reveal_multi_inl_v hinv P (.inr ⟨ss, hv1, hv2⟩) hvR_no_inr,
            ⟨rfl, rfl, rfl, rfl⟩, hinv.sess_inv, fun _ => ⟨rfl, rfl⟩, hinv.book_fresh_before_send⟩
        · let sIdx := q * (t0 - healEpoch tL) + j
          let bk0 := (esM.h.book sIdx).getD {}
          have hinv0 : ActiveSessInv C ℓ encT idOf false (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk0 (tblM sIdx) (tblL sIdx) := by
            have hs0 := hinv.sess_inv sIdx; dsimp only [bk0] at hs0 ⊢
            cases hc : ((esM.h.book sIdx).getD {}).sCorr
            · rw [hc] at hs0; exact activeSessInv_to_phase2 C ℓ encT idOf hs0
            · rw [hc] at hs0; exact hs0
          rcases activeSessInv_corruptSender C ℓ encT idOf hinv0 with ⟨sM', hcs, hinv0'⟩
          let hM1 : MultiHS Pt := { esM.h with book := Function.update esM.h.book sIdx (some { bk0 with sCorr := true }) }
          refine ⟨hM1, Function.update tblM sIdx sM',
            sim_reveal_multi_inr_v hinv P sIdx hv1 hv2 (sim_liftFS_corruptSender_run C ℓ encT idOf sIdx esM.h tblM hcs) hvR_no_inr,
            ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
          · intro sIdx'; rcases eq_or_ne sIdx' sIdx with rfl | hs
            · simpa [hM1, bk0] using hinv0'
            · simp [hM1, hs, hinv.sess_inv sIdx']
          · intro sIdx'; rcases eq_or_ne sIdx' sIdx with rfl | hs
            · simp [hM1, bk0]
            · simp [hM1, hs]
          · intro t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
            have hne_t : t1 ≠ t0 := fun heq => by subst heq; rw [← hP_send] at hep1_lt; omega
            have hne_idx : q * (t1 - healEpoch tL) + j1 ≠ sIdx := fun heq =>
              hne_t (bucketSlot_inj htH1 (healEpoch_le_of_gen4 hbk0) hj1_lt (hinv.j_lt_q hj_len) heq).1
            simp only [hM1, Function.update_of_ne hne_idx]
            exact hinv.book_fresh_before_send t1 j1 ht1_pos htH1 hj1_lt hep1_lt hh1
      rcases hvS_step with ⟨hM1, tblM1, hM_eval, hhM1, hsinv1, hbk_eq1, hbf1⟩
      have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
          pure ((some stOut, { esM with g := esM.g.afterCorr P, h := hM1 }), (fun _ => false, tblM1)) := by
        simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
        rw [hkMultiOpt_reveal]
        simp only [hguardM, Bool.false_eq_true, ↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind, hM_eval,
          pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      rw [runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM1 (some stOut) hwinM hstepM]
      simp only [show (esM.g.afterCorr P).win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
      exact hIH2 (some stOut) ssLoc rsLoc _ _ esL tblM1 tblL
        (hinv.afterCorr_step P (fun hp => Bool.noConfusion hp) (fun _ => hpl_after)
          hhLoc1 hhM1 hsinv1 hbk_eq1 hbf1)

private theorem sim_fsSend_multi_inl_v {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (ss : RatchetSenderState (BitVec 256))
    (h : Header Pt) (m : LibsignalMsgPublicPart × Plain ℓ) (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsSend
        ctx P t0 (.inl ss) h m none).run hM)).run (fun _ => false, tbl) =
    pure (((some (.inl ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss h m).1,
        ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss h m).2)), hM),
      (fun _ => false, tbl)) := by
  simp [hooksFSMultiDFBucketPaper]

private theorem sim_fsSend_multi_inr_nocheck_v {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (m : LibsignalMsgPublicPart × Plain ℓ)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hnocheck : (!(ctx.safeCh 3 P) && !((hM.book sIdx).getD {}).sCorr) = false)
    {e : ℕ × LibsignalCiphertextWithSalt32} {s' : SessHSt Pt ℓ}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl sIdx) = pure (some e, s')) :
    let bk := (hM.book sIdx).getD {}
    let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
      { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, h, e) :: bk.fsTrans }
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsSend
        ctx P t0 (.inr sIdx) h m none).run hM)).run (fun _ => false, tbl) =
    pure ((some (.inr sIdx, e), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx s')) := by
  intro bk bk'
  dsimp only [hooksFSMultiDFBucketPaper]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hnocheck, Bool.false_eq_true, ↓reduceIte, Bool.not_true, simulateQ_bind]
  rw [sim_liftFS_transmit_run C ℓ encT idOf la sIdx h m hM tbl htx]
  dsimp only [bk', bk]; simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]

private theorem sim_fsSend_multi_inr_corrupt_v
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 sIdx : ℕ) (h : Header Pt) (m : LibsignalMsgPublicPart × Plain ℓ)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hcheck : (!(ctx.safeCh 3 P) && !((hM.book sIdx).getD {}).sCorr) = true)
    {ssOut : RatchetSenderState (BitVec 256)} {sM1 sM2 : SessHSt Pt ℓ}
    (hcorr : ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () :
        StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = pure (some ssOut, sM1))
    {e : ℕ × LibsignalCiphertextWithSalt32}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 false) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run sM1 = pure (some e, sM2)) :
    let bk := (hM.book sIdx).getD {}
    let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
      { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, h, e) :: bk.fsTrans }
    (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par false).fsSend
        ctx P t0 (.inr sIdx) h m none).run hM)).run (fun _ => false, tbl) =
    pure ((some (.inr sIdx, e), { hM with book := Function.update hM.book sIdx (some bk') }),
      (fun _ => false, Function.update tbl sIdx sM2)) := by
  intro bk bk'
  dsimp only [hooksFSMultiDFBucketPaper]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hcheck, ↓reduceIte, simulateQ_bind]
  rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tbl hcorr]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, simulateQ_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let hM1 : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some { bk with sCorr := true }) }
  let tbl1 := Function.update tbl sIdx sM1
  have htx1 : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 false) (DG (lChainPRG C.F))
      (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl1 sIdx) = pure (some e, sM2) := by
    simpa [tbl1] using htx
  rw [sim_liftFS_transmit_run C ℓ encT idOf false sIdx h m hM1 tbl1 htx1]
  have htbl_upd : Function.update tbl1 sIdx sM2 = Function.update tbl sIdx sM2 := by
    funext i; by_cases hi : i = sIdx <;> simp [tbl1, hi]
  have hbk_upd : Function.update hM1.book sIdx
      (some { (hM1.book sIdx).getD {} with
        fsCount := ((hM1.book sIdx).getD {}).fsCount + 1,
        fsTrans := (((hM1.book sIdx).getD {}).fsCount + 1, h, e) :: ((hM1.book sIdx).getD {}).fsTrans }) =
      Function.update hM.book sIdx (some bk') := by
    funext i; by_cases hi : i = sIdx
    · subst hi; simp [hM1, bk', bk]
    · simp [hM1, hi]
  simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, htbl_upd]
  rw [hbk_upd]

private theorem BucketSimInv.transmit_newEp_inl {phase1 phase1' : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (bad : Bool)
    {s1Loc s1M}
    (hepLoc : esLoc.g.epMgmt 3 qep P bad = some s1Loc) (hepM : esM.g.epMgmt 3 qep P bad = some s1M)
    (hgs1 : GSync s1Loc s1M)
    (hp1 : phase1' = true → postLeak tL s1Loc = false ∧ ∀ sIdx, ((esM.h.book sIdx).getD {}).sCorr = false)
    (hp2 : phase1' = false → postLeak tL s1Loc = true)
    (hs : P.sendsIn (esLoc.g.epoch P + 1) = true)
    (hLoc1 : LocHS Pt)
    (hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions)
    (γ' : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (Tc : Pt) (σ' kVal : BitVec 256) :
    let t0 := esLoc.g.epoch P + 1
    let hdr : Header Pt := (t0, some Tc)
    let ss0 := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender kVal
    let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss0 hdr m
    let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some (.inl o.1) }
    let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩
    let esLoc' : LocES Pt ℓ :=
      { esLoc with g := s1Loc.record 3 P stLoc' rec_ false
                   h := { hLoc1 with cache := Function.update hLoc1.cache t0 (some (Tc, σ', kVal)) } }
    let esM' : MultiES Pt ℓ :=
      { esM with g := s1M.record 3 P stM' rec_ false
                 h := { esM.h with cache := Function.update esM.h.cache t0 (some (Tc, σ', kVal, none)) } }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1' rem ssLoc rsLoc esLoc' esM' (if phase1' then esM' else esL) tblM tblL := by
  intro t0 hdr ss0 o stLoc' stM' rec_ esLoc' esM'
  have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
  have hstM1 : s1M.st = esM.g.st := w7_epMgmt_st_eq hepM
  obtain ⟨_, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
  have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
  have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
  have hrec_pr := record_preserve_props s1Loc P stLoc' rec_ rfl (by simp [rec_, hep1_P]) hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1
  have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
  have hcache0_none : esM.h.cache t0 = none := hinv.cache_empty_gt t0 (by rw [← hP_send]; dsimp only [t0]; omega)
  exact
    { gsync := hgs1.record_sync P stLoc' stM' rec_ false
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := by dsimp only [esLoc']; rw [hrec_pr.2.2.2, hpr.2.2.1]; exact hinv.win_false
      lfWin_M := hinv.lfWin_M
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := fun h => by obtain ⟨hpl, hsc⟩ := hp1 h; exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := hp2
      sess_eq := by dsimp only [esLoc', esM']; rw [hhLoc1.2.2]; exact hinv.sess_eq
      sess_nodup := hinv.sess_nodup
      sess_zero_le := hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ)
      sess_epoch_ok := hinv.sess_epoch_ok
      fTable_M_iff := hinv.fTable_M_iff
      fTable_loc_eq := fun τ ik => by dsimp only [esLoc', esM']; rw [hhLoc1.2.1]; exact hinv.fTable_loc_eq τ ik
      cache_sync := fun τ => by
        dsimp only [esLoc', esM']
        rcases eq_or_ne τ t0 with rfl | hτ
        · exact Or.inr (Or.inl ⟨Tc, σ', kVal, ht0_pos, by simp, by simp⟩)
        · rw [Function.update_of_ne hτ, Function.update_of_ne hτ, hhLoc1.1]; exact hinv.cache_sync τ
      vp_id := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_id Q).1, (hinv.vp_id Q).2]
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, (hinv.vp_id Q).1, (hinv.vp_id Q).2]
      vp_tcur_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hep1_loc, t0]
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc, (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
      vp_γ_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_cka_eq Q]
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esLoc', esM', GameState.record] at hQ_sends ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr ⟨by rw [hep1_P]; exact ht0_pos, Tc, σ', kVal, none, by simp [stLoc'], by simp [hep1_P], Or.inl ⟨rfl, o.1, by simp [stM']⟩⟩
        · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
          rw [hepQ] at hQ_sends ⊢
          simp only [Function.update_of_ne hQ, hstLoc1, hstM1]
          rcases hinv.vp_cka_cache Q hQ_sends with h0 | ⟨h1, Tc', σc', kMulti', optIdx, hc, hcache, hv⟩
          · exact Or.inl h0
          · have hne_t0 : esLoc.g.epoch Q ≠ t0 := fun heq => by
              rw [heq] at hQ_sends; exact hQ ((sendsIn_iff_senderOf Q t0).mp hQ_sends |>.trans hP_send.symm)
            exact Or.inr ⟨h1, Tc', σc', kMulti', optIdx, hc, by simp [Function.update_of_ne hne_t0, hcache], hv⟩
      epoch_bound := fun Q => by
        dsimp only [esLoc', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hep1_P]; have := hinv.epoch_bound Q; dsimp only [t0]; omega
        · simp only [hep1_loc, Function.update_of_ne hQ]; have := hinv.epoch_bound Q; omega
      vS_sync := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr (Or.inl ⟨o.1, by simp [stLoc'], by simp [stM']⟩)
        · rw [Function.update_of_ne hQ, Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc, Function.update_of_ne hQ]
          exact hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        dsimp only [esLoc', esM', GameState.record] at hdom ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self, stM'] at hdom
          obtain ⟨hle, hrec⟩ := hinv.vR_dom Q τ hdom
          exact ⟨by rw [hep1_P]; dsimp only [t0]; omega, hrec⟩
        · simp only [Function.update_of_ne hQ, hstM1, hep1_loc] at hdom ⊢; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa [stLoc', stM'] using hinv.vR_sync Q τ
        · simpa [Function.update_of_ne hQ, hstLoc1, hstM1] using hinv.vR_sync Q τ
      sess_inv := hinv.sess_inv
      ss_fresh := fun τ j h1 h2 h3 hlt => hinv.ss_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      rs_fresh := fun τ j h1 h2 h3 hlt => hinv.rs_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      book_fresh_before_send := fun τ j h1 h2 h3 hlt hh =>
        hinv.book_fresh_before_send τ j h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt) (hpr.2.2.2.2.2.2.2.2.1 τ hh)
      trans_meta := fun r' hr' => by
        dsimp only [esLoc', esM', GameState.record] at hr' ⊢; rw [hpr.2.1] at hr'
        rcases List.mem_cons.mp hr' with rfl | hr_old
        · exact ⟨rfl, hP_send, by simp [rec_, hep1_P], fun h0 => by simp [rec_, t0] at h0,
            fun _ => ⟨Tc, rfl, σ', kVal, none, by simp [rec_]⟩⟩
        · rcases hinv.trans_meta r' hr_old with ⟨h1, h2, h3, h4, h5⟩
          have hne_t0 : r'.pos.epoch ≠ t0 := fun heq => by
            rw [heq, ← hP_send] at h2; rw [heq, h2] at h3; dsimp only [t0] at h3; omega
          exact ⟨h1, h2, le_trans h3 (hpr.2.2.2.2.2.2.2.2.2 _), h4, fun hpos => by
            rcases h5 hpos with ⟨Tc', hct, σc, kMulti, optIdx, hc⟩
            exact ⟨Tc', hct, σc, kMulti, optIdx, by simp [Function.update_of_ne hne_t0, hc]⟩⟩
      cache_empty_gt := fun τ hlt => by
        dsimp only [esLoc', esM', GameState.record] at hlt ⊢
        have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [← hP_send, hep1_P] at hlt; omega
        rw [Function.update_of_ne hne_t0]
        exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      healed_sender_pin := fun Q τ j hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stM'] at hvS
        · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
          have hidxQ : s1Loc.idx Q = esLoc.g.idx Q := by simp [hidx1_loc, Function.update_of_ne hQ]
          rw [hepQ] at hsQ hτ; simp only [Function.update_of_ne hQ, hstM1] at hvS ⊢; rw [hidxQ]
          have hne_t0 : τ ≠ t0 := fun heq => by
            rw [hτ] at heq; rw [heq] at hsQ; exact hQ ((sendsIn_iff_senderOf Q t0).mp hsQ |>.trans hP_send.symm)
          simp only [Function.update_of_ne hne_t0]
          exact hinv.healed_sender_pin Q τ j hsQ hτ hvS (hpr.2.2.2.2.2.2.2.2.1 τ hh)
      healed_vR_pin := fun Q τ sIdx hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢
        have hvR_orig : (esM.g.st Q).vR τ = some (.inr sIdx) := by
          rcases eq_or_ne Q P with rfl | hQ
          · simpa [stM'] using hvR
          · simpa [Function.update_of_ne hQ, hstM1] using hvR
        rcases hinv.healed_vR_pin Q τ sIdx hvR_orig (hpr.2.2.2.2.2.2.2.2.1 τ hh) with h0 | ⟨h1, Tc', σc, kMulti, hc⟩
        · exact Or.inl h0
        · have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [hcache0_none] at hc; cases hc
          exact Or.inr ⟨h1, Tc', σc, kMulti, by simp [Function.update_of_ne hne_t0, hc]⟩
      healed_book_trans := fun τ sIdx hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢; rw [hpr.2.1]
        have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx) := by
          rcases hro with hlt | hvR
          · exact Or.inl (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
          · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
            · rw [hQ] at hvR ⊢; simpa [stM'] using hvR
            · simpa [Function.update_of_ne hQ, hstM1] using hvR
        have hne_t0 : τ ≠ t0 := fun heq => by
          subst heq; rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc⟩
          · omega
          · simp at hc
        have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hne_t0)
        simp only [List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
        apply hinv.healed_book_trans τ sIdx (hpr.2.2.2.2.2.2.2.2.1 τ hh) hro_orig
        rcases hp with h0 | ⟨h1, Tc', σc, kMulti, hc⟩
        · exact Or.inl h0
        · simp only [Function.update_of_ne hne_t0] at hc; exact Or.inr ⟨h1, Tc', σc, kMulti, hc⟩ }

private theorem BucketSimInv.transmit_newEp_inr
    {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esM tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (bad : Bool)
    {s1Loc s1M}
    (hepLoc : esLoc.g.epMgmt 3 qep P bad = some s1Loc) (hepM : esM.g.epMgmt 3 qep P bad = some s1M)
    (hgs1 : GSync s1Loc s1M) (hpl1_f : postLeak tL s1Loc = false)
    (hs : P.sendsIn (esLoc.g.epoch P + 1) = true)
    (hcap : !(qep + 1 < esLoc.g.epoch P + 1) = true)
    (hbk : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true)
    (htH_beq_f : !(tL.isSome && ((esLoc.g.epoch P + 1) == healEpoch tL)) = true)
    (γ' : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (Tc : Pt) (σ' kMulti : BitVec 256)
    (j : ℕ) (hj_q : j < q) (hLoc_mid : LocHS Pt) (hM_mid : MultiHS Pt)
    (hj_len : j < (hM_mid.sessions (esLoc.g.epoch P + 1)).length)
    (hsess_eq' : hLoc_mid.sessions = hM_mid.sessions)
    (hsess_nodup' : ∀ τ, (hM_mid.sessions τ).Nodup)
    (hsess_zero' : (hM_mid.sessions 0).length ≤ q)
    (hsess_pos' : ∀ τ, 1 ≤ τ → (hM_mid.sessions τ).length + rem ≤ q)
    (hsess_ok' : ∀ τ, hM_mid.sessions τ ≠ [] →
      !(qep + 1 < τ) = true ∧ inStage2BucketGen 4 tL par τ = true ∧ !(tL.isSome && (τ == healEpoch tL)) = true)
    (hfM' : ∀ τ ik, ((hM_mid.fTable τ).lookup ik).isSome = decide (ik ∈ hM_mid.sessions τ))
    (hfLoc' : ∀ τ ik, (hLoc_mid.fTable τ).lookup ik =
      if ik ∈ hM_mid.sessions τ then some (ks (q * (τ - healEpoch tL) + (hM_mid.sessions τ).idxOf ik)) else none)
    (hsess_le : ∀ τ, (esM.h.sessions τ).length ≤ (hM_mid.sessions τ).length)
    (hmid_eq : hLoc_mid.cache = esLoc.h.cache ∧ hM_mid.cache = esM.h.cache ∧
      hM_mid.book = esM.h.book ∧ hM_mid.lfWin = esM.h.lfWin)
    (sM' sL' : SessHSt Pt ℓ)
    (hsinv' :
      let t0 := esLoc.g.epoch P + 1
      let sIdx := q * (t0 - healEpoch tL) + j
      let hdr : Header Pt := (t0, some Tc)
      let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
      let bk := (esM.h.book sIdx).getD {}
      ActiveSessInv C ℓ encT idOf (!bk.sCorr) (ks sIdx) o.1 (rsLoc sIdx)
        { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans } sM' sL') :
    let t0 := esLoc.g.epoch P + 1
    let sIdx := q * (t0 - healEpoch tL) + j
    let hdr : Header Pt := (t0, some Tc)
    let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
    let ssLoc' := Function.update ssLoc sIdx o.1
    let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with tcur := t0, γ := γ', curCkaMsg := some Tc, root := σ', vS := some (.inr sIdx) }
    let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
      { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    let esLoc' : LocES Pt ℓ :=
      { esLoc with g := s1Loc.record 3 P stLoc' rec_ false
                   h := { hLoc_mid with cache := Function.update hLoc_mid.cache t0 (some (Tc, σ', ks sIdx)) } }
    let esM' : MultiES Pt ℓ :=
      { esM with g := s1M.record 3 P stM' rec_ false
                 h := { hM_mid with cache := Function.update hM_mid.cache t0 (some (Tc, σ', kMulti, some sIdx))
                                    book := Function.update hM_mid.book sIdx (some bk') } }
    BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc esLoc' esM' esM'
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro t0 sIdx hdr o ssLoc' stLoc' stM' rec_ bk bk' esLoc' esM'
  obtain ⟨_, _, hscorr0⟩ := hinv.phase1_props rfl
  have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
  have hstM1 : s1M.st = esM.g.st := w7_epMgmt_st_eq hepM
  obtain ⟨_, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
  have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
  have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
  have hrec_pr := record_preserve_props s1Loc P stLoc' rec_ rfl (by simp [rec_, hep1_P]) hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1
  have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
  have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk
  have hcache0_none : esM.h.cache t0 = none := hinv.cache_empty_gt t0 (by rw [← hP_send]; dsimp only [t0]; omega)
  have hhealed0 : healedBy esLoc.g.tL 3 t0 = true :=
    hpr.2.2.2.2.2.2.2.2.1 t0 (healedBy_of_inStage2BucketGen_phase1 hpl1_f hbk)
  have hbk_none : esM.h.book sIdx = none :=
    hinv.book_fresh_before_send t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega) hhealed0
  exact
    { gsync := hgs1.record_sync P stLoc' stM' rec_ false
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := by dsimp only [esLoc']; rw [hrec_pr.2.2.2, hpr.2.2.1]; exact hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hmid_eq.2.2.2]; exact hinv.lfWin_M
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := fun _ => ⟨hpl1_f, rfl, fun sIdx' => by
        dsimp only [esM']; rw [hmid_eq.2.2.1]
        rcases eq_or_ne sIdx' sIdx with rfl | hs'
        · simp [bk', bk, hscorr0 sIdx]
        · simp [Function.update_of_ne hs', hscorr0 sIdx']⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := hsess_eq'
      sess_nodup := hsess_nodup'
      sess_zero_le := hsess_zero'
      sess_pos_bound := hsess_pos'
      sess_epoch_ok := hsess_ok'
      fTable_M_iff := hfM'
      fTable_loc_eq := hfLoc'
      cache_sync := fun τ => by
        dsimp only [esLoc', esM']; rw [hmid_eq.1, hmid_eq.2.1]
        rcases eq_or_ne τ t0 with rfl | hτ
        · exact Or.inr (Or.inr ⟨Tc, σ', kMulti, j, ht0_pos, hj_len, hcap, hbk, htH_beq_f, by simp [sIdx], by simp [sIdx]⟩)
        · rw [Function.update_of_ne hτ, Function.update_of_ne hτ]
          rcases hinv.cache_sync τ with h0 | h1 | ⟨Tc', σc', kMulti', j', h1, hj', hc', hb', ht', hcl, hcm⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨Tc', σc', kMulti', j', h1, lt_of_lt_of_le hj' (hsess_le τ), hc', hb', ht', hcl, hcm⟩)
      vp_id := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_id Q).1, (hinv.vp_id Q).2]
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, (hinv.vp_id Q).1, (hinv.vp_id Q).2]
      vp_tcur_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hep1_loc, t0]
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc, (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
      vp_γ_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM']
        · simp [Function.update_of_ne hQ, hstLoc1, hstM1, hinv.vp_cka_eq Q]
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esLoc', esM', GameState.record] at hQ_sends ⊢; rw [hmid_eq.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr ⟨by rw [hep1_P]; exact ht0_pos, Tc, σ', kMulti, some sIdx, by simp [stLoc'], by simp [hep1_P], Or.inr ⟨sIdx, rfl, by simp [stM']⟩⟩
        · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
          rw [hepQ] at hQ_sends ⊢
          simp only [Function.update_of_ne hQ, hstLoc1, hstM1]
          rcases hinv.vp_cka_cache Q hQ_sends with h0 | ⟨h1, Tc', σc', kMulti', optIdx, hc, hcache, hv⟩
          · exact Or.inl h0
          · have hne_t0 : esLoc.g.epoch Q ≠ t0 := fun heq => by
              rw [heq] at hQ_sends; exact hQ ((sendsIn_iff_senderOf Q t0).mp hQ_sends |>.trans hP_send.symm)
            exact Or.inr ⟨h1, Tc', σc', kMulti', optIdx, hc, by simp [Function.update_of_ne hne_t0, hcache], hv⟩
      epoch_bound := fun Q => by
        dsimp only [esLoc', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hep1_P]; have := hinv.epoch_bound Q; dsimp only [t0]; omega
        · simp only [hep1_loc, Function.update_of_ne hQ]; have := hinv.epoch_bound Q; omega
      vS_sync := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr (Or.inr ⟨t0, j, by rw [hep1_P], fun _ => hep1_P.symm, hP_send, hcap, hbk, htH_beq_f, hj_len,
            by simp [stLoc', ssLoc', sIdx], by simp [stM', sIdx]⟩)
        · simp only [Function.update_of_ne hQ, hstLoc1, hstM1, hep1_loc]
          rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj', hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq =>
              hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hj') hj_q heq).1 ▸ hP_send.symm))
            exact Or.inr (Or.inr ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht',
              lt_of_lt_of_le hj' (hsess_le τ), by simp [ssLoc', Function.update_of_ne hne_s, hv1], hv2⟩)
      vR_dom := fun Q τ hdom => by
        dsimp only [esLoc', esM', GameState.record] at hdom ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self, stM'] at hdom
          obtain ⟨hle, hrecQ⟩ := hinv.vR_dom Q τ hdom
          exact ⟨by rw [hep1_P]; dsimp only [t0]; omega, hrecQ⟩
        · simp only [Function.update_of_ne hQ, hstM1, hep1_loc] at hdom ⊢; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        have hst_vR : (Function.update s1Loc.st P stLoc' Q).vR τ = (esLoc.g.st Q).vR τ ∧
            (Function.update s1M.st P stM' Q).vR τ = (esM.g.st Q).vR τ := by
          rcases eq_or_ne Q P with rfl | hQ
          · simp [stLoc', stM']
          · simp [Function.update_of_ne hQ, hstLoc1, hstM1]
        rw [hst_vR.1, hst_vR.2]
        rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQ_rec, hc', hb', ht', hj', hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨j', hQ_rec, hc', hb', ht', lt_of_lt_of_le hj' (hsess_le τ), hv1, hv2⟩)
      sess_inv := fun sIdx' => by
        dsimp only [esM', ssLoc']; rw [hmid_eq.2.2.1]
        rcases eq_or_ne sIdx' sIdx with rfl | hs'
        · have hsCorr_eq : bk'.sCorr = bk.sCorr := rfl
          simpa [Function.update_self, hsCorr_eq, o, bk, sIdx, t0] using hsinv'
        · simpa [Function.update_of_ne hs'] using hinv.sess_inv sIdx'
      ss_fresh := fun τ j' h1 h2 h3 hlt => by
        dsimp only [esLoc', GameState.record] at hlt; dsimp only [ssLoc']
        have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
          rw [(bucketSlot_inj h2 htH_le h3 hj_q heq).1, ← hP_send, hep1_P] at hlt; omega
        rw [Function.update_of_ne hne_s]
        exact hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      rs_fresh := fun τ j' h1 h2 h3 hlt => hinv.rs_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      book_fresh_before_send := fun τ j' h1 h2 h3 hlt hh => by
        dsimp only [esLoc', esM', GameState.record] at hlt hh ⊢; rw [hmid_eq.2.2.1]
        have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
          rw [(bucketSlot_inj h2 htH_le h3 hj_q heq).1, ← hP_send, hep1_P] at hlt; omega
        rw [Function.update_of_ne hne_s]
        exact hinv.book_fresh_before_send τ j' h1 h2 h3
          (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt) (hpr.2.2.2.2.2.2.2.2.1 τ hh)
      trans_meta := fun r' hr' => by
        dsimp only [esLoc', esM', GameState.record] at hr' ⊢; rw [hpr.2.1] at hr'; rw [hmid_eq.2.1]
        rcases List.mem_cons.mp hr' with rfl | hr_old
        · exact ⟨rfl, hP_send, by simp [rec_, hep1_P], fun h0 => by simp [rec_, t0] at h0,
            fun _ => ⟨Tc, rfl, σ', kMulti, some sIdx, by simp [rec_]⟩⟩
        · rcases hinv.trans_meta r' hr_old with ⟨h1, h2, h3, h4, h5⟩
          have hne_t0 : r'.pos.epoch ≠ t0 := fun heq => by
            rw [heq, ← hP_send] at h2; rw [heq, h2] at h3; dsimp only [t0] at h3; omega
          exact ⟨h1, h2, le_trans h3 (hpr.2.2.2.2.2.2.2.2.2 _), h4, fun hpos => by
            rcases h5 hpos with ⟨Tc', hct, σc', kMulti', optIdx, hc⟩
            exact ⟨Tc', hct, σc', kMulti', optIdx, by simp [Function.update_of_ne hne_t0, hc]⟩⟩
      cache_empty_gt := fun τ hlt => by
        dsimp only [esLoc', esM', GameState.record] at hlt ⊢; rw [hmid_eq.2.1]
        have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [← hP_send, hep1_P] at hlt; omega
        rw [Function.update_of_ne hne_t0]
        exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
      healed_sender_pin := fun Q τ j' hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢; rw [hmid_eq.2.1, hmid_eq.2.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hep1_P] at hτ; simp only [Function.update_self, stM'] at hvS ⊢
          have heq_idx : q * (t0 - healEpoch tL) + j = q * (τ - healEpoch tL) + j' := by
            simp only [Option.some.injEq, Sum.inr.injEq, sIdx] at hvS; exact hvS
          rw [hτ] at heq_idx ⊢
          have hj'_eq : j' = j := by omega
          rw [hj'_eq]
          exact ⟨by simp [rec_, bk', bk, hbk_none, sIdx], Or.inr ⟨ht0_pos, Tc, σ', kMulti, rfl, by simp [sIdx]⟩⟩
        · have hepQ : s1Loc.epoch Q = esLoc.g.epoch Q := by simp [hep1_loc, Function.update_of_ne hQ]
          have hidxQ : s1Loc.idx Q = esLoc.g.idx Q := by simp [hidx1_loc, Function.update_of_ne hQ]
          rw [hepQ] at hsQ hτ; simp only [Function.update_of_ne hQ, hstM1] at hvS ⊢; rw [hidxQ]
          have hne_t0 : τ ≠ t0 := fun heq => by
            rw [hτ] at heq; rw [heq] at hsQ; exact hQ ((sendsIn_iff_senderOf Q t0).mp hsQ |>.trans hP_send.symm)
          rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hs', _, _, hb', _, hk', _, h0⟩
          · rw [h0] at hvS; cases hvS
          · rw [h0] at hvS; cases hvS
          · have heq_idx : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
              rw [hvS] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
            rw [hs' hsQ, ← hτ] at heq_idx hk' hb'
            have hk'_eq : j' = k' := by omega
            rw [hk'_eq] at hvS ⊢
            have hne_s : q * (τ - healEpoch tL) + k' ≠ sIdx := fun heq =>
              hne_t0 (bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1
            simp only [Function.update_of_ne hne_s, Function.update_of_ne hne_t0]
            exact hinv.healed_sender_pin Q τ k' hsQ hτ hvS (hpr.2.2.2.2.2.2.2.2.1 τ hh)
      healed_vR_pin := fun Q τ sIdx' hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢; rw [hmid_eq.2.1]
        have hvR_orig : (esM.g.st Q).vR τ = some (.inr sIdx') := by
          rcases eq_or_ne Q P with rfl | hQ
          · simpa [stM'] using hvR
          · simpa [Function.update_of_ne hQ, hstM1] using hvR
        rcases hinv.healed_vR_pin Q τ sIdx' hvR_orig (hpr.2.2.2.2.2.2.2.2.1 τ hh) with h0 | ⟨h1, Tc', σc', kMulti', hc⟩
        · exact Or.inl h0
        · have hne_t0 : τ ≠ t0 := fun heq => by subst heq; rw [hcache0_none] at hc; cases hc
          exact Or.inr ⟨h1, Tc', σc', kMulti', by simp [Function.update_of_ne hne_t0, hc]⟩
      healed_book_trans := fun τ sIdx' hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢
        rw [hmid_eq.2.1] at hp; rw [hpr.2.1, hmid_eq.2.2.1]
        rcases eq_or_ne τ t0 with rfl | hτ_t0
        · have hs_eq : sIdx' = sIdx := by
            rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc'⟩
            · omega
            · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc'; exact hc'.2.2.2.symm
          rw [hs_eq]
          have hfilt_nil : List.filter (fun r => r.pos.epoch == t0) esLoc.g.trans = [] :=
            List.filter_eq_nil_iff.mpr fun r' hr' hbeq => by
              have heq_ep := eq_of_beq hbeq
              rcases hinv.trans_meta r' hr' with ⟨_, hsend', hle', _, _⟩
              rw [heq_ep, ← hP_send] at hsend'; rw [heq_ep, hsend'] at hle'; dsimp only [t0] at hle'; omega
          rw [Function.update_self, List.filter_cons_of_pos (by simp [rec_]), hfilt_nil]
          simp [bk', bk, hbk_none, rec_]
        · simp only [Function.update_of_ne hτ_t0] at hp
          have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx') := by
            rcases hro with hlt | hvR
            · exact Or.inl (lt_of_le_of_lt (hpr.2.2.2.2.2.2.2.2.2 _) hlt)
            · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
              · rw [hQ] at hvR ⊢; simpa [stM'] using hvR
              · simpa [Function.update_of_ne hQ, hstM1] using hvR
          have hne_s : sIdx' ≠ sIdx := hinv.pin_slot_ne htH_le hj_q hτ_t0 hp
          have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hτ_t0)
          simp only [Function.update_of_ne hne_s, List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
          exact hinv.healed_book_trans τ sIdx' (hpr.2.2.2.2.2.2.2.2.1 τ hh) hro_orig hp }

private theorem BucketSimInv.transmit_sameEp_inl {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ)
    (hP_sends : P.sendsIn (esLoc.g.epoch P) = true)
    {ss : RatchetSenderState (BitVec 256)}
    (hvM : (esM.g.st P).vS = some (.inl ss)) :
    let ep := esLoc.g.epoch P
    let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
    let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss hdr m
    let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
    let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc' esM' (if phase1 then esM' else esL) tblM tblL := by
  intro ep hdr o stLoc' stM' rec_ esLoc' esM'
  have hP_send : P = Party.senderOf ep := (sendsIn_iff_senderOf P ep).mp hP_sends
  have hrec_pr := record_preserve_props esLoc.g P stLoc' rec_ rfl rfl hinv.comp_unhealed hinv.tL_mem_leaks
  exact
    { gsync := hinv.gsync.record_sync P stLoc' stM' rec_ false
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := hinv.lfWin_M
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := fun h => by
        obtain ⟨hpl, _, hsc⟩ := hinv.phase1_props h
        exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := fun h => hinv.phase2_props h
      sess_eq := hinv.sess_eq
      sess_nodup := hinv.sess_nodup
      sess_zero_le := hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ)
      sess_epoch_ok := hinv.sess_epoch_ok
      fTable_M_iff := hinv.fTable_M_iff
      fTable_loc_eq := hinv.fTable_loc_eq
      cache_sync := hinv.cache_sync
      vp_id := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_id Q).1, (hinv.vp_id Q).2]
        · simp [Function.update_of_ne hQ, (hinv.vp_id Q).1, (hinv.vp_id Q).2]
      vp_tcur_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
        · simp [Function.update_of_ne hQ, (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
      vp_γ_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_γ_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_root_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_cka_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_cka_eq Q]
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esLoc', esM', GameState.record] at hQ_sends ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · rcases hinv.vp_cka_cache Q hQ_sends with ⟨h0, hc, ⟨hbk0, _, _⟩ | ⟨_, hv⟩⟩ |
              ⟨h1, Tc, σc, kMulti, optIdx, hc, hcache, ⟨hopt, _, _⟩ | ⟨_, _, hv⟩⟩
          · exact Or.inl ⟨h0, by simp [stLoc', hc], Or.inl ⟨hbk0, o.1, by simp [stM']⟩⟩
          · rw [hvM] at hv; cases hv
          · exact Or.inr ⟨h1, Tc, σc, kMulti, optIdx, by simp [stLoc', hc], hcache, Or.inl ⟨hopt, o.1, by simp [stM']⟩⟩
          · rw [hvM] at hv; cases hv
        · simpa [Function.update_of_ne hQ] using hinv.vp_cka_cache Q hQ_sends
      epoch_bound := fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q)
      vS_sync := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr (Or.inl ⟨o.1, by simp [stLoc'], by simp [stM']⟩)
        · rw [Function.update_of_ne hQ, Function.update_of_ne hQ]; exact hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        dsimp only [esLoc', esM', GameState.record] at hdom ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self, stM'] at hdom; exact hinv.vR_dom Q τ hdom
        · simp only [Function.update_of_ne hQ] at hdom; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa [stLoc', stM'] using hinv.vR_sync Q τ
        · simpa [Function.update_of_ne hQ] using hinv.vR_sync Q τ
      sess_inv := hinv.sess_inv
      ss_fresh := hinv.ss_fresh
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := hinv.book_fresh_before_send
      trans_meta := fun r' hr' => by
        dsimp only [esLoc', esM', GameState.record] at hr' ⊢
        rcases List.mem_cons.mp hr' with rfl | hr_old
        · refine ⟨rfl, hP_send, le_rfl, ?_, ?_⟩
          · intro h0; dsimp only [rec_, ep] at h0
            rcases hinv.vp_cka_cache P hP_sends with ⟨_, hc, _⟩ | ⟨h1, _⟩
            · simp [rec_, hdr, ep, h0, hc]
            · omega
          · intro h1; dsimp only [rec_, ep] at h1
            rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _⟩ | ⟨_, Tc, σc, kMulti, optIdx, hc, hcache, _⟩
            · omega
            · exact ⟨Tc, by simp [rec_, hdr, hc], σc, kMulti, optIdx, hcache⟩
        · exact hinv.trans_meta r' hr_old
      cache_empty_gt := hinv.cache_empty_gt
      healed_sender_pin := fun Q τ j' hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stM'] at hvS
        · simp only [Function.update_of_ne hQ] at hvS ⊢; exact hinv.healed_sender_pin Q τ j' hsQ hτ hvS hh
      healed_vR_pin := fun Q τ sIdx hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢
        have hvR_orig : (esM.g.st Q).vR τ = some (.inr sIdx) := by
          rcases eq_or_ne Q P with rfl | hQ
          · simpa [stM'] using hvR
          · simpa [Function.update_of_ne hQ] using hvR
        exact hinv.healed_vR_pin Q τ sIdx hvR_orig hh
      healed_book_trans := fun τ sIdx hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢
        have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx) := by
          rcases hro with hlt | hvR
          · exact Or.inl hlt
          · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
            · rw [hQ] at hvR ⊢; simpa [stM'] using hvR
            · simpa [Function.update_of_ne hQ] using hvR
        have hne_ep : τ ≠ ep := fun heq => by
          subst heq
          rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _, ⟨hbk0, _⟩ | ⟨_, hv⟩⟩ |
              ⟨h1, _, _, _, optIdx, _, hcache, ⟨hopt, _⟩ | ⟨_, _, hv⟩⟩
          · rcases hp with ⟨_, _, hbk1, _⟩ | ⟨h1, _⟩
            · rw [hbk0] at hbk1; cases hbk1
            · omega
          · rw [hvM] at hv; cases hv
          · rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc⟩
            · omega
            · rw [hopt] at hcache; rw [hcache] at hc; cases hc
          · rw [hvM] at hv; cases hv
        have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hne_ep)
        simp only [List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
        exact hinv.healed_book_trans τ sIdx hh hro_orig hp }

private theorem BucketSimInv.transmit_sameEp_inr {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (j : ℕ)
    (hP_sends : P.sendsIn (esLoc.g.epoch P) = true)
    (hcap : !(qep + 1 < esLoc.g.epoch P) = true)
    (hbk : inStage2BucketGen 4 tL par (esLoc.g.epoch P) = true)
    (htH : !(tL.isSome && (esLoc.g.epoch P == healEpoch tL)) = true)
    (hj_len : j < (esM.h.sessions (esLoc.g.epoch P)).length)
    (hvM : (esM.g.st P).vS = some (.inr (q * (esLoc.g.epoch P - healEpoch tL) + j)))
    (sc' : Bool) (sM' sL' : SessHSt Pt ℓ)
    (hsc_p1 : phase1 = true → sc' = false)
    (hsinv' :
      let ep := esLoc.g.epoch P
      let sIdx := q * (ep - healEpoch tL) + j
      let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
      let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
      let bk := (esM.h.book sIdx).getD {}
      ActiveSessInv C ℓ encT idOf (!sc') (ks sIdx) o.1 (rsLoc sIdx)
        { bk with sCorr := sc', fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans } sM' sL') :
    let ep := esLoc.g.epoch P
    let sIdx := q * (ep - healEpoch tL) + j
    let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
    let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
    let ssLoc' := Function.update ssLoc sIdx o.1
    let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
    let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
    let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
    let bk := (esM.h.book sIdx).getD {}
    let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
      { bk with sCorr := sc', fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
    let esM' : MultiES Pt ℓ :=
      { esM with g := esM.g.record 3 P stM' rec_ false
                 h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc esLoc' esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro ep sIdx hdr o ssLoc' stLoc' stM' rec_ bk bk' esLoc' esM'
  have hP_send : P = Party.senderOf ep := (sendsIn_iff_senderOf P ep).mp hP_sends
  have hj_q : j < q := hinv.j_lt_q hj_len
  have htH_le : healEpoch tL ≤ ep := healEpoch_le_of_gen4 hbk
  have hrec_pr := record_preserve_props esLoc.g P stLoc' rec_ rfl rfl hinv.comp_unhealed hinv.tL_mem_leaks
  exact
    { gsync := hinv.gsync.record_sync P stLoc' stM' rec_ false
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := hinv.lfWin_M
      comp_unhealed := hrec_pr.1
      tL_mem_leaks := hrec_pr.2.1
      phase1_props := fun h => by
        obtain ⟨hpl, _, hsc0⟩ := hinv.phase1_props h
        refine ⟨hpl, by simp [h], fun sIdx' => ?_⟩
        dsimp only [esM']
        rcases eq_or_ne sIdx' sIdx with rfl | hs'
        · simp [bk', hsc_p1 h]
        · simp [Function.update_of_ne hs', hsc0 sIdx']
      phase2_props := fun h => hinv.phase2_props h
      sess_eq := hinv.sess_eq
      sess_nodup := hinv.sess_nodup
      sess_zero_le := hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ)
      sess_epoch_ok := hinv.sess_epoch_ok
      fTable_M_iff := hinv.fTable_M_iff
      fTable_loc_eq := hinv.fTable_loc_eq
      cache_sync := hinv.cache_sync
      vp_id := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_id Q).1, (hinv.vp_id Q).2]
        · simp [Function.update_of_ne hQ, (hinv.vp_id Q).1, (hinv.vp_id Q).2]
      vp_tcur_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
        · simp [Function.update_of_ne hQ, (hinv.vp_tcur_eq Q).1, (hinv.vp_tcur_eq Q).2]
      vp_γ_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_γ_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_γ_eq Q]
      vp_root_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_root_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_root_eq Q]
      vp_cka_eq := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simp [stLoc', stM', hinv.vp_cka_eq Q]
        · simp [Function.update_of_ne hQ, hinv.vp_cka_eq Q]
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esLoc', esM', GameState.record] at hQ_sends ⊢
        by_cases hQ : Q = P
        · rw [hQ] at hQ_sends ⊢
          rcases hinv.vp_cka_cache P hP_sends with ⟨h0, hc, ⟨_, _, hv⟩ | ⟨hbk0, hv⟩⟩ |
              ⟨h1, Tc, σc, kMulti, optIdx, hc, hcache, ⟨_, _, hv⟩ | ⟨sIdx', hopt, hv⟩⟩
          · rw [hvM] at hv; cases hv
          · rw [hvM] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv
            exact Or.inl ⟨h0, by simp [stLoc', hc], Or.inr ⟨hbk0, by simp [stM', sIdx, ep, ← hv]⟩⟩
          · rw [hvM] at hv; cases hv
          · rw [hvM] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv
            exact Or.inr ⟨h1, Tc, σc, kMulti, optIdx, by simp [stLoc', hc], hcache,
              Or.inr ⟨sIdx, by dsimp only [sIdx, ep]; rw [hopt, hv], by simp [stM']⟩⟩
        · simpa [Function.update_of_ne hQ] using hinv.vp_cka_cache Q hQ_sends
      epoch_bound := fun Q => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.epoch_bound Q)
      vS_sync := fun Q => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · exact Or.inr (Or.inr ⟨ep, j, le_rfl, fun _ => rfl, hP_send, hcap, hbk, htH, hj_len,
            by simp [stLoc', ssLoc', sIdx], by simp [stM', sIdx]⟩)
        · rw [Function.update_of_ne hQ, Function.update_of_ne hQ]
          rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj', hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq =>
              hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hj') hj_q heq).1 ▸ hP_send.symm))
            exact Or.inr (Or.inr ⟨τ, j', hle, hsend_eq, hQ_send, hc', hb', ht', hj',
              by simp [ssLoc', Function.update_of_ne hne_s, hv1], hv2⟩)
      vR_dom := fun Q τ hdom => by
        dsimp only [esLoc', esM', GameState.record] at hdom ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self, stM'] at hdom; exact hinv.vR_dom Q τ hdom
        · simp only [Function.update_of_ne hQ] at hdom; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        dsimp only [esLoc', esM', GameState.record]
        rcases eq_or_ne Q P with rfl | hQ
        · simpa [stLoc', stM'] using hinv.vR_sync Q τ
        · simpa [Function.update_of_ne hQ] using hinv.vR_sync Q τ
      sess_inv := fun sIdx' => by
        dsimp only [esM', ssLoc']
        rcases eq_or_ne sIdx' sIdx with rfl | hs'
        · simpa [Function.update_self, bk', o] using hsinv'
        · simpa [Function.update_of_ne hs'] using hinv.sess_inv sIdx'
      ss_fresh := fun τ j' h1 h2 h3 hlt => by
        dsimp only [esLoc', GameState.record] at hlt; dsimp only [ssLoc']
        have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
          obtain ⟨hτ_eq, _⟩ := bucketSlot_inj h2 htH_le h3 hj_q heq
          subst hτ_eq; rw [← hP_send] at hlt; omega
        rw [Function.update_of_ne hne_s]; exact hinv.ss_fresh τ j' h1 h2 h3 hlt
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := fun τ j' h1 h2 h3 hlt hh => by
        dsimp only [esLoc', esM', GameState.record] at hlt hh ⊢
        have hne_s : q * (τ - healEpoch tL) + j' ≠ sIdx := fun heq => by
          obtain ⟨hτ_eq, _⟩ := bucketSlot_inj h2 htH_le h3 hj_q heq
          subst hτ_eq; rw [← hP_send] at hlt; omega
        rw [Function.update_of_ne hne_s]; exact hinv.book_fresh_before_send τ j' h1 h2 h3 hlt hh
      trans_meta := fun r' hr' => by
        dsimp only [esLoc', esM', GameState.record] at hr' ⊢
        rcases List.mem_cons.mp hr' with rfl | hr_old
        · refine ⟨rfl, hP_send, le_rfl, ?_, ?_⟩
          · intro h0; dsimp only [rec_, ep] at h0
            rcases hinv.vp_cka_cache P hP_sends with ⟨_, hc, _⟩ | ⟨h1, _⟩
            · simp [rec_, hdr, ep, h0, hc]
            · omega
          · intro h1; dsimp only [rec_, ep] at h1
            rcases hinv.vp_cka_cache P hP_sends with ⟨h0, _⟩ | ⟨_, Tc, σc, kMulti, optIdx, hc, hcache, _⟩
            · omega
            · exact ⟨Tc, by simp [rec_, hdr, hc], σc, kMulti, optIdx, hcache⟩
        · exact hinv.trans_meta r' hr_old
      cache_empty_gt := hinv.cache_empty_gt
      healed_sender_pin := fun Q τ j' hsQ hτ hvS hh => by
        dsimp only [esLoc', esM', GameState.record] at hsQ hτ hvS hh ⊢
        rcases eq_or_ne Q P with rfl | hQ
        · simp only [Function.update_self, stM'] at hvS ⊢
          have heq_idx : q * (ep - healEpoch tL) + j = q * (τ - healEpoch tL) + j' := by
            simp only [Option.some.injEq, Sum.inr.injEq, sIdx] at hvS; exact hvS
          rw [hτ] at heq_idx ⊢
          have hj'_eq : j' = j := by dsimp only [ep] at heq_idx; omega
          rw [hj'_eq]
          obtain ⟨hidx_cnt, hpin_rest⟩ := hinv.healed_sender_pin Q ep j hP_sends rfl hvM (by dsimp only [ep]; rwa [← hτ])
          exact ⟨by simp [rec_, bk', bk, hidx_cnt, sIdx, ep], by simpa [stM', sIdx, ep] using hpin_rest⟩
        · simp only [Function.update_of_ne hQ] at hvS ⊢
          rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hs', hQ_send, _, hb', _, hk', _, h0⟩
          · rw [h0] at hvS; cases hvS
          · rw [h0] at hvS; cases hvS
          · have heq_idx : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
              rw [hvS] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
            rw [hs' hsQ, ← hτ] at heq_idx hk' hb' hQ_send
            have hk'_eq : j' = k' := by omega
            rw [hk'_eq] at hvS ⊢
            have hne_s : q * (τ - healEpoch tL) + k' ≠ sIdx := fun heq =>
              hQ (hQ_send.trans ((bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1 ▸ hP_send.symm))
            simp only [Function.update_of_ne hne_s]
            exact hinv.healed_sender_pin Q τ k' hsQ hτ hvS hh
      healed_vR_pin := fun Q τ sIdx' hvR hh => by
        dsimp only [esLoc', esM', GameState.record] at hvR hh ⊢
        have hvR_orig : (esM.g.st Q).vR τ = some (.inr sIdx') := by
          rcases eq_or_ne Q P with rfl | hQ
          · simpa [stM'] using hvR
          · simpa [Function.update_of_ne hQ] using hvR
        exact hinv.healed_vR_pin Q τ sIdx' hvR_orig hh
      healed_book_trans := fun τ sIdx' hh hro hp => by
        dsimp only [esLoc', esM', GameState.record] at hh hro hp ⊢
        have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx') := by
          rcases hro with hlt | hvR
          · exact Or.inl hlt
          · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
            · rw [hQ] at hvR ⊢; simpa [stM'] using hvR
            · simpa [Function.update_of_ne hQ] using hvR
        rcases eq_or_ne τ ep with rfl | hτ_ep
        · obtain ⟨hidx_cnt, hpin_rest⟩ := hinv.healed_sender_pin P ep j hP_sends rfl hvM hh
          have hs_eq : sIdx' = sIdx := by
            rcases hpin_rest with ⟨h0, hj0, _⟩ | ⟨h1, _, _, _, _, hc⟩
            · rcases hp with ⟨_, rfl, _⟩ | ⟨h1, _⟩
              · simp [sIdx, h0, hj0]
              · omega
            · rcases hp with ⟨h0, _⟩ | ⟨_, _, _, _, hc'⟩
              · omega
              · rw [hc] at hc'; simp only [Option.some.injEq, Prod.mk.injEq] at hc'; exact hc'.2.2.2.symm
          rw [hs_eq] at hro_orig hp ⊢
          have hprev := hinv.healed_book_trans ep sIdx hh hro_orig hp
          rw [Function.update_self, List.filter_cons_of_pos (by simp [rec_])]
          dsimp only [Option.getD, bk', bk, rec_, List.map_cons, sIdx] at hidx_cnt hprev ⊢
          rw [hidx_cnt, hprev]; rfl
        · have hne_s : sIdx' ≠ sIdx := hinv.pin_slot_ne htH_le hj_q hτ_ep hp
          have hb_ne : (rec_.pos.epoch == τ) = false := beq_false_of_ne (Ne.symm hτ_ep)
          simp only [Function.update_of_ne hne_s, List.filter_cons, hb_ne, Bool.false_eq_true, ↓reduceIte]
          exact hinv.healed_book_trans τ sIdx' hh hro_orig hp }

private theorem step_transmit_postLeak_leOne_v {phase1 : Bool} {α : Type}
    (hℓ : ℓ < 10 ^ 6) (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL)
    {s1Loc s1M}
    (hepLoc : esLoc.g.epMgmt 3 qep P r₀.isSome = some s1Loc)
    (hepM : esM.g.epMgmt 3 qep P r₀.isSome = some s1M)
    (hgs1 : GSync s1Loc s1M) (hpl1 : postLeak tL s1Loc = true) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
    LeOne
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
  have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
  have hstM1 : s1M.st = esM.g.st := w7_epMgmt_st_eq hepM
  by_cases hs : P.sendsIn (esLoc.g.epoch P + 1) = true
  · let t0 := esLoc.g.epoch P + 1
    obtain ⟨_, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
    have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
    have hidx1_P : s1Loc.idx P = 0 := by simp [hidx1_loc]
    have hep1M_P : s1M.epoch P = t0 := by rw [← hgs1.epoch_eq]; exact hep1_P
    have hidx1M_P : s1M.idx P = 0 := by rw [← hgs1.idx_eq]; exact hidx1_P
    have hsLoc_id : (s1Loc.st P).id.sendsIn ((s1Loc.st P).tcur + 1) = true := by
      rw [hstLoc1, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1]; exact hs
    have hsM_id : (s1M.st P).id.sendsIn ((s1M.st P).tcur + 1) = true := by
      rw [hstM1, (hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs
    have hplM : postLeakDFBucket tL s1M = true := by
      rw [postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm]; exact hpl1
    let hLoc1 : LocHS Pt :=
      if esLoc.h.lc.isNone && decide (healEpoch tL < t0) then { esLoc.h with lc := some (t0 - 1) } else esLoc.h
    have hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions := by
      dsimp only [hLoc1]; split <;> exact ⟨rfl, rfl, rfl⟩
    let r0Comp : ProbComp (BitVec 256) := match r₀ with | some c => pure c | none => $ᵗ (BitVec 256)
    let mkLoc (c : BitVec 256) :=
      let cOut := (dhScheme Dh).send (esLoc.g.st P).γ c
      let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
      let hdr : Header Pt := (t0, some cOut.2.1)
      let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send
        ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender pIk.2) hdr m
      (some (hdr, o.2),
        ({ esLoc with
          g := s1Loc.record 3 P
            { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some o.1 }
            ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
          h := { hLoc1 with cache := Function.update hLoc1.cache t0 (some (cOut.2.1, pIk.1, pIk.2)) } } : LocES Pt ℓ))
    let mkM (c : BitVec 256) :=
      let cOut := (dhScheme Dh).send (esLoc.g.st P).γ c
      let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
      let hdr : Header Pt := (t0, some cOut.2.1)
      let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send
        ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender pIk.2) hdr m
      ((some (hdr, o.2),
        ({ esM with
          g := s1M.record 3 P
            { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := pIk.1, vS := some (.inl o.1) }
            ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
          h := { esM.h with cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, pIk.2, none)) } } : MultiES Pt ℓ)),
        ((fun _ : ℕ => false), tblM))
    have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
        (r0Comp >>= fun c => pure (mkLoc c)) := by
      cases r₀ with
      | some c =>
        simp only [qr, r0Comp, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hepLoc, run_liftH_eq, vSend, hsLoc_id]
        simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1,
          hpl1, Bool.true_and, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind]
        by_cases hlc : (esLoc.h.lc.isNone && decide (healEpoch tL < esLoc.g.epoch P + 1)) = true
        · have hLoc1_eq : ({ esLoc.h with lc := some (esLoc.g.epoch P + 1 - 1) } : LocHS Pt) = hLoc1 := by
            dsimp only [hLoc1, t0]; rw [hlc]; rfl
          simp only [hlc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            pure_bind, simulateQ_bind, simulateQ_pure, hLoc1_eq]
          rw [sim_rootSlotBucketAt]
          simp only [Bool.true_or, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, simulateQ_pure, hep1_P, hidx1_P, zero_add, mkLoc, hinv.abort_loc, t0]
        · have hlc_f := Bool.eq_false_iff.mpr hlc
          have hLoc1_eq : esLoc.h = hLoc1 := by dsimp only [hLoc1, t0]; rw [hlc_f]; rfl
          simp only [hlc_f, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure,
            simulateQ_bind, simulateQ_pure]
          rw [sim_rootSlotBucketAt]
          simp only [Bool.true_or, ↓reduceIte, pure_bind, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, simulateQ_pure, hep1_P, hidx1_P, zero_add, hLoc1_eq, mkLoc, hinv.abort_loc, t0]
      | none =>
        simp only [qr, r0Comp, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, hepLoc, run_liftH_eq, vSend, hsLoc_id]
        simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1,
          hpl1, Bool.true_and, StateT.run_bind, StateT.run_get, bind_assoc, pure_bind, simulateQ_bind]
        by_cases hlc : (esLoc.h.lc.isNone && decide (healEpoch tL < esLoc.g.epoch P + 1)) = true
        · have hLoc1_eq : ({ esLoc.h with lc := some (esLoc.g.epoch P + 1 - 1) } : LocHS Pt) = hLoc1 := by
            dsimp only [hLoc1, t0]; rw [hlc]; rfl
          simp only [hlc, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_lift,
            StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl, hLoc1_eq]
          congr 1; funext c; rw [sim_rootSlotBucketAt]
          simp only [Bool.true_or, ↓reduceIte, pure_bind, hep1_P, hidx1_P, zero_add, mkLoc, hinv.abort_loc, t0]
        · have hlc_f := Bool.eq_false_iff.mpr hlc
          have hLoc1_eq : esLoc.h = hLoc1 := by dsimp only [hLoc1, t0]; rw [hlc_f]; rfl
          simp only [hlc_f, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_lift,
            StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
          congr 1; funext c; rw [sim_rootSlotBucketAt]
          simp only [Bool.true_or, ↓reduceIte, pure_bind, StateT.run_modify, simulateQ_pure,
            hep1_P, hidx1_P, zero_add, hLoc1_eq, mkLoc, hinv.abort_loc, t0]
    have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
          3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
        (r0Comp >>= fun c => pure (mkM c)) := by
      cases r₀ with
      | some c =>
        simp only [qr, r0Comp, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hepM, run_liftH_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
        simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
          hplM, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind]
        rw [sim_rootFSMultiDFBucketPaper]
        simp only [Bool.true_or, ↓reduceIte, pure_bind, regSessOptMultiDFBucket, StateT.run_bind, StateT.run_get,
          StateT.run_set, StateT.run_modify, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, mkM, hinv.abort_M, t0]
      | none =>
        simp only [qr, r0Comp, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hepM, run_liftH_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
        simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
          hplM, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, sim_sampleT_pubImpl]
        congr 1; funext c; rw [sim_rootFSMultiDFBucketPaper]
        simp only [Bool.true_or, ↓reduceIte, pure_bind, regSessOptMultiDFBucket, StateT.run_bind, StateT.run_get,
          StateT.run_set, StateT.run_modify, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, mkM, hinv.abort_M, t0]
    rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false,
        runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblM hwinM,
        hstepLoc, hstepM, bind_assoc, bind_assoc]
    have hcont : ∀ c : BitVec 256,
        LeOne
          (pure (mkLoc c) >>= fun p => runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r p.1) p.2
            (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr p.2.g.win))
          (pure (mkM c) >>= fun p => Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false) do
            let (_, es', we) ← (simulateQ (implEDFPaperBucketMode
              (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
              isHonestHdrFSMultiDFBucket) (r p.1.1)).run
              (p.1.2, calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket esM.h)
                (fun Q => (esM.g.st Q).tcur) qr p.1.2.g.win)
            return if false then es'.h.lfWin else authOutBucket 3 tL (es', we)).run p.2) := by
      intro c
      simp only [pure_bind, mkLoc, mkM, record_win_false, hpr.2.2.1, hgs1.win_eq.symm, hinv.win_false,
        calcWinEp, Bool.false_eq_true, ↓reduceIte]
      rw [runMultiCont_fold_false]
      exact hIH2 _ ssLoc rsLoc _ _ esL tblM tblL
        (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun hp => Bool.noConfusion hp) (fun _ => hpl1)
          hs hLoc1 hhLoc1 ((dhScheme Dh).send (esLoc.g.st P).γ c).1 ((dhScheme Dh).send (esLoc.g.st P).γ c).2.1
          ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ c).2.2).1
          ((rootPRNG C.F encPt).up (esLoc.g.st P).root ((dhScheme Dh).send (esLoc.g.st P).γ c).2.2).2)
    cases r₀ with
    | some c => dsimp only [r0Comp]; rw [pure_bind, pure_bind]; exact hcont c
    | none => dsimp only [r0Comp]; exact leOne_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun c _ => hcont c
  · have hs_f := Bool.eq_false_iff.mpr hs
    have hsM_f : P.sendsIn (esM.g.epoch P + 1) = false := by rw [← hinv.gsync.epoch_eq]; exact hs_f
    obtain ⟨_, hs1Loc_eq⟩ := epMgmt_some_not_sendsIn hepLoc hs_f
    obtain ⟨_, hs1M_eq⟩ := epMgmt_some_not_sendsIn hepM hsM_f
    subst hs1Loc_eq; subst hs1M_eq
    have hp1_f : phase1 = false := by
      cases hp1 : phase1
      · rfl
      · have := (hinv.phase1_props hp1).1; rw [hpl1] at this; cases this
    subst hp1_f
    let ep := esLoc.g.epoch P
    obtain ⟨hP_sends, _⟩ := sendsIn_of_not_sendsIn_succ P ep hs_f
    have hsM_id : (esM.g.st P).id.sendsIn ((esM.g.st P).tcur + 1) = false := by
      rw [(hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs_f
    let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
    have hhdr_M : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by rw [(hinv.vp_tcur_eq P).2, ← hinv.vp_cka_eq P]
    rcases hinv.vS_sync P with ⟨_, hvM_none⟩ | ⟨ss, hvLoc, hvM⟩ |
        ⟨t0_v, j, _, ht0_eq, _, hcap, hbk, htH, hj_len, hvLoc, hvM⟩
    · exfalso
      rcases hinv.vp_cka_cache P hP_sends with ⟨_, _, ⟨_, _, hv⟩ | ⟨_, hv⟩⟩ |
          ⟨_, _, _, _, _, _, _, ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ <;> (rw [hvM_none] at hv; cases hv)
    · let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss hdr m
      let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
      let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
      let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
      let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
      let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false }
      have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (some (hdr, o.2), esLoc') := by
        simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hepLoc, run_liftH_eq, vSend, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1, hs_f, StateT.run_pure,
          hvLoc, hkLocOpt, hooksSlotBucketOptAt, StateT.run_modify, simulateQ_pure, hdr, o, stLoc', rec_, esLoc', ep]
      have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
          pure ((some (hdr, o.2), esM'), (fun _ => false, tblM)) := by
        simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          hepM, run_liftH_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind]
        rw [sim_fsSend_multi_inl_v]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
          ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P, hinv.abort_M, hdr, o, stM', rec_, esM', ep]
      rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
          runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM tblM _ hwinM hstepM]
      simp only [show esLoc'.g.win = false from hinv.win_false, show esM'.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
      exact hIH2 (some (hdr, o.2)) ssLoc rsLoc esLoc' esM' esL tblM tblL
        (hinv.transmit_sameEp_inl P m hP_sends hvM)
    · have ht0_ep : t0_v = ep := ht0_eq hP_sends; subst ht0_ep
      let sIdx := q * (ep - healEpoch tL) + j
      let bk := (esM.h.book sIdx).getD {}
      let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
      let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
      let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
      let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
      let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
      have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
            3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (some (hdr, o.2), esLoc') := by
        simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, hepLoc, run_liftH_eq, vSend, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1, hs_f, StateT.run_pure,
          hvLoc, hkLocOpt, hooksSlotBucketOptAt, StateT.run_modify, simulateQ_pure, hdr, o, stLoc', rec_, esLoc', ep, sIdx]
      by_cases hchk : (!(esM.g.safeCh 3 P) && !bk.sCorr) = true
      · obtain ⟨_, hscorr_not⟩ := Bool.and_eq_true_iff.mp hchk
        have hsinv0 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hscorr_not] using hinv.sess_inv sIdx)
        obtain ⟨sM1, hcorr_run, hsinv1⟩ := activeSessInv_corruptSender C ℓ encT idOf hsinv0
        obtain ⟨sM2, sL2, htx_run, _, hsinv2⟩ :=
          activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf hsinv1 hdr m hshort
        let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
          { bk with sCorr := true, fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false, h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
        have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
            pure ((some (hdr, o.2), esM'), (fun _ => false, Function.update tblM sIdx sM2)) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hepM, run_liftH_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind, ep]
          rw [sim_fsSend_multi_inr_corrupt_v esM.g P (esM.g.st P).tcur (q * (esLoc.g.epoch P - healEpoch tL) + j) hdr m esM.h tblM hchk hcorr_run htx_run]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
            ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P, hinv.abort_M, hdr, bk', bk, o, stM', rec_, esM', ep, sIdx]
        rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
            runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM _ _ hwinM hstepM]
        simp only [show esLoc'.g.win = false from hinv.win_false, show esM'.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
        exact hIH2 (some (hdr, o.2)) _ rsLoc esLoc' esM' esL _ _
          (hinv.transmit_sameEp_inr P m j hP_sends hcap hbk htH hj_len hvM true sM2 sL2 (fun hp => Bool.noConfusion hp) hsinv2)
      · have hchk_f := Bool.eq_false_iff.mpr hchk
        obtain ⟨sM', sL', htx_run, _, hsinv'⟩ :=
          activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
        let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
          { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
        let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false, h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
        have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
            pure ((some (hdr, o.2), esM'), (fun _ => false, Function.update tblM sIdx sM')) := by
          simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
            hepM, run_liftH_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind, ep]
          rw [sim_fsSend_multi_inr_nocheck_v esM.g P (esM.g.st P).tcur (q * (esLoc.g.epoch P - healEpoch tL) + j) hdr m esM.h tblM hchk_f htx_run]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
            ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P, hinv.abort_M, hdr, bk', bk, o, stM', rec_, esM', ep, sIdx]
        rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
            runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM _ _ hwinM hstepM]
        simp only [show esLoc'.g.win = false from hinv.win_false, show esM'.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
        exact hIH2 (some (hdr, o.2)) _ rsLoc esLoc' esM' esL _ _
          (hinv.transmit_sameEp_inr P m j hP_sends hcap hbk htH hj_len hvM bk.sCorr sM' sL' (fun hp => Bool.noConfusion hp) hsinv')

private theorem step_chall_v {phase1 : Bool} {α : Type}
    (P : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256))
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r₀⟩))))
    LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  cases phase1
  · dsimp only [LePhase]
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false rfl,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM rfl]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH none ssLoc rsLoc esLoc esM esL tblM tblL (hinv.mono_rem (Nat.le_succ rem))
  · have hesL : esL = esM := (hinv.phase1_props rfl).2.1; subst esL
    dsimp only [LePhase]
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false rfl,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM rfl,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblL tblL none hwinM rfl]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH none ssLoc rsLoc esLoc esM esM tblM tblL (hinv.mono_rem (Nat.le_succ rem))

private theorem step1_corr_v {α : Type}
    (P : Party) (r : Option (Fig8St Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inr P)
    LeAdd
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hesL : esL = esM := (hinv.phase1_props rfl).2.1; subst esL
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  by_cases hallow : esLoc.g.corrAllowedPaper P = true
  · by_cases hpl_after : postLeak tL (esLoc.g.afterCorr P) = true
    · exact leAdd_of_le_main (step_corr_postLeak_leOne_v P r hIH2 hinv hallow hpl_after)
    · have hpl_after_f := Bool.eq_false_iff.mpr hpl_after
      have hallowM : esM.g.corrAllowedPaper P = true := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow
      have htcur_loc := (hinv.vp_tcur_eq P).1
      have htcur_M := (hinv.vp_tcur_eq P).2
      have hepA : esLoc.g.epoch .A = esM.g.epoch .A := congrFun hinv.gsync.epoch_eq .A
      have hepB : esLoc.g.epoch .B = esM.g.epoch .B := congrFun hinv.gsync.epoch_eq .B
      by_cases hguard : (mode == some false &&
          (!(esLoc.g.epoch P < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true
      · apply leAdd_of_le_main
        have hguardL : (mode == some false &&
            (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = true := by rwa [htcur_loc]
        have hguardM : (mode == some false &&
            (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = true := by rwa [htcur_M, ← hepA, ← hepB]
        have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (none, { esLoc with abort := true }) := by
          simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
          dsimp only [hkLocOpt, hooksSlotBucketOptAt]
          simp only [hguardL, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
        have hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
            pure ((none, { esM with abort := true }), (fun _ => false, tblM)) := by
          simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
          rw [hkMultiOpt_reveal]
          simp only [hguardM, ↓reduceIte, StateT.run_pure, pure_bind, abortE, StateT.run_bind, StateT.run_modify, simulateQ_pure]
        rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ none hinv.win_false hstepLoc,
            runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM none hwinM hstepM]
        simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
        exact exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks (r none)
          { esLoc with abort := true } { esM with abort := true } none tblM
          (by simp) rfl hinv.gsync.win_eq.symm hinv.gsync.leaks_eq.symm hinv.gsync.corrs_eq.symm
      · have hno_gen4_le : ∀ t0, t0 ≤ esLoc.g.epoch P → inStage2BucketGen 4 tL par t0 = false := fun t0 ht0_le => by
          cases hbk' : inStage2BucketGen 4 tL par t0
          · rfl
          · exfalso
            have hlt_ep := ltOpt_of_inStage2BucketGen_le hbk' ht0_le
            have hle_max : esLoc.g.epoch P ≤ maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B)) :=
              le_trans (by cases P <;> simp) (leak_props esLoc.g (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))).2.2.2.1
            have hpl_true : postLeak tL (esLoc.g.afterCorr P) = true := by
              change ltOpt tL (maxOpt esLoc.g.tL (max (esLoc.g.epoch .A) (esLoc.g.epoch .B))) = true
              cases tL with
              | none => rfl
              | some l => simp only [ltOpt, decide_eq_true_eq] at hlt_ep ⊢; omega
            rw [hpl_after_f] at hpl_true; cases hpl_true
        have hvR_no_inr : ∀ t0 sIdx, (esM.g.st P).vR t0 ≠ some (.inr sIdx) := fun t0 sIdx hv => by
          have hdom := (hinv.vR_dom P t0 (by simp [hv])).1
          rcases hinv.vR_sync P t0 with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, hbk0, _, _, _, _⟩
          · rw [hv] at h2; cases h2
          · rw [hv] at h2; cases h2
          · rw [hno_gen4_le t0 hdom] at hbk0; cases hbk0
        have hguardL : (mode == some false &&
            (!((esLoc.g.st P).tcur < healEpoch tL) || !(max (esLoc.g.epoch .A) (esLoc.g.epoch .B) < healEpoch tL))) = false := by
          rw [htcur_loc]; exact Bool.eq_false_iff.mpr hguard
        have hguardM : (mode == some false &&
            (!((esM.g.st P).tcur < healEpoch tL) || !(max (esM.g.epoch .A) (esM.g.epoch .B) < healEpoch tL))) = false := by
          rw [htcur_M, ← hepA, ← hepB]; exact Bool.eq_false_iff.mpr hguard
        let hLoc1 : LocHS Pt :=
          if !postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL) then
            { esLoc.h with lc := some (esLoc.g.st P).tcur }
          else esLoc.h
        have hhLoc1 : hLoc1.cache = esLoc.h.cache ∧ hLoc1.fTable = esLoc.h.fTable ∧ hLoc1.sessions = esLoc.h.sessions := by
          dsimp only [hLoc1]; split <;> exact ⟨rfl, rfl, rfl⟩
        let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (esLoc.g.st P).vS (esLoc.g.st P).vR
        have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
            pure (some stOut, { esLoc with g := esLoc.g.afterCorr P, h := hLoc1 }) := by
          simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, hallow, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
          dsimp only [hkLocOpt, hooksSlotBucketOptAt]; simp only [hguardL, Bool.false_eq_true, ↓reduceIte]
          by_cases hcond : (!postLeak tL esLoc.g && esLoc.h.lc.isNone && !((esLoc.g.st P).tcur < healEpoch tL)) = true <;>
            simp only [StateT.run_bind, StateT.run_get, hcond, Bool.false_eq_true, ↓reduceIte,
              StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, hLoc1, stOut]
        have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
            (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
            pure ((some stOut, { esM with g := esM.g.afterCorr P }), (fun _ => false, tbl)) := by
          have hrevM : (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).reveal
                esM.g P (esM.g.st P)).run esM.h)).run (fun _ => false, tbl) =
              pure ((some stOut, esM.h), (fun _ => false, tbl)) := by
            rcases hinv.vS_sync P with ⟨hv1, hv2⟩ | ⟨ss, hv1, hv2⟩ | ⟨t0, _, ht0_le, _, _, _, hbk0, _, _, _, _⟩
            · exact sim_reveal_multi_inl_v hinv P (.inl ⟨hv1, hv2⟩) (fun t s _ => hvR_no_inr t s)
            · exact sim_reveal_multi_inl_v hinv P (.inr ⟨ss, hv1, hv2⟩) (fun t s _ => hvR_no_inr t s)
            · rw [hno_gen4_le t0 ht0_le] at hbk0; cases hbk0
          simp only [qr, implEDFPaperBucketRaw, corrEPaperBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
            StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, hallowM, Bool.not_true,
            Bool.or_self, Bool.false_eq_true, ↓reduceIte, run_liftH_eq]
          rw [hkMultiOpt_reveal]
          simp only [hguardM, Bool.false_eq_true, ↓reduceIte, bind_assoc, simulateQ_bind, StateT.run_bind, hrevM,
            pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
        rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc _ (some stOut) hinv.win_false hstepLoc,
            runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblM tblM (some stOut) hwinM (hstepM false tblM),
            runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM _ tblL tblL (some stOut) hwinM (hstepM true tblL)]
        simp only [show (esLoc.g.afterCorr P).win = false from hinv.win_false,
          show (esM.g.afterCorr P).win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
        exact hIH1 (some stOut) ssLoc rsLoc _ _ _ tblM tblL
          (hinv.afterCorr_step P (fun _ => ⟨hpl_after_f, (hinv.phase1_props rfl).2.2⟩) (fun hp => Bool.noConfusion hp)
            hhLoc1 ⟨rfl, rfl, rfl, rfl⟩ hinv.sess_inv (fun _ => ⟨rfl, rfl⟩) hinv.book_fresh_before_send)
  · have hallow_f := Bool.eq_false_iff.mpr hallow
    have hallowM_f : esM.g.corrAllowedPaper P = false := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow_f
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false
          (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_loc, hinv.win_false, hallow_f]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM
          (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hwinM, hallowM_f]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblL tblL none hwinM
          (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hwinM, hallowM_f])]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH1 none ssLoc rsLoc esLoc esM esM tblM tblL (hinv.mono_rem (Nat.le_succ rem))

private theorem step1_transmit_v {α : Type}
    (hℓ : ℓ < 10 ^ 6) (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256))
    (hshort : m.1.shortB = true)
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
    LeAdd
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  obtain ⟨hpl0, hesL_eq, hscorr0⟩ := hinv.phase1_props rfl; subst esL
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  rcases hinv.gsync.epMgmt_sync qep P r₀.isSome with ⟨hnoneLoc, hnoneM⟩ | ⟨s1Loc, s1M, hepLoc, hepM, hgs1⟩
  · rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false
          (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_loc, hinv.win_false, hnoneLoc]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM
          (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hwinM, hnoneM]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblL tblL none hwinM
          (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hwinM, hnoneM])]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH1 none ssLoc rsLoc esLoc esM esM tblM tblL (hinv.mono_rem (Nat.le_succ rem))
  · by_cases hpl1 : postLeak tL s1Loc = true
    · exact leAdd_of_le_main (step_transmit_postLeak_leOne_v hℓ P m r₀ hshort r hIH2 hinv hepLoc hepM hgs1 hpl1)
    · have hpl1_f := Bool.eq_false_iff.mpr hpl1
      have hplM_f : postLeakDFBucket tL s1M = false := by
        rw [postLeakDFBucket_eq_postLeak tL s1M s1Loc hgs1.tL_eq.symm]; exact hpl1_f
      have hpr := epMgmt_some_props hepLoc hinv.comp_unhealed hinv.tL_mem_leaks
      have hstLoc1 : s1Loc.st = esLoc.g.st := hpr.1
      have hstM1 : s1M.st = esM.g.st := w7_epMgmt_st_eq hepM
      by_cases hs : P.sendsIn (esLoc.g.epoch P + 1) = true
      · let t0 := esLoc.g.epoch P + 1
        obtain ⟨hq_not, hep1_loc, hidx1_loc⟩ := epMgmt_some_sendsIn hepLoc hs
        have hep1_P : s1Loc.epoch P = t0 := by simp [hep1_loc, t0]
        have hidx1_P : s1Loc.idx P = 0 := by simp [hidx1_loc]
        have hep1M_P : s1M.epoch P = t0 := by rw [← hgs1.epoch_eq]; exact hep1_P
        have hidx1M_P : s1M.idx P = 0 := by rw [← hgs1.idx_eq]; exact hidx1_P
        have hsLoc_id : (s1Loc.st P).id.sendsIn ((s1Loc.st P).tcur + 1) = true := by
          rw [hstLoc1, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1]; exact hs
        have hsM_id : (s1M.st P).id.sendsIn ((s1M.st P).tcur + 1) = true := by
          rw [hstM1, (hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs
        have hpl_or_f : (false || decide (qep + 1 < t0)) = false := by dsimp only [t0]; simp; omega
        let r0Comp : ProbComp (BitVec 256) := match r₀ with | some c => pure c | none => $ᵗ (BitVec 256)
        let locBody (coins : BitVec 256) : ProbComp (Option (Fig8C Pt) × LocES Pt ℓ) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
          let hdr : Header Pt := (t0, some cOut.2.1)
          (if tL.isSome && decide (t0 = healEpoch tL) then
            ($ᵗ Pt : ProbComp Pt) >>= fun ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
              pure (((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1, kSample, esLoc.h)
          else if inStage2BucketGen 4 tL par t0 then
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((lookupSlotBucketAt q (((qep + 2) - healEpoch tL) * q) ks tL t0 cOut.2.2).run esLoc.h) >>= fun p =>
              pure (((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1, p.1, p.2)
          else
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            pure (pIk.1, pIk.2, esLoc.h)) >>= fun rk =>
          let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send
            ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender rk.2.1) hdr m
          pure (some (hdr, o.2),
            { esLoc with
              g := s1Loc.record 3 P { esLoc.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := rk.1, vS := some o.1 }
                ⟨⟨P, t0, 1⟩, m, (hdr, o.2)⟩ false
              h := { rk.2.2 with cache := Function.update rk.2.2.cache t0 (some (cOut.2.1, rk.1, rk.2.1)) } })
        let multiBody (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (coins : BitVec 256) :
            ProbComp ((Option (Fig8C Pt) × MultiES Pt ℓ) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
          let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
          let hdr : Header Pt := (t0, some cOut.2.1)
          (if tL.isSome && decide (t0 = healEpoch tL) then
            ($ᵗ Pt : ProbComp Pt) >>= fun ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kSample =>
              pure ((((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1, kSample, none, esM.h), (fun _ => false, tbl))
          else if inStage2BucketGen 4 tL par t0 then
            (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              ((lookupMultiDFBucketF (SS := RatchetSenderState (BitVec 256))
                (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
                (M := LibsignalMsgPublicPart × Plain ℓ) t0 cOut.2.2).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
              pure ((((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1, p.1.1, some cOut.2.2, p.1.2), p.2)
          else
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            pure ((pIk.1, pIk.2, none, esM.h), (fun _ => false, tbl))) >>= fun rk =>
          let reg := regSessOptMultiDFBucket (q + 1) tL t0 rk.1.2.2.1 rk.1.2.2.2
          let hM2 : MultiHS Pt := { reg.2 with cache := Function.update reg.2.cache t0 (some (cOut.2.1, rk.1.1, rk.1.2.1, reg.1)) }
          let ssv : RatchetSenderState (BitVec 256) ⊕ ℕ := match reg.1 with
            | none => .inl ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender rk.1.2.1)
            | some sIdx => .inr sIdx
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par la).fsSend
              s1M P t0 ssv hdr m none).run hM2)).run rk.2 >>= fun fsOut =>
          match fsOut.1.1 with
          | none => pure ((none, { esM with h := fsOut.1.2, abort := true }), fsOut.2)
          | some (v', e) =>
            pure ((some (hdr, e),
              { esM with
                g := s1M.record 3 P { esM.g.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := rk.1.1, vS := some v' }
                  ⟨⟨P, t0, 1⟩, m, (hdr, e)⟩ false
                h := fsOut.1.2 }), fsOut.2)
        have hstepLoc_pre : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = (r0Comp >>= locBody) := by
          cases r₀ with
          | some c =>
            simp only [qr, r0Comp, locBody, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepLoc, run_liftH_eq, vSend, hsLoc_id]
            simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1, hpl1_f, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind]
            rw [sim_rootSlotBucketAt]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
            by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
            · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, StateT.run_modify, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true <;>
                simp only [h3, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, StateT.run_modify, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
          | none =>
            simp only [qr, r0Comp, locBody, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, hepLoc, run_liftH_eq, vSend, hsLoc_id]
            simp only [hkLocOpt, hooksSlotBucketOptAt, hstLoc1, (hinv.vp_tcur_eq P).1, hpl1_f, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, StateT.run_lift, StateT.run_pure,
              bind_assoc, pure_bind, simulateQ_bind, simulateQ_pure, sim_sampleT_lImpl]
            congr 1; funext c; rw [sim_rootSlotBucketAt]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
            by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
            · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, StateT.run_modify, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true <;>
                simp only [h3, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, StateT.run_modify, simulateQ_pure, hep1_P, hidx1_P, zero_add, t0]
        have hstepM_pre (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
            (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
            (r0Comp >>= multiBody la tbl) := by
          cases r₀ with
          | some c =>
            simp only [qr, r0Comp, multiBody, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hepM, run_liftH_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
            simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
              hplM_f, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind]
            rw [sim_rootFSMultiDFBucketPaper]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
            by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
            · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
              congr 1
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true
              · simp only [h3, ↓reduceIte, bind_assoc, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext p; congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE]
          | none =>
            simp only [qr, r0Comp, multiBody, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr,
              QueryImpl.add_apply_inl, StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self,
              Bool.false_eq_true, ↓reduceIte, hepM, run_liftH_eq, vSend, hsM_id, hkMultiOpt_startSend, hkMultiOpt_fsSend]
            simp only [hooksFSMultiDFBucketPaper, hstM1, (hinv.vp_tcur_eq P).2, ← hinv.vp_γ_eq P, ← hinv.vp_root_eq P,
              hplM_f, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind]
            rw [sim_sampleT_pubImpl _ (fun _ => false, tbl)]
            simp only [bind_assoc, pure_bind]
            congr 1; funext c; rw [sim_rootFSMultiDFBucketPaper]; simp only [hpl_or_f, Bool.false_eq_true, ↓reduceIte, t0]
            by_cases h2 : (tL.isSome && decide (esLoc.g.epoch P + 1 = healEpoch tL)) = true
            · simp only [h2, ↓reduceIte, bind_assoc, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
              congr 1
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              by_cases h3 : inStage2BucketGen 4 tL par (esLoc.g.epoch P + 1) = true
              · simp only [h3, ↓reduceIte, bind_assoc, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext p; congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE]
              · simp only [h3, Bool.false_eq_true, ↓reduceIte, pure_bind, StateT.run_get, StateT.run_set, StateT.run_pure, simulateQ_pure, hep1M_P, hidx1M_P, zero_add, t0]
                congr 1; funext fsOut; rcases fsOut with ⟨⟨_ | ⟨v', e⟩, _⟩, _⟩ <;> simp [abortE]
        rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false,
            runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblM hwinM,
            runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tblL hwinM,
            hstepLoc_pre, hstepM_pre false tblM, hstepM_pre true tblL, bind_assoc, bind_assoc, bind_assoc]
        suffices hcoins : ∀ coins : BitVec 256,
            LeAdd
              (locBody coins >>= fun p => runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r p.1) p.2
                (calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr p.2.g.win))
              (multiBody false tblM coins >>= fun p => Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false) do
                let (_, es', we) ← (simulateQ (implEDFPaperBucketMode (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
                  3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) (r p.1.1)).run
                  (p.1.2, calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket esM.h) (fun Q => (esM.g.st Q).tcur) qr p.1.2.g.win)
                return if false then es'.h.lfWin else authOutBucket 3 tL (es', we)).run p.2)
              (multiBody true tblL coins >>= fun p => Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true) do
                let (_, es', we) ← (simulateQ (implEDFPaperBucketMode (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
                  3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false) isHonestHdrFSMultiDFBucket) (r p.1.1)).run
                  (p.1.2, calcWinEp (mode != some false) (isHonestHdrFSMultiDFBucket esM.h) (fun Q => (esM.g.st Q).tcur) qr p.1.2.g.win)
                return if true then es'.h.lfWin else authOutBucket 3 tL (es', we)).run p.2) by
          cases r₀ with
          | some c => dsimp only [r0Comp]; rw [pure_bind, pure_bind, pure_bind]; exact hcoins c
          | none => dsimp only [r0Comp]; exact leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun c _ => hcoins c
        intro coins
        dsimp only [locBody, multiBody]
        let cOut := (dhScheme Dh).send (esLoc.g.st P).γ coins
        let hdr : Header Pt := (t0, some cOut.2.1)
        have hwin1Loc : s1Loc.win = false := by rw [hpr.2.2.1]; exact hinv.win_false
        have hwin1M : s1M.win = false := by rw [← hgs1.win_eq]; exact hwin1Loc
        by_cases htH : (tL.isSome && decide (t0 = healEpoch tL)) = true
        · simp only [htH, ↓reduceIte, bind_assoc, pure_bind, regSessOptMultiDFBucket]
          refine leAdd_bind ($ᵗ Pt : ProbComp Pt) fun ir _ => leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kSample _ => ?_
          rw [sim_fsSend_multi_inl_v, sim_fsSend_multi_inl_v]
          simp only [pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          rw [runMultiCont_fold_false, runMultiCont_fold_true]
          exact hIH1 _ ssLoc rsLoc _ _ _ tblM tblL
            (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun _ => ⟨hpl1_f, hscorr0⟩)
              (fun hp => Bool.noConfusion hp) hs esLoc.h ⟨rfl, rfl, rfl⟩ cOut.1 cOut.2.1
              ((rootPRNG C.F encPt).up (esLoc.g.st P).root ir).1 kSample)
        · simp only [htH, Bool.false_eq_true, ↓reduceIte]
          by_cases hbk : inStage2BucketGen 4 tL par t0 = true
          · simp only [hbk, ↓reduceIte, bind_assoc, pure_bind]
            have ht0_pos : 1 ≤ t0 := by dsimp only [t0]; omega
            have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk
            have hcap : !(qep + 1 < t0) = true := by dsimp only [t0]; simp; omega
            have htH_beq_f : !(tL.isSome && (t0 == healEpoch tL)) = true := by
              have hbeq : (t0 == healEpoch tL) = decide (t0 = healEpoch tL) := by by_cases h : t0 = healEpoch tL <;> simp [h]
              simp [hbeq, Bool.eq_false_iff.mpr htH]
            have hP_send : P = Party.senderOf t0 := (sendsIn_iff_senderOf P t0).mp hs
            have hsc1_M : s1M.safeCh 3 P = true := by
              rw [← hgs1.safeCh_eq 3 P]; dsimp only [GameState.safeCh]; rw [hep1_P]
              exact healedBy_of_inStage2BucketGen_phase1 hpl1_f hbk
            let pIk := (rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2
            by_cases hmem : cOut.2.2 ∈ esM.h.sessions t0
            · let j := (esM.h.sessions t0).idxOf cOut.2.2
              have hj_len : j < (esM.h.sessions t0).length := List.idxOf_lt_length_of_mem hmem
              have hj_q : j < q := hinv.j_lt_q hj_len
              let sIdx := q * (t0 - healEpoch tL) + j
              have hlkLoc : (esLoc.h.fTable t0).lookup cOut.2.2 = some (ks sIdx) := by
                rw [hinv.fTable_loc_eq t0 cOut.2.2]; simp [hmem, sIdx, j]
              obtain ⟨kMulti, hlkM⟩ := Option.isSome_iff_exists.mp (by rw [hinv.fTable_M_iff t0 cOut.2.2]; simp [hmem])
              have hss_init := hinv.ss_fresh t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega)
              obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
                activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
              rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
              dsimp only [t0] at hlkLoc hlkM; rw [hlkLoc, hlkM]; simp only [pure_bind]
              rw [regSessOpt_some_mem q tL t0 cOut.2.2 esM.h hmem]
              let hM2 : MultiHS Pt := { esM.h with cache := Function.update esM.h.cache t0 (some (cOut.2.1, pIk.1, kMulti, some sIdx)) }
              have hnocheck : (!(s1M.safeCh 3 P) && !((hM2.book sIdx).getD {}).sCorr) = false := by simp [hsc1_M]
              rw [sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblM hnocheck htxM,
                  sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblL hnocheck (htxL_imp (by simp [hscorr0 sIdx]))]
              have hss_init' : ssLoc sIdx = (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initSender (ks sIdx) := hss_init
              simp only [← hss_init', pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
              rw [runMultiCont_fold_false, runMultiCont_fold_true]
              exact hIH1 _ _ rsLoc _ _ _ _ _
                (hinv.transmit_newEp_inr P m r₀.isSome hepLoc hepM hgs1 hpl1_f hs hcap hbk htH_beq_f
                  cOut.1 cOut.2.1 pIk.1 kMulti j hj_q esLoc.h esM.h hj_len hinv.sess_eq hinv.sess_nodup hinv.sess_zero_le
                  (fun τ hτ => le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
                  hinv.sess_epoch_ok hinv.fTable_M_iff hinv.fTable_loc_eq (fun _ => le_rfl) ⟨rfl, rfl, rfl, rfl⟩ sM' sL' hsinv')
            · let j := (esM.h.sessions t0).length
              have hj_q : j < q := by have := hinv.sess_pos_bound t0 ht0_pos; omega
              let sIdx := q * (t0 - healEpoch tL) + j
              have hs_lt : sIdx < ((qep + 2) - healEpoch tL) * q := bucketSlot_lt_mSess hcap hbk hj_q
              have hlkLoc : (esLoc.h.fTable t0).lookup cOut.2.2 = none := by rw [hinv.fTable_loc_eq t0 cOut.2.2]; simp [hmem]
              have hlkM : (esM.h.fTable t0).lookup cOut.2.2 = none := by
                have hiff := hinv.fTable_M_iff t0 cOut.2.2
                cases hlk : (esM.h.fTable t0).lookup cOut.2.2 with
                | none => rfl
                | some v => rw [hlk] at hiff; simp [hmem] at hiff
              have hss_init := hinv.ss_fresh t0 j ht0_pos htH_le hj_q (by rw [← hP_send]; dsimp only [t0]; omega)
              obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
                activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
              rw [sim_lookupSlotBucketAt, sim_lookupMultiDFBucketF, sim_lookupMultiDFBucketF]
              dsimp only [sIdx] at hs_lt; rw [hlkLoc, hlkM]
              have hlen_loc : (esLoc.h.sessions t0).length = j := by rw [hinv.sess_eq]
              simp only [hlen_loc, bind_assoc]
              refine leAdd_bind ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) fun kMulti _ => ?_
              simp only [hs_lt, ↓reduceIte, pure_bind]
              let hM_f : MultiHS Pt := { esM.h with fTable := Function.update esM.h.fTable t0 ((cOut.2.2, kMulti) :: esM.h.fTable t0) }
              rw [regSessOpt_some_not_mem q tL t0 cOut.2.2 hM_f hmem]
              let hLoc_mid : LocHS Pt := { esLoc.h with fTable := Function.update esLoc.h.fTable t0 ((cOut.2.2, ks sIdx) :: esLoc.h.fTable t0)
                                                        sessions := Function.update esLoc.h.sessions t0 (esLoc.h.sessions t0 ++ [cOut.2.2]) }
              let hM_mid : MultiHS Pt := { esM.h with fTable := Function.update esM.h.fTable t0 ((cOut.2.2, kMulti) :: esM.h.fTable t0)
                                                      sessions := Function.update esM.h.sessions t0 (esM.h.sessions t0 ++ [cOut.2.2]) }
              let hM2 : MultiHS Pt := { hM_mid with cache := Function.update hM_mid.cache t0 (some (cOut.2.1, pIk.1, kMulti, some sIdx)) }
              have hnocheck : (!(s1M.safeCh 3 P) && !((hM2.book sIdx).getD {}).sCorr) = false := by simp [hsc1_M]
              rw [sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblM hnocheck htxM,
                  sim_fsSend_multi_inr_nocheck_v s1M P t0 sIdx hdr m hM2 tblL hnocheck (htxL_imp (by simp [hscorr0 sIdx]))]
              simp only [← hss_init, pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
              rw [runMultiCont_fold_false, runMultiCont_fold_true]
              exact hIH1 _ _ rsLoc _ _ _ _ _
                (hinv.transmit_newEp_inr P m r₀.isSome hepLoc hepM hgs1 hpl1_f hs hcap hbk htH_beq_f
                  cOut.1 cOut.2.1 pIk.1 kMulti j hj_q hLoc_mid hM_mid (by simp [hM_mid, t0, j])
                  (by dsimp only [hLoc_mid, hM_mid]; rw [hinv.sess_eq])
                  (fun τ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ
                    · rw [Function.update_self]; exact List.nodup_append.mpr ⟨hinv.sess_nodup t0, List.nodup_singleton _,
                        fun a ha b hb heq => by subst heq; cases hb with | head => exact hmem ha | tail _ h => cases h⟩
                    · rw [Function.update_of_ne hτ]; exact hinv.sess_nodup τ)
                  (by dsimp only [hM_mid]; rw [Function.update_of_ne (by omega)]; exact hinv.sess_zero_le)
                  (fun τ hτ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · rw [Function.update_self, List.length_append, List.length_singleton]; have := hinv.sess_pos_bound t0 ht0_pos; omega
                    · rw [Function.update_of_ne hτ_eq]; exact le_trans (Nat.add_le_add_left (Nat.le_succ rem) _) (hinv.sess_pos_bound τ hτ))
                  (fun τ hne => by
                    dsimp only [hM_mid] at hne; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · exact ⟨hcap, hbk, htH_beq_f⟩
                    · rw [Function.update_of_ne hτ_eq] at hne; exact hinv.sess_epoch_ok τ hne)
                  (fun τ ik => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · simp only [Function.update_self]; exact lookup_cons_fTable_M_iff _ _ _ _ (hinv.fTable_M_iff t0) ik
                    · simp only [Function.update_of_ne hτ_eq]; exact hinv.fTable_M_iff τ ik)
                  (fun τ ik => by
                    dsimp only [hLoc_mid, hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · simp only [Function.update_self]; exact lookup_cons_fTable_loc_eq _ _ _ _ ks hmem (hinv.fTable_loc_eq t0) ik
                    · simp only [Function.update_of_ne hτ_eq]; exact hinv.fTable_loc_eq τ ik)
                  (fun τ => by
                    dsimp only [hM_mid]; rcases eq_or_ne τ t0 with rfl | hτ_eq
                    · rw [Function.update_self, List.length_append]; omega
                    · rw [Function.update_of_ne hτ_eq])
                  ⟨rfl, rfl, rfl, rfl⟩ sM' sL' hsinv')
          · simp only [hbk, Bool.false_eq_true, ↓reduceIte, pure_bind, regSessOptMultiDFBucket]
            rw [sim_fsSend_multi_inl_v, sim_fsSend_multi_inl_v]
            simp only [pure_bind, record_win_false, hwin1Loc, hwin1M, calcWinEp, Bool.false_eq_true, ↓reduceIte]
            rw [runMultiCont_fold_false, runMultiCont_fold_true]
            exact hIH1 _ ssLoc rsLoc _ _ _ tblM tblL
              (hinv.transmit_newEp_inl P m r₀.isSome hepLoc hepM hgs1 (fun _ => ⟨hpl1_f, hscorr0⟩)
                (fun hp => Bool.noConfusion hp) hs esLoc.h ⟨rfl, rfl, rfl⟩ cOut.1 cOut.2.1
                ((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).1
                ((rootPRNG C.F encPt).up (esLoc.g.st P).root cOut.2.2).2)
      · have hs_f := Bool.eq_false_iff.mpr hs
        have hsM_f : P.sendsIn (esM.g.epoch P + 1) = false := by rw [← hinv.gsync.epoch_eq]; exact hs_f
        obtain ⟨_, hs1Loc_eq⟩ := epMgmt_some_not_sendsIn hepLoc hs_f
        obtain ⟨_, hs1M_eq⟩ := epMgmt_some_not_sendsIn hepM hsM_f
        subst hs1Loc_eq; subst hs1M_eq
        let ep := esLoc.g.epoch P
        obtain ⟨hP_sends, _⟩ := sendsIn_of_not_sendsIn_succ P ep hs_f
        have hsM_id : (esM.g.st P).id.sendsIn ((esM.g.st P).tcur + 1) = false := by
          rw [(hinv.vp_id P).2, (hinv.vp_tcur_eq P).2]; exact hs_f
        let hdr : Header Pt := (ep, (esLoc.g.st P).curCkaMsg)
        have hhdr_M : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by rw [(hinv.vp_tcur_eq P).2, ← hinv.vp_cka_eq P]
        rcases hinv.vS_sync P with ⟨_, hvM_none⟩ | ⟨ss, hvLoc, hvM⟩ |
            ⟨t0_v, j, _, ht0_eq, _, hcap, hbk, htH, hj_len, hvLoc, hvM⟩
        · exfalso
          rcases hinv.vp_cka_cache P hP_sends with ⟨_, _, ⟨_, _, hv⟩ | ⟨_, hv⟩⟩ |
              ⟨_, _, _, _, _, _, _, ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ <;> (rw [hvM_none] at hv; cases hv)
        · let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send ss hdr m
          let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
          let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
          let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
          let esM1 : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false }
          have hrec_eq : (⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) = rec_ := by
            simp [rec_, ep, ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P]
          have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (some (hdr, o.2), esLoc') := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, hepLoc, run_liftH_eq, vSend, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1, hs_f, StateT.run_pure,
              hvLoc, hkLocOpt, hooksSlotBucketOptAt, StateT.run_modify, simulateQ_pure, hdr, o, stLoc', rec_, esLoc', ep]
          have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) :
              (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                  3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
              pure ((some (hdr, o.2), esM1), (fun _ => false, tbl)) := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hepM, run_liftH_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind]
            rw [sim_fsSend_multi_inl_v]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, hinv.abort_M, hrec_eq, o, stM', esM1]
          rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
              runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM1 tblM tblM _ hwinM (hstepM false tblM),
              runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM1 tblL tblL _ hwinM (hstepM true tblL)]
          simp only [show esLoc'.g.win = false from hinv.win_false, show esM1.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          exact hIH1 (some (hdr, o.2)) ssLoc rsLoc esLoc' esM1 esM1 tblM tblL
            (hinv.transmit_sameEp_inl P m hP_sends hvM)
        · have ht0_eq_ep : t0_v = ep := ht0_eq hP_sends; subst ht0_eq_ep
          let sIdx := q * (ep - healEpoch tL) + j
          let bk := (esM.h.book sIdx).getD {}
          let o := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).send (ssLoc sIdx) hdr m
          let stLoc' : LocVP Pt := { esLoc.g.st P with vS := some o.1 }
          let stM' : MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
          let rec_ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt) := ⟨⟨P, ep, esLoc.g.idx P + 1⟩, m, (hdr, o.2)⟩
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.record 3 P stLoc' rec_ false }
          have hrec_eq : (⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, o.2)⟩ : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) = rec_ := by
            simp [rec_, ep, ← congrFun hinv.gsync.epoch_eq P, ← congrFun hinv.gsync.idx_eq P]
          have hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (some (hdr, o.2), esLoc') := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true,
              ↓reduceIte, hepLoc, run_liftH_eq, vSend, (hinv.vp_id P).1, (hinv.vp_tcur_eq P).1, hs_f, StateT.run_pure,
              hvLoc, hkLocOpt, hooksSlotBucketOptAt, StateT.run_modify, simulateQ_pure, hdr, o, stLoc', rec_, esLoc', ep, sIdx]
          have hsc_M : esM.g.safeCh 3 P = true := by rw [← hinv.gsync.safeCh_eq 3 P]; exact healedBy_of_inStage2BucketGen_phase1 hpl0 hbk
          have hnocheck : (!(esM.g.safeCh 3 P) && !bk.sCorr) = false := by simp [hsc_M]
          obtain ⟨sM', sL', htxM, htxL_imp, hsinv'⟩ :=
            activeSessInv_transmit C (hrt_and_len_check ℓ hℓ).1 ℓ (hrt_and_len_check ℓ hℓ).2 encT idOf (hinv.sess_inv sIdx) hdr m hshort
          let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
            { bk with fsCount := bk.fsCount + 1, fsTrans := (bk.fsCount + 1, hdr, o.2) :: bk.fsTrans }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.record 3 P stM' rec_ false, h := { esM.h with book := Function.update esM.h.book sIdx (some bk') } }
          have hstepML (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ)
              (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
                (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
                (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, m.1), m.2)).run (tbl sIdx) = pure (some o.2, s')) :
              (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                  3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tbl) =
              pure ((some (hdr, o.2), esM'), (fun _ => false, Function.update tbl sIdx s')) := by
            simp only [qr, implEDFPaperBucketRaw, transmitEBucket, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
              StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
              hepM, run_liftH_eq, vSend, hsM_id, bind_assoc, hhdr_M, hvM, hkMultiOpt_fsSend, simulateQ_bind, ep]
            dsimp only [bk, sIdx, ep] at hnocheck htx
            rw [sim_fsSend_multi_inr_nocheck_v esM.g P (esM.g.st P).tcur (q * (esLoc.g.epoch P - healEpoch tL) + j) hdr m esM.h tbl hnocheck htx]
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure,
              hinv.abort_M, hrec_eq, bk', bk, o, stM', esM', sIdx, ep]
          rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' _ hinv.win_false hstepLoc,
              runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM _ _ hwinM (hstepML false tblM sM' htxM),
              runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblL _ _ hwinM (hstepML true tblL sL' (htxL_imp (by simp [hscorr0 sIdx])))]
          simp only [show esLoc'.g.win = false from hinv.win_false, show esM'.g.win = false from hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
          exact hIH1 (some (hdr, o.2)) _ rsLoc esLoc' esM' esM' _ _
            (hinv.transmit_sameEp_inr P m j hP_sends hcap hbk htH hj_len hvM bk.sCorr sM' sL' (fun _ => hscorr0 sIdx) hsinv')

end PerKeyPass1

private theorem step2_chall {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) {α : Type}
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r₀⟩))))
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) :=
  step_chall_v P m₀ m₁ r₀ r hIH hinv

private theorem step1_chall {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) {α : Type}
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inr ⟨P, m₀, m₁, r₀⟩))))
    LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) :=
  step_chall_v P m₀ m₁ r₀ r hIH1 hinv

private theorem step2_corr {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) {α : Type}
    (r : Option (Fig8St Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inr P)
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) := by
  intro qr
  by_cases hallow : esLoc.g.corrAllowedPaper P = true
  · exact step_corr_postLeak_leOne_v P r hIH hinv hallow (postLeak_afterCorr_of_postLeak P (hinv.phase2_props rfl))
  · have hallow_f := Bool.eq_false_iff.mpr hallow
    have hallowM_f : esM.g.corrAllowedPaper P = false := by rw [← hinv.gsync.corrAllowedPaper_eq P]; exact hallow_f
    have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false
          (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_loc, hinv.win_false, hallow_f]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM
          (by simp [qr, implEDFPaperBucketRaw, corrEPaperBucket, hinv.abort_M, hwinM, hallowM_f])]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH none ssLoc rsLoc esLoc esM esL tblM tblL (hinv.mono_rem (Nat.le_succ rem))

private theorem step1_corr {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) {α : Type}
    (r : Option (Fig8St Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inr P)
    LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) :=
  step1_corr_v P r hIH1 hIH2 hinv

private theorem step2_transmit {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (hℓ : ℓ < 10 ^ 6) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) (hshort : m.1.shortB = true) {α : Type}
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  rcases hinv.gsync.epMgmt_sync qep P r₀.isSome with ⟨hnoneLoc, hnoneM⟩ | ⟨s1Loc, s1M, hepLoc, hepM, hgs1⟩
  · rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc none hinv.win_false
          (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_loc, hinv.win_false, hnoneLoc]),
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM tblM tblM none hwinM
          (by simp [qr, implEDFPaperBucketRaw, transmitEBucket, hinv.abort_M, hwinM, hnoneM])]
    simp only [hinv.win_false, hwinM, calcWinEp, Bool.false_eq_true, ↓reduceIte]
    exact hIH2 none ssLoc rsLoc esLoc esM esL tblM tblL (hinv.mono_rem (Nat.le_succ rem))
  · exact step_transmit_postLeak_leOne_v hℓ P m r₀ hshort r hIH2 hinv hepLoc hepM hgs1
      (postLeak_epMgmt_of_postLeak (hinv.phase2_props rfl) hepLoc)

private theorem step1_transmit {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep rem : ℕ) (hℓ : ℓ < 10 ^ 6) (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (P : Party) (m : LibsignalMsgPublicPart × Plain ℓ) (r₀ : Option (BitVec 256)) (hshort : m.1.shortB = true) {α : Type}
    (r : Option (Fig8C Pt) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
            (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256)) (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inl (.inl ⟨P, m, r₀⟩))))
    LeAdd (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
          (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) :=
  step1_transmit_v hℓ P m r₀ hshort r hIH1 hIH2 hinv

section PerKeyRecvBuilders

variable {Pt : Type} [DecidableEq Pt]
variable {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

private theorem filter_map_delete_pos_v {Msg : Type}
    (L : List (Record Msg (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (pos : Pos) (hsend : ∀ r ∈ L, r.pos.epoch = pos.epoch → r.pos.sender = pos.sender) :
    (((L.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == pos.epoch)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))) =
    (((L.filter (fun r => r.pos.epoch == pos.epoch)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))).filter (fun x => x.1 != pos.idx)) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have htl_send : ∀ r ∈ tl, r.pos.epoch = pos.epoch → r.pos.sender = pos.sender :=
      fun r hr => hsend r (List.mem_cons_of_mem hd hr)
    by_cases hep : hd.pos.epoch = pos.epoch
    · have hs_eq : hd.pos.sender = pos.sender := hsend hd List.mem_cons_self hep
      have hpos_bne : (hd.pos != pos) = (hd.pos.idx != pos.idx) := by
        rcases hd with ⟨⟨ps, pe, pi⟩, m, ct⟩; rcases pos with ⟨qs, qe, qi⟩
        dsimp only at hep hs_eq ⊢; subst hep; subst hs_eq
        by_cases hi : pi = qi <;> simp [hi, bne]
      have hep_beq : (hd.pos.epoch == pos.epoch) = true := beq_iff_eq.mpr hep
      cases hidx : (hd.pos.idx != pos.idx)
      · simp only [List.filter_cons, hpos_bne, hidx, hep_beq, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact ih htl_send
      · simp only [List.filter_cons, hpos_bne, hidx, hep_beq, ↓reduceIte, List.map_cons]
        exact congrArg ((hd.pos.idx, hd.ct.1, hd.ct.2) :: ·) (ih htl_send)
    · have hep_beq : (hd.pos.epoch == pos.epoch) = false := beq_false_of_ne hep
      cases hpos : (hd.pos != pos) <;>
        simp only [List.filter_cons, hpos, hep_beq, Bool.false_eq_true, ↓reduceIte] <;> exact ih htl_send

private theorem filter_delete_pos_ne_v {Msg : Type}
    (L : List (Record Msg (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (pos : Pos) (τ : ℕ) (hτ : τ ≠ pos.epoch) :
    (L.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == τ) =
      L.filter (fun r => r.pos.epoch == τ) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hep : hd.pos.epoch = τ
    · have hne_pos : (hd.pos != pos) = true := bne_iff_ne.mpr fun heq => hτ (by rw [← hep, heq])
      have hep_beq : (hd.pos.epoch == τ) = true := beq_iff_eq.mpr hep
      simp only [List.filter_cons, hne_pos, hep_beq, ↓reduceIte]; exact congrArg (hd :: ·) ih
    · have hep_beq : (hd.pos.epoch == τ) = false := beq_false_of_ne hep
      cases hpos : (hd.pos != pos) <;>
        simp only [List.filter_cons, hpos, hep_beq, Bool.false_eq_true, ↓reduceIte] <;> exact ih

private theorem accept_compUnhealed {St Msg C' : Type}
    (s : GameState St Msg C') (P : Party) (st' : St) (pos : Pos) (hcu : CompUnhealed s) :
    CompUnhealed (s.accept P st' pos) := by
  rcases accept_epoch_eq s P st' pos with ⟨hepP, hepQ, htL_eq, _⟩
  refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · have hr0 : r ∈ s.trans := (List.mem_filter.mp hr).1
    have hle0 := hcu.1 r hr0
    by_cases hP : r.pos.sender = P
    · rw [hP] at hle0 ⊢; rw [hepP]; exact le_trans hle0 (le_max_left _ _)
    · rw [hepQ r.pos.sender hP]; exact hle0
  · rw [htL_eq]; exact hcu.2 p (List.mem_filter.mp hp).1

private theorem BucketSimInv.reject_book_update {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (sIdx : ℕ) {hM' : MultiHS Pt} {sM' sL' : SessHSt Pt ℓ}
    (hhM : hM'.lfWin = esM.h.lfWin ∧ hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions)
    (hbook_ne : ∀ i, i ≠ sIdx → hM'.book i = esM.h.book i)
    (hsc_p1 : phase1 = true → ((hM'.book sIdx).getD {}).sCorr = false)
    (hcnt : ((hM'.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount)
    (hinv_s' : ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL')
    (hbf_at : ∀ t1 j1, 1 ≤ t1 → healEpoch tL ≤ t1 → j1 < q →
      esLoc.g.epoch (Party.senderOf t1) < t1 → healedBy esLoc.g.tL 3 t1 = true →
      q * (t1 - healEpoch tL) + j1 = sIdx → hM'.book sIdx = none)
    (htr_at : ∀ τ, healedBy esLoc.g.tL 3 τ = true →
      ((τ = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ τ ∧ ∃ Tc σc kMulti, esM.h.cache τ = some (Tc, σc, kMulti, some sIdx))) →
      ((hM'.book sIdx).getD {}).fsTrans = ((esM.h.book sIdx).getD {}).fsTrans) :
    let esM' : MultiES Pt ℓ := { esM with h := hM' }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro esM'
  exact
    { gsync := hinv.gsync
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM.1]; exact hinv.lfWin_M
      comp_unhealed := hinv.comp_unhealed
      tL_mem_leaks := hinv.tL_mem_leaks
      phase1_props := fun h => by
        obtain ⟨hpl, _, hsc0⟩ := hinv.phase1_props h
        refine ⟨hpl, by simp [h], fun i => ?_⟩
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · exact hsc_p1 h
        · rw [hbook_ne i hi]; exact hsc0 i
      phase2_props := hinv.phase2_props
      sess_eq := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_eq
      sess_nodup := fun τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_nodup τ
      sess_zero_le := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_pos_bound τ hτ
      sess_epoch_ok := fun τ hne => by dsimp only [esM'] at hne; rw [hhM.2.2.2] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.1, hhM.2.2.2]; exact hinv.fTable_M_iff τ ik
      fTable_loc_eq := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.fTable_loc_eq τ ik
      cache_sync := fun τ => by dsimp only [esM']; rw [hhM.2.1, hhM.2.2.2]; exact hinv.cache_sync τ
      vp_id := hinv.vp_id
      vp_tcur_eq := hinv.vp_tcur_eq
      vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq
      vp_cka_eq := hinv.vp_cka_eq
      vp_cka_cache := fun Q hQ => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.vp_cka_cache Q hQ
      epoch_bound := hinv.epoch_bound
      vS_sync := fun Q => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.vS_sync Q
      vR_dom := hinv.vR_dom
      vR_sync := fun Q τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.vR_sync Q τ
      sess_inv := fun i => by
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · rw [Function.update_self, Function.update_self]; exact hinv_s'
        · rw [hbook_ne i hi, Function.update_of_ne hi, Function.update_of_ne hi]; exact hinv.sess_inv i
      ss_fresh := hinv.ss_fresh
      rs_fresh := hinv.rs_fresh
      book_fresh_before_send := fun t1 j1 h1 h2 h3 h4 h5 => by
        dsimp only [esM']
        rcases eq_or_ne (q * (t1 - healEpoch tL) + j1) sIdx with heq | hne
        · rw [heq]; exact hbf_at t1 j1 h1 h2 h3 h4 h5 heq
        · rw [hbook_ne _ hne]; exact hinv.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
      trans_meta := fun r hr => by
        rcases hinv.trans_meta r hr with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4, fun hp => by dsimp only [esM']; rw [hhM.2.1]; exact h5 hp⟩
      cache_empty_gt := fun τ hlt => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.cache_empty_gt τ hlt
      healed_sender_pin := fun Q τ j' hs hτ hv hh => by
        dsimp only [esM'] at hs hτ hv hh ⊢; rw [hhM.2.1]
        have hcnt' : ((hM'.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount =
            ((esM.h.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount := by
          rcases eq_or_ne (q * (τ - healEpoch tL) + j') sIdx with heq | hne
          · rw [heq]; exact hcnt
          · rw [hbook_ne _ hne]
        rw [hcnt']; exact hinv.healed_sender_pin Q τ j' hs hτ hv hh
      healed_vR_pin := fun Q τ i hv hh => by dsimp only [esM'] at hv hh ⊢; rw [hhM.2.1]; exact hinv.healed_vR_pin Q τ i hv hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢; rw [hhM.2.1] at hp
        rcases eq_or_ne i sIdx with rfl | hi
        · rw [htr_at τ hh hp]; exact hinv.healed_book_trans τ i hh hro hp
        · rw [hbook_ne i hi]; exact hinv.healed_book_trans τ i hh hro hp }

private theorem BucketSimInv.accept_inl {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (pos : Pos)
    (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    {stLoc' : LocVP Pt} {stM' : MultiVP Pt} {rs' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = max (esLoc.g.epoch P) pos.epoch ∧ stM'.tcur = max (esLoc.g.epoch P) pos.epoch)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ stM'.curCkaMsg = (esM.g.st P).curCkaMsg)
    (hvS : stLoc'.vS = (esLoc.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hvR_eq : stLoc'.vR pos.epoch = some rs' ∧ stM'.vR pos.epoch = some (.inl rs'))
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → stLoc'.vR τ = (esLoc.g.st P).vR τ ∧ stM'.vR τ = (esM.g.st P).vR τ) :
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' pos }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc' esM'
      (if phase1 then esM' else esL) tblM tblL := by
  intro esLoc' esM'
  have hP_ns : P.sendsIn pos.epoch = false := (not_sendsIn_iff_receiverOf P pos.epoch).mpr hP_recv
  obtain ⟨hepP, hepQ, htL_eq, hleaks_eq⟩ := accept_epoch_eq esLoc.g P stLoc' pos
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ esLoc'.g.epoch Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · dsimp only [esLoc']; rw [hepP]; exact le_max_left _ _
    · dsimp only [esLoc']; rw [hepQ Q hQ]
  have hsend_P : P.sendsIn (esLoc'.g.epoch P) = true → esLoc'.g.epoch P = esLoc.g.epoch P := fun hs => by
    dsimp only [esLoc'] at hs ⊢; rw [hepP] at hs ⊢
    by_cases hle : pos.epoch ≤ esLoc.g.epoch P
    · exact Nat.max_eq_left hle
    · rw [Nat.max_eq_right (by omega)] at hs; rw [hP_ns] at hs; cases hs
  have hstLoc_P : esLoc'.g.st P = stLoc' := by simp [esLoc', GameState.accept, GameState.delete]
  have hstM_P : esM'.g.st P = stM' := by simp [esM', GameState.accept, GameState.delete]
  have hstLoc_ne : ∀ Q, Q ≠ P → esLoc'.g.st Q = esLoc.g.st Q := fun Q hQ => by
    simp [esLoc', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hstM_ne : ∀ Q, Q ≠ P → esM'.g.st Q = esM.g.st Q := fun Q hQ => by
    simp [esM', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  exact
    { gsync := hinv.gsync.accept_sync P stLoc' stM' pos
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := hinv.lfWin_M
      comp_unhealed := accept_compUnhealed esLoc.g P stLoc' pos hinv.comp_unhealed
      tL_mem_leaks := fun cur hc => by dsimp only [esLoc'] at hc ⊢; rw [htL_eq] at hc; rw [hleaks_eq]; exact hinv.tL_mem_leaks cur hc
      phase1_props := fun h => by obtain ⟨hpl, _, hsc⟩ := hinv.phase1_props h; exact ⟨hpl, by simp [h], hsc⟩
      phase2_props := hinv.phase2_props
      sess_eq := hinv.sess_eq
      sess_nodup := hinv.sess_nodup
      sess_zero_le := hinv.sess_zero_le
      sess_pos_bound := hinv.sess_pos_bound
      sess_epoch_ok := hinv.sess_epoch_ok
      fTable_M_iff := hinv.fTable_M_iff
      fTable_loc_eq := hinv.fTable_loc_eq
      cache_sync := hinv.cache_sync
      vp_id := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hid
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_id Q
      vp_tcur_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; dsimp only [esLoc']; rw [hepP]; exact htcur
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vp_tcur_eq Q
      vp_γ_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hγ
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_γ_eq Q
      vp_root_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hroot
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_root_eq Q
      vp_cka_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hcka.1, hcka.2]; exact hinv.vp_cka_eq Q
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_cka_eq Q
      vp_cka_cache := fun Q hQ_sends => by
        rcases eq_or_ne Q P with rfl | hQ
        · have heq := hsend_P hQ_sends
          rw [heq] at hQ_sends ⊢; rw [hstLoc_P, hstM_P, hcka.1, hvS.2]
          exact hinv.vp_cka_cache Q hQ_sends
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc'] at hQ_sends ⊢; rw [hepQ Q hQ] at hQ_sends ⊢
          exact hinv.vp_cka_cache Q hQ_sends
      epoch_bound := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · dsimp only [esLoc']; rw [hepP]; exact hep_bound_P
        · dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.epoch_bound Q
      vS_sync := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hvS.1, hvS.2]
          rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j, hle, hse, hQ_send, hc, hb, ht, hj, hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨τ, j, le_trans hle (hep_mono Q),
              fun hs => by rw [hsend_P hs]; exact hse (by rwa [← hsend_P hs]), hQ_send, hc, hb, ht, hj, hv1, hv2⟩)
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hdom; dsimp only [esLoc']; rw [hepP]
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact ⟨le_max_right _ _, hP_recv⟩
          · rw [(hvR_ne τ hτ).2] at hdom
            obtain ⟨hle, hrec⟩ := hinv.vR_dom Q τ hdom; exact ⟨le_trans hle (le_max_left _ _), hrec⟩
        · rw [hstM_ne Q hQ] at hdom; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact Or.inr (Or.inl ⟨rs', hvR_eq.1, hvR_eq.2⟩)
          · rw [(hvR_ne τ hτ).1, (hvR_ne τ hτ).2]; exact hinv.vR_sync Q τ
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vR_sync Q τ
      sess_inv := hinv.sess_inv
      ss_fresh := fun τ j h1 h2 h3 hlt => hinv.ss_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      rs_fresh := fun τ j h1 h2 h3 hlt => hinv.rs_fresh τ j h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      book_fresh_before_send := fun τ j h1 h2 h3 hlt hh =>
        hinv.book_fresh_before_send τ j h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt) hh
      trans_meta := fun r hr => by
        have hr0 : r ∈ esLoc.g.trans := (List.mem_filter.mp hr).1
        rcases hinv.trans_meta r hr0 with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, le_trans h3 (hep_mono _), h4, h5⟩
      cache_empty_gt := fun τ hlt => hinv.cache_empty_gt τ (lt_of_le_of_lt (hep_mono _) hlt)
      healed_sender_pin := fun Q τ j hs hτ hv hh => by
        rcases eq_or_ne Q P with rfl | hQ
        · have heq := hsend_P hs
          rw [heq] at hs hτ; rw [hstM_P, hvS.2] at hv; rw [hstM_P, hcka.2]
          exact hinv.healed_sender_pin Q τ j hs hτ hv hh
        · rw [hstM_ne Q hQ] at hv ⊢; dsimp only [esLoc'] at hs hτ; rw [hepQ Q hQ] at hs hτ
          exact hinv.healed_sender_pin Q τ j hs hτ hv hh
      healed_vR_pin := fun Q τ sIdx hv hh => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hv
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · rw [hvR_eq.2] at hv; cases hv
          · rw [(hvR_ne τ hτ).2] at hv; exact hinv.healed_vR_pin Q τ sIdx hv hh
        · rw [hstM_ne Q hQ] at hv; exact hinv.healed_vR_pin Q τ sIdx hv hh
      healed_book_trans := fun τ sIdx hh hro hp => by
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · exfalso; rw [← hP_recv] at hro
          rcases hro with hlt | hvR
          · dsimp only [esLoc'] at hlt; rw [hepP] at hlt; omega
          · rw [hstM_P, hvR_eq.2] at hvR; cases hvR
        · have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr sIdx) := by
            rcases hro with hlt | hvR
            · exact Or.inl (lt_of_le_of_lt (hep_mono _) hlt)
            · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
              · rw [hQ] at hvR ⊢; rw [hstM_P, (hvR_ne τ hτ).2] at hvR; exact hvR
              · rw [hstM_ne _ hQ] at hvR; exact hvR
          dsimp only [esLoc', GameState.accept, GameState.delete]
          rw [filter_delete_pos_ne_v esLoc.g.trans pos τ hτ]
          exact hinv.healed_book_trans τ sIdx hh hro_orig hp }

private theorem BucketSimInv.accept_inr {phase1 : Bool}
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (P : Party) (pos : Pos) (j : ℕ)
    (hP_recv : P = Party.receiverOf pos.epoch)
    (hep_bound_P : max (esLoc.g.epoch P) pos.epoch + rem ≤ q)
    (hcap : !(qep + 1 < pos.epoch) = true)
    (hbk : inStage2BucketGen 4 tL par pos.epoch = true)
    (htH : !(tL.isSome && (pos.epoch == healEpoch tL)) = true)
    (hj_len : j < (esM.h.sessions pos.epoch).length)
    {stLoc' : LocVP Pt} {stM' : MultiVP Pt}
    {rs' : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {hM' : MultiHS Pt} {sM' sL' : SessHSt Pt ℓ}
    (hid : stLoc'.id = P ∧ stM'.id = P)
    (htcur : stLoc'.tcur = max (esLoc.g.epoch P) pos.epoch ∧ stM'.tcur = max (esLoc.g.epoch P) pos.epoch)
    (hγ : stLoc'.γ = stM'.γ) (hroot : stLoc'.root = stM'.root)
    (hcka : stLoc'.curCkaMsg = (esLoc.g.st P).curCkaMsg ∧ stM'.curCkaMsg = (esM.g.st P).curCkaMsg)
    (hvS : stLoc'.vS = (esLoc.g.st P).vS ∧ stM'.vS = (esM.g.st P).vS)
    (hvR_eq : stLoc'.vR pos.epoch = some rs' ∧ stM'.vR pos.epoch = some (.inr (q * (pos.epoch - healEpoch tL) + j)))
    (hvR_ne : ∀ τ, τ ≠ pos.epoch → stLoc'.vR τ = (esLoc.g.st P).vR τ ∧ stM'.vR τ = (esM.g.st P).vR τ)
    (hhM : hM'.lfWin = esM.h.lfWin ∧ hM'.cache = esM.h.cache ∧ hM'.fTable = esM.h.fTable ∧ hM'.sessions = esM.h.sessions)
    (hbook_ne : ∀ i, i ≠ q * (pos.epoch - healEpoch tL) + j → hM'.book i = esM.h.book i)
    (hsc_p1 : phase1 = true → ((hM'.book (q * (pos.epoch - healEpoch tL) + j)).getD {}).sCorr = false)
    (hinv_s' : let sIdx := q * (pos.epoch - healEpoch tL) + j
      ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
        (ssLoc sIdx) rs' ((hM'.book sIdx).getD {}) sM' sL')
    (hhealed_t0 : let t0 := pos.epoch; let sIdx := q * (t0 - healEpoch tL) + j
      healedBy esLoc.g.tL 3 t0 = true →
      t0 ≤ esLoc.g.epoch (Party.senderOf t0) ∧
      ((t0 = 0 ∧ sIdx = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
       (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some sIdx))) ∧
      ((hM'.book sIdx).getD {}).fsCount = ((esM.h.book sIdx).getD {}).fsCount ∧
      ((hM'.book sIdx).getD {}).fsTrans =
        ((esLoc.g.accept P stLoc' pos).trans.filter (fun r => r.pos.epoch == t0)).map
          (fun r => (r.pos.idx, r.ct.1, r.ct.2))) :
    let sIdx := q * (pos.epoch - healEpoch tL) + j
    let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' pos }
    let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' pos, h := hM' }
    BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc (Function.update rsLoc sIdx rs')
      esLoc' esM' (if phase1 then esM' else esL)
      (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') := by
  intro sIdx esLoc' esM'
  have hj_q : j < q := hinv.j_lt_q hj_len
  have htH_le : healEpoch tL ≤ pos.epoch := healEpoch_le_of_gen4 hbk
  have hP_ns : P.sendsIn pos.epoch = false := (not_sendsIn_iff_receiverOf P pos.epoch).mpr hP_recv
  obtain ⟨hepP, hepQ, htL_eq, hleaks_eq⟩ := accept_epoch_eq esLoc.g P stLoc' pos
  have hep_mono : ∀ Q, esLoc.g.epoch Q ≤ esLoc'.g.epoch Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ
    · dsimp only [esLoc']; rw [hepP]; exact le_max_left _ _
    · dsimp only [esLoc']; rw [hepQ Q hQ]
  have hsend_P : P.sendsIn (esLoc'.g.epoch P) = true → esLoc'.g.epoch P = esLoc.g.epoch P := fun hs => by
    dsimp only [esLoc'] at hs ⊢; rw [hepP] at hs ⊢
    by_cases hle : pos.epoch ≤ esLoc.g.epoch P
    · exact Nat.max_eq_left hle
    · rw [Nat.max_eq_right (by omega)] at hs; rw [hP_ns] at hs; cases hs
  have hstLoc_P : esLoc'.g.st P = stLoc' := by simp [esLoc', GameState.accept, GameState.delete]
  have hstM_P : esM'.g.st P = stM' := by simp [esM', GameState.accept, GameState.delete]
  have hstLoc_ne : ∀ Q, Q ≠ P → esLoc'.g.st Q = esLoc.g.st Q := fun Q hQ => by
    simp [esLoc', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hstM_ne : ∀ Q, Q ≠ P → esM'.g.st Q = esM.g.st Q := fun Q hQ => by
    simp [esM', GameState.accept, GameState.delete, Function.update_of_ne hQ]
  have hne_slot : ∀ τ j', healEpoch tL ≤ τ → j' < q → τ ≠ pos.epoch → q * (τ - healEpoch tL) + j' ≠ sIdx :=
    fun τ j' h1 h2 hne heq => hne (bucketSlot_inj h1 htH_le h2 hj_q heq).1
  exact
    { gsync := hinv.gsync.accept_sync P stLoc' stM' pos
      abort_loc := hinv.abort_loc
      abort_M := hinv.abort_M
      win_false := hinv.win_false
      lfWin_M := by dsimp only [esM']; rw [hhM.1]; exact hinv.lfWin_M
      comp_unhealed := accept_compUnhealed esLoc.g P stLoc' pos hinv.comp_unhealed
      tL_mem_leaks := fun cur hc => by dsimp only [esLoc'] at hc ⊢; rw [htL_eq] at hc; rw [hleaks_eq]; exact hinv.tL_mem_leaks cur hc
      phase1_props := fun h => by
        obtain ⟨hpl, _, hsc0⟩ := hinv.phase1_props h
        refine ⟨hpl, by simp [h], fun i => ?_⟩
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · exact hsc_p1 h
        · rw [hbook_ne i hi]; exact hsc0 i
      phase2_props := hinv.phase2_props
      sess_eq := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_eq
      sess_nodup := fun τ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_nodup τ
      sess_zero_le := by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_zero_le
      sess_pos_bound := fun τ hτ => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.sess_pos_bound τ hτ
      sess_epoch_ok := fun τ hne => by dsimp only [esM'] at hne; rw [hhM.2.2.2] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.1, hhM.2.2.2]; exact hinv.fTable_M_iff τ ik
      fTable_loc_eq := fun τ ik => by dsimp only [esM']; rw [hhM.2.2.2]; exact hinv.fTable_loc_eq τ ik
      cache_sync := fun τ => by dsimp only [esM']; rw [hhM.2.1, hhM.2.2.2]; exact hinv.cache_sync τ
      vp_id := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hid
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_id Q
      vp_tcur_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; dsimp only [esLoc']; rw [hepP]; exact htcur
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vp_tcur_eq Q
      vp_γ_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hγ
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_γ_eq Q
      vp_root_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]; exact hroot
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_root_eq Q
      vp_cka_eq := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hcka.1, hcka.2]; exact hinv.vp_cka_eq Q
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; exact hinv.vp_cka_eq Q
      vp_cka_cache := fun Q hQ_sends => by
        dsimp only [esM']; rw [hhM.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · have heq := hsend_P hQ_sends
          rw [heq] at hQ_sends ⊢; rw [hstLoc_P, hstM_P, hcka.1, hvS.2]
          exact hinv.vp_cka_cache Q hQ_sends
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc'] at hQ_sends ⊢; rw [hepQ Q hQ] at hQ_sends ⊢
          exact hinv.vp_cka_cache Q hQ_sends
      epoch_bound := fun Q => by
        rcases eq_or_ne Q P with rfl | hQ
        · dsimp only [esLoc']; rw [hepP]; exact hep_bound_P
        · dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.epoch_bound Q
      vS_sync := fun Q => by
        dsimp only [esM']; rw [hhM.2.2.2]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P, hvS.1, hvS.2]
          rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j', hle, hse, hQ_send, hc, hb, ht, hj, hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨τ, j', le_trans hle (hep_mono Q),
              fun hs => by rw [hsend_P hs]; exact hse (by rwa [← hsend_P hs]), hQ_send, hc, hb, ht, hj, hv1, hv2⟩)
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vS_sync Q
      vR_dom := fun Q τ hdom => by
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hdom; dsimp only [esLoc']; rw [hepP]
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact ⟨le_max_right _ _, hP_recv⟩
          · rw [(hvR_ne τ hτ).2] at hdom
            obtain ⟨hle, hrec⟩ := hinv.vR_dom Q τ hdom; exact ⟨le_trans hle (le_max_left _ _), hrec⟩
        · rw [hstM_ne Q hQ] at hdom; dsimp only [esLoc']; rw [hepQ Q hQ]; exact hinv.vR_dom Q τ hdom
      vR_sync := fun Q τ => by
        dsimp only [esM']; rw [hhM.2.2.2]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstLoc_P, hstM_P]
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · exact Or.inr (Or.inr ⟨j, hP_recv, hcap, hbk, htH, hj_len, by rw [Function.update_self]; exact hvR_eq.1, hvR_eq.2⟩)
          · rw [(hvR_ne τ hτ).1, (hvR_ne τ hτ).2]
            rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQr, hc', hb', ht', hj', hv1, hv2⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · have hne := hne_slot τ j' (healEpoch_le_of_gen4 hb') (hinv.j_lt_q hj') hτ
              exact Or.inr (Or.inr ⟨j', hQr, hc', hb', ht', hj', by rw [Function.update_of_ne hne]; exact hv1, hv2⟩)
        · rw [hstLoc_ne Q hQ, hstM_ne Q hQ]
          rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j', hQr, hc', hb', ht', hj', hv1, hv2⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · have hτ : τ ≠ pos.epoch := fun heq => hQ (by rw [hQr, heq, ← hP_recv])
            have hne := hne_slot τ j' (healEpoch_le_of_gen4 hb') (hinv.j_lt_q hj') hτ
            exact Or.inr (Or.inr ⟨j', hQr, hc', hb', ht', hj', by rw [Function.update_of_ne hne]; exact hv1, hv2⟩)
      sess_inv := fun i => by
        dsimp only [esM']; rcases eq_or_ne i sIdx with rfl | hi
        · rw [Function.update_self, Function.update_self, Function.update_self]; exact hinv_s'
        · rw [hbook_ne i hi, Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne hi]
          exact hinv.sess_inv i
      ss_fresh := fun τ j' h1 h2 h3 hlt => hinv.ss_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      rs_fresh := fun τ j' h1 h2 h3 hlt => by
        have hτ : τ ≠ pos.epoch := fun heq => by
          subst heq; rw [← hP_recv] at hlt; dsimp only [esLoc'] at hlt; rw [hepP] at hlt; omega
        rw [Function.update_of_ne (hne_slot τ j' h2 h3 hτ)]
        exact hinv.rs_fresh τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt)
      book_fresh_before_send := fun τ j' h1 h2 h3 hlt hh => by
        dsimp only [esM']
        have hτ : τ ≠ pos.epoch := fun heq => by
          subst heq; have hle := (hhealed_t0 hh).1
          have := lt_of_le_of_lt (hep_mono _) hlt; omega
        rw [hbook_ne _ (hne_slot τ j' h2 h3 hτ)]
        exact hinv.book_fresh_before_send τ j' h1 h2 h3 (lt_of_le_of_lt (hep_mono _) hlt) hh
      trans_meta := fun r hr => by
        have hr0 : r ∈ esLoc.g.trans := (List.mem_filter.mp hr).1
        rcases hinv.trans_meta r hr0 with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, le_trans h3 (hep_mono _), h4, fun hp => by dsimp only [esM']; rw [hhM.2.1]; exact h5 hp⟩
      cache_empty_gt := fun τ hlt => by dsimp only [esM']; rw [hhM.2.1]; exact hinv.cache_empty_gt τ (lt_of_le_of_lt (hep_mono _) hlt)
      healed_sender_pin := fun Q τ j' hs hτ hv hh => by
        dsimp only [esM'] at hs hτ hv hh ⊢; rw [hhM.2.1]
        have horig : Q.sendsIn (esLoc.g.epoch Q) = true ∧ τ = esLoc.g.epoch Q ∧
            (esM.g.st Q).vS = some (.inr (q * (τ - healEpoch tL) + j')) ∧
            (esM'.g.st Q).curCkaMsg = (esM.g.st Q).curCkaMsg := by
          rcases eq_or_ne Q P with rfl | hQ
          · have heq := hsend_P hs; rw [heq] at hs hτ; rw [hstM_P, hvS.2] at hv; rw [hstM_P, hcka.2]
            exact ⟨hs, hτ, hv, rfl⟩
          · rw [hstM_ne Q hQ] at hv ⊢; dsimp only [esLoc'] at hs hτ; rw [hepQ Q hQ] at hs hτ
            exact ⟨hs, hτ, hv, rfl⟩
        rcases horig with ⟨hs0, hτ0, hv0, hcka0⟩
        have hcnt' : ((hM'.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount =
            ((esM.h.book (q * (τ - healEpoch tL) + j')).getD {}).fsCount := by
          rcases eq_or_ne (q * (τ - healEpoch tL) + j') sIdx with heq | hne
          · rcases hinv.vS_sync Q with ⟨_, h0⟩ | ⟨_, _, h0⟩ | ⟨τ', k', _, hse', _, _, hb', _, hk', _, h0⟩
            · rw [h0] at hv0; cases hv0
            · rw [h0] at hv0; cases hv0
            · have heq_k : q * (τ' - healEpoch tL) + k' = q * (τ - healEpoch tL) + j' := by
                rw [hv0] at h0; simp only [Option.some.injEq, Sum.inr.injEq] at h0; exact h0.symm
              rw [hse' hs0, ← hτ0] at heq_k hb' hk'
              have hj'_eq : j' = k' := by omega
              subst hj'_eq
              have hτ_eq := (bucketSlot_inj (healEpoch_le_of_gen4 hb') htH_le (hinv.j_lt_q hk') hj_q heq).1
              subst hτ_eq; rw [heq]; exact (hhealed_t0 hh).2.2.1
          · rw [hbook_ne _ hne]
        rw [hcnt', hcka0]; exact hinv.healed_sender_pin Q τ j' hs0 hτ0 hv0 hh
      healed_vR_pin := fun Q τ i hv hh => by
        dsimp only [esM'] at hv hh ⊢; rw [hhM.2.1]
        rcases eq_or_ne Q P with rfl | hQ
        · rw [hstM_P] at hv
          rcases eq_or_ne τ pos.epoch with rfl | hτ
          · rw [hvR_eq.2] at hv; simp only [Option.some.injEq, Sum.inr.injEq] at hv; subst hv
            exact (hhealed_t0 hh).2.1
          · rw [(hvR_ne τ hτ).2] at hv; exact hinv.healed_vR_pin Q τ i hv hh
        · rw [hstM_ne Q hQ] at hv; exact hinv.healed_vR_pin Q τ i hv hh
      healed_book_trans := fun τ i hh hro hp => by
        dsimp only [esM'] at hh hro hp ⊢; rw [hhM.2.1] at hp
        rcases eq_or_ne τ pos.epoch with rfl | hτ
        · rw [← hP_recv] at hro
          rcases hro with hlt | hvR
          · exfalso; dsimp only [esLoc'] at hlt; rw [hepP] at hlt; omega
          · rw [hstM_P, hvR_eq.2] at hvR; simp only [Option.some.injEq, Sum.inr.injEq] at hvR; subst hvR
            exact (hhealed_t0 hh).2.2.2
        · have hro_orig : esLoc.g.epoch (Party.receiverOf τ) < τ ∨ (esM.g.st (Party.receiverOf τ)).vR τ = some (.inr i) := by
            rcases hro with hlt | hvR
            · exact Or.inl (lt_of_le_of_lt (hep_mono _) hlt)
            · right; rcases eq_or_ne (Party.receiverOf τ) P with hQ | hQ
              · rw [hQ] at hvR ⊢; rw [hstM_P, (hvR_ne τ hτ).2] at hvR; exact hvR
              · rw [hstM_ne _ hQ] at hvR; exact hvR
          have hne_s : i ≠ sIdx := hinv.pin_slot_ne htH_le hj_q hτ hp
          rw [hbook_ne i hne_s]
          dsimp only [esLoc', GameState.accept, GameState.delete]
          rw [filter_delete_pos_ne_v esLoc.g.trans pos τ hτ]
          exact hinv.healed_book_trans τ i hh hro_orig hp }

end PerKeyRecvBuilders

private theorem recv_inTransit_some_props {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    {esLoc : LocES Pt ℓ} {esM : MultiES Pt ℓ}
    (hgs : GSync esLoc.g esM.g)
    (htr : ∀ r ∈ esLoc.g.trans,
      r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
      r.pos.epoch ≤ esLoc.g.epoch r.pos.sender ∧
      (r.pos.epoch = 0 → r.ct.1 = (0, none)) ∧
      (1 ≤ r.pos.epoch → ∃ Tc, r.ct.1 = (r.pos.epoch, some Tc) ∧
        ∃ σc kMulti optIdx, esM.h.cache r.pos.epoch = some (Tc, σc, kMulti, optIdx)))
    {P : Party} {c : Fig8C Pt} {r0 : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hinT : esLoc.g.inTransit P.other c = some r0) :
    esM.g.inTransit P.other c = some r0 ∧
    r0 ∈ esLoc.g.trans ∧ r0.pos.sender = P.other ∧ r0.ct = c ∧
    r0.pos.epoch = c.1.1 ∧ P = Party.receiverOf c.1.1 ∧ P.sendsIn c.1.1 = false ∧
    (1 ≤ c.1.1 → ∃ Tc, c.1 = (c.1.1, some Tc) ∧
      ∃ σc kMulti optIdx, esM.h.cache c.1.1 = some (Tc, σc, kMulti, optIdx)) := by
  have hinM : esM.g.inTransit P.other c = some r0 := by
    unfold GameState.inTransit at hinT ⊢; rw [← hgs.trans_eq]; exact hinT
  have hmem : r0 ∈ esLoc.g.trans := List.mem_of_find?_eq_some hinT
  have hpred := List.find?_some hinT
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  obtain ⟨hsend, hct⟩ := hpred
  obtain ⟨hep_ct, hsend_of, _, _, hpos1⟩ := htr r0 hmem
  have hep : r0.pos.epoch = c.1.1 := by rw [← hep_ct, hct]
  have hP_other : P.other = Party.senderOf c.1.1 := by rw [← hsend, hsend_of, hep]
  have hP : P = Party.receiverOf c.1.1 := by unfold Party.receiverOf; rw [← hP_other]; cases P <;> rfl
  refine ⟨hinM, hmem, hsend, hct, hep, hP, (not_sendsIn_iff_receiverOf P c.1.1).mpr hP, fun h1 => ?_⟩
  obtain ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩ := hpos1 (by omega)
  rw [hct, hep] at hct1; rw [hep] at hcache
  exact ⟨Tc, hct1, σc, kMulti, optIdx, hcache⟩

private theorem recv_filter_map_delete_pos {Msg Pt : Type} [DecidableEq Pt]
    (L : List (Record Msg (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (pos : Pos) (hsend : ∀ r ∈ L, r.pos.epoch = pos.epoch → r.pos.sender = pos.sender) :
    (((L.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == pos.epoch)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))) =
    (((L.filter (fun r => r.pos.epoch == pos.epoch)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))).filter (fun x => x.1 != pos.idx)) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    have htl_send : ∀ r ∈ tl, r.pos.epoch = pos.epoch → r.pos.sender = pos.sender :=
      fun r hr => hsend r (List.mem_cons_of_mem hd hr)
    by_cases hep : hd.pos.epoch = pos.epoch
    · have hs_eq : hd.pos.sender = pos.sender := hsend hd List.mem_cons_self hep
      have hpos_bne : (hd.pos != pos) = (hd.pos.idx != pos.idx) := by
        rcases hd with ⟨⟨ps, pe, pi⟩, m, ct⟩; rcases pos with ⟨qs, qe, qi⟩
        dsimp only at hep hs_eq ⊢; subst hep; subst hs_eq
        by_cases hi : pi = qi <;> simp [hi, bne]
      have hep_beq : (hd.pos.epoch == pos.epoch) = true := beq_iff_eq.mpr hep
      cases hidx : (hd.pos.idx != pos.idx)
      · simp only [List.filter_cons, hpos_bne, hidx, hep_beq, Bool.false_eq_true, ↓reduceIte, List.map_cons]
        exact ih htl_send
      · simp only [List.filter_cons, hpos_bne, hidx, hep_beq, ↓reduceIte, List.map_cons]
        exact congrArg ((hd.pos.idx, hd.ct.1, hd.ct.2) :: ·) (ih htl_send)
    · have hep_beq : (hd.pos.epoch == pos.epoch) = false := beq_false_of_ne hep
      cases hpos : (hd.pos != pos) <;>
        simp only [List.filter_cons, hpos, hep_beq, Bool.false_eq_true, ↓reduceIte] <;>
        exact ih htl_send

private theorem recv_filter_delete_pos_ne {Msg Pt : Type} [DecidableEq Pt]
    (L : List (Record Msg (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (pos : Pos) (τ : ℕ) (hτ : τ ≠ pos.epoch) :
    (L.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == τ) =
      L.filter (fun r => r.pos.epoch == τ) := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hep : hd.pos.epoch = τ
    · have hne_pos : (hd.pos != pos) = true := by rw [bne_iff_ne]; intro heq; exact hτ (hep ▸ congrArg Pos.epoch heq)
      simp only [List.filter_cons, hne_pos, beq_iff_eq.mpr hep, ↓reduceIte]
      exact congrArg (hd :: ·) ih
    · cases hpos : (hd.pos != pos) <;>
        simp only [List.filter_cons, hpos, beq_false_of_ne hep, Bool.false_eq_true, ↓reduceIte] <;>
        exact ih

private theorem recv_ct_beq_eq_decide (c1 c2 : ℕ × LibsignalCiphertextWithSalt32) :
    (c1 == c2) = @BEq.beq _ instBEqOfDecidableEq c1 c2 := by
  apply Bool.eq_iff_iff.mpr; rw [ct_beq_iff_local]; exact decide_eq_true_iff.symm

private theorem recv_fsTrans_find_eq {Pt : Type} [DecidableEq Pt]
    (L : List (ℕ × (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))))
    (hdr : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32) :
    L.find? (fun x =>
      @BEq.beq (Header Pt × (ℕ × LibsignalCiphertextWithSalt32))
        (@instBEqProd (Header Pt) (ℕ × LibsignalCiphertextWithSalt32)
          (@instBEqProd ℕ (Option Pt) instBEqOfDecidableEq Option.instBEq)
          instBEqOfDecidableEq) x.2 (hdr, (idxC, ctC))) =
    L.find? (fun x => x.2 == (hdr, (idxC, ctC))) := by
  congr 1; funext x
  change (x.2.1 == hdr && @BEq.beq _ instBEqOfDecidableEq x.2.2 (idxC, ctC)) = (x.2.1 == hdr && x.2.2 == (idxC, ctC))
  rw [recv_ct_beq_eq_decide]

section PerKeyDeliver

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

private theorem recv_startRecv_honest_cache_loc
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (Tc : Pt) (σc kVal : BitVec 256) (hLoc : LocHS Pt)
    (hc : hLoc.cache t0 = some (Tc, σc, kVal)) :
    ((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv ctx P t0 γ0 σ0 Tc).run hLoc =
      pure (some (some (((dhScheme Dh).receive γ0 Tc).1, σc,
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kVal)), hLoc) := by
  simp [hkLocOpt, hooksSlotBucketOptAt, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]

private theorem recv_startRecv_honest_cache_multi {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (γ0 : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σ0 : BitVec 256) (Tc : Pt) (σc kMulti : BitVec 256) (optIdx : Option ℕ)
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
    (hc : hM.cache t0 = some (Tc, σc, kMulti, optIdx)) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv ctx P t0 γ0 σ0 Tc).run hM)).run
      (fun _ => false, tbl) =
    pure ((some (some (((dhScheme Dh).receive γ0 Tc).1, σc,
      match optIdx with
      | none => .inl ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kMulti)
      | some sIdx => .inr sIdx)), hM), (fun _ => false, tbl)) := by
  rw [hkMultiOpt_startRecv]
  cases optIdx <;> cases mode with
  | none => simp [hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]
  | some g => cases g <;> simp [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, StateT.run_pure, hc]

private theorem recv_sim_fsRecv_multi_inl {la : Bool}
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 : ℕ) (rs : RatchetReceiverState (BitVec 256) (BitVec 256))
    (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (rec_ : Option (Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)))
    (hM : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
        ctx P t0 (.inl rs) h e rec_).run hM)).run (fun _ => false, tbl) =
    pure ((some (((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs h e).map
      fun o => (.inl o.1, o.2.1, o.2.2)), hM), (fun _ => false, tbl)) := by
  rw [hkMultiOpt_fsRecv]; simp [hooksFSMultiDFBucketPaper, StateT.run_pure]

private theorem deliver_sim_fsRecv_multi_inr {phase1 : Bool}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 sIdx : ℕ) (c : Fig8C Pt)
    (r0 : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (hM : MultiHS Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hp1 : phase1 = true → healedBy ctx.tL 3 t0 = true ∧ ((hM.book sIdx).getD {}).sCorr = false)
    (hinv_s : ActiveSessInv C ℓ encT idOf (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx))
    (hheal_match : healedBy ctx.tL 3 t0 = true →
      ((hM.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) =
        some (r0.pos.idx, c.1, c.2)) :
    match (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) c.1 c.2 with
    | none =>
      ∃ hM' sM' sL',
        (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblM) =
          pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true →
          (simulateQ (pubFsImplOpt C ℓ encT idOf true)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblL) =
            pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true → ((hM'.book sIdx).getD {}).fsTrans = ((hM.book sIdx).getD {}).fsTrans) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      ∃ hM' sM' sL',
        (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true →
          (simulateQ (pubFsImplOpt C ℓ encT idOf true)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 (some r0)).run hM)).run (fun _ => false, tblL) =
            pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true →
          ((hM'.book sIdx).getD {}).fsTrans = (((hM.book sIdx).getD {}).fsTrans).filter (·.1 != r0.pos.idx)) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) rsLoc' ((hM'.book sIdx).getD {}) sM' sL' := by
  rcases c with ⟨hdr, idxC, ctC⟩; dsimp only at hheal_match ⊢
  obtain ⟨hrt, hℓ'⟩ := hrt_and_len_check ℓ hℓ
  let bk := (hM.book sIdx).getD {}
  have hfind_eq := recv_fsTrans_find_eq bk.fsTrans hdr idxC ctC
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) with
  | some mEntry =>
    obtain ⟨p, hpub, hdeliv⟩ := activeSessInv_deliver C hD hrt ℓ hℓ' encT idOf hinv_s hdr (idxC, ctC) hmatch
    cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
    | none =>
      rw [hrecv] at hdeliv; obtain ⟨sM', sL', hstepM, hstepL_imp, hinv_s'⟩ := hdeliv
      have hrun (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ)
          (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some .rejected, s')) :
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) (some r0)).run hM)).run (fun _ => false, tbl) =
          pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := by
        rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
        cases la <;> (
          simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.false_and, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_deliver_some_run C ℓ encT idOf _ sIdx hdr idxC ctC p hpub hM tbl hstep]
          simp [Option.map, withPub, StateT.run_pure])
      refine ⟨hM, sM', sL', hrun false tblM sM' hstepM, fun h1 => ?_,
        ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s'⟩
      have hsc := (hp1 h1).2
      exact ⟨hrun true tblL sL' (hstepL_imp (by rw [hsc]; rfl)), hsc⟩
    | some val =>
      rcases val with ⟨rsLoc', idxOut, pmOut⟩
      rw [hrecv] at hdeliv; obtain ⟨_, sM', sL', hstepM, hstepL_imp, hp_eq, hinv_s'⟩ := hdeliv
      have hpm : (p, pmOut.2) = pmOut := by ext; exact hp_eq.symm; rfl
      let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
        { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
      let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
      have hbk'_eq : (hM'.book sIdx).getD {} = bk' := by simp [hM']
      have hrun (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ)
          (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some (.accepted idxOut (some pmOut.2)), s')) :
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) (some r0)).run hM)).run (fun _ => false, tbl) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tbl sIdx s')) := by
        rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
        cases la <;> (
          simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.false_and, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_deliver_some_run C ℓ encT idOf _ sIdx hdr idxC ctC p hpub hM tbl hstep]
          simp [Option.map, withPub, hpm, StateT.run_modify, StateT.run_pure, hM', bk', bk])
      refine ⟨hM', sM', sL', hrun false tblM sM' hstepM, fun h1 => ?_,
        ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp [hM', Function.update_of_ne hi],
        by simp [hM', bk', bk], ?_, by rw [hbk'_eq]; exact hinv_s'⟩
      · have hsc := (hp1 h1).2
        exact ⟨hrun true tblL sL' (hstepL_imp (by rw [hsc]; rfl)), by rw [hbk'_eq]; exact hsc⟩
      · intro hh; have hmEq := hheal_match hh
        change bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = some (r0.pos.idx, hdr, (idxC, ctC)) at hmEq
        rw [hmatch] at hmEq; injection hmEq with hmEq'
        simp [hM', bk', bk, congrArg Prod.fst hmEq']
  | none =>
    have hheal_f : healedBy ctx.tL 3 t0 = false := by
      cases hh : healedBy ctx.tL 3 t0 with
      | false => rfl
      | true => have hm := hheal_match hh; change bk.fsTrans.find? _ = _ at hm; rw [hmatch] at hm; cases hm
    have hp1_imp : ∀ (Q : Prop), phase1 = true → Q := fun _ h1 => by have := (hp1 h1).1; rw [hheal_f] at this; cases this
    have hcorr_red :
        ∃ (hM_c : MultiHS Pt) (sM_c : SessHSt Pt ℓ),
          (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) (some r0)).run hM)).run (fun _ => false, tblM) =
          (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((hooksFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
                (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) 1 4 qep tL par false).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) (some r0)).run hM_c)).run
            (fun _ => false, Function.update tblM sIdx sM_c) ∧
          (hM_c.lfWin = hM.lfWin ∧ hM_c.cache = hM.cache ∧ hM_c.fTable = hM.fTable ∧ hM_c.sessions = hM.sessions) ∧
          (∀ i, i ≠ sIdx → hM_c.book i = hM.book i) ∧
          ((hM_c.book sIdx).getD {}).sCorr = true ∧
          ((hM_c.book sIdx).getD {}).fsCount = bk.fsCount ∧ ((hM_c.book sIdx).getD {}).fsTrans = bk.fsTrans ∧
          ActiveSessInv C ℓ encT idOf false (ks sIdx) (ssLoc sIdx) (rsLoc sIdx)
            ((hM_c.book sIdx).getD {}) sM_c (tblL sIdx) := by
      cases hsc : bk.sCorr with
      | false =>
        have hinv_p2 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hsc] using hinv_s)
        obtain ⟨sM_c, hcs, hinv_c⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv_p2
        let hM_c : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some { bk with sCorr := true }) }
        have hbkc_eq : (hM_c.book sIdx).getD {} = { bk with sCorr := true } := by simp [hM_c]
        refine ⟨hM_c, sM_c, ?_, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => by simp [hM_c, Function.update_of_ne hi],
          by simp [hM_c], by simp [hM_c, bk], by simp [hM_c, bk], by rw [hbkc_eq]; exact hinv_c⟩
        rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch, recv_fsTrans_find_eq, hbkc_eq]; dsimp only; rw [hmatch]
        have hsc_raw : ((hM.book sIdx).getD {}).sCorr = false := hsc
        simp only [Option.isNone, Option.isSome, hheal_f, hsc_raw,
          Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
        rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tblM hcs]
        simp [StateT.run_bind, StateT.run_modify, hM_c, bk]
      | true =>
        refine ⟨hM, tblM sIdx, ?_, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, hsc, rfl, rfl, by simpa [bk, hsc] using hinv_s⟩
        rw [hkMultiOpt_fsRecv, Function.update_eq_self]
    obtain ⟨hM_c, sM_c, hcs_eq, hc_eqs, hc_oth, hbkc_sc, hbkc_cnt, hbkc_tr, hinv_c⟩ := hcorr_red
    let tblM_c := Function.update tblM sIdx sM_c
    have hmatch_c : ((hM_c.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none := by
      rw [hbkc_tr]; exact hmatch
    cases hpub : lPubOf protoSignalCodec ctC with
    | none =>
      have hrecv_none : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) = none := by
        rw [lFS_receive_eq, hpub]
      rw [hrecv_none]
      refine ⟨hM_c, sM_c, tblL sIdx, ?_, hp1_imp _, hc_eqs, hc_oth, hbkc_cnt,
        (fun hh => by rw [hheal_f] at hh; cases hh), by rw [hbkc_sc]; exact hinv_c⟩
      rw [hcs_eq]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch_c]
      simp only [Option.isNone, Option.isSome, hheal_f, hbkc_sc, Bool.not_false, Bool.not_true,
        Bool.true_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_inject_none_run C ℓ encT idOf false sIdx hdr idxC ctC hpub hM_c tblM_c]
      simp [StateT.run_pure, tblM_c]
    | some p =>
      have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hinv_c hbkc_sc hdr (idxC, ctC) hmatch_c p hpub
      cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
      | none =>
        rw [hrecv] at hinj; obtain ⟨sM', hstep_inj, hinv_c'⟩ := hinj
        have hstep_inj' : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), (idxC, ctC))).run (tblM_c sIdx) = pure (some .rejected, sM') := by simpa [tblM_c] using hstep_inj
        refine ⟨hM_c, sM', tblL sIdx, ?_, hp1_imp _, hc_eqs, hc_oth, hbkc_cnt,
          (fun hh => by rw [hheal_f] at hh; cases hh), by rw [hbkc_sc]; exact hinv_c'⟩
        rw [hcs_eq]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch_c]
        simp only [Option.isNone, Option.isSome, hheal_f, hbkc_sc, Bool.not_false, Bool.not_true,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
        rw [sim_liftFS_inject_some_run C ℓ encT idOf false sIdx hdr idxC ctC p hpub hM_c tblM_c hstep_inj']
        simp [Option.map, withPub, StateT.run_pure, tblM_c, Function.update_idem]
      | some val =>
        rcases val with ⟨rsLoc', idxOut, pmOut⟩
        rw [hrecv] at hinj; obtain ⟨sM', hstep_inj, hp_eq, hinv_c'⟩ := hinj
        have hpm : (p, pmOut.2) = pmOut := by ext; exact hp_eq.symm; rfl
        have hstep_inj' : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), (idxC, ctC))).run (tblM_c sIdx) = pure (some (.accepted idxOut (some pmOut.2)), sM') := by
          simpa [tblM_c] using hstep_inj
        let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) :=
          { (hM_c.book sIdx).getD {} with fsTrans := ((hM_c.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
        let hM' : MultiHS Pt := { hM_c with book := Function.update hM_c.book sIdx (some bk') }
        have hbk'_eq : (hM'.book sIdx).getD {} = bk' := by simp [hM']
        refine ⟨hM', sM', tblL sIdx, ?_, hp1_imp _, hc_eqs,
          (fun i hi => by simp [hM', Function.update_of_ne hi, hc_oth i hi]),
          (by simp [hM', bk', bk, hbkc_cnt]), (fun hh => by rw [hheal_f] at hh; cases hh),
          (by rw [hbk'_eq]; exact hbkc_sc ▸ hinv_c')⟩
        rw [hcs_eq]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hmatch_c]
        simp only [Option.isNone, Option.isSome, hheal_f, hbkc_sc, Bool.not_false, Bool.not_true,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
        rw [sim_liftFS_inject_some_run C ℓ encT idOf false sIdx hdr idxC ctC p hpub hM_c tblM_c hstep_inj']
        simp [Option.map, withPub, hpm, StateT.run_modify, StateT.run_pure, tblM_c, Function.update_idem, hM', bk']

private theorem deliverE_of_vRecv_loc (P : Party) (c : Fig8C Pt)
    (r0 : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (esLoc : LocES Pt ℓ) (hLoc' : LocHS Pt)
    (hab : esLoc.abort = false) (hwin : esLoc.g.win = false) (hinT : esLoc.g.inTransit P.other c = some r0)
    (vOut : Option (LocVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hvR : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) = pure (some vOut, hLoc')) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) =
    match vOut with
    | none => pure (some .rejected, { esLoc with h := hLoc' })
    | some (stLoc', t', i', m') =>
      pure (some (.accepted t' i' (if esLoc.g.chall.contains r0.pos then none else some m')),
        { esLoc with g := esLoc.g.accept P stLoc' r0.pos, h := hLoc' }) := by
  intro qr
  simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    deliverE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, bucketAuthCfg, Bool.false_and, run_liftH_eq, bind_assoc, simulateQ_bind]
  cases vOut with
  | none => dsimp only; rw [hvR]; simp [StateT.run_pure]
  | some val => rcases val with ⟨st', t', i', m'⟩; dsimp only; rw [hvR]; simp [commitE, hkLocOpt, hooksSlotBucketOptAt, StateT.run_pure, StateT.run_modify]

private theorem deliverE_of_vRecv_multi {la : Bool} (P : Party) (c : Fig8C Pt)
    (r0 : Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (esM : MultiES Pt ℓ) (hM' : MultiHS Pt) (tblM tblM' : ℕ → SessHSt Pt ℓ)
    (hab : esM.abort = false) (hwin : esM.g.win = false) (hinM : esM.g.inTransit P.other c = some r0)
    (vOut : Option (MultiVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ)))
    (hvR : (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun _ => false, tblM) =
      pure ((some vOut, hM'), (fun _ => false, tblM'))) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
    match vOut with
    | none => pure ((some .rejected, { esM with h := hM' }), (fun _ => false, tblM'))
    | some (stM', t', i', m') =>
      pure ((some (.accepted t' i' (if esM.g.chall.contains r0.pos then none else some m')),
        { esM with g := esM.g.accept P stM' r0.pos, h := hM' }), (fun _ => false, tblM')) := by
  intro qr
  simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
    deliverE, StateT.run_bind, StateT.run_get, pure_bind, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinM, bucketAuthCfg, Bool.false_and, run_liftH_eq, bind_assoc, simulateQ_bind]
  cases vOut with
  | none => dsimp only; rw [hvR]; simp [StateT.run_pure]
  | some val => rcases val with ⟨st', t', i', m'⟩; dsimp only; rw [hvR]; simp [commitE, hkMultiOpt_commit, StateT.run_pure, StateT.run_modify]

private theorem lePhase_of_pure_step {phase1 : Bool} {α : Type}
    (qr : (Fig8SpecDF Pt ℓ).Domain)
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (u : (Fig8SpecDF Pt ℓ).Range qr)
    (esLoc esLoc' : LocES Pt ℓ) (esM esM' esL : MultiES Pt ℓ)
    (tblM tblM' tblL tblL' : ℕ → SessHSt Pt ℓ)
    (hesL : phase1 = true → esL = esM)
    (hwinL : esLoc.g.win = false) (hwinM : esM.g.win = false)
    (hwinL' : esLoc'.g.win = false) (hwinM' : esM'.g.win = false)
    (hstepLoc : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (((implEDFPaperBucketRaw (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esLoc) = pure (u, esLoc'))
    (hstepM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblM) =
      pure ((u, esM'), (fun _ => false, tblM')))
    (hstepL : phase1 = true → (simulateQ (pubFsImplOpt C ℓ encT idOf true)
      (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
        3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
      pure ((u, esM'), (fun _ => false, tblL')))
    (hcont : LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) (if phase1 then esM' else esL) none tblL')) :
    LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  cases phase1
  · dsimp only [LePhase] at hcont ⊢
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' u hwinL hstepLoc,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM tblM' u hwinM hstepM]
    simpa only [hwinL', hwinM', calcWinEp, Bool.false_eq_true, ↓reduceIte] using hcont
  · have heq := hesL rfl; subst esL
    dsimp only [LePhase] at hcont ⊢
    rw [runLocCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc esLoc' u hwinL hstepLoc,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblM tblM' u hwinM hstepM,
        runMultiCont_inr_of_step _ _ _ _ _ _ _ _ _ _ _ _ qr r esM esM' tblL tblL' u hwinM (hstepL rfl)]
    simpa only [hwinL', hwinM', calcWinEp, Bool.false_eq_true, ↓reduceIte] using hcont

private theorem step_deliver_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inl (.inl (.inl (.inr ⟨P, c⟩)))) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inl (.inr ⟨P, c⟩)))
    LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hmono : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
    cases phase1
    · exact hinv.mono_rem (Nat.le_succ rem)
    · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    have hinM : esM.g.inTransit P.other c = none := by unfold GameState.inTransit at hinT ⊢; rw [← hinv.gsync.trans_eq]; exact hinT
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_loc, hinv.win_false, hinT])
      (by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_M, hwinM, hinM])
      (fun _ => by simp [qr, implEDFPaperBucketRaw, deliverE, hinv.abort_M, hwinM, hinM])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | some r0 =>
    obtain ⟨hinM, hr0_mem, hr0_send, hr0_ct, hr0_ep, hP_recv, hP_ns, hpos1⟩ :=
      recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
    let t0 := c.1.1
    have hsLoc_id : (esLoc.g.st P).id.sendsIn t0 = false := by rw [(hinv.vp_id P).1]; exact hP_ns
    have hsM_id : (esM.g.st P).id.sendsIn t0 = false := by rw [(hinv.vp_id P).2]; exact hP_ns
    have htcur_loc : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).1
    have htcur_M : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).2
    by_cases ht_gt : esLoc.g.epoch P + 1 < t0
    · exact lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
        hinv.win_false hwinM hinv.win_false hwinM
        (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none
          (by simp [vRecv, t0, hsLoc_id, htcur_loc, ht_gt, StateT.run_pure]))
        (deliverE_of_vRecv_multi P c r0 esM esM.h tblM tblM hinv.abort_M hwinM hinM none
          (by simp [vRecv, t0, hsM_id, htcur_M, ht_gt, StateT.run_pure]))
        (fun _ => deliverE_of_vRecv_multi P c r0 esM esM.h tblL tblL hinv.abort_M hwinM hinM none
          (by simp [vRecv, t0, hsM_id, htcur_M, ht_gt, StateT.run_pure]))
        (hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL hmono)
    · have ht0_le_ep1 : t0 ≤ esLoc.g.epoch P + 1 := Nat.le_of_not_lt ht_gt
      let mkS1Loc (γ_new : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ_new : BitVec 256)
          (rs : RatchetReceiverState (BitVec 256) (BitVec 256)) : LocVP Pt :=
        { esLoc.g.st P with tcur := max (esLoc.g.epoch P) t0, γ := γ_new, root := σ_new,
                            vR := Function.update (esLoc.g.st P).vR t0 (some rs) }
      let mkS1M (γ_new : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σ_new : BitVec 256)
          (vr : RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ) : MultiVP Pt :=
        { esM.g.st P with tcur := max (esLoc.g.epoch P) t0, γ := γ_new, root := σ_new,
                          vR := Function.update (esM.g.st P).vR t0 (some vr) }
      have hvR_stage :
          (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) = pure (some none, esLoc.h) ∧
           ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              ((vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              pure ((some none, esM.h), (fun (_ : ℕ) => false, tbl))) ∨
          (∃ γ_new σ_new rs,
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) =
              pure (some (((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2).map
                (fun o => ({ mkS1Loc γ_new σ_new rs with
                  vR := Function.update (mkS1Loc γ_new σ_new rs).vR t0 (some o.1) }, t0, o.2.1, o.2.2))), esLoc.h) ∧
            ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              ((vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              pure ((some (((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2).map
                (fun o => ({ mkS1M γ_new σ_new (.inl rs) with
                  vR := Function.update (mkS1M γ_new σ_new (.inl rs)).vR t0 (some (.inl o.1)) }, t0, o.2.1, o.2.2))),
                esM.h), (fun (_ : ℕ) => false, tbl))) ∨
          (∃ γ_new σ_new j,
            !(qep + 1 < t0) = true ∧ inStage2BucketGen 4 tL par t0 = true ∧
            !(tL.isSome && (t0 == healEpoch tL)) = true ∧ j < (esM.h.sessions t0).length ∧
            (healedBy esLoc.g.tL 3 t0 = true →
              (t0 = 0 ∧ q * (t0 - healEpoch tL) + j = 0 ∧ inStage2BucketGen 4 tL par 0 = true ∧ tL = none) ∨
              (1 ≤ t0 ∧ ∃ Tc σc kMulti, esM.h.cache t0 = some (Tc, σc, kMulti, some (q * (t0 - healEpoch tL) + j)))) ∧
            (esLoc.g.epoch (Party.receiverOf t0) < t0 ∨
              (esM.g.st (Party.receiverOf t0)).vR t0 = some (.inr (q * (t0 - healEpoch tL) + j))) ∧
            simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              ((vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                esLoc.g P (esLoc.g.st P) c (some r0)).run esLoc.h) =
              pure (some (((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive
                (rsLoc (q * (t0 - healEpoch tL) + j)) c.1 c.2).map
                (fun o => ({ mkS1Loc γ_new σ_new (rsLoc (q * (t0 - healEpoch tL) + j)) with
                  vR := Function.update (mkS1Loc γ_new σ_new (rsLoc (q * (t0 - healEpoch tL) + j))).vR
                    t0 (some o.1) }, t0, o.2.1, o.2.2))), esLoc.h) ∧
            ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              ((vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                esM.g P (esM.g.st P) c (some r0)).run esM.h)).run (fun (_ : ℕ) => false, tbl) =
              ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
                  esM.g P t0 (.inr (q * (t0 - healEpoch tL) + j)) c.1 c.2 (some r0)).run esM.h)).run
                (fun (_ : ℕ) => false, tbl) >>= fun p =>
                pure ((p.1.1.map (Option.map (fun o =>
                  ({ mkS1M γ_new σ_new (.inr (q * (t0 - healEpoch tL) + j)) with
                    vR := Function.update (mkS1M γ_new σ_new (.inr (q * (t0 - healEpoch tL) + j))).vR
                      t0 (some o.1) }, t0, o.2.1, o.2.2))), p.1.2), p.2))) := by
        have hγ_sync : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp_γ_eq P).symm
        have hroot_sync : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp_root_eq P).symm
        by_cases ht_new : t0 = esLoc.g.epoch P + 1
        · have ht1 : 1 ≤ t0 := by omega
          have hep_max : max (esLoc.g.epoch P) t0 = t0 := Nat.max_eq_right (by omega)
          obtain ⟨Tc, hc1, σc, kMulti, optIdx, hcacheM⟩ := hpos1 ht1
          have hc12 : c.1.2 = some Tc := by rw [hc1]
          rcases hinv.cache_sync t0 with ⟨_, hcn⟩ | ⟨Tc', σc', kVal, _, hcLoc, hcM⟩ |
              ⟨Tc', σc', kMulti', j, _, hj_len, hcap, hbk_gen, htH_ne, hcLoc, hcM⟩
          · rw [hcn] at hcacheM; cases hcacheM
          · rw [hcacheM] at hcM; simp only [Option.some.injEq, Prod.mk.injEq] at hcM; rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
            right; left
            refine ⟨((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, σc,
              (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kMulti, ?_, fun la tbl => ?_⟩
            · dsimp only [vRecv, mkS1Loc]; simp only [t0] at hsLoc_id ht_gt ht_new hep_max ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti esLoc.h hcLoc]
              simp only [hep_max, pure_bind, simulateQ_pure, Function.update_self, hkLocOpt, hooksSlotBucketOptAt]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kMulti) c.1 c.2) <;> simp [StateT.run_pure]
            · dsimp only [vRecv, mkS1M]; simp only [t0] at hsM_id ht_gt ht_new hep_max ⊢
              simp only [hsM_id, htcur_M, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, hγ_sync, hroot_sync, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_multi esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti none esM.h tbl hcacheM]
              simp only [hep_max, pure_bind, StateT.run_bind, simulateQ_bind, Function.update_self]
              rw [recv_sim_fsRecv_multi_inl esM.g P c.1.1 ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kMulti) c.1 c.2 (some r0) esM.h tbl]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kMulti) c.1 c.2) <;> simp [StateT.run_pure]
          · rw [hcacheM] at hcM; simp only [Option.some.injEq, Prod.mk.injEq] at hcM; rcases hcM with ⟨rfl, rfl, rfl, rfl⟩
            let sIdx := q * (t0 - healEpoch tL) + j
            have hep_recv_lt : esLoc.g.epoch (Party.receiverOf t0) < t0 := by rw [← hP_recv]; omega
            have hrs_init : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks sIdx) = rsLoc sIdx :=
              (hinv.rs_fresh t0 j ht1 (healEpoch_le_of_gen4 hbk_gen) (hinv.j_lt_q hj_len) hep_recv_lt).symm
            right; right
            refine ⟨((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1, σc, j, hcap, hbk_gen, htH_ne, hj_len,
              fun _ => Or.inr ⟨ht1, Tc, σc, kMulti, hcacheM⟩, Or.inl hep_recv_lt, ?_, fun la tbl => ?_⟩
            · dsimp only [vRecv, mkS1Loc]; simp only [t0, sIdx] at hsLoc_id ht_gt ht_new hep_max hrs_init hcLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc (ks (q * (c.1.1 - healEpoch tL) + j)) esLoc.h hcLoc, hrs_init]
              simp only [hep_max, pure_bind, simulateQ_pure, Function.update_self, hkLocOpt, hooksSlotBucketOptAt]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc (q * (c.1.1 - healEpoch tL) + j)) c.1 c.2) <;> simp [StateT.run_pure]
            · dsimp only [vRecv, mkS1M]; simp only [t0] at hsM_id ht_gt ht_new hep_max ⊢
              simp only [hsM_id, htcur_M, ht_gt, Bool.false_or, decide_false, Bool.false_eq_true, eq_true ht_new, ↓reduceIte, hc12, hγ_sync, hroot_sync, StateT.run_bind, simulateQ_bind]
              rw [recv_startRecv_honest_cache_multi esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc σc kMulti (some (q * (c.1.1 - healEpoch tL) + j)) esM.h tbl hcacheM]
              simp only [hep_max, pure_bind, StateT.run_bind, simulateQ_bind, Function.update_self]
              congr 1; funext p; rcases p with ⟨⟨o1, _⟩, _⟩
              cases o1 with
              | none => simp [StateT.run_pure]
              | some o2 => cases o2 <;> simp [StateT.run_pure]
        · have hep_max : max (esLoc.g.epoch P) t0 = esLoc.g.epoch P := Nat.max_eq_left (by omega)
          rcases hinv.vR_sync P t0 with ⟨hvLoc_n, hvM_n⟩ | ⟨rs, hvLoc, hvM⟩ |
              ⟨j, _, hcap, hbk_gen, htH_ne, hj_len, hvLoc, hvM⟩
          · exact Or.inl ⟨by simp [vRecv, t0, htcur_loc, ht_new, hvLoc_n, StateT.run_pure],
                          fun _ _ => by simp [vRecv, t0, htcur_M, ht_new, hvM_n, StateT.run_pure]⟩
          · right; left; refine ⟨(esLoc.g.st P).γ, (esLoc.g.st P).root, rs, ?_, fun la tbl => ?_⟩
            · have hs1_eq : mkS1Loc (esLoc.g.st P).γ (esLoc.g.st P).root rs = esLoc.g.st P := by
                dsimp only [mkS1Loc]; rw [hep_max, ← htcur_loc, Function.update_eq_self_iff.mpr hvLoc.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsLoc_id ht_gt ht_new hvLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, hvLoc, hkLocOpt, hooksSlotBucketOptAt]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2) <;> simp [StateT.run_pure]
            · have hs1_eq : mkS1M (esLoc.g.st P).γ (esLoc.g.st P).root (.inl rs) = esM.g.st P := by
                dsimp only [mkS1M]; rw [hep_max, ← htcur_M, ← hγ_sync, ← hroot_sync, Function.update_eq_self_iff.mpr hvM.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsM_id ht_gt ht_new hvM ⊢
              simp only [hsM_id, htcur_M, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, simulateQ_bind, hvM]
              rw [recv_sim_fsRecv_multi_inl esM.g P c.1.1 rs c.1 c.2 (some r0) esM.h tbl]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2) <;> simp [StateT.run_pure]
          · let sIdx := q * (t0 - healEpoch tL) + j
            right; right
            refine ⟨(esLoc.g.st P).γ, (esLoc.g.st P).root, j, hcap, hbk_gen, htH_ne, hj_len,
              hinv.healed_vR_pin P t0 sIdx hvM, Or.inr (by rw [← hP_recv]; exact hvM), ?_, fun la tbl => ?_⟩
            · have hs1_eq : mkS1Loc (esLoc.g.st P).γ (esLoc.g.st P).root (rsLoc sIdx) = esLoc.g.st P := by
                dsimp only [mkS1Loc, sIdx]; rw [hep_max, ← htcur_loc, Function.update_eq_self_iff.mpr hvLoc.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsLoc_id ht_gt ht_new hvLoc ⊢
              simp only [hsLoc_id, htcur_loc, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, pure_bind, hvLoc, hkLocOpt, hooksSlotBucketOptAt]
              cases ((lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc (q * (c.1.1 - healEpoch tL) + j)) c.1 c.2) <;> simp [StateT.run_pure]
            · have hs1_eq : mkS1M (esLoc.g.st P).γ (esLoc.g.st P).root (.inr sIdx) = esM.g.st P := by
                dsimp only [mkS1M, sIdx]; rw [hep_max, ← htcur_M, ← hγ_sync, ← hroot_sync, Function.update_eq_self_iff.mpr hvM.symm]
              rw [hs1_eq]; dsimp only [vRecv]; simp only [t0] at hsM_id ht_gt ht_new hvM ⊢
              simp only [hsM_id, htcur_M, ht_gt, ht_new, Bool.false_or, decide_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, pure_bind, simulateQ_bind, hvM]
              congr 1; funext p; rcases p with ⟨⟨o1, _⟩, _⟩
              cases o1 with
              | none => simp [StateT.run_pure]
              | some o2 => cases o2 <;> simp [StateT.run_pure]
      rcases hvR_stage with ⟨hvLoc, hvM⟩ |
          ⟨γ_new, σ_new, rs, hvLoc, hvM⟩ |
          ⟨γ_new, σ_new, j, hcap, hbk_gen, htH_ne, hj_len, hpin_t0, hro_pre, hvLoc, hvM⟩
      · exact lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
          hinv.win_false hwinM hinv.win_false hwinM
          (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none hvLoc)
          (deliverE_of_vRecv_multi P c r0 esM esM.h tblM tblM hinv.abort_M hwinM hinM none (hvM false tblM))
          (fun _ => deliverE_of_vRecv_multi P c r0 esM esM.h tblL tblL hinv.abort_M hwinM hinM none (hvM true tblL))
          (hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL hmono)
      · dsimp only at hvLoc hvM
        cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs c.1 c.2 with
        | none =>
          rw [hrecv] at hvLoc; dsimp only [Option.map] at hvLoc
          have hvM' (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := by have h := hvM la tbl; rw [hrecv] at h; exact h
          exact lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
            hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none hvLoc)
            (deliverE_of_vRecv_multi P c r0 esM esM.h tblM tblM hinv.abort_M hwinM hinM none (hvM' false tblM))
            (fun _ => deliverE_of_vRecv_multi P c r0 esM esM.h tblL tblL hinv.abort_M hwinM hinM none (hvM' true tblL))
            (hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL hmono)
        | some val =>
          rcases val with ⟨rs', idxOut, pmOut⟩
          rw [hrecv] at hvLoc; dsimp only [mkS1Loc] at hvLoc; simp only [Option.map, Function.update_idem] at hvLoc
          have hvM' (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := by
            have h := hvM la tbl; rw [hrecv] at h; dsimp only [mkS1M] at h; simpa only [Option.map, Function.update_idem] using h
          let ep' := max (esLoc.g.epoch P) t0
          let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esLoc.g.st P).vR t0 (some rs') }
          let stM' : MultiVP Pt := { esM.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esM.g.st P).vR t0 (some (.inl rs')) }
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' r0.pos }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' r0.pos }
          have hstepM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := by
            have h := deliverE_of_vRecv_multi P c r0 esM esM.h tbl tbl hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut)) (hvM' la tbl)
            rw [← hinv.gsync.chall_eq] at h; exact h
          refine lePhase_of_pure_step qr r (some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)))
            esLoc esLoc' esM esM' esL tblM tblM tblL tblL hesL_eq hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT (some (stLoc', t0, idxOut, pmOut)) hvLoc)
            (hstepM false tblM) (fun _ => hstepM true tblL) ?_
          have hinv' := (hinv.mono_rem (Nat.le_succ rem)).accept_inl (stLoc' := stLoc') (stM' := stM') P r0.pos
            (by rw [hr0_ep]; exact hP_recv) (by rw [hr0_ep]; have := hinv.epoch_bound P; omega)
            ⟨(hinv.vp_id P).1, (hinv.vp_id P).2⟩ ⟨by rw [hr0_ep], by rw [hr0_ep]⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
            ⟨by dsimp only [stLoc', t0]; rw [hr0_ep, Function.update_self],
             by dsimp only [stM', t0]; rw [hr0_ep, Function.update_self]⟩
            (fun τ hτ => ⟨by dsimp only [stLoc', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)],
                          by dsimp only [stM', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)]⟩)
          exact hIH _ ssLoc rsLoc esLoc' esM' _ tblM tblL hinv'
      · dsimp only at hvLoc hvM
        let sIdx := q * (t0 - healEpoch tL) + j
        have htH_le : healEpoch tL ≤ t0 := healEpoch_le_of_gen4 hbk_gen
        have hj_q : j < q := hinv.j_lt_q hj_len
        have hheal_match : healedBy esM.g.tL 3 t0 = true →
            ((esM.h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (c.1, c.2)) = some (r0.pos.idx, c.1, c.2) := by
          intro hhM
          have hh : healedBy esLoc.g.tL 3 t0 = true := by rwa [hinv.gsync.tL_eq]
          rw [hinv.healed_book_trans t0 sIdx hh hro_pre (hpin_t0 hh)]
          have hP_oth : P.other = Party.senderOf c.1.1 := by rw [← hr0_send, (hinv.trans_meta r0 hr0_mem).2.1, hr0_ep]
          have hff := find_filter_map_trans esLoc.g.trans P c hP_oth (fun r' hr' => ⟨(hinv.trans_meta r' hr').1.symm, (hinv.trans_meta r' hr').2.1⟩)
          dsimp only [t0]; rw [hff]
          change (esLoc.g.inTransit P.other c).map (fun r => (r.pos.idx, r.ct.1, r.ct.2)) = _
          rw [hinT, Option.map_some, hr0_ct]
        have hp1_heal : phase1 = true → healedBy esM.g.tL 3 t0 = true ∧ ((esM.h.book sIdx).getD {}).sCorr = false := fun h1 =>
          ⟨by rw [← hinv.gsync.tL_eq]; exact healedBy_of_inStage2BucketGen_phase1 (hinv.phase1_props h1).1 hbk_gen,
           (hinv.phase1_props h1).2.2 sIdx⟩
        have hsim_inr := deliver_sim_fsRecv_multi_inr (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep) (tL := tL) (par := par)
          hD hℓ esM.g P t0 sIdx c r0 ssLoc rsLoc esM.h tblM tblL hp1_heal (hinv.sess_inv sIdx) hheal_match
        cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) c.1 c.2 with
        | none =>
          rw [hrecv] at hvLoc hsim_inr; dsimp only [Option.map] at hvLoc
          obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM', hoth, hcnt, hheal_tr, hinv_s'⟩ := hsim_inr
          let esM' : MultiES Pt ℓ := { esM with h := hM' }
          have hvM_f := by have h := hvM false tblM; rw [hfsM] at h; simpa only [pure_bind, Option.map] using h
          have hstepL : phase1 = true → (simulateQ (pubFsImplOpt C ℓ encT idOf true)
              (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
              pure ((some .rejected, esM'), (fun _ => false, Function.update tblL sIdx sL')) := fun h1 => by
            have hv := hvM true tblL; rw [(hfsL_imp h1).1] at hv
            exact deliverE_of_vRecv_multi P c r0 esM hM' tblL (Function.update tblL sIdx sL') hinv.abort_M hwinM hinM none
              (by simpa only [pure_bind, Option.map] using hv)
          refine lePhase_of_pure_step qr r (some .rejected) esLoc esLoc esM esM' esL tblM (Function.update tblM sIdx sM')
            tblL (Function.update tblL sIdx sL') hesL_eq hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT none hvLoc)
            (deliverE_of_vRecv_multi P c r0 esM hM' tblM (Function.update tblM sIdx sM') hinv.abort_M hwinM hinM none hvM_f)
            hstepL ?_
          exact hIH (some .rejected) ssLoc rsLoc esLoc esM' _ _ _
            ((hinv.mono_rem (Nat.le_succ rem)).reject_book_update sIdx hhM' hoth
              (fun h1 => (hfsL_imp h1).2) hcnt hinv_s'
              (fun t1 j1 _ htH1 hj1_lt hep1_lt _ heq => by
                obtain ⟨rfl, _⟩ := bucketSlot_inj htH1 htH_le hj1_lt hj_q heq
                obtain ⟨_, hs_of, hle, _, _⟩ := hinv.trans_meta r0 hr0_mem
                rw [hr0_ep] at hs_of hle; rw [← hs_of] at hep1_lt; omega)
              (fun τ hh hp => by
                rcases eq_or_ne τ t0 with rfl | hne
                · exact hheal_tr (by rw [← hinv.gsync.tL_eq]; exact hh)
                · exact False.elim (hinv.pin_slot_ne htH_le hj_q hne hp rfl)))
        | some val =>
          rcases val with ⟨rsLoc_new, idxOut, pmOut⟩
          rw [hrecv] at hvLoc hsim_inr; dsimp only [mkS1Loc] at hvLoc; simp only [Option.map, Function.update_idem] at hvLoc
          obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM', hoth, hcnt, hheal_tr, hinv_s'⟩ := hsim_inr
          let ep' := max (esLoc.g.epoch P) t0
          let stLoc' : LocVP Pt := { esLoc.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esLoc.g.st P).vR t0 (some rsLoc_new) }
          let stM' : MultiVP Pt := { esM.g.st P with tcur := ep', γ := γ_new, root := σ_new, vR := Function.update (esM.g.st P).vR t0 (some (.inr sIdx)) }
          let esLoc' : LocES Pt ℓ := { esLoc with g := esLoc.g.accept P stLoc' r0.pos }
          let esM' : MultiES Pt ℓ := { esM with g := esM.g.accept P stM' r0.pos, h := hM' }
          have hvM_f := by have h := hvM false tblM; rw [hfsM] at h; dsimp only [mkS1M] at h; simpa only [pure_bind, Option.map, Function.update_idem] using h
          have hstepM_f := deliverE_of_vRecv_multi P c r0 esM hM' tblM (Function.update tblM sIdx sM') hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut)) hvM_f
          rw [← hinv.gsync.chall_eq] at hstepM_f
          have hstepL : phase1 = true → (simulateQ (pubFsImplOpt C ℓ encT idOf true)
              (((implEDFPaperBucketRaw (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
                3 qep maxForwardJumps (bucketAuthCfg 1 tL par)) (.inr qr)).run esM)).run (fun _ => false, tblL) =
              pure ((some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)), esM'),
                (fun _ => false, Function.update tblL sIdx sL')) := fun h1 => by
            have hv := hvM true tblL; rw [(hfsL_imp h1).1] at hv; dsimp only [mkS1M] at hv
            have h := deliverE_of_vRecv_multi P c r0 esM hM' tblL (Function.update tblL sIdx sL') hinv.abort_M hwinM hinM (some (stM', t0, idxOut, pmOut))
              (by simpa only [pure_bind, Option.map, Function.update_idem] using hv)
            rwa [← hinv.gsync.chall_eq] at h
          refine lePhase_of_pure_step qr r (some (.accepted t0 idxOut (if esLoc.g.chall.contains r0.pos then none else some pmOut)))
            esLoc esLoc' esM esM' esL tblM (Function.update tblM sIdx sM') tblL (Function.update tblL sIdx sL') hesL_eq
            hinv.win_false hwinM hinv.win_false hwinM
            (deliverE_of_vRecv_loc P c r0 esLoc esLoc.h hinv.abort_loc hinv.win_false hinT (some (stLoc', t0, idxOut, pmOut)) hvLoc)
            hstepM_f hstepL ?_
          obtain ⟨_, hr0_send_of, hr0_le_ep, _, _⟩ := hinv.trans_meta r0 hr0_mem
          have hinv' := (hinv.mono_rem (Nat.le_succ rem)).accept_inr (stLoc' := stLoc') (stM' := stM') P r0.pos j
            (by rw [hr0_ep]; exact hP_recv) (by rw [hr0_ep]; have := hinv.epoch_bound P; omega)
            (by rw [hr0_ep]; exact hcap) (by rw [hr0_ep]; exact hbk_gen) (by rw [hr0_ep]; exact htH_ne)
            (by rw [hr0_ep]; exact hj_len)
            ⟨(hinv.vp_id P).1, (hinv.vp_id P).2⟩ ⟨by rw [hr0_ep], by rw [hr0_ep]⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
            ⟨by dsimp only [stLoc', t0]; rw [hr0_ep, Function.update_self],
             by dsimp only [stM', t0, sIdx]; rw [hr0_ep, Function.update_self]⟩
            (fun τ hτ => ⟨by dsimp only [stLoc', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)],
                          by dsimp only [stM', t0]; rw [Function.update_of_ne (hr0_ep ▸ hτ)]⟩)
            hhM' (by rw [hr0_ep]; exact hoth) (fun h1 => by rw [hr0_ep]; exact (hfsL_imp h1).2)
            (by rw [hr0_ep]; exact hinv_s')
            (fun hh => by
              rw [hr0_ep] at hh ⊢
              have hsend : ∀ r ∈ esLoc.g.trans, r.pos.epoch = r0.pos.epoch → r.pos.sender = r0.pos.sender := fun r hr heq => by
                rw [(hinv.trans_meta r hr).2.1, hr0_send_of, heq]
              have htr_eq := recv_filter_map_delete_pos esLoc.g.trans r0.pos hsend
              rw [hr0_ep] at htr_eq
              refine ⟨by rw [← hr0_ep] at *; rw [← hr0_send_of]; exact hr0_le_ep, hpin_t0 hh, hcnt, ?_⟩
              rw [hheal_tr (by rw [← hinv.gsync.tL_eq]; exact hh),
                  hinv.healed_book_trans c.1.1 sIdx hh hro_pre (hpin_t0 hh)]
              simpa only [GameState.accept, GameState.delete] using htr_eq.symm)
          exact hIH _ ssLoc (Function.update rsLoc sIdx rsLoc_new) esLoc' esM' _ _ _ (by simpa only [hr0_ep, t0, sIdx] using hinv')

end PerKeyDeliver

section PerKeyInject

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {mode : Option Bool} {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
variable {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
variable {ℓ q qep rem : ℕ} {tL : Option ℕ} {par : Bool} {ks : ℕ → BitVec 256}

private abbrev runMultiContSt (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (tL : Option ℕ) (par la : Bool) {α : Type}
    (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (es : MultiES Pt ℓ) (we : Option ℕ) (st : (ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) : ProbComp Bool :=
  Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf la) do
    let (_, es', we') ← (simulateQ (implEDFPaperBucketMode
      (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
      3 qep maxForwardJumps (bucketAuthCfg 1 tL par) (mode != some false)
      isHonestHdrFSMultiDFBucket) oa).run (es, we)
    return if la then es'.h.lfWin else authOutBucket 3 tL (es', we')).run st

private theorem inj_tH_check_false_of_gen4 {t0 : ℕ}
    (h : inStage2BucketGen 4 tL par t0 = true) :
    (tL.isSome && (t0 == healEpoch tL)) = false := by
  simp only [inStage2BucketGen, lastLeakGuessAdmissible, healedBy, Bool.and_eq_true] at h
  cases tL with
  | none => simp
  | some l =>
    simp only [Option.isSome_some, Bool.true_and, beq_eq_false_iff_ne, healEpoch]
    simp only [decide_eq_true_eq] at h; omega

private theorem inj_calcWinEp_sync {esLoc : LocES Pt ℓ} {esM : MultiES Pt ℓ}
    {ssLoc rsLoc esL tblM tblL} {phase1 : Bool}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM esL tblM tblL)
    (gMain : Bool) (qr : (Fig8SpecDF Pt ℓ).Domain) (w : Bool) :
    calcWinEp gMain (isHonestHdrSlotBucket esLoc.h) (fun P => (esLoc.g.st P).tcur) qr w =
      calcWinEp gMain (isHonestHdrFSMultiDFBucket esM.h) (fun P => (esM.g.st P).tcur) qr w := by
  rw [funext (isHonestHdr_eq_of_cache_sync hinv.cache_sync),
      funext fun P => (hinv.vp_tcur_eq P).1.trans (hinv.vp_tcur_eq P).2.symm]

private theorem inj_healed_win_zero {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc rsLoc esLoc esM esL tblM tblL)
    {tWin : ℕ} (hheal : healedBy esLoc.g.tL 3 tWin = true)
    {we : Option ℕ} (hwe : we = none ∨ we = some tWin)
    {α : Type} (oa : OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α) (cM : ProbComp Bool) :
    LeOne (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks oa { esLoc with g := { esLoc.g with win := true } } we) cM := by
  refine exit_cLoc_zero_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks oa _ we cM (by simp) ?_
  rcases hwe with rfl | rfl
  · rfl
  · have hpl := hinv.phase2_props rfl; unfold postLeak at hpl
    cases htL : esLoc.g.tL with
    | none => rw [htL] at hpl; cases hpl
    | some cur =>
      rw [htL] at hpl hheal; simp only [healedBy, decide_eq_true_eq] at hheal
      have hlt : cur < tWin := by omega
      have hno : authLosingConditionsAvoided 3 tL tWin { esLoc.g with win := true } = false :=
        authLosing_false_of_leak_lt_tWin (hinv.tL_mem_leaks cur htL) hpl hlt
      simp [authOutBucket, _root_.CryptoGames.SM.Engine.authOut, hno]

private theorem inj_new_recv_sess {ssLoc rsLoc esLoc esM tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esM tblM tblL)
    {t0 : ℕ} {ik : Pt} (kMulti : BitVec 256)
    (ht1 : 1 ≤ t0) (hcap : !(qep + 1 < t0) = true) (hgen : inStage2BucketGen 4 tL par t0 = true)
    (htH_f : !(tL.isSome && (t0 == healEpoch tL)) = true) (hnotmem : ik ∉ esM.h.sessions t0) :
    let sIdx := q * (t0 - healEpoch tL) + (esM.h.sessions t0).length
    let hLoc' : LocHS Pt :=
      { esLoc.h with
        fTable := Function.update esLoc.h.fTable t0 ((ik, ks sIdx) :: esLoc.h.fTable t0)
        sessions := Function.update esLoc.h.sessions t0 (esLoc.h.sessions t0 ++ [ik]) }
    let hM' : MultiHS Pt :=
      { esM.h with
        fTable := Function.update esM.h.fTable t0 ((ik, kMulti) :: esM.h.fTable t0)
        sessions := Function.update esM.h.sessions t0 (esM.h.sessions t0 ++ [ik]) }
    BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc rsLoc
      { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM tblL := by
  intro sIdx hLoc' hM'
  exact
    { gsync := hinv.gsync, abort_loc := hinv.abort_loc, abort_M := hinv.abort_M
      win_false := hinv.win_false, lfWin_M := hinv.lfWin_M
      comp_unhealed := hinv.comp_unhealed, tL_mem_leaks := hinv.tL_mem_leaks
      phase1_props := fun _ => ⟨(hinv.phase1_props rfl).1, rfl, (hinv.phase1_props rfl).2.2⟩
      phase2_props := fun hp => Bool.noConfusion hp
      sess_eq := funext fun τ => by by_cases hτ : τ = t0 <;> simp [hLoc', hM', hτ, hinv.sess_eq]
      sess_nodup := fun τ => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hM'] using List.Nodup.append (hinv.sess_nodup t0) (List.nodup_singleton ik) (by simp [hnotmem])
        · simp [hM', hτ, hinv.sess_nodup τ]
      sess_zero_le := by simpa [hM', Function.update_of_ne (show (0 : ℕ) ≠ t0 by omega)] using hinv.sess_zero_le
      sess_pos_bound := fun τ hτ1 => by
        by_cases hτ : τ = t0
        · subst τ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; have := hinv.sess_pos_bound t0 ht1; omega
        · simp only [hM', Function.update_of_ne hτ]; have := hinv.sess_pos_bound τ hτ1; omega
      sess_epoch_ok := fun τ hne => by
        by_cases hτ : τ = t0
        · subst τ; exact ⟨hcap, hgen, htH_f⟩
        · simp only [hM', Function.update_of_ne hτ] at hne; exact hinv.sess_epoch_ok τ hne
      fTable_M_iff := fun τ ik' => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hM'] using lookup_cons_fTable_M_iff _ _ ik kMulti (hinv.fTable_M_iff t0) ik'
        · simp [hM', hτ, hinv.fTable_M_iff τ ik']
      fTable_loc_eq := fun τ ik' => by
        by_cases hτ : τ = t0
        · subst τ; simpa [hLoc', hM', sIdx] using lookup_cons_fTable_loc_eq _ _ ik _ ks hnotmem (hinv.fTable_loc_eq t0) ik'
        · simp [hLoc', hM', hτ, hinv.fTable_loc_eq τ ik']
      cache_sync := fun τ => by
        rcases hinv.cache_sync τ with h0 | h1 | ⟨Tc, σc, kM0, j, ht, hj, hc1, hc2, hc3, h1, h2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨Tc, σc, kM0, j, ht, ?_, hc1, hc2, hc3, h1, h2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      vp_id := hinv.vp_id, vp_tcur_eq := hinv.vp_tcur_eq, vp_γ_eq := hinv.vp_γ_eq
      vp_root_eq := hinv.vp_root_eq, vp_cka_eq := hinv.vp_cka_eq, vp_cka_cache := hinv.vp_cka_cache
      epoch_bound := fun Q => by dsimp only; have := hinv.epoch_bound Q; omega
      vS_sync := fun Q => by
        rcases hinv.vS_sync Q with h0 | h1 | ⟨τ, j, hle, hs, hp, hc1, hc2, hc3, hj, hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨τ, j, hle, hs, hp, hc1, hc2, hc3, ?_, hv1, hv2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      vR_dom := hinv.vR_dom
      vR_sync := fun Q τ => by
        rcases hinv.vR_sync Q τ with h0 | h1 | ⟨j, hp, hc1, hc2, hc3, hj, hv1, hv2⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · refine Or.inr (Or.inr ⟨j, hp, hc1, hc2, hc3, ?_, hv1, hv2⟩)
          by_cases hτ : τ = t0
          · subst hτ; simp only [hM', Function.update_self, List.length_append, List.length_singleton]; omega
          · simpa [hM', Function.update_of_ne hτ] using hj
      sess_inv := hinv.sess_inv, ss_fresh := hinv.ss_fresh, rs_fresh := hinv.rs_fresh
      book_fresh_before_send := hinv.book_fresh_before_send, trans_meta := hinv.trans_meta
      cache_empty_gt := hinv.cache_empty_gt, healed_sender_pin := hinv.healed_sender_pin
      healed_vR_pin := hinv.healed_vR_pin, healed_book_trans := hinv.healed_book_trans }

/-- Pure post-processing applied to the output of `vRecv` by both `injectE` and `deliverForgeE`. -/
private def injPostVRecv {T M E Γv Sv SSv RSv HS : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E]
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

private theorem injectE_raw_after_guards {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (habort : es.abort = false) (hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 3)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run es =
      ((_root_.CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t')) cfg P es p)) := by
  change (_root_.CryptoGames.SM.Engine.injectE hk 3 qep cfg ⟨P, c⟩).run es = _
  unfold _root_.CryptoGames.SM.Engine.injectE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard, Bool.false_eq_true, ↓reduceIte, run_liftH_eq, bind_assoc]
  congr 1; funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, _root_.CryptoGames.SM.Engine.abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases hgt : qep + 1 < t'
    · simp [hgt, StateT.run_pure, habort]
    · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [_root_.CryptoGames.SM.Engine.commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]

private theorem deliverForgeE_raw_after_guards {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ CCoins T Sig SS RS M E HS Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hk : _root_.CryptoGames.SM.Engine.Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (qep maxSkip : ℕ) (cfg : Config M) (hcommit : hk.commit = fun _ _ _ new => pure (some new))
    (P : Party) (c c' : Header T × E) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (r_rec : Record M (Header T × E)) (habort : es.abort = false) (hwin : es.g.win = false)
    (hinT : es.g.inTransit P.other c = some r_rec)
    (hg2 : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r_rec.pos || (c.1 != c'.1)) = false) :
    ((implEDFPaperBucketRaw hk 3 qep maxSkip cfg) (.inr (.inr ⟨P, c, c'⟩))).run es =
      ((_root_.CryptoGames.SM.Engine.vRecv hk es.g P (es.g.st P) c' none).run es.h >>= fun p =>
        pure (injPostVRecv (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) cfg P es p)) := by
  change (_root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE hk 3 qep cfg ⟨P, c, c'⟩).run es = _
  unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE
  simp only [StateT.run_bind, StateT.run_get, pure_bind, habort, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hinT, hg2, run_liftH_eq, bind_assoc]
  congr 1; funext ⟨o, h'⟩
  rcases o with _ | (_ | ⟨st', t', i', m'⟩)
  · simp [injPostVRecv, _root_.CryptoGames.SM.Engine.abortE, StateT.run_modify]
  · simp [injPostVRecv, StateT.run_pure, habort]
  · dsimp only [injPostVRecv]
    by_cases h1 : qep + 1 < t'
    · simp [h1, StateT.run_pure, habort]
    · by_cases h2 : t' = r_rec.pos.epoch
      · subst h2; simp only [h1, decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [_root_.CryptoGames.SM.Engine.commitE, hcommit, StateT.run_bind, StateT.run_pure, StateT.run_modify, habort]
      · simp [h2, StateT.run_pure, habort]

private theorem inj_fsRecv_inr_step {phase1 : Bool} (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (ctx : Ctx (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
      (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
    (P : Party) (t0 sIdx : ℕ) (c : Fig8C Pt)
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (hM : MultiHS Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hp1 : phase1 = true → healedBy ctx.tL 3 t0 = true ∧ ((hM.book sIdx).getD {}).sCorr = false)
    (hinv_s : ActiveSessInv C ℓ encT idOf (!((hM.book sIdx).getD {}).sCorr) (ks sIdx)
      (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    (phase1 = true ∧ ∃ sL',
      (simulateQ (pubFsImplOpt C ℓ encT idOf true)
        (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true).fsRecv
          ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblL) =
        pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL'))) ∨
    match (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) c.1 c.2 with
    | none =>
      ∃ hM' sM' sL',
        (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblM) =
          pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (phase1 = true →
          (simulateQ (pubFsImplOpt C ℓ encT idOf true)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true).fsRecv
              ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblL) =
            pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) ∧
          ((hM'.book sIdx).getD {}).sCorr = false) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = true → hM' = hM) ∧
        ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
          (ssLoc sIdx) (rsLoc sIdx) ((hM'.book sIdx).getD {}) sM' sL'
    | some (rsLoc', idxOut, pmOut) =>
      (phase1 = false ∧ healedBy ctx.tL 3 t0 = true) ∨
      ∃ hM' sM' sL',
        (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
            ctx P t0 (.inr sIdx) c.1 c.2 none).run hM)).run (fun _ => false, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
        (hM'.lfWin = hM.lfWin ∧ hM'.cache = hM.cache ∧ hM'.fTable = hM.fTable ∧ hM'.sessions = hM.sessions) ∧
        (∀ i, i ≠ sIdx → hM'.book i = hM.book i) ∧
        ((hM'.book sIdx).getD {}).fsCount = ((hM.book sIdx).getD {}).fsCount ∧
        (healedBy ctx.tL 3 t0 = false →
          ActiveSessInv C ℓ encT idOf (!((hM'.book sIdx).getD {}).sCorr) (ks sIdx)
            (ssLoc sIdx) rsLoc' ((hM'.book sIdx).getD {}) sM' sL') := by
  rcases c with ⟨hdr, idxC, ctC⟩; dsimp only
  obtain ⟨hrt, hℓ'⟩ := hrt_and_len_check ℓ hℓ
  let bk := (hM.book sIdx).getD {}
  have hfind_eq := recv_fsTrans_find_eq bk.fsTrans hdr idxC ctC
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) with
  | some mEntry =>
    right
    obtain ⟨p, hpub, hdeliv⟩ := activeSessInv_deliver C hD hrt ℓ hℓ' encT idOf hinv_s hdr (idxC, ctC) hmatch
    cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
    | none =>
      rw [hrecv] at hdeliv; obtain ⟨sM', sL', hstepM, hstepL_imp, hinv_s'⟩ := hdeliv
      have hrun (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ)
          (hstep : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
            (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
            ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some .rejected, s')) :
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM)).run (fun _ => false, tbl) =
          pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := by
        rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
        simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
        cases la <;> (
          simp only [Option.isNone, Option.isSome, Bool.false_and, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_deliver_some_run C ℓ encT idOf _ sIdx hdr idxC ctC p hpub hM tbl hstep]
          simp [Option.map, withPub, StateT.run_pure])
      refine ⟨hM, sM', sL', hrun false tblM sM' hstepM, fun h1 => ?_,
        ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s'⟩
      have hsc := (hp1 h1).2; exact ⟨hrun true tblL sL' (hstepL_imp (by rw [hsc]; rfl)), hsc⟩
    | some val =>
      rcases val with ⟨rsLoc', idxOut, pmOut⟩
      rw [hrecv] at hdeliv; obtain ⟨_, sM', sL', hstepM, _, hp_eq, hinv_s'⟩ := hdeliv
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
      let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
      right
      refine ⟨hM', sM', sL', ?_, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _,
        by simp [hM', bk', bk], fun _ => by simpa [hM', bk', bk] using hinv_s'⟩
      rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
      simp only [Option.isNone, Option.isSome, Bool.false_and, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_deliver_some_run C ℓ encT idOf false sIdx hdr idxC ctC p hpub hM tblM hstepM]
      simp [Option.map, withPub, hpm, hM', bk', bk, StateT.run_pure, StateT.run_modify]
  | none =>
    have hinj_none (la : Bool) (hM0 : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ)
        (hm0 : ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
        (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM0.book sIdx).getD {}).sCorr) = false)
        (hpub : lPubOf protoSignalCodec ctC = none) :
        (simulateQ (pubFsImplOpt C ℓ encT idOf la)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
            ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM0)).run (fun _ => false, tbl) =
        pure ((some none, hM0), (fun _ => false, tbl)) := by
      rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hm0]
      simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true, hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_inject_none_run C ℓ encT idOf la sIdx hdr idxC ctC hpub hM0 tbl]
      simp [StateT.run_pure]
    have hinj_rej (la : Bool) (hM0 : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart) (s' : SessHSt Pt ℓ)
        (hm0 : ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
        (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM0.book sIdx).getD {}).sCorr) = false)
        (hpub : lPubOf protoSignalCodec ctC = some p)
        (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
          ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some .rejected, s')) :
        (simulateQ (pubFsImplOpt C ℓ encT idOf la)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv
            ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM0)).run (fun _ => false, tbl) =
        pure ((some none, hM0), (fun _ => false, Function.update tbl sIdx s')) := by
      rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hm0]
      simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true, hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_inject_some_run C ℓ encT idOf la sIdx hdr idxC ctC p hpub hM0 tbl hstep]
      simp [Option.map, withPub, StateT.run_pure]
    have hinj_acc_f (hM0 : MultiHS Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart)
        (idxOut : ℕ) (msg : Plain ℓ) (s' : SessHSt Pt ℓ)
        (hm0 : ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none)
        (hnc : (!(healedBy ctx.tL (2 + 1) t0) && !((hM0.book sIdx).getD {}).sCorr) = false)
        (hpub : lPubOf protoSignalCodec ctC = some p)
        (hstep : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
          ((hdr, p), (idxC, ctC))).run (tbl sIdx) = pure (some (.accepted idxOut (some msg)), s')) :
        let bk0 := (hM0.book sIdx).getD {}
        let bk' := { bk0 with fsTrans := bk0.fsTrans.filter (·.1 != idxOut) }
        (simulateQ (pubFsImplOpt C ℓ encT idOf false)
          (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
            ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM0)).run (fun _ => false, tbl) =
        pure ((some (some (.inr sIdx, idxOut, (p, msg))), { hM0 with book := Function.update hM0.book sIdx (some bk') }),
          (fun _ => false, Function.update tbl sIdx s')) := by
      rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
      simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [recv_fsTrans_find_eq, hm0]
      simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true, hnc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
      rw [sim_liftFS_inject_some_run C ℓ encT idOf false sIdx hdr idxC ctC p hpub hM0 tbl hstep]
      simp [Option.map, withPub, StateT.run_pure, StateT.run_modify]
    cases hphase : phase1 with
    | true =>
      obtain ⟨hhealed, hsc_f⟩ := hp1 hphase
      have hnc : (!(healedBy ctx.tL (2 + 1) t0) && !bk.sCorr) = false := by
        change (!(healedBy ctx.tL 3 t0) && !bk.sCorr) = false; simp [hhealed]
      have hact1 : ActiveSessInv C ℓ encT idOf true (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk (tblM sIdx) (tblL sIdx) := by
        simpa [bk, hsc_f] using hinv_s
      cases hpub : lPubOf protoSignalCodec ctC with
      | none =>
        right; have hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) = none := by
          rw [lFS_receive_eq, hpub]
        rw [hrecv]
        refine ⟨hM, tblM sIdx, tblL sIdx, ?_, fun _ => ⟨?_, hsc_f⟩, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s⟩
        · simpa [Function.update_eq_self] using hinj_none false hM tblM hmatch hnc hpub
        · simpa [Function.update_eq_self] using hinj_none true hM tblL hmatch hnc hpub
      | some p =>
        rcases activeSessInv_inject_phase1 C ℓ encT idOf hact1 hdr (idxC, ctC) hmatch p hpub with
          ⟨msg, sL', _, hlt, hinjL⟩ | hres
        · left; refine ⟨rfl, sL', ?_⟩
          rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
          have hnc' : (!healedBy ctx.tL (2 + 1) t0 && !((hM.book sIdx).getD {}).sCorr) = false := hnc
          simp only [Option.isNone, Option.isSome, Bool.true_and, Bool.not_true, hnc', Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_inject_some_run C ℓ encT idOf true sIdx hdr idxC ctC p hpub hM tblL hinjL]
          simp [Option.map, withPub, bk, hsc_f, hlt, StateT.run_pure, StateT.run_modify]
        · right
          cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            rw [hrecv] at hres; obtain ⟨sM', sL', hinjM, hinjL, hact'⟩ := hres
            exact ⟨hM, sM', sL', hinj_rej false hM tblM p sM' hmatch hnc hpub hinjM,
              fun _ => ⟨hinj_rej true hM tblL p sL' hmatch hnc hpub hinjL, hsc_f⟩,
              ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, by simpa [bk, hsc_f] using hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrecv] at hres; obtain ⟨sM', sL', hinjM, _, _, hp_eq, _⟩ := hres
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
            let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
            right
            exact ⟨hM', sM', sL', by simpa [hpm, hM', bk', bk] using hinj_acc_f hM tblM p idxOut pmOut.2 sM' hmatch hnc hpub hinjM,
              ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _, by simp [hM', bk', bk],
              fun hh => by rw [hhealed] at hh; cases hh⟩
    | false =>
      right
      cases hchk : (!(healedBy ctx.tL 3 t0) && !bk.sCorr) with
      | false =>
        have hchk' : (!(healedBy ctx.tL (2 + 1) t0) && !bk.sCorr) = false := hchk
        cases hpub : lPubOf protoSignalCodec ctC with
        | none =>
          have hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) = none := by
            rw [lFS_receive_eq, hpub]
          rw [hrecv]
          exact ⟨hM, tblM sIdx, tblL sIdx, by simpa [Function.update_eq_self] using hinj_none false hM tblM hmatch hchk' hpub,
            fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hinv_s⟩
        | some p =>
          cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            obtain ⟨sM', sL', hinjM, hact'⟩ : ∃ sM' sL',
                (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
                  (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
                  ((hdr, p), (idxC, ctC))).run (tblM sIdx) = pure (some .rejected, sM') ∧
                ActiveSessInv C ℓ encT idOf (!bk.sCorr) (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) bk sM' sL' := by
              cases hsc : bk.sCorr with
              | true =>
                have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [bk, hsc] using hinv_s) hsc hdr (idxC, ctC) hmatch p hpub
                rw [hrecv] at h2; obtain ⟨sM', hm, ha⟩ := h2; exact ⟨sM', tblL sIdx, hm, by simpa [hsc] using ha⟩
              | false =>
                have h1 := activeSessInv_inject_receive_none C ℓ encT idOf (by simpa [bk, hsc] using hinv_s) hdr (idxC, ctC) hmatch p hpub hrecv
                obtain ⟨sM', sL', hm, ha⟩ := h1; exact ⟨sM', sL', hm, by simpa [hsc] using ha⟩
            exact ⟨hM, sM', sL', hinj_rej false hM tblM p sM' hmatch hchk' hpub hinjM,
              fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, rfl, fun _ => rfl, hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            cases hheal : healedBy ctx.tL 3 t0 with
            | true => exact Or.inl ⟨rfl, rfl⟩
            | false =>
              have hsc : bk.sCorr = true := by cases hs : bk.sCorr <;> simp [hheal, hs] at hchk ⊢
              have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [bk, hsc] using hinv_s) hsc hdr (idxC, ctC) hmatch p hpub
              rw [hrecv] at h2; obtain ⟨sM', hinjM, hp_eq, hact'⟩ := h2
              have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
              let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
              let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
              right
              exact ⟨hM', sM', tblL sIdx, by simpa [hpm, hM', bk', bk] using hinj_acc_f hM tblM p idxOut pmOut.2 sM' hmatch hchk' hpub hinjM,
                ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _, by simp [hM', bk', bk],
                fun _ => by simpa [hM', bk', bk, hsc] using hact'⟩
      | true =>
        have hheal_f : healedBy ctx.tL 3 t0 = false := by cases hh : healedBy ctx.tL 3 t0 <;> simp [hh] at hchk ⊢
        have hheal_f' : healedBy ctx.tL (2 + 1) t0 = false := hheal_f
        have hsc_f : bk.sCorr = false := by cases hs : bk.sCorr <;> simp [hs] at hchk ⊢
        have hinv2 := activeSessInv_to_phase2 C ℓ encT idOf (sL' := tblL sIdx) (by simpa [bk, hsc_f] using hinv_s)
        obtain ⟨sM1, hcorr, hinv1⟩ := activeSessInv_corruptSender C ℓ encT idOf hinv2
        let bk1 : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) := { bk with sCorr := true }
        let hM1 : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk1) }
        let tbl1 := Function.update tblM sIdx sM1
        have hcorr_step : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
            (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
              ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM)).run (fun _ => false, tblM) =
            (simulateQ (pubFsImplOpt C ℓ encT idOf false)
              (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).fsRecv
                ctx P t0 (.inr sIdx) hdr (idxC, ctC) none).run hM1)).run (fun _ => false, tbl1) := by
          rw [hkMultiOpt_fsRecv]; dsimp only [hooksFSMultiDFBucketPaper, pubFsImplOpt]
          simp only [StateT.run_bind, StateT.run_get, pure_bind]; rw [hfind_eq, hmatch]
          have hsc_f' : ((hM.book sIdx).getD {}).sCorr = false := hsc_f
          have hmatch' : List.find? (fun x => x.2 == (hdr, idxC, ctC)) ((hM.book sIdx).getD {}).fsTrans = none := hmatch
          simp only [Option.isNone, Option.isSome, Bool.not_true, hheal_f', hsc_f',
            Bool.not_false, Bool.and_self, ↓reduceIte, StateT.run_bind, simulateQ_bind]
          rw [sim_liftFS_corruptSender_run C ℓ encT idOf sIdx hM tblM hcorr]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, hM1, bk1, bk, tbl1]
          rw [recv_fsTrans_find_eq]
          simp only [Function.update_self, Option.getD_some, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, hmatch', Option.map_none,
            Option.getD_none, StateT.run_bind, simulateQ_bind]
        have hm1 : ((hM1.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, (idxC, ctC))) = none := by simp [hM1, bk1, hmatch]
        have hnc1 : (!(healedBy ctx.tL (2 + 1) t0) && !((hM1.book sIdx).getD {}).sCorr) = false := by simp [hM1, bk1]
        have hsc1 : ((hM1.book sIdx).getD {}).sCorr = true := by simp [hM1, bk1]
        cases hpub : lPubOf protoSignalCodec ctC with
        | none =>
          have hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) = none := by
            rw [lFS_receive_eq, hpub]
          rw [hrecv]
          refine ⟨hM1, sM1, tblL sIdx, hcorr_step.trans (hinj_none false hM1 tbl1 hm1 hnc1 hpub),
            fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _,
            by simp [hM1, bk1, bk], (fun hh => by rw [hheal_f] at hh; cases hh), by simpa [hM1, bk1, bk] using hinv1⟩
        | some p =>
          have h2 := activeSessInv_inject_phase2 C ℓ encT idOf (by simpa [hM1, bk1] using hinv1) hsc1 hdr (idxC, ctC) hm1 p hpub
          cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) hdr (idxC, ctC) with
          | none =>
            rw [hrecv] at h2; obtain ⟨sM', hinjM, hact'⟩ := h2
            have htu : Function.update tbl1 sIdx sM' = Function.update tblM sIdx sM' := Function.update_idem _ _ _
            exact ⟨hM1, sM', tblL sIdx, by simpa [htu] using hcorr_step.trans (hinj_rej false hM1 tbl1 p sM' hm1 hnc1 hpub (by simpa [tbl1] using hinjM)),
              fun hp => Bool.noConfusion hp, ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _,
              by simp [hM1, bk1, bk], (fun hh => by rw [hheal_f] at hh; cases hh), by simpa [hM1, bk1, bk] using hact'⟩
          | some val =>
            rcases val with ⟨rsLoc', idxOut, pmOut⟩
            rw [hrecv] at h2; obtain ⟨sM', hinjM, hp_eq, hact'⟩ := h2
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            let bk' : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32) := { bk with sCorr := true, fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
            let hM' : MultiHS Pt := { hM with book := Function.update hM.book sIdx (some bk') }
            have htu : Function.update tbl1 sIdx sM' = Function.update tblM sIdx sM' := Function.update_idem _ _ _
            have hbu : Function.update hM1.book sIdx (some { bk1 with fsTrans := bk1.fsTrans.filter (·.1 != idxOut) }) =
                Function.update hM.book sIdx (some bk') := by
              funext i; by_cases hi : i = sIdx <;> simp [hM1, bk1, bk', hi]
            right
            exact ⟨hM', sM', tblL sIdx,
              by simpa [hpm, htu, hbu, hM1, bk1, hM', bk'] using hcorr_step.trans (hinj_acc_f hM1 tbl1 p idxOut pmOut.2 sM' hm1 hnc1 hpub (by simpa [tbl1] using hinjM)),
              ⟨rfl, rfl, rfl, rfl⟩, fun i hi => Function.update_of_ne hi _ _, by simp [hM', bk', bk],
              fun _ => by simpa [hM', bk', bk, hM1, bk1] using hact'⟩

/-- Unified post-`vRecv` continuation after `s₁` has been computed (with `.inl rs0` or `.inr sIdx` at `c.1.1`). -/
private theorem inj_finish_after_s1 {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc1 esM1 esL0 tblM tblL} {rem1 : ℕ}
    (hinv1 : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem1 ssLoc rsLoc esLoc1 esM1 (if phase1 then esM1 else esL0) tblM tblL)
    (hrem : rem ≤ rem1) (hep_P : esLoc1.g.epoch P + (rem + 1) ≤ q)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hP_recv : P = Party.receiverOf c.1.1) (ht0_le : c.1.1 ≤ esLoc1.g.epoch P + 1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1))
    (s₁Loc : LocVP Pt) (s₁M : MultiVP Pt)
    (hid : s₁Loc.id = P ∧ s₁M.id = P)
    (htcur : s₁Loc.tcur = max (esLoc1.g.epoch P) c.1.1 ∧ s₁M.tcur = max (esLoc1.g.epoch P) c.1.1)
    (hγ : s₁Loc.γ = s₁M.γ) (hroot : s₁Loc.root = s₁M.root)
    (hcka : s₁Loc.curCkaMsg = (esLoc1.g.st P).curCkaMsg ∧ s₁M.curCkaMsg = (esM1.g.st P).curCkaMsg)
    (hvS : s₁Loc.vS = (esLoc1.g.st P).vS ∧ s₁M.vS = (esM1.g.st P).vS)
    (hvR_ne : ∀ τ, τ ≠ c.1.1 → s₁Loc.vR τ = (esLoc1.g.st P).vR τ ∧ s₁M.vR τ = (esM1.g.st P).vR τ)
    (hvR_at :
      (∃ rs0, s₁Loc.vR c.1.1 = some rs0 ∧ s₁M.vR c.1.1 = some (.inl rs0)) ∨
      (∃ j, !(qep + 1 < c.1.1) = true ∧ inStage2BucketGen 4 tL par c.1.1 = true ∧
        !(tL.isSome && (c.1.1 == healEpoch tL)) = true ∧ j < (esM1.h.sessions c.1.1).length ∧
        s₁Loc.vR c.1.1 = some (rsLoc (q * (c.1.1 - healEpoch tL) + j)) ∧
        s₁M.vR c.1.1 = some (.inr (q * (c.1.1 - healEpoch tL) + j)))) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × LocHS Pt) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc1 p
      runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool) (p : (Option (Option (MultiVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × MultiHS Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM1 p.1
      runMultiContSt mode C Dh encPt encT idOf ℓ q qep tL par la (r z.1) z.2 (weFn z.2.g.win) p.2
    let tailL := simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((match s₁Loc.vR c.1.1 with
        | none => pure (some none)
        | some v => do
          match ← (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).fsRecv esLoc1.g P c.1.1 v c.1 c.2 none with
          | none => pure none
          | some none => pure (some none)
          | some (some (v', i, m)) => pure (some (some ({ s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some v') }, c.1.1, i, m)))).run esLoc1.h)
    let tailM (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) := (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((match s₁M.vR c.1.1 with
        | none => pure (some none)
        | some v => do
          match ← (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv esM1.g P c.1.1 v c.1 c.2 none with
          | none => pure none
          | some none => pure (some none)
          | some (some (v', i, m)) => pure (some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some v') }, c.1.1, i, m)))).run esM1.h)).run (fun _ => false, tbl)
    LePhase phase1 (tailL >>= postL) (tailM false tblM >>= postM false) (tailM true tblL >>= postM true) := by
  intro postL postM tailL tailM
  have hwinM1 : esM1.g.win = false := by rw [← hinv1.gsync.win_eq]; exact hinv1.win_false
  have hL_fs : ∀ rs0, s₁Loc.vR c.1.1 = some rs0 →
      tailL = pure (match (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs0 c.1 c.2 with
        | none => some none
        | some (rs', i, m) => some (some ({ s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }, c.1.1, i, m)), esLoc1.h) := fun rs0 hv => by
    dsimp only [tailL]; rw [hv]
    simp only [hkLocOpt, hooksSlotBucketOptAt, pure_bind]
    cases (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs0 c.1 c.2 <;> simp [StateT.run_pure, simulateQ_pure]
  have hwin_eq_branch : ∀ (hM' : MultiHS Pt) (tblM' : ℕ → SessHSt Pt ℓ),
      let esLocW : LocES Pt ℓ := { esLoc1 with g := { esLoc1.g with win := true } }
      let esMW : MultiES Pt ℓ := { esM1 with g := { esM1.g with win := true }, h := hM' }
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r (some .rejected)) esLocW (weFn true))
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r (some .rejected)) esMW (weFn true) tblM')
        (tailM true tblL >>= postM true) := fun hM' tblM' =>
    lePhase_of_leOne (exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks
      (r (some .rejected)) _ _ (weFn true) tblM' (by simp) (hinv1.abort_M.trans hinv1.abort_loc.symm) rfl
      hinv1.gsync.leaks_eq.symm hinv1.gsync.corrs_eq.symm)
  rcases hvR_at with ⟨rs0, hvL, hvM⟩ | ⟨j, hcap, hbk, htH, hj_len, hvL, hvM⟩
  · have hM_fs : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        tailM la tbl = pure ((match (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs0 c.1 c.2 with
          | none => some none
          | some (rs', i, m) => some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inl rs')) }, c.1.1, i, m)), esM1.h), (fun _ => false, tbl)) := fun la tbl => by
      dsimp only [tailM]; rw [hvM]
      simp only [StateT.run_bind, simulateQ_bind]; rw [recv_sim_fsRecv_multi_inl]
      cases (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs0 c.1 c.2 <;> simp [Option.map, StateT.run_pure, simulateQ_pure]
    rw [hL_fs rs0 hvL, hM_fs false tblM, hM_fs true tblL]; simp only [pure_bind]
    cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rs0 c.1 c.2 with
    | none =>
      simp only [postL, postM, injPostVRecv, hinv1.win_false, hwinM1, hwe_f]
      have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
      cases phase1 <;> exact hIH_r
    | some val =>
      rcases val with ⟨rs', idxOut, pmOut⟩
      simp only [postL, postM, injPostVRecv]
      cases hbad : badCond c.1.1 with
      | true =>
        simp only [↓reduceIte, hinv1.win_false, hwinM1, hwe_f]
        have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
        cases phase1 <;> exact hIH_r
      | false =>
        let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
        have htriv_eq := hinv1.gsync.trivial_eq 3 pos
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases htrivL : esLoc1.g.trivial 3 pos with
        | true =>
          let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }
          let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inl rs')) }
          have hwL : ∀ st', (esLoc1.g.accept P st' pos).win = false := fun _ => hinv1.win_false
          have hwM : ∀ st', (esM1.g.accept P st' pos).win = false := fun _ => hwinM1
          simp only [pos, htrivL, ← htriv_eq, ↓reduceIte, hwL, hwM, hwe_f]
          have hacc := (hinv1.mono_rem hrem).accept_inl (stLoc' := stLoc') (stM' := stM') P pos hP_recv
            (by dsimp only [pos]; omega) hid htcur hγ hroot hcka hvS
            ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
            (fun τ hτ => ⟨(Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).1, (Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).2⟩)
          have hIH_a := hIH (some (.accepted c.1.1 idxOut (some pmOut))) ssLoc rsLoc _ _ _ tblM tblL hacc
          cases phase1 <;> exact hIH_a
        | false =>
          simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte]
          cases hinjF : (bucketAuthCfg (Msg := LibsignalMsgPublicPart × Plain ℓ) 1 tL par).injectFull c.1.1 with
          | true =>
            simp only [↓reduceIte]
            exact lePhase_of_leOne (exit_halted_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks
              (r (some .rejected)) _ _ (weFn true) tblM (by simp) (hinv1.abort_M.trans hinv1.abort_loc.symm) rfl
              hinv1.gsync.leaks_eq.symm hinv1.gsync.corrs_eq.symm)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hinv1.win_false, hwinM1, hwe_f]
            have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 esM1 _ tblM tblL (hinv1.mono_rem hrem)
            cases phase1 <;> exact hIH_r
  · let sIdx := q * (c.1.1 - healEpoch tL) + j
    have hp1_prop : phase1 = true → healedBy esM1.g.tL 3 c.1.1 = true ∧ ((esM1.h.book sIdx).getD {}).sCorr = false := fun hp1 =>
      ⟨by rw [← hinv1.gsync.tL_eq]; exact healedBy_of_inStage2BucketGen_phase1 (hinv1.phase1_props hp1).1 hbk,
       (hinv1.phase1_props hp1).2.2 sIdx⟩
    have hstep := inj_fsRecv_inr_step (mode := mode) (Dh := Dh) (encPt := encPt) (q := q) (qep := qep)
      (tL := tL) (par := par) (ks := ks) (phase1 := phase1) hD hℓ esM1.g P c.1.1 sIdx c ssLoc rsLoc esM1.h tblM tblL hp1_prop (hinv1.sess_inv sIdx)
    rcases hstep with ⟨hp1_t, sL', hlf_run⟩ | hstep
    · subst hp1_t
      have htailL : tailM true tblL = pure ((none, { esM1.h with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL')) := by
        dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hlf_run]
        simp [StateT.run_pure, simulateQ_pure]
      rw [htailL]; simp only [pure_bind, postM, injPostVRecv, hwinM1, hwe_f]
      exact exit_lfWin_leAdd mode C Dh encPt encT idOf ℓ q qep tL par _ _ (r none) _ none _ rfl rfl
    · rw [hL_fs (rsLoc sIdx) hvL]
      cases hrecv : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive (rsLoc sIdx) c.1 c.2 with
      | none =>
        rw [hrecv] at hstep
        obtain ⟨hM', sM', sL', hfsM, hfsL_imp, hhM, hbk_ne, hcnt, hheal_eq, hact'⟩ := hstep
        have htailM_f : tailM false tblM = pure ((some none, hM'), (fun _ => false, Function.update tblM sIdx sM')) := by
          dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hfsM]; simp [StateT.run_pure, simulateQ_pure]
        have hinv_rej := (hinv1.mono_rem hrem).reject_book_update sIdx hhM hbk_ne (fun hp1 => (hfsL_imp hp1).2) hcnt hact'
          (fun t1 j1 h1 h2 h3 h4 h5 heq => by
            by_cases hhe : healedBy esLoc1.g.tL 3 c.1.1 = true
            · rw [hheal_eq (by rw [← hinv1.gsync.tL_eq]; exact hhe), ← heq]; exact hinv1.book_fresh_before_send t1 j1 h1 h2 h3 h4 h5
            · have hne : t1 ≠ c.1.1 := fun h => hhe (h ▸ h5)
              exact False.elim (hne (bucketSlot_inj h2 (healEpoch_le_of_gen4 hbk) h3 (hinv1.j_lt_q hj_len) heq).1))
          (fun τ hhe hp => by
            by_cases hτ : τ = c.1.1
            · subst hτ; rw [hheal_eq (by rw [← hinv1.gsync.tL_eq]; exact hhe)]
            · exact False.elim (hinv1.pin_slot_ne (healEpoch_le_of_gen4 hbk) (hinv1.j_lt_q hj_len) hτ hp rfl))
        rw [htailM_f]; simp only [pure_bind, postL, postM, injPostVRecv, hinv1.win_false, hwinM1, hwe_f]
        cases hp : phase1 with
        | false =>
          subst hp; exact hIH (some .rejected) ssLoc rsLoc esLoc1 _ esL0 _ _ hinv_rej
        | true =>
          subst hp
          have htailM_t : tailM true tblL = pure ((some none, hM'), (fun _ => false, Function.update tblL sIdx sL')) := by
            dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [(hfsL_imp rfl).1]; simp [StateT.run_pure, simulateQ_pure]
          rw [htailM_t]; simp only [pure_bind, hwinM1, hwe_f]
          have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc1 _ _ _ _ hinv_rej
          exact hIH_r
      | some val =>
        rcases val with ⟨rs', idxOut, pmOut⟩
        rw [hrecv] at hstep
        have hbad_f : badCond c.1.1 = false := by rw [hbad_iff]; simpa using hcap
        let pos : Pos := ⟨P.other, c.1.1, idxOut⟩
        have hinjF : (bucketAuthCfg (Msg := LibsignalMsgPublicPart × Plain ℓ) 1 tL par).injectFull c.1.1 = true := by
          simpa [bucketAuthCfg] using inStage2Bucket_of_gen4 hbk
        rcases hstep with ⟨hp1_f, hhealM⟩ | ⟨hM', sM', sL', hfsM, hhM, hbk_ne, hcnt, hact_unh⟩
        · subst hp1_f
          have hhealL : healedBy esLoc1.g.tL 3 c.1.1 = true := by rw [hinv1.gsync.tL_eq]; exact hhealM
          have htrivL : esLoc1.g.trivial 3 pos = false := trivial_eq_false_of_healed hinv1.comp_unhealed hhealL
          simp only [pure_bind, postL, injPostVRecv, hbad_f, pos, htrivL, hinjF, Bool.false_eq_true, ↓reduceIte]
          exact inj_healed_win_zero hinv1 hhealL hwe_t _ _
        · have htailM_f : tailM false tblM = pure ((some (some ({ s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inr sIdx)) }, c.1.1, idxOut, pmOut)), hM'), (fun _ => false, Function.update tblM sIdx sM')) := by
            dsimp only [tailM]; rw [hvM]; simp only [StateT.run_bind, simulateQ_bind]; rw [hfsM]; simp [StateT.run_pure, simulateQ_pure]
          have htriv_eq := hinv1.gsync.trivial_eq 3 pos
          rw [htailM_f]; simp only [pure_bind, postL, postM, injPostVRecv, hbad_f, Bool.false_eq_true, ↓reduceIte]
          cases hheal : healedBy esLoc1.g.tL 3 c.1.1 with
          | true =>
            have htrivL : esLoc1.g.trivial 3 pos = false := trivial_eq_false_of_healed hinv1.comp_unhealed hheal
            simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte, hinjF]
            exact hwin_eq_branch hM' (Function.update tblM sIdx sM')
          | false =>
            have hp1_f : phase1 = false := by
              cases hp : phase1
              · rfl
              · have := (hp1_prop hp).1; rw [← hinv1.gsync.tL_eq, hheal] at this; cases this
            subst hp1_f
            cases htrivL : esLoc1.g.trivial 3 pos with
            | true =>
              let stLoc' : LocVP Pt := { s₁Loc with vR := Function.update s₁Loc.vR c.1.1 (some rs') }
              let stM' : MultiVP Pt := { s₁M with vR := Function.update s₁M.vR c.1.1 (some (.inr sIdx)) }
              have hwL : ∀ st', (esLoc1.g.accept P st' pos).win = false := fun _ => hinv1.win_false
              have hwM : ∀ st', (esM1.g.accept P st' pos).win = false := fun _ => hwinM1
              simp only [pos, htrivL, ← htriv_eq, ↓reduceIte, hwL, hwM, hwe_f]
              have hacc := (hinv1.mono_rem hrem).accept_inr (stLoc' := stLoc') (stM' := stM') P pos j hP_recv
                (by dsimp only [pos]; omega) hcap hbk htH hj_len hid htcur hγ hroot hcka hvS
                ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
                (fun τ hτ => ⟨(Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).1, (Function.update_of_ne hτ _ _).trans (hvR_ne τ hτ).2⟩)
                hhM hbk_ne (fun hp => Bool.noConfusion hp) (hact_unh (by rw [← hinv1.gsync.tL_eq]; exact hheal))
                (fun hh => by rw [hheal] at hh; cases hh)
              have hIH_a := hIH (some (.accepted c.1.1 idxOut (some pmOut))) ssLoc _ _ _ _ _ _ hacc
              exact hIH_a
            | false =>
              simp only [pos, htrivL, ← htriv_eq, Bool.false_eq_true, ↓reduceIte, hinjF]
              exact hwin_eq_branch hM' (Function.update tblM sIdx sM')

/-- Unified `vRecv` coupling for both `injectE` and `deliverForgeE` across both `phase1 = false` and `phase1 = true`. -/
private theorem inj_vRecv_step {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt) (badCond : ℕ → Bool) (weFn : Bool → Option ℕ)
    (r : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL0 tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM (if phase1 then esM else esL0) tblM tblL)
    (hwe_f : weFn false = none) (hwe_t : weFn true = none ∨ weFn true = some c.1.1)
    (hbad_iff : badCond c.1.1 = decide (qep + 1 < c.1.1)) :
    let postL (p : Option (Option (LocVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × LocHS Pt) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esLoc p
      runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r z.1) z.2 (weFn z.2.g.win)
    let postM (la : Bool) (p : (Option (Option (MultiVP Pt × ℕ × ℕ × (LibsignalMsgPublicPart × Plain ℓ))) × MultiHS Pt) × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) :=
      let z := injPostVRecv badCond (bucketAuthCfg 1 tL par) P esM p.1
      runMultiContSt mode C Dh encPt encT idOf ℓ q qep tL par la (r z.1) z.2 (weFn z.2.g.win) p.2
    LePhase phase1
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
      ((simulateQ (pubFsImplOpt C ℓ encT idOf false)
        ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
      ((simulateQ (pubFsImplOpt C ℓ encT idOf true)
        ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
  intro postL postM
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hidL : (esLoc.g.st P).id = P := (hinv.vp_id P).1
  have hidM : (esM.g.st P).id = P := (hinv.vp_id P).2
  have htcurL : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).1
  have htcurM : (esM.g.st P).tcur = esLoc.g.epoch P := (hinv.vp_tcur_eq P).2
  have hγ_eq : (esM.g.st P).γ = (esLoc.g.st P).γ := (hinv.vp_γ_eq P).symm
  have hroot_eq : (esM.g.st P).root = (esLoc.g.st P).root := (hinv.vp_root_eq P).symm
  have hep_P : esLoc.g.epoch P + (rem + 1) ≤ q := hinv.epoch_bound P
  have hpure_rej
      (hL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
          esLoc.g P (esLoc.g.st P) c none).run esLoc.h) = pure (some none, esLoc.h))
      (hM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
        ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
          esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) = pure ((some none, esM.h), (fun _ => false, tbl))) :
      LePhase phase1
        (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
            esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
        ((simulateQ (pubFsImplOpt C ℓ encT idOf false)
          ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
            esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
        ((simulateQ (pubFsImplOpt C ℓ encT idOf true)
          ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
            esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
    rw [hL, hM false tblM, hM true tblL]; simp only [pure_bind, postL, postM, injPostVRecv, hinv.win_false, hwinM, hwe_f]
    have hIH_r := hIH (some .rejected) ssLoc rsLoc esLoc esM _ tblM tblL (hinv.mono_rem (Nat.le_succ rem))
    cases phase1 <;> exact hIH_r
  by_cases hbad_ep : (P.sendsIn c.1.1 || decide (esLoc.g.epoch P + 1 < c.1.1)) = true
  · refine hpure_rej ?_ fun la tbl => ?_
    · unfold _root_.CryptoGames.SM.Engine.vRecv; simp [hidL, htcurL, hbad_ep, StateT.run_pure]
    · unfold _root_.CryptoGames.SM.Engine.vRecv; simp [hidM, htcurM, hbad_ep, StateT.run_pure]
  · have hP_ns : P.sendsIn c.1.1 = false := by cases hs : P.sendsIn c.1.1 <;> simp [hs] at hbad_ep ⊢
    have hnot_gt : ¬ (esLoc.g.epoch P + 1 < c.1.1) := by
      have : decide (esLoc.g.epoch P + 1 < c.1.1) = false := by cases hd : decide (esLoc.g.epoch P + 1 < c.1.1) <;> simp [hd, hP_ns] at hbad_ep ⊢
      exact decide_eq_false_iff_not.mp this
    have hP_recv : P = Party.receiverOf c.1.1 := (not_sendsIn_iff_receiverOf P c.1.1).mp hP_ns
    have ht0_le : c.1.1 ≤ esLoc.g.epoch P + 1 := Nat.le_of_not_lt hnot_gt
    by_cases hnew : c.1.1 = esLoc.g.epoch P + 1
    · have ht1 : 1 ≤ c.1.1 := by omega
      have hmax : max (esLoc.g.epoch P) c.1.1 = c.1.1 := Nat.max_eq_right (by omega)
      cases hc2 : c.1.2 with
      | none =>
        refine hpure_rej ?_ fun la tbl => ?_
        · unfold _root_.CryptoGames.SM.Engine.vRecv
          simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp [hnew, hc2, StateT.run_pure]
        · unfold _root_.CryptoGames.SM.Engine.vRecv
          simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp [hnew, hc2, StateT.run_pure]
      | some Tn =>
        have hvL_sr : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              esLoc.g P (esLoc.g.st P) c none).run esLoc.h) =
            (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
              (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) >>= fun p =>
              match p.1 with
              | none => pure (none, p.2)
              | some none => pure (some none, p.2)
              | some (some (γ', σ', v0)) =>
                let s₁ : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σ', vR := Function.update (esLoc.g.st P).vR c.1.1 (some v0) }
                simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                  ((match s₁.vR c.1.1 with
                    | none => pure (some none)
                    | some v => do
                      match ← (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).fsRecv esLoc.g P c.1.1 v c.1 c.2 none with
                      | none => pure none
                      | some none => pure (some none)
                      | some (some (v', i, m)) => pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run p.2)) := by
          unfold _root_.CryptoGames.SM.Engine.vRecv
          simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp only [hnew, ↓reduceIte, hc2, StateT.run_bind, simulateQ_bind]
          congr 1; funext ⟨o, h'⟩; rcases o with _ | (_ | ⟨γ', σ', v0⟩)
          · simp
          · simp
          · simp; refine bind_congr fun ⟨o, h''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
        have hvM_sr : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
            (simulateQ (pubFsImplOpt C ℓ encT idOf la)
              ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
                esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) =
            ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
              (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
              match p.1.1 with
              | none => pure ((none, p.1.2), p.2)
              | some none => pure ((some none, p.1.2), p.2)
              | some (some (γ', σ', v0)) =>
                let s₁ : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σ', vR := Function.update (esM.g.st P).vR c.1.1 (some v0) }
                (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                  ((match s₁.vR c.1.1 with
                    | none => pure (some none)
                    | some v => do
                      match ← (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv esM.g P c.1.1 v c.1 c.2 none with
                      | none => pure none
                      | some none => pure (some none)
                      | some (some (v', i, m)) => pure (some (some ({ s₁ with vR := Function.update s₁.vR c.1.1 (some v') }, c.1.1, i, m)))).run p.1.2)).run p.2) := fun la tbl => by
          unfold _root_.CryptoGames.SM.Engine.vRecv
          simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          simp only [hnew, ↓reduceIte, hc2, hγ_eq, hroot_eq, StateT.run_bind, simulateQ_bind]
          congr 1; funext ⟨⟨o, h'⟩, st'⟩; rcases o with _ | (_ | ⟨γ', σ', v0⟩)
          · simp
          · simp
          · simp; refine bind_congr fun ⟨⟨o, h''⟩, st''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
        have hmiss_branch
            (hL_miss : esLoc.h.cache c.1.1 = none ∨ ∃ Tc σc kV, Tc ≠ Tn ∧ esLoc.h.cache c.1.1 = some (Tc, σc, kV))
            (hM_miss : esM.h.cache c.1.1 = none ∨ ∃ Tc σc kV opt, Tc ≠ Tn ∧ esM.h.cache c.1.1 = some (Tc, σc, kV, opt)) :
            LePhase phase1
              (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
                  esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= postL)
              ((simulateQ (pubFsImplOpt C ℓ encT idOf false)
                ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false)
                  esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblM) >>= postM false)
              ((simulateQ (pubFsImplOpt C ℓ encT idOf true)
                ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par true)
                  esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tblL) >>= postM true) := by
          have hbk_eq : inStage2Bucket 1 tL par c.1.1 = inStage2BucketGen 4 tL par c.1.1 := rfl
          by_cases hrej_cond : (mode == some true) = true ∨ (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = false
          · have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) = pure (some none, esLoc.h) := by
              rcases hL_miss with hc | ⟨Tc, σc, kV, hne, hc⟩ <;> (
                dsimp only [hkLocOpt, hooksSlotBucketOptAt]
                simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq]
                try simp only [hne, ↓reduceIte]
                cases hm : (mode == some true) with
                | true =>
                  simp only [↓reduceIte]
                  cases hgen : inStage2BucketGen 4 tL par c.1.1 with
                  | false => simp [StateT.run_pure]
                  | true =>
                    have htH : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by simpa [beq_iff_eq] using inj_tH_check_false_of_gen4 hgen
                    simp [htH, StateT.run_pure]
                | false =>
                  have hbg : (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = false := hrej_cond.resolve_left (by simp [hm])
                  simp [hbg, StateT.run_pure])
            have hsrM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                pure ((some none, esM.h), (fun _ => false, tbl)) := fun la tbl => by
              rw [hkMultiOpt_startRecv]
              rcases hM_miss with hc | ⟨Tc, σc, kV, opt, hne, hc⟩ <;> (
                cases hm : (mode == some true) with
                | true =>
                  simp only [↓reduceIte, hooksFSMultiDFBucketPaperMode, StateT.run_bind, StateT.run_get, pure_bind, hc]
                  try simp only [hne, ↓reduceIte]
                  cases hgen : inStage2BucketGen 4 tL par c.1.1 with
                  | false => simp [StateT.run_pure]
                  | true =>
                    have htH := inj_tH_check_false_of_gen4 hgen
                    simp [htH, StateT.run_pure]
                | false =>
                  have hbg : (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = false := hrej_cond.resolve_left (by simp [hm])
                  simp only [Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc]
                  try simp only [hne, ↓reduceIte]
                  simp [hbg, StateT.run_pure])
            exact hpure_rej (by rw [hvL_sr, hsrL, pure_bind]) (fun la tbl => by rw [hvM_sr la tbl, hsrM la tbl, pure_bind])
          · push Not at hrej_cond
            have hm_f : (mode == some true) = false := Bool.eq_false_iff.mpr hrej_cond.1
            have hbg_t : (!(qep + 1 < c.1.1) && inStage2BucketGen 4 tL par c.1.1) = true := Bool.eq_true_of_not_eq_false hrej_cond.2
            have ⟨hcap, hgen⟩ := Bool.and_eq_true_iff.mp hbg_t
            have htH_beq : (tL.isSome && (c.1.1 == healEpoch tL)) = false := inj_tH_check_false_of_gen4 hgen
            have htH_dec : (tL.isSome && decide (c.1.1 = healEpoch tL)) = false := by simpa [beq_iff_eq] using htH_beq
            have htH_not : !(tL.isSome && (c.1.1 == healEpoch tL)) = true := by simp [htH_beq]
            let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
            let pr := (rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2
            cases hp : phase1 with
            | false =>
              subst hp
              have hplL : postLeak tL esLoc.g = true := hinv.phase2_props rfl
              have hplM : postLeakDFBucket tL esM.g = true := by rw [postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm]; exact hplL
              let rs0 := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver pr.2
              let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some rs0) }
              let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs0)) }
              have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                  (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                    esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                  pure (some (some (kk.1, pr.1, rs0)), esLoc.h) := by
                rcases hL_miss with hc | ⟨Tc, σc, kV, hne, hc⟩ <;> (
                  dsimp only [hkLocOpt, hooksSlotBucketOptAt, kk, pr, rs0]
                  simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq, hm_f, hcap, hgen, Bool.and_self, htH_dec, hplL, Bool.false_eq_true, ↓reduceIte]
                  try simp only [hne, ↓reduceIte]
                  simp [StateT.run_pure])
              have hsrM : (simulateQ (pubFsImplOpt C ℓ encT idOf false)
                  (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par false).startRecv
                    esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tblM) =
                  pure ((some (some (kk.1, pr.1, .inl rs0)), esM.h), (fun _ => false, tblM)) := by
                rw [hkMultiOpt_startRecv]
                rcases hM_miss with hc | ⟨Tc, σc, kV, opt, hne, hc⟩ <;> (
                  simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc, hcap, hgen, Bool.and_self, htH_beq, hplM]
                  try simp only [hne, ↓reduceIte]
                  simp [kk, pr, rs0, StateT.run_pure])
              rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM]; simp only [pure_bind]
              exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                (Or.inl ⟨rs0, Function.update_self _ _ _, Function.update_self _ _ _⟩)
            | true =>
              subst hp
              have hplL : postLeak tL esLoc.g = false := (hinv.phase1_props rfl).1
              have hplM : postLeakDFBucket tL esM.g = false := by rw [postLeakDFBucket_eq_postLeak tL esM.g esLoc.g hinv.gsync.tL_eq.symm]; exact hplL
              by_cases hmem : kk.2 ∈ esM.h.sessions c.1.1
              · let j := (esM.h.sessions c.1.1).idxOf kk.2
                let sIdx := q * (c.1.1 - healEpoch tL) + j
                have hj_len : j < (esM.h.sessions c.1.1).length := List.idxOf_lt_length_of_mem hmem
                have hj_q : j < q := hinv.j_lt_q hj_len
                have hrs_eq : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks sIdx) = rsLoc sIdx :=
                  (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hgen) hj_q (by rw [← hP_recv]; omega)).symm
                have hlkL : (esLoc.h.fTable c.1.1).lookup kk.2 = some (ks sIdx) := by
                  rw [hinv.fTable_loc_eq c.1.1 kk.2]; simp [hmem, sIdx, j]
                have hlkM_some : ((esM.h.fTable c.1.1).lookup kk.2).isSome = true := by
                  rw [hinv.fTable_M_iff c.1.1 kk.2]; simp [hmem]
                obtain ⟨kM_hit, hlkM⟩ := Option.isSome_iff_exists.mp hlkM_some
                let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
                let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
                have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                    (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                      esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                    pure (some (some (kk.1, pr.1, rsLoc sIdx)), esLoc.h) := by
                  rcases hL_miss with hc | ⟨Tc, σc, kV, hne, hc⟩ <;> (
                    dsimp only [hkLocOpt, hooksSlotBucketOptAt]
                    simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq, hm_f, hcap, hgen, Bool.and_self, htH_dec, hplL, Bool.false_eq_true, ↓reduceIte]
                    try simp only [hne, ↓reduceIte]
                    simp only [StateT.run_bind, simulateQ_bind]
                    rw [sim_lookupSlotBucketAt]; simp [kk, pr, hlkL, hrs_eq, StateT.run_pure])
                have hsrM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                    (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                      esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                    pure ((some (some (kk.1, pr.1, .inr sIdx)), esM.h), (fun _ => false, tbl)) := fun la tbl => by
                  rw [hkMultiOpt_startRecv]
                  rcases hM_miss with hc | ⟨Tc, σc, kV, opt, hne, hc⟩ <;> (
                    simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc, hcap, hgen, Bool.and_self, htH_beq, hplM]
                    try simp only [hne, ↓reduceIte]
                    simp only [StateT.run_bind, simulateQ_bind]
                    rw [sim_lookupMultiDFBucketF]
                    simp [kk, pr, hlkM, regSessMultiDFBucket, hmem, sIdx, j, StateT.run_set, StateT.run_pure])
                rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
                exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                  s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                  (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                  (Or.inr ⟨j, hcap, hgen, htH_not, hj_len, Function.update_self _ _ _, Function.update_self _ _ _⟩)
              · let j := (esM.h.sessions c.1.1).length
                let sIdx := q * (c.1.1 - healEpoch tL) + j
                have hj_q : j < q := by have := hinv.sess_pos_bound c.1.1 ht1; omega
                have hlen_eq : (esLoc.h.sessions c.1.1).length = j := by rw [congrFun hinv.sess_eq c.1.1]
                have hsIdx_lt : q * (c.1.1 - healEpoch tL) + (esLoc.h.sessions c.1.1).length < ((qep + 2) - healEpoch tL) * q := by
                  rw [hlen_eq]
                  have hge : healEpoch tL ≤ c.1.1 := healEpoch_le_of_gen4 hgen
                  have hle : c.1.1 ≤ qep + 1 := Nat.le_of_not_lt (by simpa using hcap)
                  have h1 : c.1.1 - healEpoch tL + 1 ≤ (qep + 2) - healEpoch tL := by omega
                  calc q * (c.1.1 - healEpoch tL) + j < q * (c.1.1 - healEpoch tL) + q := Nat.add_lt_add_left hj_q _
                    _ = q * (c.1.1 - healEpoch tL + 1) := by ring
                    _ ≤ q * ((qep + 2) - healEpoch tL) := Nat.mul_le_mul_left q h1
                    _ = ((qep + 2) - healEpoch tL) * q := Nat.mul_comm _ _
                have hrs_eq : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks sIdx) = rsLoc sIdx :=
                  (hinv.rs_fresh c.1.1 j ht1 (healEpoch_le_of_gen4 hgen) hj_q (by rw [← hP_recv]; omega)).symm
                have hlkL : (esLoc.h.fTable c.1.1).lookup kk.2 = none := by
                  rw [hinv.fTable_loc_eq c.1.1 kk.2]; simp [hmem]
                have hlkM : (esM.h.fTable c.1.1).lookup kk.2 = none := by
                  have := hinv.fTable_M_iff c.1.1 kk.2; simp only [hmem, decide_false] at this
                  cases hlk : (esM.h.fTable c.1.1).lookup kk.2 with | none => rfl | some _ => rw [hlk] at this; cases this
                let hLoc' : LocHS Pt :=
                  { esLoc.h with
                    fTable := Function.update esLoc.h.fTable c.1.1 ((kk.2, ks sIdx) :: esLoc.h.fTable c.1.1)
                    sessions := Function.update esLoc.h.sessions c.1.1 (esLoc.h.sessions c.1.1 ++ [kk.2]) }
                let hM' (kMulti : BitVec 256) : MultiHS Pt :=
                  { esM.h with
                    fTable := Function.update esM.h.fTable c.1.1 ((kk.2, kMulti) :: esM.h.fTable c.1.1)
                    sessions := Function.update esM.h.sessions c.1.1 (esM.h.sessions c.1.1 ++ [kk.2]) }
                let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
                let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := kk.1, root := pr.1, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
                have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                    (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                      esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esLoc.h) =
                    (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun _ => pure (some (some (kk.1, pr.1, rsLoc sIdx)), hLoc')) := by
                  rcases hL_miss with hc | ⟨Tc, σc, kV, hne, hc⟩ <;> (
                    dsimp only [hkLocOpt, hooksSlotBucketOptAt]
                    simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, hbk_eq, hm_f, hcap, hgen, Bool.and_self, htH_dec, hplL, Bool.false_eq_true, ↓reduceIte]
                    try simp only [hne, ↓reduceIte]
                    simp only [StateT.run_bind, simulateQ_bind]
                    rw [sim_lookupSlotBucketAt]; simp only [kk, pr, hlkL, hsIdx_lt, ↓reduceIte, bind_assoc, pure_bind, StateT.run_pure, simulateQ_pure]
                    rw [hlen_eq, hrs_eq])
                have hsrM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                    (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                      esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tn).run esM.h)).run (fun _ => false, tbl) =
                    (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kMulti =>
                      pure ((some (some (kk.1, pr.1, .inr sIdx)), hM' kMulti), (fun _ => false, tbl))) := fun la tbl => by
                  rw [hkMultiOpt_startRecv]
                  rcases hM_miss with hc | ⟨Tc, σc, kV, opt, hne, hc⟩ <;> (
                    simp only [hm_f, Bool.false_eq_true, ↓reduceIte, hooksFSMultiDFBucketPaper, StateT.run_bind, StateT.run_get, pure_bind, hc, hcap, hgen, Bool.and_self, htH_beq, hplM]
                    try simp only [hne, ↓reduceIte]
                    simp only [StateT.run_bind, simulateQ_bind]
                    rw [sim_lookupMultiDFBucketF]
                    simp [kk, pr, hlkM, regSessMultiDFBucket, hmem, sIdx, j, hM', StateT.run_set, StateT.run_pure])
                rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]
                simp only [bind_assoc, pure_bind]
                refine leAdd_bind ($ᵗ (BitVec 256)) fun kMulti _ => ?_
                have hinv1 := inj_new_recv_sess hinv kMulti ht1 hcap hgen htH_not hmem
                have hj_len' : j < ((hM' kMulti).sessions c.1.1).length := by simp [hM', j]
                exact inj_finish_after_s1 (esL0 := esL0) hD hℓ P c badCond weFn r hIH hinv1 (le_refl rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
                  s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
                  (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
                  (Or.inr ⟨j, hcap, hgen, htH_not, hj_len', Function.update_self _ _ _, Function.update_self _ _ _⟩)
        rcases hinv.cache_sync c.1.1 with ⟨hcL, hcM⟩ | ⟨Tc, σc, kVal, _, hcL, hcM⟩ |
            ⟨Tc, σc, kMulti, j, ht1', hj_len, hcap, hbk, htH, hcL, hcM⟩
        · exact hmiss_branch (Or.inl hcL) (Or.inl hcM)
        · by_cases hT : Tc = Tn
          · subst hT
            let γ' := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1
            let rs0 := (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver kVal
            let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esLoc.g.st P).vR c.1.1 (some rs0) }
            let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inl rs0)) }
            have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esLoc.h) =
                pure (some (some (γ', σc, rs0)), esLoc.h) := by
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 _ _ Tc σc kVal esLoc.h hcL]; simp [γ', rs0]
            have hsrM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esM.h)).run (fun _ => false, tbl) =
                pure ((some (some (γ', σc, .inl rs0)), esM.h), (fun _ => false, tbl)) := fun la tbl =>
              recv_startRecv_honest_cache_multi esM.g P c.1.1 _ _ Tc σc kVal none esM.h tbl hcM
            rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
            exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
              s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
              (Or.inl ⟨rs0, Function.update_self _ _ _, Function.update_self _ _ _⟩)
          · exact hmiss_branch (Or.inr ⟨Tc, σc, kVal, hT, hcL⟩) (Or.inr ⟨Tc, σc, kVal, none, hT, hcM⟩)
        · by_cases hT : Tc = Tn
          · subst hT
            let sIdx := q * (c.1.1 - healEpoch tL) + j
            let γ' := ((dhScheme Dh).receive (esLoc.g.st P).γ Tc).1
            let s₁Loc : LocVP Pt := { esLoc.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esLoc.g.st P).vR c.1.1 (some (rsLoc sIdx)) }
            let s₁M : MultiVP Pt := { esM.g.st P with tcur := c.1.1, γ := γ', root := σc, vR := Function.update (esM.g.st P).vR c.1.1 (some (.inr sIdx)) }
            have hrs_eq : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).initReceiver (ks sIdx) = rsLoc sIdx :=
              (hinv.rs_fresh c.1.1 j ht1' (healEpoch_le_of_gen4 hbk) (hinv.j_lt_q hj_len) (by rw [← hP_recv]; omega)).symm
            have hsrL : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
                (((hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).startRecv
                  esLoc.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esLoc.h) =
                pure (some (some (γ', σc, rsLoc sIdx)), esLoc.h) := by
              rw [recv_startRecv_honest_cache_loc esLoc.g P c.1.1 _ _ Tc σc (ks sIdx) esLoc.h hcL, hrs_eq]; simp [γ']
            have hsrM : ∀ la tbl, (simulateQ (pubFsImplOpt C ℓ encT idOf la)
                (((hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).startRecv
                  esM.g P c.1.1 (esLoc.g.st P).γ (esLoc.g.st P).root Tc).run esM.h)).run (fun _ => false, tbl) =
                pure ((some (some (γ', σc, .inr sIdx)), esM.h), (fun _ => false, tbl)) := fun la tbl =>
              recv_startRecv_honest_cache_multi esM.g P c.1.1 _ _ Tc σc kMulti (some sIdx) esM.h tbl hcM
            rw [hvL_sr, hsrL, hvM_sr false tblM, hsrM false tblM, hvM_sr true tblL, hsrM true tblL]; simp only [pure_bind]
            exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
              s₁Loc s₁M ⟨hidL, hidM⟩ ⟨hmax.symm, hmax.symm⟩ rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
              (fun τ hτ => ⟨Function.update_of_ne hτ _ _, Function.update_of_ne hτ _ _⟩)
              (Or.inr ⟨j, hcap, hbk, htH, hj_len, Function.update_self _ _ _, Function.update_self _ _ _⟩)
          · exact hmiss_branch (Or.inr ⟨Tc, σc, ks (q * (c.1.1 - healEpoch tL) + j), hT, hcL⟩)
              (Or.inr ⟨Tc, σc, kMulti, some (q * (c.1.1 - healEpoch tL) + j), hT, hcM⟩)
    · have hmax : max (esLoc.g.epoch P) c.1.1 = esLoc.g.epoch P := Nat.max_eq_left (by omega)
      have hvL_old : simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
            esLoc.g P (esLoc.g.st P) c none).run esLoc.h) =
          simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((match (esLoc.g.st P).vR c.1.1 with
              | none => pure (some none)
              | some v => do
                match ← (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks).fsRecv esLoc.g P c.1.1 v c.1 c.2 none with
                | none => pure none
                | some none => pure (some none)
                | some (some (v', i, m)) => pure (some (some ({ esLoc.g.st P with vR := Function.update (esLoc.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))).run esLoc.h) := by
        unfold _root_.CryptoGames.SM.Engine.vRecv; simp only [hidL, htcurL, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnew]
        cases hv : (esLoc.g.st P).vR c.1.1 with
        | none => simp [hv]
        | some v => simp [hv, hidL, htcurL]; refine bind_congr fun ⟨o, h''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
      have hvM_old : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
              esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) =
          (simulateQ (pubFsImplOpt C ℓ encT idOf la)
            ((match (esM.g.st P).vR c.1.1 with
              | none => pure (some none)
              | some v => do
                match ← (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la).fsRecv esM.g P c.1.1 v c.1 c.2 none with
                | none => pure none
                | some none => pure (some none)
                | some (some (v', i, m)) => pure (some (some ({ esM.g.st P with vR := Function.update (esM.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)))).run esM.h)).run (fun _ => false, tbl) := fun la tbl => by
        unfold _root_.CryptoGames.SM.Engine.vRecv; simp only [hidM, htcurM, hP_ns, hnot_gt, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnew]
        cases hv : (esM.g.st P).vR c.1.1 with
        | none => simp [hv]
        | some v => simp [hv, hidM, htcurM]; refine bind_congr fun ⟨⟨o, h''⟩, st''⟩ => ?_; rcases o with _ | (_ | ⟨v', i, m⟩) <;> congr!
      rcases hinv.vR_sync P c.1.1 with ⟨hvL, hvM⟩ | ⟨rs0, hvL, hvM⟩ | ⟨j, _, hcap, hbk, htH, hj_len, hvL, hvM⟩
      · exact hpure_rej (by rw [hvL_old, hvL]; simp [StateT.run_pure]) (fun la tbl => by rw [hvM_old la tbl, hvM]; simp [StateT.run_pure])
      · rw [hvL_old, hvM_old false tblM, hvM_old true tblL]
        exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
          (esLoc.g.st P) (esM.g.st P) ⟨hidL, hidM⟩ ⟨by rw [htcurL, hmax], by rw [htcurM, hmax]⟩
          hγ_eq.symm hroot_eq.symm ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) (Or.inl ⟨rs0, hvL, hvM⟩)
      · rw [hvL_old, hvM_old false tblM, hvM_old true tblL]
        exact inj_finish_after_s1 hD hℓ P c badCond weFn r hIH hinv (Nat.le_succ rem) hep_P hwe_f hwe_t hP_recv ht0_le hbad_iff
          (esLoc.g.st P) (esM.g.st P) ⟨hidL, hidM⟩ ⟨by rw [htcurL, hmax], by rw [htcurM, hmax]⟩
          hγ_eq.symm hroot_eq.symm ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (fun _ _ => ⟨rfl, rfl⟩) (Or.inr ⟨j, hcap, hbk, htH, hj_len, hvL, hvM⟩)

private theorem step_inject_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inl (.inl (.inr ⟨P, c⟩))) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inl (.inl (.inr ⟨P, c⟩))
    LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hsafe_eq : esLoc.g.safeInj 3 = esM.g.safeInj 3 := by
    unfold GameState.safeInj; simp [hinv.gsync.epoch_eq, hinv.gsync.tL_eq]
  have hinT_eq : esLoc.g.inTransit P.other c = esM.g.inTransit P.other c := by
    unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
  have hg_eq : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) =
      (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) := by
    rw [hinv.abort_loc, hinv.abort_M, hinv.win_false, hwinM, hinT_eq, hsafe_eq]
  cases hg : (esLoc.abort || esLoc.g.win || (esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj 3)) with
  | true =>
    have hgM : (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = true := hg_eq ▸ hg
    have hmono : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
      cases phase1; · exact hinv.mono_rem (Nat.le_succ rem)
      · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold _root_.CryptoGames.SM.Engine.injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hg, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold _root_.CryptoGames.SM.Engine.injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hgM, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold _root_.CryptoGames.SM.Engine.injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hgM, ↓reduceIte, StateT.run_pure, simulateQ_pure])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | false =>
    have hgM : (esM.abort || esM.g.win || (esM.g.inTransit P.other c).isSome || !(esM.g.safeInj 3)) = false := hg_eq ▸ hg
    have hwe_sync := inj_calcWinEp_sync hinv (mode != some false) qr
    let weFn := calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr
    have hwe_t : weFn true = none ∨ weFn true = some c.1.1 := by
      dsimp only [weFn, calcWinEp, qr]; cases (mode != some false)
      · by_cases h : (decide (c.1.1 = (esLoc.g.st P).tcur + 1) && !isHonestHdrSlotBucket esLoc.h c.1) = true <;> simp [h]
      · right; rfl
    have hinv' : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
      cases phase1; · exact hinv
      · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv
    have hstep := inj_vRecv_step (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
      (ℓ := ℓ) (q := q) (qep := qep) (rem := rem) (tL := tL) (par := par) (ks := ks) (esL0 := esL)
      hD hℓ P c (fun t' => decide (qep + 1 < t')) weFn r hIH hinv' rfl hwe_t rfl
    have hLoc_rw : runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
        (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
          ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
            esLoc.g P (esLoc.g.st P) c none).run esLoc.h) >>= fun p =>
          let z := injPostVRecv (fun t' => decide (qep + 1 < t')) (bucketAuthCfg 1 tL par) P esLoc p
          runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r z.1) z.2 (weFn z.2.g.win)) := by
      rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false]
      rw [injectE_raw_after_guards _ qep maxForwardJumps _ rfl P c esLoc hinv.abort_loc hg]
      simp [simulateQ_bind, weFn]
    have hMulti_rw : ∀ la tbl, runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tbl =
        ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
          ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
            esM.g P (esM.g.st P) c none).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
          let z := injPostVRecv (fun t' => decide (qep + 1 < t')) (bucketAuthCfg 1 tL par) P esM p.1
          runMultiContSt mode C Dh encPt encT idOf ℓ q qep tL par la (r z.1) z.2 (weFn z.2.g.win) p.2) := fun la tbl => by
      rw [runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tbl hwinM]
      rw [injectE_raw_after_guards _ qep maxForwardJumps _ (by funext _ _ _ _; rw [hkMultiOpt_commit]) P c esM hinv.abort_M hgM]
      rw [simulateQ_bind, StateT.run_bind, bind_assoc]
      congr 1; funext p
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, ← hwe_sync, weFn]
    cases hp : phase1 with
    | false =>
      rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢
      rw [hLoc_rw, hMulti_rw false tblM]; exact hstep
    | true =>
      have hesL : esL = esM := hesL_eq hp; subst esL; rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢
      rw [hLoc_rw, hMulti_rw false tblM, hMulti_rw true tblL]; exact hstep

private theorem step_deliverForge_v {phase1 : Bool} {α : Type}
    (hD : ∀ k x, C.D k (C.E k x) = x) (hℓ : ℓ < 10 ^ 6)
    (P : Party) (c c' : Fig8C Pt)
    (r : (Fig8SpecDF Pt ℓ).Range (.inr ⟨P, c, c'⟩) → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LePhase phase1
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    {ssLoc rsLoc esLoc esM esL tblM tblL}
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    let qr : (Fig8SpecDF Pt ℓ).Domain := .inr ⟨P, c, c'⟩
    LePhase phase1
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  intro qr
  have hwinM : esM.g.win = false := by rw [← hinv.gsync.win_eq]; exact hinv.win_false
  have hesL_eq : phase1 = true → esL = esM := fun h => (hinv.phase1_props h).2.1
  have hmono : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 rem ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
    cases phase1; · exact hinv.mono_rem (Nat.le_succ rem)
    · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv.mono_rem (Nat.le_succ rem)
  have hinT_eq : esLoc.g.inTransit P.other c = esM.g.inTransit P.other c := by unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
  cases hinT : esLoc.g.inTransit P.other c with
  | none =>
    have hinM : esM.g.inTransit P.other c = none := hinT_eq ▸ hinT
    exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
      hinv.win_false hwinM hinv.win_false hwinM
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp [hinv.abort_loc, hinv.win_false, hinT])
      (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp [hinv.abort_M, hwinM, hinM])
      (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp [hinv.abort_M, hwinM, hinM])
      (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
  | some r_rec =>
    obtain ⟨hinM, _, _, _, hr_ep, _, _, _⟩ := recv_inTransit_some_props hinv.gsync hinv.trans_meta hinT
    have hinT'_eq : esLoc.g.inTransit P.other c' = esM.g.inTransit P.other c' := by unfold GameState.inTransit; rw [hinv.gsync.trans_eq]
    have hg2_eq : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) =
        ((esM.g.inTransit P.other c').isSome || esM.g.comp.contains r_rec.pos || (c.1 != c'.1)) := by
      rw [hinT'_eq, hinv.gsync.comp_eq]
    cases hg2 : ((esLoc.g.inTransit P.other c').isSome || esLoc.g.comp.contains r_rec.pos || (c.1 != c'.1)) with
    | true =>
      have hg2M := hg2_eq ▸ hg2
      exact lePhase_of_pure_step qr r none esLoc esLoc esM esM esL tblM tblM tblL tblL hesL_eq
        hinv.win_false hwinM hinv.win_false hwinM
        (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_loc, hinv.win_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinT, hg2, StateT.run_pure, simulateQ_pure])
        (by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinM, hg2M, StateT.run_pure, simulateQ_pure])
        (fun _ => by simp only [qr, implEDFPaperBucketRaw, QueryImpl.add_apply_inr]; unfold _root_.CryptoGames.SM.Construction.DeliverForge.deliverForgeE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinv.abort_M, hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hinM, hg2M, StateT.run_pure, simulateQ_pure])
        (hIH none ssLoc rsLoc esLoc esM _ tblM tblL hmono)
    | false =>
      have hg2M := hg2_eq ▸ hg2
      have hhdr_eq : c.1 = c'.1 := by
        have hne : (c.1 != c'.1) = false := (Bool.or_eq_false_iff.mp hg2).2
        simpa [bne_eq_false_iff_eq] using hne
      have hbad_iff : (decide (qep + 1 < c'.1.1) || (c'.1.1 != r_rec.pos.epoch)) = decide (qep + 1 < c'.1.1) := by
        rw [← hhdr_eq, hr_ep]; simp
      have hwe_sync := inj_calcWinEp_sync hinv (mode != some false) qr
      let weFn := calcWinEp (mode != some false) (isHonestHdrSlotBucket esLoc.h) (fun Q => (esLoc.g.st Q).tcur) qr
      have hwe_t : weFn true = none ∨ weFn true = some c'.1.1 := by
        dsimp only [weFn, calcWinEp, qr]; cases (mode != some false) <;> simp [_root_.CryptoGames.SM.Construction.DeliverForge.dfQueryTargetEpoch]
      have hinv' : BucketSimInv C ℓ encT idOf q qep tL par ks phase1 (rem + 1) ssLoc rsLoc esLoc esM (if phase1 then esM else esL) tblM tblL := by
        cases phase1; · exact hinv
        · simpa only [↓reduceIte, ← hesL_eq rfl] using hinv
      have hstep := inj_vRecv_step (mode := mode) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
        (ℓ := ℓ) (q := q) (qep := qep) (rem := rem) (tL := tL) (par := par) (ks := ks) (esL0 := esL)
        hD hℓ P c' (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) weFn r hIH hinv' rfl hwe_t hbad_iff
      have hLoc_rw : runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none =
          (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
            ((_root_.CryptoGames.SM.Engine.vRecv (hkLocOpt mode C Dh encPt encT idOf ℓ q qep tL par ks)
              esLoc.g P (esLoc.g.st P) c' none).run esLoc.h) >>= fun p =>
            let z := injPostVRecv (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) (bucketAuthCfg 1 tL par) P esLoc p
            runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r z.1) z.2 (weFn z.2.g.win)) := by
        rw [runLocCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esLoc hinv.win_false]
        rw [deliverForgeE_raw_after_guards _ qep maxForwardJumps _ rfl P c c' esLoc r_rec hinv.abort_loc hinv.win_false hinT hg2]
        simp [simulateQ_bind, weFn]
      have hMulti_rw : ∀ la tbl, runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par la
          (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tbl =
          ((simulateQ (pubFsImplOpt C ℓ encT idOf la)
            ((_root_.CryptoGames.SM.Engine.vRecv (hkMultiOpt mode C Dh encPt encT idOf ℓ q qep tL par la)
              esM.g P (esM.g.st P) c' none).run esM.h)).run (fun _ => false, tbl) >>= fun p =>
            let z := injPostVRecv (fun t' => decide (qep + 1 < t') || (t' != r_rec.pos.epoch)) (bucketAuthCfg 1 tL par) P esM p.1
            runMultiContSt mode C Dh encPt encT idOf ℓ q qep tL par la (r z.1) z.2 (weFn z.2.g.win) p.2) := fun la tbl => by
        rw [runMultiCont_inr_eq _ _ _ _ _ _ _ _ _ _ _ _ qr r esM tbl hwinM]
        rw [deliverForgeE_raw_after_guards _ qep maxForwardJumps _ (by funext _ _ _ _; rw [hkMultiOpt_commit]) P c c' esM r_rec hinv.abort_M hwinM hinM hg2M]
        rw [simulateQ_bind, StateT.run_bind, bind_assoc]
        refine bind_congr fun p => ?_
        simp only [simulateQ_pure, StateT.run_pure, pure_bind, ← hwe_sync, weFn]
      cases hp : phase1 with
      | false =>
        rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢
        rw [hLoc_rw, hMulti_rw false tblM]; exact hstep
      | true =>
        have hesL : esL = esM := hesL_eq hp; subst esL; rw [hp] at hstep; dsimp only [LePhase] at hstep ⊢
        rw [hLoc_rw, hMulti_rw false tblM, hMulti_rw true tblL]; exact hstep

end PerKeyInject

private theorem step2_dispatch {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (hℓ : ℓ < 10 ^ 6) (_hq_pos : 0 < q)
    (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (rem : ℕ) (qr : (Fig8SpecDF Pt ℓ).Domain)
    (hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
    {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks false (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    LeOne
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM) := by
  rcases qr with ((((⟨P, m, r₀⟩ | ⟨P, m₀, m₁, r₀⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · have hshort : m.1.shortB = true :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB
        (by simpa [badSendMsgDF] using hbad)
    exact step2_transmit mode C Dh encPt encT idOf ℓ q qep rem hℓ tL par ks P m r₀ hshort r hIH2
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step2_chall mode C Dh encPt encT idOf ℓ q qep rem tL par ks P m₀ m₁ r₀ r hIH2
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step_deliver_v hD hℓ P c r hIH2 hinv
  · exact step_inject_v hD hℓ P c r hIH2 hinv
  · exact step2_corr mode C Dh encPt encT idOf ℓ q qep rem tL par ks P r hIH2
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step_deliverForge_v hD hℓ P c c' r hIH2 hinv

private theorem step1_dispatch {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey)
    (ℓ q qep : ℕ) (hℓ : ℓ < 10 ^ 6) (_hq_pos : 0 < q)
    (tL : Option ℕ) (par : Bool) (ks : ℕ → BitVec 256)
    (rem : ℕ) (qr : (Fig8SpecDF Pt ℓ).Domain)
    (hbad : badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (.inr qr) = false)
    {α : Type}
    (r : (Fig8SpecDF Pt ℓ).Range qr → OracleComp (unifSpec + Fig8SpecDF Pt ℓ) α)
    (hIH1 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks true rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeAdd
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM')
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true (r u) esL' none tblL'))
    (hIH2 : ∀ u ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL',
      BucketSimInv C ℓ encT idOf q qep tL par ks false rem ssLoc' rsLoc' esLoc' esM' esL' tblM' tblL' →
      LeOne
        (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks (r u) esLoc' none)
        (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false (r u) esM' none tblM'))
    (hq_r : ∀ u, MakesAtMostQueriesDF (r u) rem)
    (ssLoc : ℕ → RatchetSenderState (BitVec 256))
    (rsLoc : ℕ → RatchetReceiverState (BitVec 256) (BitVec 256))
    (esLoc : LocES Pt ℓ) (esM esL : MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : BucketSimInv C ℓ encT idOf q qep tL par ks true (rem + 1) ssLoc rsLoc esLoc esM esL tblM tblL) :
    LeAdd
      (runLocCont mode C Dh encPt encT idOf ℓ q qep tL par ks
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esLoc none)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par false
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esM none tblM)
      (runMultiCont mode C Dh encPt encT idOf ℓ q qep tL par true
        (liftM (OracleSpec.query (spec := unifSpec + Fig8SpecDF Pt ℓ) (.inr qr)) >>= r) esL none tblL) := by
  rcases qr with ((((⟨P, m, r₀⟩ | ⟨P, m₀, m₁, r₀⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · have hshort : m.1.shortB = true :=
      Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB
        (by simpa [badSendMsgDF] using hbad)
    exact step1_transmit mode C Dh encPt encT idOf ℓ q qep rem hℓ tL par ks P m r₀ hshort r hIH1 hIH2
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step1_chall mode C Dh encPt encT idOf ℓ q qep rem tL par ks P m₀ m₁ r₀ r hIH1
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step_deliver_v hD hℓ P c r hIH1 hinv
  · exact step_inject_v hD hℓ P c r hIH1 hinv
  · exact step1_corr mode C Dh encPt encT idOf ℓ q qep rem tL par ks P r hIH1 hIH2
      ssLoc rsLoc esLoc esM esL tblM tblL hinv
  · exact step_deliverForge_v hD hℓ P c c' r hIH1 hinv

private theorem localSlotBucketOptAt_perKey_coupling
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (mode : Option Bool) (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (hq_pos : 0 < q) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : w7SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let M_sess := ((qep + 2) - healEpoch tL) * q
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    LeAdd
      (localSlotBucketOptAt mode q M_sess ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf false)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep false tL par A)).run
        (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pubFsImplOpt C ℓ encT idOf true)
        (redFSAuthDFPaperMultiBucketOpt mode (q + 1) (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 4 qep true tL par A)).run
        (fun _ => false, tbl0)) := by
  exact init_coupled_leAdd mode C Dh encPt encT idOf lam ℓ q qep hq_pos tL par ks bs A
    (fun ssLoc rsLoc esLoc esM esL tblM tblL hinv =>
      phase1_opt_leAdd mode C Dh encPt encT idOf ℓ q qep tL par ks
        (fun oa rem hq_oa hsh_oa =>
          phase2_opt_leOne mode C Dh encPt encT idOf ℓ q qep tL par ks
            (step2_dispatch mode C Dh hD encPt encT hinj hdum idOf ℓ q qep hℓ hq_pos tL par ks)
            oa rem hq_oa hsh_oa)
        (step1_dispatch mode C Dh hD encPt encT hinj hdum idOf ℓ q qep hℓ hq_pos tL par ks)
        A q hq hsh ssLoc rsLoc esLoc esM esL tblM tblL hinv)

end PerKeyCoupling

end W7PerKeyCoupling

/-- Sub-lemma 3 (Per-`(ks, bs)` `LeAdd` simulation coupling for `Raw`): Couples
`localSlotBucketOptAt none q M ks` (`M = ((qep + 2) - healEpoch tL) * q`, `0 < q`) to the
`la = false` + `la = true` `pubFsMultiImpl` executions of `redFSAuthDFPaperMultiBucket`. -/
private theorem localSlotBucketRaw_leAdd_pubFs
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (hq_pos : 0 < q) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let cka0 := dhScheme Dh
    let prng0 := rootPRNG C.F encPt
    let fs0 := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let M := ((qep + 2) - healEpoch tL) * q
    let impl := fun la => fsImpl (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    LeAdd
      (localSlotBucketOptAt none q M ks cka0 prng0 fs0 lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl false))
        (redFSAuthDFPaperMultiBucket (q + 1) cka0 prng0 fs0 lam 1 4 qep false tL par A)).run
        ((fun _ => false), tbl0))
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl true))
        (redFSAuthDFPaperMultiBucket (q + 1) cka0 prng0 fs0 lam 1 4 qep true tL par A)).run
        ((fun _ => false), tbl0)) :=
  localSlotBucketOptAt_perKey_coupling none C Dh hD encPt encT hinj hdum idOf lam hℓ
    q qep hq_pos tL par ks bs A hq hsh

/-- Sub-lemma 4 (Per-`(ks, bs)` `LeAdd` simulation coupling for `Mode`): Couples
`localSlotBucketOptAt (some gMain) q M ks` (`M = ((qep + 2) - healEpoch tL) * q`, `0 < q`) to the
`la = false` + `la = true` `pubFsMultiImpl` executions of `redFSAuthDFPaperMultiBucketMode`. -/
private theorem localSlotBucketMode_leAdd_pubFs
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q qep : ℕ) (hq_pos : 0 < q) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let cka0 := dhScheme Dh
    let prng0 := rootPRNG C.F encPt
    let fs0 := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let M := ((qep + 2) - healEpoch tL) * q
    let impl := fun la => fsImpl (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    LeAdd
      (localSlotBucketOptAt (some gMain) q M ks cka0 prng0 fs0 lam qep tL par A)
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl false))
        (redFSAuthDFPaperMultiBucketMode (q + 1) cka0 prng0 fs0 lam 1 4 qep gMain false tL par A)).run
        ((fun _ => false), tbl0))
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl true))
        (redFSAuthDFPaperMultiBucketMode (q + 1) cka0 prng0 fs0 lam 1 4 qep gMain true tL par A)).run
        ((fun _ => false), tbl0)) :=
  localSlotBucketOptAt_perKey_coupling (some gMain) C Dh hD encPt encT hinj hdum idOf lam hℓ
    q qep hq_pos tL par ks bs A hq hsh

/-! ### Glue Theorems (`localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split` & `Mode`) -/

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketRaw_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketRaw_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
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
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  by_cases hq0 : q = 0
  · subst hq0
    have hzero := localAuthDFPaperBucketOpt_eq_zero_of_q_zero none
      (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A hq
    dsimp only [localAuthDFPaperBucketOpt] at hzero
    rw [hzero]
    simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    let M := ((qep + 2) - healEpoch tL) * q
    refine le_multiSessRealWinProb_of_perKey_local C ℓ encT idOf Adv
      (localAuthDFPaperBucketRaw (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A)
      (fun ks => localSlotBucketOptAt none q M ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      M (0 : BitVec 256)
      (localAuthBucketOpt_le_sampleVec (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 q M qep hq_pos none tL par A hq)
      (fun la => multiSessPubToAD_offRange protoSignalCodec _ M
        (redFSAuthDFPaperMultiBucket_offRange_raw ℓ Pt C Dh encPt encT idOf lam q qep tL par la A hq))
      (fun ks bs => ?_)
    dsimp only [Adv]
    rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
      simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
    exact localSlotBucketRaw_leAdd_pubFs C Dh hD encPt encT hinj hdum idOf lam hℓ
      q qep hq_pos tL par ks bs A hq hsh

/-- Glue theorem for `SessionAuthMultiReal.localAuthDFPaperBucketMode_le_multiSessRealWinProb`
(`SessionAuthMultiRealBucket.lean`). -/
theorem localAuthDFPaperBucketMode_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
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
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  by_cases hq0 : q = 0
  · subst hq0
    have hzero := localAuthDFPaperBucketOpt_eq_zero_of_q_zero (some gMain)
      (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep tL par A hq
    dsimp only [localAuthDFPaperBucketOpt] at hzero
    rw [hzero]
    simp
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    let M := ((qep + 2) - healEpoch tL) * q
    refine le_multiSessRealWinProb_of_perKey_local C ℓ encT idOf Adv
      (localAuthDFPaperBucketMode (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 1 qep gMain tL par A)
      (fun ks => localSlotBucketOptAt (some gMain) q M ks (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam qep tL par A)
      M (0 : BitVec 256)
      (localAuthBucketOpt_le_sampleVec (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 q M qep hq_pos (some gMain) tL par A hq)
      (fun la => multiSessPubToAD_offRange protoSignalCodec _ M
        (redFSAuthDFPaperMultiBucketMode_offRange ℓ Pt C Dh encPt encT idOf lam q qep hq_pos gMain tL par la A hq))
      (fun ks bs => ?_)
    dsimp only [Adv]
    rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
      simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
    exact localSlotBucketMode_leAdd_pubFs C Dh hD encPt encT hinj hdum idOf lam hℓ
      q qep hq_pos gMain tL par ks bs A hq hsh

end

end Computational.Proofs.E2E.SessionAuthMultiRealBucketSplit
