/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperBucketPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthLazy -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMultiBucketInactive
import Computational.Proofs.E2E.SessionAuthHooksPot
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.GameHop.StateSim
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.E2E.SessionAuthMultiDec
import Computational.Proofs.E2E.SessionAuthMultiShort
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.FSAEADRed
/-! # Stage-2 Multi-Session Paper `DeliverForge` Hop-3 (`FSMultiSpec`) Bucket Bridges (`[B7]` × `[B8]`) -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
public section
open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM (authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (Header Mode healEpoch sampleT inStage2BucketGen redFSAuthDFPaperMulti redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketMode PartyState)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF MakesAtMostQueriesDF authOutBucket authOutBucketPaper bucketAuthCfg engRunDFPaperBucket hooksLocalBucket initLocalBucket localAuthDFPaperBucket localAuthDFShiftedDir2Paper localAuthDFShiftedPaper)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS lIdeal lAeadR lChainPRG LibsignalCiphertextWithSalt32)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (badSendMsgDF SendMsgsOkDF GuardedSMDFShort)
open _root_.CryptoGames.FSAEAD (encBadMsg)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsAuthCompBoundWith fsCostedRedsInst macForgeryTerm)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit sessLift multiSessSpec sessOffRange onSess onAnySess isQueryBoundP_query_bind_pure_zero')
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsInit fsImpl fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (fsInjQ isQueryBoundP_bind_zero_left)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (GuardedMultiInjectShort fsOutsideClass onAnySess_fsOutsideClass_inr_spec)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange multiSessPubToAD_decBound multiSessPubToAD_shortAD multiSessPubToAD_oneADClass multiSessPubToAD_guardedShort)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessFsAdv multiSessPubToAD TwoModeMultiSessBounds RouterAdvCompat)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb multiSessEndWinProb multiSess_two_modes_le_sum_fsAuthCompBoundWith_min sum_range_mul_mod_div)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMultiGen redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedDir2PaperMulti)
private theorem two_mul_evalDist_unif_bool_bind_aux (f : Bool → ProbComp Bool) :
    2 * 𝒟[($ᵗ Bool : ProbComp Bool) >>= f] {true} = 𝒟[f true] {true} + 𝒟[f false] {true} := by
  have hfg : (($ᵗ Bool : ProbComp Bool) >>= f) =
      (do let sel ← ($ᵗ Bool : ProbComp Bool); if sel then f true else f false) := by
    congr 1; ext b; cases b <;> rfl
  rw [hfg, Computational.Proofs.GameHop.Rnd.evalDist_uniformBool_ite_true]
  exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
private theorem simulateQ_sessLift_sampleT_run_eq_aux {ι σ : Type} {G : OracleSpec.{0, 0} ι}
    (sub : QueryImpl G (StateT σ ProbComp)) {α : Type} [SampleableType α] (st : ℕ → σ) :
    (simulateQ (sessLift sub) (sampleT (tspec := multiSessSpec G) α)).run st =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  unfold sampleT; induction ($ᵗ α : ProbComp α) using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind n k ih =>
    change (simulateQ (sessLift sub) ((query (spec := unifSpec + multiSessSpec G) (.inl n)) >>= fun u =>
        liftComp (k u) (unifSpec + multiSessSpec G))).run st = ((query (spec := unifSpec) n >>= k) >>= fun a => pure (a, st))
    rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query]; simp only [sessLift, bind_assoc]
    exact congrArg (query (spec := unifSpec) n >>= ·) (funext fun u => ih u st)
private theorem sampleT_bind_isQueryBoundP_aux {ι : Type} {G : OracleSpec.{0, 0} ι} {α β : Type} [SampleableType α]
    (Pbad : (unifSpec + G).Domain → Prop) [DecidablePred Pbad] (hInl : ∀ n, ¬ Pbad (.inl n))
    {k : ℕ} (f : α → OracleComp (unifSpec + G) β) (hf : ∀ a, (f a).IsQueryBoundP Pbad k) :
    (sampleT (tspec := G) α >>= f).IsQueryBoundP Pbad k := by
  refine isQueryBoundP_bind_zero_left ?_ hf; unfold sampleT
  exact IsQueryBoundP.liftComp_subSpec (p := fun _ => False) (fun n => ⟨False.elim, fun h => hInl n h⟩)
    (Computational.Proofs.GameHop.StateSim.isQueryBoundP_false ($ᵗ α : ProbComp α) 0)
private theorem sampleT_guardedMultiInjectShort_bind_aux {Pt : Type} {ℓ : ℕ} {α : Type} [SampleableType α]
    (f : α → MultiSessFsAdv Pt ℓ) (hf : ∀ a, GuardedMultiInjectShort (f a)) :
    GuardedMultiInjectShort (sampleT α >>= f) := by
  unfold GuardedMultiInjectShort sampleT
  exact (CryptoGames.GuardedSafe.GuardedSafePost.liftComp_unif
    (tspec := multiSessSpec (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32))
    (fun _ => False.elim) ($ᵗ α : ProbComp α)).bind fun a _ => hf a
section BucketTwoModeHelpers
open _root_.CryptoGames.FSAEAD (encBadMsg queryADOutsideClass)
open _root_.CryptoGames.SM.Construction (PartyState FSMultiSpec)
@[reducible] private def badBucketQuery {SS RS T M E : Type} (q qep : ℕ) (tL : Option ℕ) (okM : M → Bool) :
    (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool
  | .inl _ => false
  | .inr ⟨sIdx, q₀⟩ => decide (((qep + 2) - healEpoch tL) * q ≤ sIdx) ||
    encBadMsg (SS := SS) (RS := RS) okM (.inr q₀) ||
    queryADOutsideClass (SS := SS) (RS := RS) (fun h : Header T => h.1)
      (healEpoch tL + sIdx / q) (.inr q₀)
private theorem badBucketQuery_predSafe {SS RS T M E : Type} (q Δbucket qep : ℕ) (tL : Option ℕ)
    (par : Bool) (okM : M → Bool) :
    BucketPredSafe q Δbucket qep tL par okM (badBucketQuery (SS := SS) (RS := RS) (T := T) (M := M) (E := E) q qep tL okM) where
  inl_false _ := rfl
  corrupt_false sIdx _ hS := by
    simp [badBucketQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass]
  transmit_false sIdx hdr m hS hm := by
    simp [badBucketQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hm, hS.2.1]
  challenge_false sIdx hdr m₀ m₁ hS hm0 hm1 := by
    simp [badBucketQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hm0, hm1, hS.2.1]
  deliver_false sIdx hdr e hS := by
    simp [badBucketQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hS.2.1]
  inject_false sIdx hdr e hS := by
    simp [badBucketQuery, Nat.not_le_of_gt hS.1, encBadMsg, queryADOutsideClass, hS.2.1]
private theorem redFSAuthDFPaperMultiBucket_badBucketQuery_zero {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) {okB okM : M → Bool} (hok : ∀ m, okB m = true → okM m = true)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okB A) :
    (redFSAuthDFPaperMultiBucket (q + 1) cka prng fs lam Δcka Δbucket qep la tL par A).IsQueryBoundP
      (fun x => badBucketQuery q qep tL okM x = true) 0 :=
  redFSAuthDFPaperMultiBucket_zeroPost_gen cka prng fs lam
    (Bad := badSendMsgDF (St := PartyState Γ T RSt SS RS) (Coins := CCoins) (C := Header T × E) okB)
    (fun _ m _ hnb => hok m (by simpa [badSendMsgDF] using hnb))
    (badBucketQuery_predSafe q Δbucket qep tL par okM) hΔb A hq hsh
private theorem redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) {okB okM : M → Bool} (hok : ∀ m, okB m = true → okM m = true)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF okB A) :
    (redFSAuthDFPaperMultiBucketMode (q + 1) cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => badBucketQuery q qep tL okM x = true) 0 :=
  redFSAuthDFPaperMultiBucketMode_zeroPost_gen cka prng fs lam
    (Bad := badSendMsgDF (St := PartyState Γ T RSt SS RS) (Coins := CCoins) (C := Header T × E) okB)
    (fun _ m _ hnb => hok m (by simpa [badSendMsgDF] using hnb))
    (badBucketQuery_predSafe q Δbucket qep tL par okM) hΔb A hq hsh
end BucketTwoModeHelpers
section ModeDecHelpers
open _root_.CryptoGames.FSAEAD (transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.SM (Config specDF)
open _root_.CryptoGames.SM.Engine (Hooks EState VP TComp coinsE)
open _root_.CryptoGames.SM.Construction (PartyState sampleT bucketAuthCfgGen FSMultiSpec FSMultiBook FSMultiDFBucketState liftFSMultiDFBucket lookupMultiDFBucketF rootFSMultiDFBucketPaper hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode isHonestHdrFSMultiDFBucket initFSMultiDFBucketPaper redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (engRunDFPaperBucketMode implEDFPaperBucketMode implEDFPaperBucketRaw withWinEpDF withWinEpDFMode)
open Computational.Proofs.E2E.SessionAuthHooksPot (PotBound potBound_simulateQ_run ShallowHooksPot coinsE_pot implEDFPaperBucketRaw_inr_pot withWinEpDF_pot)
private theorem query_eq_liftM_dec {ι : Type} {spec : OracleSpec.{0, 0} ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl
private theorem lift_inr_query_eq_dec {ι₁ ι₂ : Type} {s₁ : OracleSpec.{0, 0} ι₁} {s₂ : OracleSpec.{0, 0} ι₂}
    (q₀ : s₂.Domain) : (liftM (OracleSpec.query q₀) : OracleComp (s₁ + s₂) (s₂.Range q₀)) = liftM (OracleSpec.query (spec := s₁ + s₂) (Sum.inr q₀)) := rfl
private def fsInjMultiPred {SS RS T M E : Type} : (unifSpec + FSMultiSpec SS RS T M E).Domain → Bool
  | .inl _ => false
  | .inr ⟨_, .inr _⟩ => true
  | .inr ⟨_, .inl _⟩ => false
private theorem fsInjMultiPred_inl {SS RS T M E : Type} (u : unifSpec.Domain) : fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (.inl u) = false := rfl
private theorem sampleT_inj_pot {SS RS T M E : Type} (α : Type) [SampleableType α] (rem : ℕ) : PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E))
      (fun _ => rem) (sampleT (tspec := FSMultiSpec SS RS T M E) α) rem :=
  PotBound.of_zero_queries fsInjMultiPred_inl ($ᵗ α : ProbComp α) rem
private theorem lift_sampleT_inj_pot {SS RS T M E HS : Type} (α : Type) [SampleableType α] (h : HS) (rem : ℕ) :
    PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E))
      (fun _ => rem) ((StateT.lift (sampleT α)).run h) rem := by
  rw [StateT.run_lift]; exact (sampleT_inj_pot α rem).bind fun _ _ hk => PotBound.pure hk
private theorem liftFSMultiDFBucket_inj_zero {SS RS T M E Sig K I : Type} (sIdx : ℕ) (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (hq : fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (.inr ⟨sIdx, q₀⟩) = false)
    (h : FSMultiDFBucketState T Sig K I E) (rem : ℕ) :
    PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)) (fun _ => rem)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) rem := by
  have hstep : ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun r => Pure.pure (r, h)) := by
    rw [lift_inr_query_eq_dec]; simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hstep]; exact (PotBound.query_zero rem hq).bind fun _ _ hk => PotBound.pure hk
private theorem liftFSMultiDFBucket_inj_le_one {SS RS T M E Sig K I : Type} (sIdx : ℕ) (q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
    (h : FSMultiDFBucketState T Sig K I E) (rem : ℕ) : PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)) (fun _ => rem)
      ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
        sIdx (liftM (OracleSpec.query q₀))).run h) (rem + 1) := by
  have hstep : ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
      sIdx (liftM (OracleSpec.query q₀))).run h) =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E) (.inr ⟨sIdx, q₀⟩) >>= fun r => Pure.pure (r, h)) := by
    rw [lift_inr_query_eq_dec]; simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hstep]; exact (PotBound.query_le_one (m := rem) le_rfl).bind fun _ _ hk => PotBound.pure hk
private theorem lookupMultiDFBucketF_inj {SS RS T M E Sig K I : Type} [DecidableEq I] [SampleableType K] (t0 : ℕ) (ik : I) (h : FSMultiDFBucketState T Sig K I E) (rem : ℕ) :
    PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E))
      (fun _ => rem) ((lookupMultiDFBucketF (SS := SS) (RS := RS) (M := M) t0 ik).run h) rem := by
  unfold lookupMultiDFBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => exact PotBound.pure le_rfl
  | none =>
    simp only [StateT.run_bind]; exact (lift_sampleT_inj_pot K h rem).bind fun _ _ hk => by
      simp only [StateT.run_modify, StateT.run_pure, pure_bind]; exact PotBound.pure hk
private theorem rootFSMultiDFBucketPaper_inj {KR RSt K I T SS RS M E : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) (h : FSMultiDFBucketState T RSt K I E) (rem : ℕ) :
    PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)) (fun _ => rem)
      ((rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
        prng Δbucket qep tL par t0 pl ik0 σ0).run h) rem := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · exact PotBound.pure le_rfl
  · split
    · split
      · simp only [StateT.run_bind]; refine (lift_sampleT_inj_pot I h rem).bind fun ⟨_, h1⟩ _ hm => ?_
        exact ((lift_sampleT_inj_pot K h1 rem).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 => PotBound.pure hm2
      · simp only [StateT.run_bind]; exact (lookupMultiDFBucketF_inj t0 ik0 h rem).bind fun _ _ hm => PotBound.pure hm
    · split
      · simp only [StateT.run_bind]; refine (lift_sampleT_inj_pot I h rem).bind fun ⟨_, h1⟩ _ hm => ?_
        exact ((lift_sampleT_inj_pot K h1 rem).mono (fun _ => le_rfl) hm).bind fun _ _ hm2 => PotBound.pure hm2
      · exact PotBound.pure le_rfl
private theorem fsSendTailBucket_inj {SS RS T M E Sig K I : Type} (sIdx : ℕ) (hdr : Header T) (m : M)
    (pair : Option (M × M)) (h : FSMultiDFBucketState T Sig K I E) (rem : ℕ) : PotBound (fsInjMultiPred (SS := SS) (RS := RS) (T := T) (M := M) (E := E)) (fun _ => rem)
      ((do
        let e? ← match pair with
          | some (m₀, m₁) => liftFSMultiDFBucket sIdx (challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)
          | none => liftFSMultiDFBucket sIdx (transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)
        match e? with
        | none => return none
        | some e =>
          modify fun st : FSMultiDFBucketState T Sig K I E =>
            let b0 := (st.book sIdx).getD {}
            let cnt' := b0.fsCount + 1
            let b' : FSMultiBook T E := { b0 with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b0.fsTrans }
            { st with book := Function.update st.book sIdx (some b') }
          return some ((.inr sIdx : SS ⊕ ℕ), e)).run h) rem := by
  rcases pair with _ | ⟨m₀, m₁⟩
  · simp only [StateT.run_bind, transmitQuery, query_eq_liftM_dec]
    refine (liftFSMultiDFBucket_inj_zero sIdx _ rfl h rem).bind fun ⟨o, _⟩ _ hm => ?_
    rcases o with _ | _ <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;> exact PotBound.pure hm
  · simp only [StateT.run_bind, challengeQuery, query_eq_liftM_dec]
    refine (liftFSMultiDFBucket_inj_zero sIdx _ rfl h rem).bind fun ⟨o, _⟩ _ hm => ?_
    rcases o with _ | _ <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;> exact PotBound.pure hm
private theorem hooksFSMultiDFBucketPaperMode_inj_pot {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka Δbucket qep : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool) : ShallowHooksPot fsInjMultiPred (fun _ => 0)
      (hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la) where
  inl_false := fsInjMultiPred_inl
  startSend_pot _ _ t0 γ0 σ0 r0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]; rcases r0 with _ | c
    · simp only [StateT.run_bind]; refine (lift_sampleT_inj_pot CCoins h rem).bind fun ⟨coins, h1⟩ _ hm1 => ?_
      refine ((rootFSMultiDFBucketPaper_inj prng Δbucket qep tL par t0 _ (cka.send γ0 coins).2.2 σ0 h1 rem).mono
        (fun _ => le_rfl) hm1).bind fun _ _ hm2 => ?_
      simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; exact PotBound.pure hm2
    · simp only [StateT.run_bind, StateT.run_pure, pure_bind]
      refine (rootFSMultiDFBucketPaper_inj prng Δbucket qep tL par t0 _ (cka.send γ0 c).2.2 σ0 h rem).bind fun _ _ hm2 => ?_
      simp only [StateT.run_get, StateT.run_set, pure_bind]; exact PotBound.pure hm2
  startRecv_pot _ _ t0 γ0 σ0 tn0 h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]; split
      · exact PotBound.pure le_rfl
      · split
        · split
          · exact PotBound.pure le_rfl
          · split
            · exact PotBound.pure le_rfl
            · simp only [StateT.run_bind]
              refine (lookupMultiDFBucketF_inj t0 (cka.receive γ0 tn0).2 h rem).bind fun _ _ hm1 => ?_
              simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; exact PotBound.pure hm1
        · exact PotBound.pure le_rfl
    · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]; rcases h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
      · dsimp only; split_ifs <;> exact PotBound.pure le_rfl
      · dsimp only; by_cases ht : tCached = tn0
        · subst ht; simp only [↓reduceIte]; exact PotBound.pure le_rfl
        · simp only [ht, ↓reduceIte]; split_ifs <;> exact PotBound.pure le_rfl
  fsSend_pot _ _ _ ssv hdr m pair h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]; rcases ssv with _ | sIdx
    · exact PotBound.pure (by omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split
      · simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_dec]
        refine (liftFSMultiDFBucket_inj_zero sIdx _ rfl h (rem + 1)).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PotBound.pure (by omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact (fsSendTailBucket_inj (SS := SS) (RS := RS) sIdx hdr m pair _ rem).mono (fun _ => le_rfl) (by omega)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact (fsSendTailBucket_inj (SS := SS) (RS := RS) sIdx hdr m pair h rem).mono (fun _ => le_rfl) (by omega)
  fsRecv_pot _ _ _ rsv hdr e rec h rem := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper, Nat.add_zero]; rcases rsv with _ | sIdx
    · exact PotBound.pure (by omega)
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      let matched : Option (ℕ × Header T × E) := ((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))
      have hTail : ∀ h' : FSMultiDFBucketState T RSt K I E, PotBound fsInjMultiPred (fun _ => rem)
          ((do
            let res ← if matched.isSome then liftFSMultiDFBucket sIdx (deliverQuery (SenderState := SS) (ReceiverState := RS) hdr e)
              else liftFSMultiDFBucket sIdx (injectQuery (SenderState := SS) (ReceiverState := RS) hdr e)
            match res with
            | none => return (none : Option (Option ((RS ⊕ ℕ) × ℕ × M)))
            | some .rejected => return some none
            | some (.accepted i mo') =>
              let s1 ← get
              let bk1 := (s1.book sIdx).getD {}
              if la && matched.isNone && (!bk1.sCorr) && bk1.fsCount < i then
                modify fun (s : FSMultiDFBucketState T RSt K I E) => { s with lfWin := true }
                return none
              else
                let drop := (matched.map (fun (x : ℕ × Header T × E) => x.1)).getD i
                modify fun (s : FSMultiDFBucketState T RSt K I E) =>
                  let b := (s.book sIdx).getD {}
                  let b' : FSMultiBook T E := { b with fsTrans := b.fsTrans.filter (·.1 != drop) }
                  { s with book := Function.update s.book sIdx (some b') }
                match mo', rec with
                | some m, _ => return some (some ((.inr sIdx : RS ⊕ ℕ), i, m))
                | none, some r => return some (some ((.inr sIdx : RS ⊕ ℕ), i, r.msg))
                | none, none => return none).run h') (rem + 1) := by
        intro h'; split_ifs
        · simp only [StateT.run_bind, deliverQuery, query_eq_liftM_dec]
          refine (liftFSMultiDFBucket_inj_le_one sIdx _ h' rem).bind fun ⟨res, _⟩ _ hm1 => ?_
          rcases res with _ | (_ | ⟨_, mo'⟩)
          · exact PotBound.pure hm1
          · exact PotBound.pure hm1
          · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PotBound.pure hm1
            · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact PotBound.pure hm1
        · simp only [StateT.run_bind, injectQuery, query_eq_liftM_dec]
          refine (liftFSMultiDFBucket_inj_le_one sIdx _ h' rem).bind fun ⟨res, _⟩ _ hm1 => ?_
          rcases res with _ | (_ | ⟨_, mo'⟩)
          · exact PotBound.pure hm1
          · exact PotBound.pure hm1
          · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PotBound.pure hm1
            · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact PotBound.pure hm1
      split
      · simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_dec]
        refine (liftFSMultiDFBucket_inj_zero sIdx _ rfl h (rem + 1)).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PotBound.pure (by omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact (hTail _).mono (fun _ => le_rfl) (by omega)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hTail h
  commit_pot _ _ _ _ _ rem := PotBound.pure le_rfl
  reveal_pot ctx P vp h rem := by
    have hRev : PotBound fsInjMultiPred (fun _ => rem)
        (((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).reveal ctx P vp).run h) (rem + 1) := by
      dsimp only [hooksFSMultiDFBucketPaper]; rcases vp.vS with _ | (_ | sIdx)
      · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by omega)
      · simp only [pure_bind]; split_ifs <;> exact PotBound.pure (by omega)
      · simp only [StateT.run_bind, corruptSenderQuery, query_eq_liftM_dec]
        refine (liftFSMultiDFBucket_inj_zero sIdx _ rfl h (rem + 1)).bind fun ⟨o, _⟩ _ hm1 => ?_
        rcases o with _ | _
        · simp only [StateT.run_pure, pure_bind]; exact PotBound.pure (by omega)
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; split_ifs <;> exact PotBound.pure (by omega)
    dsimp only [hooksFSMultiDFBucketPaperMode, Nat.add_zero]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · exact PotBound.pure (by omega)
      · exact hRev
    · exact hRev
private theorem initFSMultiDFBucketPaper_inj {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K] (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ) : PotBound fsInjMultiPred (fun _ => rem)
      ((initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par).run ({} : FSMultiDFBucketState T RSt K I E)) rem := by
  unfold initFSMultiDFBucketPaper; simp only [StateT.run_bind]
  refine (lift_sampleT_inj_pot KR ({} : FSMultiDFBucketState T RSt K I E) rem).bind fun ⟨kr, h1⟩ _ hm1 => ?_
  refine ((lift_sampleT_inj_pot KC h1 rem).mono (fun _ => le_rfl) hm1).bind fun ⟨_, h2⟩ _ hm2 => ?_
  refine ((rootFSMultiDFBucketPaper_inj (T := T) (SS := SS) (RS := RS) (M := M) (E := E)
    prng Δbucket qep tL par 0 false lam (prng.init kr) h2 rem).mono (fun _ => le_rfl) hm2).bind fun _ _ hm3 => ?_
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]; exact PotBound.pure hm3
private theorem withWinEpDFMode_pot {ι : Type} {tspec : OracleSpec.{0, 0} ι} {St Msg Coins T' E' VPt HS : Type} {P : (unifSpec + tspec).Domain → Bool}
    {pot : EState VPt Msg (Header T' × E') HS → ℕ} (gMain : Bool) (isHonest : HS → Header T' → Bool) (epOf : VPt → ℕ)
    (impl : QueryImpl (unifSpec + specDF St Msg Coins (Header T' × E')) (StateT (EState VPt Msg (Header T' × E') HS) (TComp tspec)))
    (t : (unifSpec + specDF St Msg Coins (Header T' × E')).Domain) (st : EState VPt Msg (Header T' × E') HS × Option ℕ) {rem b : ℕ}
    (h : PotBound P (fun z => rem + pot z.2) ((impl t).run st.1) b) : PotBound P (fun z => rem + pot z.2.1) ((withWinEpDFMode gMain isHonest epOf impl t).run st) b := by
  unfold withWinEpDFMode; split
  · exact withWinEpDF_pot _ _ impl t st h
  · dsimp only [StateT.run_mk]; exact h.bind fun ⟨r', s'⟩ k hk => PotBound.pure (by dsimp only at hk ⊢; exact hk)
private theorem redFSAuthDFPaperMultiBucketMode_dec_onAnySess {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K] (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (q Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP (fun x => onAnySess fsInjQ x = true) q := by
  suffices hPub : (redFSAuthDFPaperMultiBucketMode L cka prng fs lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
      (fun x => fsInjMultiPred x = true) q from
    hPub.of_imp fun x hx => by rcases x with _ | ⟨_, _ | _⟩ <;> exact hx
  have hq' : A.IsQueryBoundP (fun x => x.isRight = true) q := hq.of_imp fun x hx => by cases x <;> exact hx
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode; rw [bind_assoc]
  let hk := hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la
  let rawImpl := implEDFPaperBucketRaw hk (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
  let impl := withWinEpDFMode gMain isHonestHdrFSMultiDFBucket (fun vp => vp.tcur) rawImpl
  have hkPot := hooksFSMultiDFBucketPaperMode_inj_pot L cka prng fs Δcka Δbucket qep gMain tL par la
  refine ((initFSMultiDFBucketPaper_inj L cka prng fs lam Δbucket qep tL par q).bind
    (post := fun _ => 0) fun ⟨vs, h⟩ m hm => ?_).to_isQueryBoundP
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind]; exact PotBound.pure (Nat.zero_le m)
  · simp only [bind_assoc]
    let es₀ : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiDFBucketState T RSt K I E) :=
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }
    exact ((potBound_simulateQ_run fsInjMultiPred (fun _ => 0) impl
      (fun u st rem => withWinEpDFMode_pot (pot := fun _ => 0) (rem := rem) gMain _ _
        rawImpl (.inl u) st (coinsE_pot (pot := fun _ => 0) fsInjMultiPred_inl u st.1 rem))
      (fun qr st rem => withWinEpDFMode_pot (pot := fun _ => 0) (rem := rem) gMain _ _
        rawImpl (.inr qr) st (implEDFPaperBucketRaw_inr_pot hkPot (2 + Δcka) qep fs.maxSkip _ qr st.1 rem))
      q A hq' (es₀, none)).mono (fun _ => Nat.zero_le _) (by omega)).bind fun _ m2 _ =>
      PotBound.pure (Nat.zero_le m2)
end ModeDecHelpers
section ModeShortHelpers
open _root_.CryptoGames.FSAEAD (transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery)
open _root_.CryptoGames.GuardedSafe (GuardedSafePost GuardedSafeS guardedSafeS_pure guardedSafeS_pure_true guardedSafeS_get_bind guardedSafeS_bind_true guardedSafeS_bind_and guardedSafeS_set_true guardedSafeS_modify_true guardedSafeS_lift_true)
open _root_.CryptoGames.SM (Config)
open _root_.CryptoGames.SM.Engine (Hooks EState VP Ctx HM TComp liftH abortE coinsE vSend vRecv commitE deliverE injectE)
open _root_.CryptoGames.SM.Construction (sampleT FSMultiSpec FSMultiDFBucketState hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode isHonestHdrFSMultiDFBucket rootFSMultiDFBucketPaper initFSMultiDFBucketPaper liftFSMultiDFBucket lookupMultiDFBucketF bucketAuthCfgGen redFSAuthDFPaperMultiBucketModeGen)
open _root_.CryptoGames.SM.Construction.DeliverForge (engRunDFPaperBucketMode implEDFPaperBucketMode implEDFPaperBucketRaw transmitEBucket challEBucket corrEPaperBucket deliverForgeE withWinEpDF withWinEpDFMode)
open _root_.CryptoGames.Ratchet.LibsignalInst (fsRespShort fsInjectLong)
open _root_.CryptoVerification.LibsignalSession (signalEncodeFits32_proto)
open _root_.CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed (FsSendShort lFS_fsSendShort)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (smDFRespShort)
local notation "E₀" => ℕ × LibsignalCiphertextWithSalt32
private theorem query_eq_liftM_fg {ι : Type} {spec : OracleSpec.{0, 0} ι} (t : spec.Domain) :
    (query (spec := spec) t : OracleComp spec (spec.Range t)) = liftM (spec.query t) := rfl
private def multiRespShortRaw {SS RS AD Msg : Type} : (t : (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Domain) →
    (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Range t → Prop
  | .inr ⟨_, o⟩, r => fsRespShort (SS := SS) (RS := RS) (AD := AD) (Msg := Msg) (.inr o) r
  | .inl _, _ => True
private def multiInjectLongRaw {SS RS AD Msg : Type} : (unifSpec + OracleSpec.sigma (fun _ : ℕ => _root_.CryptoGames.FSAEAD.spec SS RS AD Msg E₀)).Domain → Prop
  | .inr ⟨_, o⟩ => fsInjectLong (SS := SS) (RS := RS) (AD := AD) (Msg := Msg) (.inr o)
  | .inl _ => False
private abbrev MultiFGSafeS {SS RS T M σ α : Type} (P : α → Prop) (x : StateT σ (TComp (FSMultiSpec SS RS T M E₀)) α) : Prop :=
  GuardedSafeS (multiRespShortRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (multiInjectLongRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M)) (fun _ => True) (fun a _ => P a ∧ True) x
private abbrev MultiFGSafeSTrue {SS RS T M σ α : Type} (x : StateT σ (TComp (FSMultiSpec SS RS T M E₀)) α) : Prop :=
  GuardedSafeS (multiRespShortRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
    (multiInjectLongRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M)) (fun _ => True) (fun _ _ => True) x
private theorem multiFGSafePost_sampleT {SS RS T M : Type} (α : Type) [SampleableType α] :
    GuardedSafePost (multiRespShortRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (multiInjectLongRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M))
      (fun _ => True) (sampleT (tspec := FSMultiSpec SS RS T M E₀) α) :=
  GuardedSafePost.liftComp_unif (fun _ => not_false) ($ᵗ α)
private theorem multiFGSafeS_lift_sampleT {SS RS T M σ : Type} (α : Type) [SampleableType α] : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (σ := σ)
      (StateT.lift (sampleT (tspec := FSMultiSpec SS RS T M E₀) α)) :=
  guardedSafeS_lift_true (multiFGSafePost_sampleT α)
private structure MultiHooksFGSafe {HS Γ T RSt SS RS M CCoins Γv Sv SSv RSv : Type}
    (ok : M → Bool) (hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv) : Prop where
  startSend_fg : ∀ ctx P t γ σ r, MultiFGSafeSTrue (hk.startSend ctx P t γ σ r)
  startRecv_fg : ∀ ctx P t γ σ Tn, MultiFGSafeSTrue (hk.startRecv ctx P t γ σ Tn)
  fsSend_fg : ∀ ctx P t ssv h m pair, ok m = true →
    MultiFGSafeS (fun res => ∀ ssv' (e : E₀), res = some (ssv', e) → e.2.1.1.length + 8 < 2 ^ 32) (hk.fsSend ctx P t ssv h m pair)
  fsRecv_fg : ∀ ctx P t rsv h (e : E₀) rec, e.2.1.1.length < 2 ^ 32 → MultiFGSafeSTrue (hk.fsRecv ctx P t rsv h e rec)
  reveal_fg : ∀ ctx P vp, MultiFGSafeSTrue (hk.reveal ctx P vp)
  commit_fg : ∀ ctx P old new, MultiFGSafeSTrue (hk.commit ctx P old new)
private theorem multiFGSafeS_liftH_true {SS RS T M HS Γv Sv SSv RSv α : Type}
    {x : HM (FSMultiSpec SS RS T M E₀) HS α} (hx : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) x) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (liftH x : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E₀) HS) (TComp (FSMultiSpec SS RS T M E₀)) α) :=
  fun es _ => by unfold liftH; exact (hx es.h trivial).bind fun _ _ => GuardedSafePost.pure trivial
private theorem multiFGSafeS_liftH_and {SS RS T M HS Γv Sv SSv RSv α : Type} {C : α → Prop}
    {x : HM (FSMultiSpec SS RS T M E₀) HS α} (hx : MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M) C x) :
    MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M) C
      (liftH x : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E₀) HS) (TComp (FSMultiSpec SS RS T M E₀)) α) :=
  fun es _ => by unfold liftH; exact (hx es.h trivial).bind fun p hp => GuardedSafePost.pure ⟨hp.1, trivial⟩
private theorem multiFGSafeS_abortE {SS RS T M HS Γv Sv SSv RSv : Type} : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (abortE : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E₀) HS) (TComp (FSMultiSpec SS RS T M E₀)) Unit) := by
  unfold abortE; exact guardedSafeS_modify_true _ fun _ _ => trivial
private theorem multiFGSafeS_coinsE {SS RS T M HS Γv Sv SSv RSv : Type} (u : ℕ) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (coinsE u : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E₀) HS) (TComp (FSMultiSpec SS RS T M E₀)) _) :=
  fun _ _ => (GuardedSafePost.query not_false).bind fun _ _ => GuardedSafePost.pure trivial
private theorem multiFGSafeS_commitE {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv} (hSpec : MultiHooksFGSafe ok hk) (s : Ctx Γv T Sv SSv RSv M E₀) (P : Party)
    (old new : VP Γv T Sv SSv RSv) (pos : _root_.CryptoGames.SM.Pos) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (commitE hk s P old new pos) := by
  unfold commitE
  refine guardedSafeS_bind_true (multiFGSafeS_liftH_true (hSpec.commit_fg _ P old new)) fun res => ?_
  cases res with
  | none => exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure_true none
  | some _ => exact guardedSafeS_pure_true _
private theorem multiFGSafeS_vSend {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv}
    (hSpec : MultiHooksFGSafe ok hk) (ctx : Ctx Γv T Sv SSv RSv M E₀) (P : Party) (s : VP Γv T Sv SSv RSv)
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (hm : ok m = true) : MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun res => ∀ vp' (c : Header T × E₀), res = some (vp', c) → c.2.2.1.1.length + 8 < 2 ^ 32)
      (vSend hk ctx P s m pair r) := by
  unfold vSend; have hdef : (default : E₀).2.1.1.length + 8 < 2 ^ 32 := by decide
  by_cases h1 : s.id.sendsIn (s.tcur + 1) = true
  · simp only [h1, ↓reduceIte]
    refine guardedSafeS_bind_true (hSpec.startSend_fg ctx P (s.tcur + 1) s.γ s.root r) fun res => ?_
    rcases res with _ | ⟨γ', T', σ', ss⟩
    · simp only [pure_bind]; exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
    · simp only [pure_bind]
      refine guardedSafeS_bind_and (hSpec.fsSend_fg ctx P (s.tcur + 1) ss (s.tcur + 1, some T') m pair hm) fun res' hres' => ?_
      rcases res' with _ | ⟨v', e⟩
      · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
      · refine guardedSafeS_pure _ fun _ _ => ⟨?_, trivial⟩; rintro _ _ ⟨⟩; exact hres' v' e rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases s.vS with
    | none => refine guardedSafeS_pure _ fun _ _ => ⟨?_, trivial⟩; rintro _ _ ⟨⟩; exact hdef
    | some v =>
      refine guardedSafeS_bind_and (hSpec.fsSend_fg ctx P s.tcur v (s.tcur, s.curCkaMsg) m pair hm) fun res' hres' => ?_
      rcases res' with _ | ⟨v', e⟩
      · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
      · refine guardedSafeS_pure _ fun _ _ => ⟨?_, trivial⟩; rintro _ _ ⟨⟩; exact hres' v' e rfl
private theorem multiFGSafeS_vRecv {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv}
    (hSpec : MultiHooksFGSafe ok hk) (ctx : Ctx Γv T Sv SSv RSv M E₀) (P : Party) (s : VP Γv T Sv SSv RSv)
    (c : Header T × E₀) (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E₀))) (hc : c.2.2.1.1.length < 2 ^ 32) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (vRecv hk ctx P s c rec) := by
  unfold vRecv; dsimp only; split
  · exact guardedSafeS_pure_true (some none)
  · split
    · cases c.1.2 with
      | none => simp only [pure_bind]; exact guardedSafeS_pure_true (some none)
      | some Tn =>
        refine guardedSafeS_bind_true (hSpec.startRecv_fg ctx P c.1.1 s.γ s.root Tn) fun res => ?_
        rcases res with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [pure_bind]; exact guardedSafeS_pure_true none
        · simp only [pure_bind]; exact guardedSafeS_pure_true (some none)
        · simp only [pure_bind, Function.update_self]
          refine guardedSafeS_bind_true (hSpec.fsRecv_fg ctx P c.1.1 rs c.1 c.2 rec hc) fun res' => ?_
          rcases res' with _ | (_ | ⟨v', i, m⟩) <;> exact guardedSafeS_pure_true _
    · simp only [pure_bind]; cases s.vR c.1.1 with
      | none => exact guardedSafeS_pure_true (some none)
      | some v =>
        refine guardedSafeS_bind_true (hSpec.fsRecv_fg ctx P c.1.1 v c.1 c.2 rec hc) fun res' => ?_
        rcases res' with _ | (_ | ⟨v', i, m⟩) <;> exact guardedSafeS_pure_true _
private theorem multiFGSafeS_transmitEBucket {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv}
    (hSpec : MultiHooksFGSafe ok hk) (Δ qep : ℕ) (q : Party × M × Option CCoins) (hok : ok q.2.1 = true) : MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun res => ∀ c : Header T × E₀, res = some c → c.2.2.1.1.length + 8 < 2 ^ 32)
      (transmitEBucket hk Δ qep q) := by
  rcases q with ⟨P, m, r⟩; unfold transmitEBucket; refine guardedSafeS_get_bind fun es _ => ?_; by_cases h1 : (es.abort || es.g.win) = true
  · simp only [h1, ↓reduceIte]; exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ ⟨⟩, trivial⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; cases es.g.epMgmt Δ qep P r.isSome with
    | none => exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ ⟨⟩, trivial⟩
    | some s₁ =>
      refine guardedSafeS_bind_and (multiFGSafeS_liftH_and (multiFGSafeS_vSend hSpec s₁ P (s₁.st P) m none r hok)) fun res hres => ?_
      rcases res with _ | ⟨st', c⟩
      · exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure none fun _ _ => ⟨by rintro _ ⟨⟩, trivial⟩
      · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
        refine guardedSafeS_pure (some c) fun _ _ => ⟨?_, trivial⟩; rintro _ ⟨⟩; exact hres st' c rfl
private theorem multiFGSafeS_challEBucket {SS RS T M HS CCoins Γv Sv SSv RSv : Type} (q : Party × M × M × Option CCoins) : MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun res => ∀ c : Header T × E₀, res = some c → c.2.2.1.1.length + 8 < 2 ^ 32)
      (challEBucket q : StateT (EState (VP Γv T Sv SSv RSv) M (Header T × E₀) HS) (TComp (FSMultiSpec SS RS T M E₀)) _) := by
  unfold challEBucket; exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ ⟨⟩, trivial⟩
private theorem multiFGSafeS_deliverE {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv} (hSpec : MultiHooksFGSafe ok hk) (maxSkip : ℕ) (cfg : Config M)
    (q : Party × (Header T × E₀)) (hc : q.2.2.2.1.1.length < 2 ^ 32) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (deliverE hk maxSkip cfg q) := by
  rcases q with ⟨P, c⟩; unfold deliverE; refine guardedSafeS_get_bind fun es _ => ?_; by_cases h1 : (es.abort || es.g.win) = true
  · simp only [h1, ↓reduceIte]; exact guardedSafeS_pure_true none
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; cases es.g.inTransit P.other c with
    | none => exact guardedSafeS_pure_true none
    | some r =>
      refine guardedSafeS_bind_true (multiFGSafeS_liftH_true (multiFGSafeS_vRecv hSpec es.g P (es.g.st P) c (some r) hc)) fun res => ?_
      rcases res with _ | (_ | ⟨st', t', i', m'⟩)
      · exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure_true none
      · by_cases h2 : (cfg.deliverWin && es.g.mustBeCorrect maxSkip P r) = true
        · simp only [h2, ↓reduceIte]; exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; exact guardedSafeS_pure_true _
      · refine guardedSafeS_bind_true (multiFGSafeS_commitE hSpec es.g P (es.g.st P) st' r.pos) fun s₁? => ?_
        rcases s₁? with _ | s₁
        · exact guardedSafeS_pure_true none
        · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
private theorem multiFGSafeS_injectE {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv} (hSpec : MultiHooksFGSafe ok hk) (Δ qep : ℕ) (cfg : Config M)
    (q : Party × (Header T × E₀)) (hc : q.2.2.2.1.1.length < 2 ^ 32) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (injectE hk Δ qep cfg q) := by
  rcases q with ⟨P, c⟩; unfold injectE; dsimp only; refine guardedSafeS_get_bind fun es _ => ?_; split_ifs with h1
  · exact guardedSafeS_pure_true none
  · refine guardedSafeS_bind_true (multiFGSafeS_liftH_true (multiFGSafeS_vRecv hSpec es.g P (es.g.st P) c none hc)) fun res => ?_
    rcases res with _ | (_ | ⟨st', t', i', m'⟩)
    · exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure_true none
    · exact guardedSafeS_pure_true _
    · by_cases h2 : qep + 1 < t'
      · simp only [h2, ↓reduceIte]; exact guardedSafeS_pure_true _
      · simp only [h2, ↓reduceIte]; split_ifs
        · refine guardedSafeS_bind_true (multiFGSafeS_commitE hSpec es.g P (es.g.st P) st' ⟨P.other, t', i'⟩) fun s₁? => ?_
          rcases s₁? with _ | s₁
          · exact guardedSafeS_pure_true none
          · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
        · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
        · exact guardedSafeS_pure_true _
private theorem multiFGSafeS_deliverForgeE {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} [DecidableEq T] [DecidableEq M] {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv} (hSpec : MultiHooksFGSafe ok hk) (Δ qep : ℕ) (cfg : Config M)
    (q : Party × (Header T × E₀) × (Header T × E₀)) (hc' : q.2.2.2.2.1.1.length < 2 ^ 32) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (deliverForgeE hk Δ qep cfg q) := by
  rcases q with ⟨P, c, c'⟩; unfold deliverForgeE; dsimp only; refine guardedSafeS_get_bind fun es _ => ?_; by_cases h1 : (es.abort || es.g.win) = true
  · simp only [h1, ↓reduceIte]; exact guardedSafeS_pure_true none
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]; cases es.g.inTransit P.other c with
    | none => exact guardedSafeS_pure_true none
    | some r =>
      by_cases h2 : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || c.1 != c'.1) = true
      · simp only [h2, ↓reduceIte]; exact guardedSafeS_pure_true none
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        refine guardedSafeS_bind_true (multiFGSafeS_liftH_true (multiFGSafeS_vRecv hSpec es.g P (es.g.st P) c' none hc')) fun res => ?_
        rcases res with _ | (_ | ⟨st', t', i', m'⟩)
        · exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure_true none
        · exact guardedSafeS_pure_true _
        · by_cases h3 : (decide (qep + 1 < t') || t' != r.pos.epoch) = true
          · simp only [h3, ↓reduceIte]; exact guardedSafeS_pure_true _
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; split_ifs
            · refine guardedSafeS_bind_true (multiFGSafeS_commitE hSpec es.g P (es.g.st P) st' ⟨P.other, t', i'⟩) fun s₁? => ?_
              rcases s₁? with _ | s₁
              · exact guardedSafeS_pure_true none
              · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
            · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
            · exact guardedSafeS_pure_true _
private theorem multiFGSafeS_corrEPaperBucket {SS RS T M HS Γ RSt CCoins Γv Sv SSv RSv : Type} {ok : M → Bool}
    {hk : Hooks (FSMultiSpec SS RS T M E₀) HS Γ T RSt SS RS M E₀ CCoins Γv Sv SSv RSv} (hSpec : MultiHooksFGSafe ok hk) (P : Party) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M) (corrEPaperBucket hk P) := by
  unfold corrEPaperBucket; refine guardedSafeS_get_bind fun es _ => ?_; split
  · exact guardedSafeS_pure_true none
  · refine guardedSafeS_bind_true (multiFGSafeS_liftH_true (hSpec.reveal_fg es.g P (es.g.st P))) fun res => ?_
    cases res with
    | none => exact guardedSafeS_bind_true multiFGSafeS_abortE fun _ => guardedSafeS_pure_true none
    | some st => exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true (some st)
private theorem multiFGSafeS_liftFSMultiDFBucket_query {SS RS T M Sig K I : Type} (sIdx : ℕ) {q₀ : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E₀).Domain}
    (hq₀ : ¬ multiInjectLongRaw (SS := SS) (RS := RS) (AD := Header T) (Msg := M) (.inr ⟨sIdx, q₀⟩)) :
    MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun a => fsRespShort (SS := SS) (RS := RS) (AD := Header T) (Msg := M) (.inr q₀) a)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (liftM (OracleSpec.query
          (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E₀) (.inr q₀)))) := fun h _ => by
  have hq : ((liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀)
      (Sig := Sig) (K := K) (I := I) sIdx (liftM (OracleSpec.query
        (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E₀) (.inr q₀)))).run h) =
      (query (spec := unifSpec + FSMultiSpec SS RS T M E₀) (Sum.inr ⟨sIdx, q₀⟩) >>= fun a => pure (a, h)) := by
    simp [liftFSMultiDFBucket, StateT.run_lift]
  rw [hq]; exact (GuardedSafePost.query hq₀).bind fun _ ha => GuardedSafePost.pure ⟨ha, trivial⟩
private theorem multiFGSafeS_liftFSMultiDFBucket_transmit {SS RS T M Sig K I : Type} (sIdx : ℕ) (hdr : Header T) (m : M) : MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun a : Option E₀ => ∀ e, a = some e → e.2.1.1.length + 8 < 2 ^ 32)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (transmitQuery (SenderState := SS) (ReceiverState := RS) hdr m)) := fun h _ => by
  unfold transmitQuery; rw [query_eq_liftM_fg]
  exact (multiFGSafeS_liftFSMultiDFBucket_query (q₀ := .inl (.inl (.inl (.inl (.inl (hdr, m))))))
    sIdx not_false h trivial).mono fun ⟨a, _⟩ ⟨ha, _⟩ => ⟨fun e he => by subst he; simpa [fsRespShort] using ha, trivial⟩
private theorem multiFGSafeS_liftFSMultiDFBucket_challenge {SS RS T M Sig K I : Type} (sIdx : ℕ) (hdr : Header T) (m₀ m₁ : M) :
    MultiFGSafeS (SS := SS) (RS := RS) (T := T) (M := M)
      (fun a : Option E₀ => ∀ e, a = some e → e.2.1.1.length + 8 < 2 ^ 32)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (challengeQuery (SenderState := SS) (ReceiverState := RS) hdr m₀ m₁)) := fun h _ => by
  unfold challengeQuery; rw [query_eq_liftM_fg]
  exact (multiFGSafeS_liftFSMultiDFBucket_query (q₀ := .inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁))))))
    sIdx not_false h trivial).mono fun ⟨a, _⟩ ⟨ha, _⟩ => ⟨fun e he => by subst he; simpa [fsRespShort] using ha, trivial⟩
private theorem multiFGSafeS_liftFSMultiDFBucket_corrupt {SS RS T M Sig K I : Type} (sIdx : ℕ) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (corruptSenderQuery (SenderState := SS) (ReceiverState := RS)
          (AssocData := Header T) (Message := M) (Ciphertext := E₀))) := fun h _ => by
  unfold corruptSenderQuery; rw [query_eq_liftM_fg]
  exact (multiFGSafeS_liftFSMultiDFBucket_query (q₀ := .inl (.inl (.inl (.inr ())))) sIdx not_false h trivial).mono fun _ _ => trivial
private theorem multiFGSafeS_liftFSMultiDFBucket_deliver {SS RS T M Sig K I : Type} (sIdx : ℕ) (hdr : Header T) (e : E₀) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (deliverQuery (SenderState := SS) (ReceiverState := RS) (Message := M) hdr e)) := fun h _ => by
  unfold deliverQuery; rw [query_eq_liftM_fg]; exact (multiFGSafeS_liftFSMultiDFBucket_query (q₀ := .inl (.inr (hdr, e))) sIdx not_false h trivial).mono fun _ _ => trivial
private theorem multiFGSafeS_liftFSMultiDFBucket_inject {SS RS T M Sig K I : Type} (sIdx : ℕ) (hdr : Header T) (e : E₀) (he : e.2.1.1.length < 2 ^ 32) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (liftFSMultiDFBucket (SS := SS) (RS := RS) (T := T) (M := M) (E := E₀) (Sig := Sig) (K := K) (I := I)
        sIdx (injectQuery (SenderState := SS) (ReceiverState := RS) (Message := M) hdr e)) := fun h _ => by
  unfold injectQuery; rw [query_eq_liftM_fg]
  exact (multiFGSafeS_liftFSMultiDFBucket_query (q₀ := .inr (hdr, e)) sIdx (fun hlong => hlong he) h trivial).mono fun _ _ => trivial
private theorem multiFGSafeS_lookupMultiDFBucketF {SS RS T M Sig K I : Type} [DecidableEq I] [SampleableType K] (t0 : ℕ) (Ik : I) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (lookupMultiDFBucketF (T := T) (RSt := Sig) (K := K) (I := I) (SS := SS) (RS := RS) (M := M) (E := E₀) t0 Ik) := by
  unfold lookupMultiDFBucketF; refine guardedSafeS_get_bind fun s _ => ?_; dsimp only
  cases (s.fTable t0).lookup Ik with
  | some k => exact guardedSafeS_pure_true k
  | none =>
    refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT K) fun k => ?_
    exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true k
private theorem multiFGSafeS_rootFSMultiDFBucketPaper {KR RSt K I T SS RS M : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR RSt I K) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl : Bool) (ik0 : I) (σ0 : RSt) :
    MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (rootFSMultiDFBucketPaper (T := T) (SS := SS) (RS := RS) (M := M) (E := E₀) prng Δbucket qep tL par t0 pl ik0 σ0) := by
  unfold rootFSMultiDFBucketPaper; dsimp only; split
  · exact guardedSafeS_pure_true _
  · split
    · split
      · refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT I) fun _ => ?_
        exact guardedSafeS_bind_true (multiFGSafeS_lift_sampleT K) fun _ => guardedSafeS_pure_true _
      · exact guardedSafeS_bind_true (multiFGSafeS_lookupMultiDFBucketF t0 ik0) fun _ => guardedSafeS_pure_true _
    · split
      · refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT I) fun _ => ?_
        exact guardedSafeS_bind_true (multiFGSafeS_lift_sampleT K) fun _ => guardedSafeS_pure_true _
      · exact guardedSafeS_pure_true _
private theorem hooksFSMultiDFBucketPaperMode_fgSafe {KC Γ CCoins T I KR RSt K SS RS M : Type} {ok : M → Bool}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K] (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (hfs : FsSendShort ok fs) (Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    MultiHooksFGSafe ok (hooksFSMultiDFBucketPaperMode L cka prng fs Δcka Δbucket qep gMain tL par la) where
  startSend_fg _ _ t0 γ0 σ0 r0 := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]; rcases r0 with _ | c
    · refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT CCoins) fun coins => ?_
      refine guardedSafeS_bind_true (multiFGSafeS_rootFSMultiDFBucketPaper prng Δbucket qep tL par t0 _ (cka.send γ0 coins).2.2 σ0) fun _ => ?_
      refine guardedSafeS_get_bind fun _ _ => ?_
      exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
    · simp only [pure_bind]
      refine guardedSafeS_bind_true (multiFGSafeS_rootFSMultiDFBucketPaper prng Δbucket qep tL par t0 _ (cka.send γ0 c).2.2 σ0) fun _ => ?_
      refine guardedSafeS_get_bind fun _ _ => ?_
      exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
  startRecv_fg _ _ t0 γ0 σ0 tn0 := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; refine guardedSafeS_get_bind fun _ _ => ?_; split
      · exact guardedSafeS_pure_true _
      · split
        · split
          · exact guardedSafeS_pure_true none
          · split
            · exact guardedSafeS_pure_true _
            · refine guardedSafeS_bind_true (multiFGSafeS_lookupMultiDFBucketF t0 (cka.receive γ0 tn0).2) fun _ => ?_
              refine guardedSafeS_get_bind fun _ _ => ?_
              exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
        · exact guardedSafeS_pure_true (some none)
    · simp only [↓reduceIte]; refine guardedSafeS_get_bind fun h _ => ?_; rcases h.cache t0 with _ | ⟨tCached, σc, kVal, optIdx⟩
      · dsimp only; split_ifs <;> exact guardedSafeS_pure_true _
      · dsimp only; by_cases ht : tCached = tn0
        · subst ht; simp only [↓reduceIte]; exact guardedSafeS_pure_true _
        · simp only [ht, ↓reduceIte]; split_ifs <;> exact guardedSafeS_pure_true _
  fsSend_fg _ _ _ ssv hdr m pair hm := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]; rcases ssv with ss | sIdx
    · refine guardedSafeS_pure _ fun _ _ => ⟨?_, trivial⟩; rintro _ _ ⟨⟩; exact hfs ss hdr m hm
    · refine guardedSafeS_get_bind fun _ _ => ?_; split
      · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_corrupt sIdx) fun r => ?_
        rcases r with _ | _
        · simp only [pure_bind, Bool.not_false, ↓reduceIte]; exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
        · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
          simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rcases pair with _ | ⟨m₀, m₁⟩
          · refine guardedSafeS_bind_and (multiFGSafeS_liftFSMultiDFBucket_transmit sIdx hdr m) fun e? he? => ?_
            rcases e? with _ | e
            · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
            · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ =>
                guardedSafeS_pure _ fun _ _ => ⟨by rintro _ _ ⟨⟩; exact he? e rfl, trivial⟩
          · refine guardedSafeS_bind_and (multiFGSafeS_liftFSMultiDFBucket_challenge sIdx hdr m₀ m₁) fun e? he? => ?_
            rcases e? with _ | e
            · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
            · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ =>
                guardedSafeS_pure _ fun _ _ => ⟨by rintro _ _ ⟨⟩; exact he? e rfl, trivial⟩
      · simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rcases pair with _ | ⟨m₀, m₁⟩
        · refine guardedSafeS_bind_and (multiFGSafeS_liftFSMultiDFBucket_transmit sIdx hdr m) fun e? he? => ?_
          rcases e? with _ | e
          · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
          · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ =>
              guardedSafeS_pure _ fun _ _ => ⟨by rintro _ _ ⟨⟩; exact he? e rfl, trivial⟩
        · refine guardedSafeS_bind_and (multiFGSafeS_liftFSMultiDFBucket_challenge sIdx hdr m₀ m₁) fun e? he? => ?_
          rcases e? with _ | e
          · exact guardedSafeS_pure none fun _ _ => ⟨by rintro _ _ ⟨⟩, trivial⟩
          · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ =>
              guardedSafeS_pure _ fun _ _ => ⟨by rintro _ _ ⟨⟩; exact he? e rfl, trivial⟩
  fsRecv_fg _ _ _ rsv hdr e rec he := by
    dsimp only [hooksFSMultiDFBucketPaperMode, hooksFSMultiDFBucketPaper]; rcases rsv with rs | sIdx
    · exact guardedSafeS_pure_true _
    · refine guardedSafeS_get_bind fun _ _ => ?_; split
      · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_corrupt sIdx) fun r => ?_
        rcases r with _ | _
        · simp only [pure_bind, Bool.not_false, ↓reduceIte]; exact guardedSafeS_pure_true none
        · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
          simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs
          · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_deliver sIdx hdr e) fun res => ?_
            rcases res with _ | (_ | ⟨_, mo'⟩)
            · exact guardedSafeS_pure_true none
            · exact guardedSafeS_pure_true (some none)
            · dsimp only; refine guardedSafeS_get_bind fun _ _ => ?_; split_ifs
              · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true none
              · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
                rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact guardedSafeS_pure_true _
          · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_inject sIdx hdr e he) fun res => ?_
            rcases res with _ | (_ | ⟨_, mo'⟩)
            · exact guardedSafeS_pure_true none
            · exact guardedSafeS_pure_true (some none)
            · dsimp only; refine guardedSafeS_get_bind fun _ _ => ?_; split_ifs
              · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true none
              · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
                rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact guardedSafeS_pure_true _
      · simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split_ifs
        · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_deliver sIdx hdr e) fun res => ?_
          rcases res with _ | (_ | ⟨_, mo'⟩)
          · exact guardedSafeS_pure_true none
          · exact guardedSafeS_pure_true (some none)
          · dsimp only; refine guardedSafeS_get_bind fun _ _ => ?_; split_ifs
            · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true none
            · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
              rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact guardedSafeS_pure_true _
        · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_inject sIdx hdr e he) fun res => ?_
          rcases res with _ | (_ | ⟨_, mo'⟩)
          · exact guardedSafeS_pure_true none
          · exact guardedSafeS_pure_true (some none)
          · dsimp only; refine guardedSafeS_get_bind fun _ _ => ?_; split_ifs
            · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true none
            · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
              rcases mo' with _ | _ <;> rcases rec with _ | _ <;> exact guardedSafeS_pure_true _
  commit_fg _ _ _ new := guardedSafeS_pure_true (some new)
  reveal_fg ctx P vp := by
    have hRev : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
        ((hooksFSMultiDFBucketPaper L cka prng fs Δcka Δbucket qep tL par la).reveal ctx P vp) := by
      dsimp only [hooksFSMultiDFBucketPaper]; rcases vp.vS with _ | (_ | sIdx)
      · simp only [pure_bind]; split_ifs <;> exact guardedSafeS_pure_true _
      · simp only [pure_bind]; split_ifs <;> exact guardedSafeS_pure_true _
      · refine guardedSafeS_bind_true (multiFGSafeS_liftFSMultiDFBucket_corrupt sIdx) fun o => ?_
        rcases o with _ | _
        · simp only [pure_bind]; exact guardedSafeS_pure_true none
        · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ _ => trivial) fun _ => ?_
          simp only [pure_bind]; split_ifs <;> exact guardedSafeS_pure_true _
    dsimp only [hooksFSMultiDFBucketPaperMode]; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
      · exact guardedSafeS_pure_true none
      · exact hRev
    · exact hRev
private theorem multiFGSafeS_initFSMultiDFBucketPaper {KC Γ CCoins T I KR RSt K SS RS M : Type}
    [DecidableEq I] [SampleableType KR] [SampleableType KC] [SampleableType I] [SampleableType K] (L : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E₀) (lam : I) (Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) : MultiFGSafeSTrue (SS := SS) (RS := RS) (T := T) (M := M)
      (initFSMultiDFBucketPaper L cka prng fs lam Δbucket qep tL par) := by
  unfold initFSMultiDFBucketPaper
  refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT KR) fun kr => ?_
  refine guardedSafeS_bind_true (multiFGSafeS_lift_sampleT KC) fun _ => ?_
  refine guardedSafeS_bind_true (multiFGSafeS_rootFSMultiDFBucketPaper prng Δbucket qep tL par 0 false lam (prng.init kr)) fun _ => ?_
  refine guardedSafeS_get_bind fun _ _ => ?_
  exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => trivial) fun _ => guardedSafeS_pure_true _
private theorem guardedMultiInjectShort_of_raw {Pt : Type} {ℓ : ℕ} (c : Computational.Proofs.E2E.SessionAuthBridge.MultiSessPubFsAdv Pt ℓ)
    (h : GuardedSafePost multiRespShortRaw multiInjectLongRaw (fun _ => True) c) : GuardedMultiInjectShort c := by
  induction h with
  | pure _ => exact GuardedSafePost.pure trivial
  | @query_bind q _ hnb _ ih =>
    rcases q with u | ⟨s, ((((_ | _) | _) | _) | _) | ⟨_, _, _⟩⟩ <;>
      exact GuardedSafePost.query_bind hnb fun r hr => ih r hr
private theorem lFS_fsSendShort_atomic {Pt : Type} (C : Crypto) (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    FsSendShort (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) := by
  intro ss hdr m hm
  exact lFS_fsSendShort C protoSignalCodec signalEncodeFits32_proto ℓ (by omega) encT idOf
    maxForwardJumps ss hdr m (atomicShortPubB_imp_shortB hm)
private theorem redFSAuthDFPaperMultiBucketMode_guardedMultiInjectShort {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (L : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6)
    (Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par la : Bool) (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) (hg : GuardedSMDFShort A) : GuardedMultiInjectShort
      (redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (rootPRNG C.F encPt) (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain la tL par A) := by
  refine guardedMultiInjectShort_of_raw _ ?_
  let fs := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
  have hSpec := hooksFSMultiDFBucketPaperMode_fgSafe L (dhScheme Dh) (rootPRNG C.F encPt) fs
    (lFS_fsSendShort_atomic C ℓ hℓ encT idOf) Δcka Δbucket qep gMain tL par la
  have hA := hg.and_isQueryBoundP hsh
  unfold redFSAuthDFPaperMultiBucketMode redFSAuthDFPaperMultiBucketModeGen engRunDFPaperBucketMode implEDFPaperBucketMode; rw [bind_assoc]
  refine (multiFGSafeS_initFSMultiDFBucketPaper L (dhScheme Dh) (rootPRNG C.F encPt) fs lam
    Δbucket qep tL par {} trivial).bind fun ⟨vs, h⟩ _ => ?_
  rcases vs with _ | ⟨vA, vB⟩
  · simp only [pure_bind]; exact GuardedSafePost.pure trivial
  · simp only [bind_assoc]
    let rawImpl := implEDFPaperBucketRaw
      (hooksFSMultiDFBucketPaperMode L (dhScheme Dh) (rootPRNG C.F encPt) fs Δcka Δbucket qep gMain tL par la)
      (2 + Δcka) qep fs.maxSkip (bucketAuthCfgGen Δbucket tL par)
    let es₀ : EState _ (LibsignalMsgPublicPart × Plain ℓ) (Header Pt × E₀)
        (FSMultiDFBucketState Pt (BitVec 256) (BitVec 256) Pt E₀) :=
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h }
    refine (GuardedSafePost.simulateQ_run (I := fun _ => True) hA ?_ (s := (es₀, none)) trivial).bind
      fun _ _ => GuardedSafePost.pure trivial
    intro qt hpt ⟨s, winEp⟩ _
    have hstep : GuardedSafePost multiRespShortRaw multiInjectLongRaw
        (fun r => smDFRespShort qt r.1 ∧ True) ((rawImpl qt).run s) := by
      rcases qt with u | (tr | qdf)
      · dsimp only [rawImpl, implEDFPaperBucketRaw]; exact (multiFGSafeS_coinsE u s trivial).mono fun _ _ => ⟨trivial, trivial⟩
      · rcases tr with ((((q | q) | q) | q) | P)
        · have hok_q : atomicShortPubB q.2.1.1 = true := by
            have hnb : ¬ badSendMsgDF (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
                (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
                (.inr (.inl (.inl (.inl (.inl (.inl q)))))) = true := fun hb => hpt (Or.inr hb)
            simpa [badSendMsgDF] using hnb
          dsimp only [rawImpl, implEDFPaperBucketRaw]; exact multiFGSafeS_transmitEBucket hSpec (2 + Δcka) qep q hok_q s trivial
        · dsimp only [rawImpl, implEDFPaperBucketRaw]; exact multiFGSafeS_challEBucket q s trivial
        · dsimp only [rawImpl, implEDFPaperBucketRaw]
          exact (multiFGSafeS_deliverE hSpec fs.maxSkip _ q
            (Decidable.of_not_not fun hnl => hpt (Or.inl hnl)) s trivial).mono fun _ _ => ⟨trivial, trivial⟩
        · dsimp only [rawImpl, implEDFPaperBucketRaw]
          exact (multiFGSafeS_injectE hSpec (2 + Δcka) qep _ q
            (Decidable.of_not_not fun hnl => hpt (Or.inl hnl)) s trivial).mono fun _ _ => ⟨trivial, trivial⟩
        · dsimp only [rawImpl, implEDFPaperBucketRaw]; exact (multiFGSafeS_corrEPaperBucket hSpec P s trivial).mono fun _ _ => ⟨trivial, trivial⟩
      · dsimp only [rawImpl, implEDFPaperBucketRaw]
        exact (multiFGSafeS_deliverForgeE hSpec (2 + Δcka) qep _ qdf
          (Decidable.of_not_not fun hnl => hpt (Or.inl hnl)) s trivial).mono fun _ _ => ⟨trivial, trivial⟩
    unfold withWinEpDFMode; cases gMain
    · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [StateT.run_mk]; exact hstep.bind fun ⟨r', _⟩ hr => GuardedSafePost.pure ⟨hr.1, trivial⟩
    · simp only [↓reduceIte]; unfold withWinEpDF; dsimp only [StateT.run_mk]; exact hstep.bind fun ⟨r', _⟩ hr => GuardedSafePost.pure ⟨hr.1, trivial⟩
end ModeShortHelpers
section LibsignalBridges
variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
/-- `TwoModeMultiSessBounds` (`M = ((qep + 2) - healEpoch tL) * q`) for `multiSessPubToAD` on
`redFSAuthDFPaperMultiBucket`. -/
theorem redFSAuthDFPaperMultiBucket_twoModeMultiSessBounds
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hg : GuardedSMDFShort A) :
    TwoModeMultiSessBounds maxForwardJumps (2 * q)
      (((qep + 2) - healEpoch tL) * q) q
      (fun la (_ : Unit) =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep la tL par A)) := by
  have hComb : ∀ la,
      (redFSAuthDFPaperMultiBucket (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep la tL par A).IsQueryBoundP
        (fun x => badBucketQuery q qep tL
          (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) x = true) 0 :=
    fun la => redFSAuthDFPaperMultiBucket_badBucketQuery_zero
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
      (fun _ hm => Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB hm)
      q Δcka Δbucket qep hΔb tL par la A hq hsh
  refine
    { offRange := fun la _ => multiSessPubToAD_offRange protoSignalCodec _ (((qep + 2) - healEpoch tL) * q)
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [sessOffRange] at hx
          · simp only [sessOffRange] at hx; simp [badBucketQuery, hx])
      decBound := fun la _ => multiSessPubToAD_decBound protoSignalCodec _ q
        (Computational.Proofs.E2E.SessionAuthMultiDec.redFSAuthDFPaperMultiBucket_dec_onAnySess (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q Δcka Δbucket qep tL par la A hq)
      shortAD := fun la _ => multiSessPubToAD_shortAD protoSignalCodec _
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [onAnySess] at hx
          · have hbad : encBadMsg (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
                (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
                (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) (.inr q₀) = true := by
              rcases q₀ with (((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _) <;> exact hx
            simp [badBucketQuery, hbad])
      guardedShort := fun la _ => multiSessPubToAD_guardedShort protoSignalCodec _
        (Computational.Proofs.E2E.SessionAuthMultiShort.redFSAuthDFPaperMultiBucket_guardedMultiInjectShort (q + 1) C Dh encPt encT idOf lam hℓ Δcka Δbucket qep tL par la A hsh hg)
      oneADClass := fun la j _ => ⟨healEpoch tL + j / q, multiSessPubToAD_oneADClass protoSignalCodec _ j (healEpoch tL + j / q)
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [onSess] at hx
          · simp only [onSess, Bool.and_eq_true, decide_eq_true_eq] at hx; rcases hx with ⟨rfl, hout⟩
            have hany : onAnySess (fsOutsideClass (fun h : Header Pt => h.1) (healEpoch tL + sIdx / q)) (.inr ⟨sIdx, q₀⟩) = true := hout
            rw [onAnySess_fsOutsideClass_inr_spec (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
              (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))] at hany
            simp [badBucketQuery, hany])⟩ }

/-- `TwoModeMultiSessBounds` (`M = ((qep + 2) - healEpoch tL) * q`) for `multiSessPubToAD` on
each `gMain : Bool` branch of `redFSAuthDFPaperMultiBucketMode`. -/
theorem redFSAuthDFPaperMultiBucketMode_twoModeMultiSessBounds
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega)
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hg : GuardedSMDFShort A) :
    TwoModeMultiSessBounds maxForwardJumps (2 * q)
      (((qep + 2) - healEpoch tL) * q) q
      (fun la (_ : Unit) =>
        multiSessPubToAD protoSignalCodec
          (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh)
            (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
            lam Δcka Δbucket qep gMain la tL par A)) := by
  have hComb : ∀ la,
      (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka Δbucket qep gMain la tL par A).IsQueryBoundP
        (fun x => badBucketQuery q qep tL
          (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) x = true) 0 :=
    fun la => redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero
      (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
      (fun _ hm => Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB hm)
      q Δcka Δbucket qep hΔb gMain tL par la A hq hsh
  refine
    { offRange := fun la _ => multiSessPubToAD_offRange protoSignalCodec _ (((qep + 2) - healEpoch tL) * q)
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [sessOffRange] at hx
          · simp only [sessOffRange] at hx; simp [badBucketQuery, hx])
      decBound := fun la _ => multiSessPubToAD_decBound protoSignalCodec _ q
        (redFSAuthDFPaperMultiBucketMode_dec_onAnySess (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam q Δcka Δbucket qep gMain tL par la A hq)
      shortAD := fun la _ => multiSessPubToAD_shortAD protoSignalCodec _
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [onAnySess] at hx
          · have hbad : encBadMsg (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
                (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
                (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) (.inr q₀) = true := by
              rcases q₀ with (((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _) <;> exact hx
            simp [badBucketQuery, hbad])
      guardedShort := fun la _ => multiSessPubToAD_guardedShort protoSignalCodec _
        (redFSAuthDFPaperMultiBucketMode_guardedMultiInjectShort (q + 1) C Dh encPt encT idOf lam hℓ
          Δcka Δbucket qep gMain tL par la A hsh hg)
      oneADClass := fun la j _ => ⟨healEpoch tL + j / q, multiSessPubToAD_oneADClass protoSignalCodec _ j (healEpoch tL + j / q)
        ((hComb la).of_imp fun x hx => by
          rcases x with _ | ⟨sIdx, q₀⟩; · simp [onSess] at hx
          · simp only [onSess, Bool.and_eq_true, decide_eq_true_eq] at hx; rcases hx with ⟨rfl, hout⟩
            have hany : onAnySess (fsOutsideClass (fun h : Header Pt => h.1) (healEpoch tL + sIdx / q)) (.inr ⟨sIdx, q₀⟩) = true := hout
            rw [onAnySess_fsOutsideClass_inr_spec (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
              (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))] at hany
            simp [badBucketQuery, hany])⟩ }

/-- Uniform epoch-class (`k₀ := healEpoch tL + j / q`, independent of `gMain : Bool`) single-AD-class
query bound on `multiSessPubToAD` of `redFSAuthDFPaperMultiBucketMode`, matching the `honeAD`
premise of `localAuthDFPaperBucket_main_add_forgedHdr_le_fsAuthCompBoundWith_of_branches`. -/
theorem redFSAuthDFPaperMultiBucketMode_oneADClass_uniform
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q Δcka Δbucket qep : ℕ) (hΔb : 2 ≤ Δbucket := by omega) (tL : Option ℕ) (par : Bool)
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (la : Bool) (j : ℕ) :
    ∃ k₀ : ℕ, ∀ gMain : Bool,
      (multiSessPubToAD protoSignalCodec
        (redFSAuthDFPaperMultiBucketMode (q + 1) (dhScheme Dh)
          (CryptoGames.Ratchet.rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps)
          lam Δcka Δbucket qep gMain la tL par A)).IsQueryBoundP
        (fun t => onSess (fsOutsideClass
          (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) k₀) j t = true) 0 := by
  refine ⟨healEpoch tL + j / q, fun gMain => ?_⟩
  have hComb := redFSAuthDFPaperMultiBucketMode_badBucketQuery_zero
    (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam
    (fun _ hm => Computational.Proofs.ReductionDsl.Fig8Atomic.atomicShortPubB_imp_shortB hm)
    q Δcka Δbucket qep hΔb gMain tL par la A hq hsh
  exact multiSessPubToAD_oneADClass protoSignalCodec _ j (healEpoch tL + j / q)
    (hComb.of_imp fun x hx => by
      rcases x with _ | ⟨sIdx, q₀⟩; · simp [onSess] at hx
      · simp only [onSess, Bool.and_eq_true, decide_eq_true_eq] at hx; rcases hx with ⟨rfl, hout⟩
        have hany : onAnySess (fsOutsideClass (fun h : Header Pt => h.1) (healEpoch tL + sIdx / q)) (.inr ⟨sIdx, q₀⟩) = true := hout
        rw [onAnySess_fsOutsideClass_inr_spec (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
          (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))] at hany
        simp [badBucketQuery, hany])

theorem twoModeMultiSessBounds_coinBool {α : Type} {B qR M qd : ℕ}
    (Adv : Bool → Bool → α → MultiSessFsAdv Pt ℓ)
    (hTrue : TwoModeMultiSessBounds B qR M qd (Adv true))
    (hFalse : TwoModeMultiSessBounds B qR M qd (Adv false))
    (honeAD : ∀ la j o, ∃ k₀ : ℕ, ∀ gMain,
      (Adv gMain la o).IsQueryBoundP
        (fun t => onSess (fsOutsideClass (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1) k₀) j t = true) 0) :
    TwoModeMultiSessBounds B qR M qd (fun la o => sampleT Bool >>= fun gMain => Adv gMain la o) where
  offRange la o := sampleT_bind_isQueryBoundP_aux _ (fun _ => by simp [sessOffRange]) _
    fun gMain => by cases gMain; exact hFalse.offRange la o; exact hTrue.offRange la o
  decBound la o := sampleT_bind_isQueryBoundP_aux _ (fun _ => by simp [onAnySess]) _
    fun gMain => by cases gMain; exact hFalse.decBound la o; exact hTrue.decBound la o
  shortAD la o := sampleT_bind_isQueryBoundP_aux _ (fun _ => by simp [onAnySess]) _
    fun gMain => by cases gMain; exact hFalse.shortAD la o; exact hTrue.shortAD la o
  guardedShort la o := sampleT_guardedMultiInjectShort_bind_aux _
    fun gMain => by cases gMain; exact hFalse.guardedShort la o; exact hTrue.guardedShort la o
  oneADClass la j o := by
    obtain ⟨k₀, hk₀⟩ := honeAD la j o
    exact ⟨k₀, sampleT_bind_isQueryBoundP_aux _ (fun _ => by simp [onSess]) _ (hk₀ ·)⟩

theorem multiSessRealWinProb_add_eq_two_mul_coinBool
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (Adv : Bool → Bool → MultiSessFsAdv Pt ℓ) (la : Bool) :
    multiSessRealWinProb C ℓ encT idOf (Adv true) la +
      multiSessRealWinProb C ℓ encT idOf (Adv false) la =
    2 * multiSessRealWinProb C ℓ encT idOf
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la := by
  unfold multiSessRealWinProb
  rw [simulateQ_bind, StateT.run_bind, simulateQ_sessLift_sampleT_run_eq_aux]
  simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]; symm
  exact two_mul_evalDist_unif_bool_bind_aux (fun gMain =>
    (simulateQ (sessLift (lazyInit fsInit (fsImpl (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
      (CryptoGames.FSAEAD.Thm5.hp 0 0 la)))) (Adv gMain la)).run (fun _ => none) >>= fun x => pure x.1)

theorem multiSessEndWinProb_coinBool_eq_zero
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ)
    (Adv : Bool → Bool → MultiSessFsAdv Pt ℓ) (la : Bool)
    (hTrue : multiSessEndWinProb C ℓ encT idOf qR (Adv true) la = 0)
    (hFalse : multiSessEndWinProb C ℓ encT idOf qR (Adv false) la = 0) :
    multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la = 0 := by
  have h2 : 2 * multiSessEndWinProb C ℓ encT idOf qR
      (fun la' => sampleT Bool >>= fun gMain => Adv gMain la') la = 0 := by
    unfold multiSessEndWinProb at *; dsimp only at *
    rw [simulateQ_bind, StateT.run_bind, simulateQ_sessLift_sampleT_run_eq_aux]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] at *
    rw [two_mul_evalDist_unif_bool_bind_aux, hTrue, hFalse, add_zero]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
end LibsignalBridges
end
end Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFSMulti
