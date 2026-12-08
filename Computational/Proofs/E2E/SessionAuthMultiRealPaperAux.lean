/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDefs
public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Construction
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthRouter -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthFS -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.E2E.SessionAuthLazy
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Auxiliary Multi-Session Invariant and Eager-Key Helpers for `SessionAuthMultiRealPaper`

Provides `sessTag`, `pubFsSessImpl`, `AllSessLt`, `MultiSessIdxInv`, the `redFSAuthDFPaperMulti`
off-range bound, and eager local key-sampling helpers for `localAuthDFPaper_le_multiSessRealWinProb`.-/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiRealPaperAux

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult authLosingConditionsAvoided
  healedBy lastLeakGuessAdmissible)
open _root_.CryptoGames.SM.Engine (EState VP Policy Hooks HM TComp vSend vRecv transmitE challE
  deliverE injectE commitE abortE coinsE authOut liftH)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode PartyState
  hooksFSMulti initFSMultiRaw liftFSMulti lookupMultiF mkParties realParty
  regSessMulti regSessOptMulti rootFSMulti sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (EStateL LState eraseSt evalDist_bind_eq_zero
  hooksLocal initLocal lImpl localAuthDFPaper lookupFL regSess regSessOf rootL runLocDFPaper)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF specDF corrEPaper deliverForgeE implEDFPaper)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  dummyKey lAead lAeadR lChainPRG lFS lIdeal lPubOf)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (fwd fwd_inl fwd_inr lazyInit multiSessSpec
  sessLift sessLift_inl sessLift_inr sessLiftCore sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl fsInit fsSpec)

/-! ### 1. Multi-Session `pubFsSessImpl` Fusion (`sessLift impl ∘ sessTag`) -/

@[expose] def sessTag {Pt : Type} {ℓ : ℕ} (s : ℕ) :
    QueryImpl
      (unifSpec + fsSpec (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (OracleComp (unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)))
  | .inl n => liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)) (.inl n))
  | .inr q => liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)) (.inr ⟨s, q⟩))

theorem simulateQ_sessLift_sessTag {Pt : Type} {ℓ : ℕ} {σ α : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp))
    (s : ℕ)
    (inner : OracleComp (unifSpec + fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) α)
    (tbl : ℕ → σ) :
    (simulateQ (sessLift impl) (simulateQ (sessTag s) inner)).run tbl =
      (fun z => (z.1, Function.update tbl s z.2)) <$> (simulateQ (fwd impl) inner).run (tbl s) := by
  induction inner using OracleComp.inductionOn generalizing tbl with
  | pure a => simp
  | query_bind x k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rcases x with n | q
    · simp only [add_apply_inl, sessTag, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, sessLift_inl, fwd_inl, QueryImpl.ofLift_eq_id', PFunctor.Handler.liftTarget_apply,
        PFunctor.selfMonomial_B, QueryImpl.id'_apply, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, map_bind, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u tbl
    · simp only [add_apply_inr, sessTag, StateT.run_bind, fwd_inr, map_bind]
      have hstep :
          (simulateQ (sessLift impl) (liftM (OracleSpec.query
            (spec := unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
              (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32))
            (.inr ⟨s, q⟩)))).run tbl =
          (fun r => (r.1, Function.update tbl s r.2)) <$> (impl q).run (tbl s) := by
        simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
          sessLift_inr, sessLiftCore, StateT.run_mk]; rfl
      erw [hstep]; simp only [bind_map_left]
      exact bind_congr fun z => by rw [ih z.1 (Function.update tbl s z.2), Function.update_self]; simp [Function.update_idem]

@[expose] def pubFsSessImpl {Pt : Type} {ℓ : ℕ} {σ : Type}
    (impl : QueryImpl (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp)) :
    QueryImpl
      (_root_.CryptoGames.FSAEAD.spec
        (_root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
        (_root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      (StateT (Bool × σ) ProbComp) :=
  fun q => StateT.mk fun (ended0, h0) => do
    let ((ans, ended0'), h0') ←
      (simulateQ (fwd impl)
        ((_root_.CryptoGames.FSAEAD.pubRedImpl
          (SS := _root_.CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
          (RS := _root_.CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
          (AD := Header Pt) (M := Plain ℓ)
          (fun c : ℕ × LibsignalCiphertextWithSalt32 => lPubOf protoSignalCodec c.2)
          (.inr q)).run ended0)).run h0
    return (ans, (ended0', h0'))

/-! ### 2. `AllSessLt` Combinators for `sessOffRange M_sess` -/

inductive AllSessLt (M_sess : ℕ) {SS RS T M E : Type} :
    {α : Type} →
      OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α →
      Prop where
  | pure {α : Type} (a : α) : AllSessLt M_sess (pure a)
  | coin {α : Type} (n : ℕ)
      (k : Fin (n + 1) →
        OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α) :
      (∀ u, AllSessLt M_sess (k u)) →
      AllSessLt M_sess
        (liftM (OracleSpec.query
          (spec := unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E))
          (.inl n)) >>= k)
  | sess {α : Type} (s : ℕ) (hs : s < M_sess)
      (q_fs : (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain)
      (k : (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)).Range (.inr ⟨s, q_fs⟩) →
        OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α) :
      (∀ u, AllSessLt M_sess (k u)) →
      AllSessLt M_sess
        (liftM (OracleSpec.query
          (spec := unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E))
          (.inr ⟨s, q_fs⟩)) >>= k)

theorem AllSessLt.bind_support {M_sess : ℕ} {SS RS T M E α β : Type}
    {oa : OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α}
    {k : α → OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) β}
    (hoa : AllSessLt M_sess oa)
    (hk : ∀ a ∈ support oa, AllSessLt M_sess (k a)) :
    AllSessLt M_sess (oa >>= k) := by
  induction hoa with
  | pure a => rw [pure_bind]; exact hk a (by simp)
  | coin n r _ ih => rw [bind_assoc]; exact .coin n _ fun u => ih u fun a ha => hk a (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query _ u, ha⟩)
  | sess s hs q_fs r _ ih => rw [bind_assoc]; exact .sess s hs q_fs _ fun u => ih u fun a ha => hk a (by rw [mem_support_bind_iff]; exact ⟨u, mem_support_query _ u, ha⟩)

theorem AllSessLt.map {M_sess : ℕ} {SS RS T M E α β : Type}
    (f : α → β)
    {oa : OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α}
    (hoa : AllSessLt M_sess oa) :
    AllSessLt M_sess (f <$> oa) := by
  rw [map_eq_bind_pure_comp]; exact hoa.bind_support fun a _ => .pure (f a)

set_option synthInstance.maxHeartbeats 200000 in
theorem AllSessLt.liftProbComp {M_sess : ℕ} {SS RS T M E α : Type}
    (c : ProbComp α) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      (liftM c :
        OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α) := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa using AllSessLt.pure a
  | query_bind n r ih =>
    change AllSessLt M_sess (simulateQ _ (liftM (query n) >>= r))
    simp only [simulateQ_bind, simulateQ_query]; exact .coin n _ fun u => ih u

set_option synthInstance.maxHeartbeats 200000 in
private theorem AllSessLt.ofSampleT {M_sess : ℕ} {SS RS T M E α : Type} [SampleableType α] :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      (sampleT (tspec := FSMultiSpec SS RS T M E) α) := by
  unfold sampleT FSMultiSpec; exact AllSessLt.liftProbComp ($ᵗ α : ProbComp α)

private theorem AllSessLt.liftSampleT {M_sess : ℕ} {SS RS T M E HS α : Type}
    [SampleableType α] (h : HS) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      ((StateT.lift (sampleT (tspec := FSMultiSpec SS RS T M E) α)).run h) :=
  AllSessLt.ofSampleT.bind_support fun _ _ => .pure _

theorem AllSessLt.to_isQueryBoundP {M_sess : ℕ} {SS RS T M E α : Type}
    {oa : OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α}
    (hoa : AllSessLt M_sess oa) :
    oa.IsQueryBoundP (fun t => sessOffRange M_sess t = true) 0 := by
  induction hoa with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | coin n r _ ih =>
    have hf : sessOffRange M_sess (.inl n : ℕ ⊕ (_ : ℕ) × (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain) = false := rfl
    rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [hf]), fun u => by simpa [hf] using ih u⟩
  | sess s hs q_fs r _ ih =>
    have hf : sessOffRange M_sess (.inr ⟨s, q_fs⟩) = false := by simp [sessOffRange]; omega
    rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl (by simp [hf]), fun u => by simpa [hf] using ih u⟩

theorem liftFSMulti_allSessLt {T RSt K I SS RS M E α : Type} {M_sess sIdx : ℕ}
    (hs : sIdx < M_sess) (h : FSMultiState T RSt K I E)
    (x : _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    AllSessLt M_sess ((liftFSMulti (T := T) sIdx x).run h) := by
  unfold liftFSMulti StateT.lift
  refine AllSessLt.bind_support ?_ fun a _ => .pure (a, h)
  induction x using OracleComp.inductionOn with
  | pure a => simpa using AllSessLt.pure a
  | query_bind t r ih =>
    rw [simulateQ_query_bind]
    rcases t with n | qfs
    · exact .coin n _ fun u => ih u
    · exact .sess sIdx hs qfs _ fun u => ih u

private abbrev AllSpec {SS RS T M E α : Type} (M_sess : ℕ) (Post : α → Prop)
    (oa : OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α) : Prop :=
  AllSessLt M_sess oa ∧ ∀ z ∈ support oa, Post z

private theorem AllSpec.pure {SS RS T M E α : Type} {M_sess : ℕ} {Post : α → Prop} {a : α} (ha : Post a) :
    AllSpec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess Post (Pure.pure a) :=
  ⟨.pure a, fun z hz => by simp only [support_pure, Set.mem_singleton_iff] at hz; exact hz ▸ ha⟩

private theorem AllSpec.bind {SS RS T M E α β : Type} {M_sess : ℕ} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) α}
    {k : α → OracleComp (unifSpec + multiSessSpec (_root_.CryptoGames.FSAEAD.spec SS RS (Header T) M E)) β}
    (h : AllSpec M_sess P oa) (hk : ∀ a, P a → AllSpec M_sess Q (k a)) : AllSpec M_sess Q (oa >>= k) :=
  ⟨h.1.bind_support fun a ha => (hk a (h.2 a ha)).1,
   fun z hz => by rw [mem_support_bind_iff] at hz; rcases hz with ⟨a, ha, hz⟩; exact (hk a (h.2 a ha)).2 z hz⟩

private theorem AllSpec.liftSampleT {SS RS T M E HS α : Type} [SampleableType α] {M_sess : ℕ} (h : HS) :
    AllSpec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess (fun w : α × HS => w.2 = h)
      ((StateT.lift (sampleT (tspec := FSMultiSpec SS RS T M E) α)).run h) :=
  ⟨AllSessLt.liftSampleT h, fun w hw => by
    change w ∈ support (sampleT (tspec := FSMultiSpec SS RS T M E) α >>= fun a => Pure.pure (a, h)) at hw
    rw [mem_support_bind_iff] at hw; rcases hw with ⟨_, _, hw⟩
    simp only [support_pure, Set.mem_singleton_iff] at hw; exact (Prod.ext_iff.mp hw).2⟩

private theorem AllSpec.liftFSMultiRun {T RSt K I SS RS M E α : Type} {M_sess sIdx : ℕ}
    (hs : sIdx < M_sess) (h : FSMultiState T RSt K I E)
    (x : _root_.CryptoGames.FSAEAD.AdversaryComp SS RS (Header T) M E α) :
    AllSpec M_sess (fun u : α × FSMultiState T RSt K I E => u.2 = h) ((liftFSMulti (T := T) sIdx x).run h) :=
  ⟨liftFSMulti_allSessLt hs h x, fun u hu => by
    unfold liftFSMulti at hu
    change u ∈ support (simulateQ _ x >>= fun a => Pure.pure (a, h)) at hu
    rw [mem_support_bind_iff] at hu; rcases hu with ⟨_, _, hu⟩
    simp only [support_pure, Set.mem_singleton_iff] at hu; exact (Prod.ext_iff.mp hu).2⟩

/-! ### 3. Zero-Probability Shortcuts & Lookahead Inject Helper -/

theorem localAuthDFPaper_eq_zero_of_not_validGuess
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E)
    (lam : I) (Δcka qep : ℕ) (tL : Option ℕ) (t : ℕ)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = false)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthDFPaper cka prng fs lam Δcka qep tL t A] {true} = 0 := by
  unfold localAuthDFPaper runLocDFPaper
  refine evalDist_bind_eq_zero _ _ fun r _ => ?_
  rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
  · simp
  · refine evalDist_bind_eq_zero _ _ fun r' _ => ?_
    simp [authOut, Mode.policy, authLosingConditionsAvoided, hvg]

theorem injectL_lookahead_some_accepted {MK CK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq C]
    (ae : AEADScheme MK (ℕ × AD) M C) (G : ℕ → _root_.PRGScheme CK (CK × MK)) (maxSkip : ℕ)
    {k : CK}
    {stR : _root_.CryptoGames.FSAEAD.State
      (_root_.CryptoGames.FSAEAD.RatchetSenderState CK)
      (_root_.CryptoGames.FSAEAD.RatchetReceiverState CK MK) AD M (ℕ × C)}
    {sM sL : _root_.CryptoGames.FSAEAD.Thm5.HSt CK MK AD M C}
    (hsync : _root_.CryptoGames.FSAEAD.Thm5.Ends.SyncRML ae G k stR sM sL)
    (a : AD) (i : ℕ) (e : C) (msg : M)
    (hend : sM.1.ended = false)
    (hany : (sM.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false)
    (hcont : i ∉ sM.1.skipped)
    (hout : ¬ (i ≤ sM.1.receiverIdx ∨ maxSkip < i - sM.1.receiverIdx - 1))
    (_hlt : sM.1.lastSentIdx < i)
    (hdec : ae.dec (_root_.CryptoGames.FSAEAD.Thm5.Ends.keyAt G k (i - 1)) (i, a) e = some msg) :
    ∃ sL',
      (_root_.CryptoGames.FSAEAD.Thm5.injectH ae G maxSkip
        (_root_.CryptoGames.FSAEAD.Thm5.hp 0 0 true) (_root_.CryptoGames.FSAEAD.Thm5.DG G)
        (none : Option (_root_.CryptoGames.FSAEAD.Thm5.SpecialOps AD M C ProbComp))
        (a, i, e)).run sL = pure (some (.accepted i (some msg)), sL') := by
  have hsL1 := hsync.sL_eq
  unfold _root_.CryptoGames.FSAEAD.Thm5.injectH
  simp only [StateT.run_bind, _root_.CryptoGames.FSAEAD.Thm5.getH_run, pure_bind,
    show sL.1.ended = false by rw [hsL1]; exact hend,
    show (sL.1.inTransit.any (fun r => r.ad == a && r.ct == (i, e))) = false by rw [hsL1]; exact hany,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    _root_.CryptoGames.FSAEAD.Thm5.Ends.receiveH_none_run_of_in_window ae G maxSkip true
      hsync.wf_seedL a e (by rw [hsL1]; exact hcont) (by rw [hsL1]; exact hout) (by simp),
    hdec, _root_.CryptoGames.FSAEAD.Thm5.modifyH_run, StateT.run_pure]
  exact ⟨_, rfl⟩

/-! ### 4. `MultiSessIdxInv` & `HooksFSMulti` Session-Index Specs -/

structure MultiSessIdxInv {Γ T RSt SS RS K I M E : Type}
    (M_sess rem : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)) : Prop where
  vS_lt : ∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) → sIdx < es.h.sessions.length
  vR_lt : ∀ P ep sIdx, (es.g.st P).vR ep = some (.inr sIdx) → sIdx < es.h.sessions.length
  cache_lt : ∀ ep Tc σc k sIdx,
    es.h.cache ep = some (Tc, σc, k, some sIdx) → sIdx < es.h.sessions.length
  len_le : es.h.sessions.length + rem ≤ M_sess

theorem lookupMultiF_allSessLt {T RSt K I SS RS M E : Type}
    [DecidableEq I] [SampleableType K] {M_sess : ℕ}
    (Ik : I) (h : FSMultiState T RSt K I E) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      ((lookupMultiF Ik).run h) ∧
    ∀ z ∈ support ((lookupMultiF (SS := SS) (RS := RS) (M := M) Ik).run h),
      z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧ z.2.book = h.book ∧ z.2.lfWin = h.lfWin := by
  change AllSpec M_sess _ _; unfold lookupMultiF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases h.table.lookup Ik with
  | some k => simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind, pure_bind, StateT.run_modify, StateT.run_pure]
    exact (AllSpec.liftSampleT h).bind fun ⟨_, h1⟩ hh1 => by rw [hh1]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩

theorem regSessMulti_spec {T RSt K I SS RS M E : Type}
    [DecidableEq I] {M_sess : ℕ}
    (Ik : I) (h : FSMultiState T RSt K I E) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      ((regSessMulti Ik).run h) ∧
    ∀ z ∈ support ((regSessMulti (SS := SS) (RS := RS) (M := M) Ik).run h),
      z.1 < z.2.sessions.length ∧
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      z.2.cache = h.cache ∧ z.2.book = h.book ∧ z.2.lfWin = h.lfWin := by
  change AllSpec M_sess _ _; unfold regSessMulti; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hmem : Ik ∈ h.sessions
  · simp only [hmem, ↓reduceIte, StateT.run_pure]
    exact AllSpec.pure ⟨List.idxOf_lt_length_of_mem hmem, le_rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  · simp only [hmem, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure]
    exact AllSpec.pure ⟨by simp [List.length_append], by simp [List.length_append], by simp [List.length_append], rfl, rfl, rfl⟩

theorem regSessOptMulti_spec {T RSt K I SS RS M E : Type}
    [DecidableEq I] {M_sess : ℕ}
    (sid : Option I) (h : FSMultiState T RSt K I E) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      ((regSessOptMulti sid).run h) ∧
    ∀ z ∈ support ((regSessOptMulti (SS := SS) (RS := RS) (M := M) sid).run h),
      (∀ sIdx, z.1 = some sIdx → sIdx < z.2.sessions.length) ∧
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      z.2.cache = h.cache ∧ z.2.book = h.book ∧ z.2.lfWin = h.lfWin := by
  change AllSpec M_sess _ _; unfold regSessOptMulti
  cases sid with
  | none => simp only [StateT.run_pure]; exact AllSpec.pure ⟨by rintro _ ⟨⟩, le_rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  | some Ik =>
    rw [StateT.run_map, map_eq_bind_pure_comp]
    exact AllSpec.bind (regSessMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) Ik h)
      fun _ ⟨hlt, h1, h2, hc, hb, hlf⟩ => AllSpec.pure ⟨by rintro _ ⟨⟩; exact hlt, h1, h2, hc, hb, hlf⟩

theorem rootFSMulti_spec {KR RSt I K T SS RS M E : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (prng : PRFPRNG KR RSt I K) (mo : Mode) (ep : ℕ) (Ik : I) (σ : RSt)
    (h : FSMultiState T RSt K I E) :
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess
      ((rootFSMulti prng mo ep Ik σ).run h) ∧
    ∀ z ∈ support ((rootFSMulti (SS := SS) (RS := RS) (M := M) prng mo ep Ik σ).run h),
      z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧ z.2.book = h.book ∧ z.2.lfWin = h.lfWin := by
  change AllSpec M_sess _ _; unfold rootFSMulti; split_ifs
  · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩
  · simp only [StateT.run_bind, StateT.run_pure]
    exact (AllSpec.liftSampleT h).bind fun ⟨_, h1⟩ hh1 => (AllSpec.liftSampleT h1).bind fun ⟨_, h2⟩ hh2 => by
      dsimp only at hh1 hh2; rw [hh2, hh1]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩
  · simp only [StateT.run_bind, StateT.run_pure]
    exact AllSpec.bind (lookupMultiF_allSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) Ik h)
      fun _ hp => AllSpec.pure hp
  · simp only [StateT.run_bind, StateT.run_pure]
    exact (AllSpec.liftSampleT h).bind fun ⟨_, h1⟩ hh1 => by
      dsimp only at hh1; rw [hh1]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩
  · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, rfl, rfl⟩

theorem startSend_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (γ : Γ) (σ : RSt) (r : Option CCoins)
    (h : FSMultiState T RSt K I E)
    (hcache : ∀ ep' Tc σc k sIdx,
      h.cache ep' = some (Tc, σc, k, some sIdx) → sIdx < h.sessions.length) :
    let m := ((hooksFSMulti cka prng fs Δcka mo false la).startSend ctx P ep γ σ r).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess m ∧
    ∀ z ∈ support m,
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      (∀ v, z.1 = some v → ∀ sIdx, v.2.2.2 = .inr sIdx → sIdx < z.2.sessions.length) ∧
      (∀ ep' Tc σc k sIdx,
        z.2.cache ep' = some (Tc, σc, k, some sIdx) → sIdx < z.2.sessions.length) := by
  intro m; change AllSpec M_sess _ m; dsimp only [m, hooksFSMulti]
  cases r with
  | none =>
    simp only [StateT.run_bind]
    refine (AllSpec.liftSampleT h).bind fun ⟨coins, h0⟩ hh0 => ?_; dsimp only at hh0; rw [hh0]
    refine AllSpec.bind (rootFSMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) prng mo ep (cka.send γ coins).2.2 σ h)
      fun ⟨⟨σ', k0, sid⟩, h1⟩ ⟨hse1, hca1, _, _⟩ => ?_
    refine AllSpec.bind (regSessOptMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) sid h1)
      fun ⟨optIdx, h2⟩ ⟨hv_lt, hv_le1, hv_le2, hvcache, _, _⟩ => ?_
    simp only [StateT.run_modify, pure_bind, StateT.run_pure]; dsimp only at hse1 hca1 hv_lt hv_le1 hv_le2 hvcache
    have hl1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
    refine AllSpec.pure ?_; dsimp only; refine ⟨by omega, by omega, ?_, ?_⟩
    · rintro _ ⟨⟩ sIdx hs; cases hopt : optIdx with
      | none => simp [hopt] at hs
      | some idx => simp only [hopt, Sum.inr.injEq] at hs; subst hs; exact hv_lt idx hopt
    · intro ep' Tc σc k sIdx hce; by_cases hep : ep' = ep
      · subst hep; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hce; exact hv_lt sIdx hce.2.2.2
      · simp only [Function.update_of_ne hep, hvcache, hca1] at hce; exact lt_of_lt_of_le (hcache ep' Tc σc k sIdx hce) (by omega)
  | some coins =>
    simp only [StateT.run_bind, StateT.run_pure, pure_bind]
    refine AllSpec.bind (rootFSMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) prng mo ep (cka.send γ coins).2.2 σ h)
      fun ⟨⟨σ', k0, sid⟩, h1⟩ ⟨hse1, hca1, _, _⟩ => ?_
    refine AllSpec.bind (regSessOptMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) sid h1)
      fun ⟨optIdx, h2⟩ ⟨hv_lt, hv_le1, hv_le2, hvcache, _, _⟩ => ?_
    simp only [StateT.run_modify]; dsimp only at hse1 hca1 hv_lt hv_le1 hv_le2 hvcache
    have hl1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
    refine AllSpec.pure ?_; dsimp only; refine ⟨by omega, by omega, ?_, ?_⟩
    · rintro _ ⟨⟩ sIdx hs; cases hopt : optIdx with
      | none => simp [hopt] at hs
      | some idx => simp only [hopt, Sum.inr.injEq] at hs; subst hs; exact hv_lt idx hopt
    · intro ep' Tc σc k sIdx hce; by_cases hep : ep' = ep
      · subst hep; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hce; exact hv_lt sIdx hce.2.2.2
      · simp only [Function.update_of_ne hep, hvcache, hca1] at hce; exact lt_of_lt_of_le (hcache ep' Tc σc k sIdx hce) (by omega)

theorem startRecv_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (γ : Γ) (σ : RSt) (Tn : T)
    (h : FSMultiState T RSt K I E)
    (hcache : ∀ ep' Tc σc k sIdx,
      h.cache ep' = some (Tc, σc, k, some sIdx) → sIdx < h.sessions.length) :
    let m := ((hooksFSMulti cka prng fs Δcka mo false la).startRecv ctx P ep γ σ Tn).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess m ∧
    ∀ z ∈ support m,
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      (∀ inner, z.1 = some (some inner) → ∀ sIdx, inner.2.2 = .inr sIdx → sIdx < z.2.sessions.length) ∧
      z.2.cache = h.cache := by
  intro m; change AllSpec M_sess _ m; dsimp only [m, hooksFSMulti]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases hce : h.cache ep with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs
    · simp only [StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, by rintro _ ⟨⟩, rfl⟩
    · simp only [StateT.run_bind]
      refine AllSpec.bind (lookupMultiF_allSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) (cka.receive γ Tn).2 h)
        fun ⟨_, h1⟩ ⟨hse1, hca1, _, _⟩ => ?_
      refine AllSpec.bind (regSessMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) (cka.receive γ Tn).2 h1)
        fun ⟨sIdx, h2⟩ ⟨hv_lt, hv_le1, hv_le2, hvca, _, _⟩ => ?_
      simp only [StateT.run_pure]; dsimp only at hse1 hca1 hv_lt hv_le1 hv_le2 hvca
      have hl1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
      refine AllSpec.pure ?_; dsimp only; exact ⟨by omega, by omega, by rintro _ ⟨⟩ _ ⟨⟩; exact hv_lt, hvca.trans hca1⟩
    · simp only [StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, by rintro _ ⟨⟩, rfl⟩
  | some quad =>
    rcases quad with ⟨Tc, σc, k, optIdx⟩
    by_cases hT : Tc = Tn
    · simp only [hT, ↓reduceIte, StateT.run_pure]
      refine AllSpec.pure ⟨le_rfl, Nat.le_succ _, ?_, rfl⟩
      rintro _ ⟨⟩ sIdx hs; cases optIdx with
      | none => simp at hs
      | some idx => simp only [Sum.inr.injEq] at hs; subst hs; exact hcache ep Tc σc k idx hce
    · simp only [hT, ↓reduceIte, Bool.false_eq_true]; split_ifs
      · simp only [StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, by rintro _ ⟨⟩, rfl⟩
      · simp only [StateT.run_bind]
        refine AllSpec.bind (lookupMultiF_allSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) (cka.receive γ Tn).2 h)
          fun ⟨_, h1⟩ ⟨hse1, hca1, _, _⟩ => ?_
        refine AllSpec.bind (regSessMulti_spec (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (M_sess := M_sess) (cka.receive γ Tn).2 h1)
          fun ⟨sIdx, h2⟩ ⟨hv_lt, hv_le1, hv_le2, hvca, _, _⟩ => ?_
        simp only [StateT.run_pure]; dsimp only at hse1 hca1 hv_lt hv_le1 hv_le2 hvca
        have hl1 : h1.sessions.length = h.sessions.length := congrArg List.length hse1
        refine AllSpec.pure ?_; dsimp only; exact ⟨by omega, by omega, by rintro _ ⟨⟩ _ ⟨⟩; exact hv_lt, hvca.trans hca1⟩
      · simp only [StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, by rintro _ ⟨⟩, rfl⟩

theorem fsSend_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (ssv : SS ⊕ ℕ) (hdr : Header T) (m : M) (pair : Option (M × M))
    (h : FSMultiState T RSt K I E)
    (hssv : ∀ sIdx, ssv = .inr sIdx → sIdx < h.sessions.length)
    (hlen : h.sessions.length ≤ M_sess) :
    let act := ((hooksFSMulti cka prng fs Δcka mo false la).fsSend ctx P ep ssv hdr m pair).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess act ∧
    ∀ z ∈ support act,
      z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
      (∀ p, z.1 = some p → ∀ sIdx, p.1 = .inr sIdx → sIdx < z.2.sessions.length) := by
  intro act; change AllSpec M_sess _ act; dsimp only [act, hooksFSMulti]
  rcases ssv with ss | sIdx
  · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩⟩
  · have hs_lt : sIdx < h.sessions.length := hssv sIdx rfl
    have hs_M : sIdx < M_sess := lt_of_lt_of_le hs_lt hlen
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hc1 : (!(ctx.safeCh (2 + Δcka) P) && !((h.book sIdx).getD {}).sCorr) = true
    · simp only [hc1, ↓reduceIte]; cases la
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        refine (AllSpec.liftFSMultiRun hs_M h _).bind fun ⟨cRes, h0⟩ hh0 => ?_; dsimp only at hh0; rw [hh0]
        rcases cRes with _ | _
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
        · simp only [StateT.run_bind, StateT.run_modify, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
          rcases pair with _ | ⟨m₀, m₁⟩ <;>
          · simp only [StateT.run_bind]
            refine (AllSpec.liftFSMultiRun hs_M _ _).bind fun ⟨e?, h2⟩ hh2 => ?_; dsimp only at hh2; rw [hh2]
            rcases e? with _ | e
            · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
            · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
              exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩
      · simp only [↓reduceIte, Bool.not_false, StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
    · simp only [hc1, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      rcases pair with _ | ⟨m₀, m₁⟩ <;>
      · simp only [StateT.run_bind]
        refine (AllSpec.liftFSMultiRun hs_M _ _).bind fun ⟨e?, h2⟩ hh2 => ?_; dsimp only at hh2; rw [hh2]
        rcases e? with _ | e
        · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩

theorem fsRecv_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (rsv : RS ⊕ ℕ) (hdr : Header T) (e : E)
    (rec : Option (Record M (Header T × E)))
    (h : FSMultiState T RSt K I E)
    (hrsv : ∀ sIdx, rsv = .inr sIdx → sIdx < h.sessions.length)
    (hlen : h.sessions.length ≤ M_sess) :
    let act := ((hooksFSMulti cka prng fs Δcka mo false la).fsRecv ctx P ep rsv hdr e rec).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess act ∧
    ∀ z ∈ support act,
      z.2.sessions = h.sessions ∧ z.2.cache = h.cache ∧
      (∀ tri, z.1 = some (some tri) → ∀ sIdx, tri.1 = .inr sIdx → sIdx < z.2.sessions.length) := by
  intro act; change AllSpec M_sess _ act; dsimp only [act, hooksFSMulti]
  rcases rsv with rs | sIdx
  · simp only [StateT.run_pure]
    exact AllSpec.pure ⟨rfl, rfl, fun _ htri _ hidx => by cases hrcv : fs.receive rs hdr e <;> simp [hrcv] at htri; subst htri; simp at hidx⟩
  · have hs_lt : sIdx < h.sessions.length := hrsv sIdx rfl
    have hs_M : sIdx < M_sess := lt_of_lt_of_le hs_lt hlen
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hc1 : ((((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isNone &&
        !(_root_.CryptoGames.SM.healedBy ctx.tL (2 + Δcka) ep) && !((h.book sIdx).getD {}).sCorr) = true
    · simp only [hc1, ↓reduceIte]; cases la
      · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        refine (AllSpec.liftFSMultiRun hs_M h _).bind fun ⟨cRes, h0⟩ hh0 => ?_; dsimp only at hh0; rw [hh0]
        rcases cRes with _ | _
        · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
        · simp only [StateT.run_bind, StateT.run_modify, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind]
          (by_cases hm : (((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isSome = true <;>
            simp only [hm, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]) <;>
          · refine (AllSpec.liftFSMultiRun hs_M _ _).bind fun ⟨res, h2⟩ hh2 => ?_; dsimp only at hh2; rw [hh2]
            rcases res with _ | (_ | ⟨i, mo'⟩)
            · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
            · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
            · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
              · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
              · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
                rcases mo' with _ | m
                · rcases rec with _ | _ <;> simp only [StateT.run_pure]
                  · exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
                  · exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩
                · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩
      · simp only [↓reduceIte, Bool.not_false, StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
    · simp only [hc1, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      (by_cases hm : (((h.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e))).isSome = true <;>
        simp only [hm, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]) <;>
      · refine (AllSpec.liftFSMultiRun hs_M _ _).bind fun ⟨res, h2⟩ hh2 => ?_; dsimp only at hh2; rw [hh2]
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
        · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
        · simp only [StateT.run_bind, StateT.run_get, pure_bind]; split_ifs
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
            rcases mo' with _ | m
            · rcases rec with _ | _ <;> simp only [StateT.run_pure]
              · exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩⟩
              · exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩
            · simp only [StateT.run_pure]; exact AllSpec.pure ⟨rfl, rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact hs_lt⟩

theorem reveal_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (h : FSMultiState T RSt K I E)
    (hvp : ∀ sIdx, vp.vS = some (.inr sIdx) → sIdx < h.sessions.length)
    (hlen : h.sessions.length ≤ M_sess) :
    let act := ((hooksFSMulti cka prng fs Δcka mo false la).reveal ctx P vp).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess act ∧
    ∀ z ∈ support act, z.2.sessions = h.sessions ∧ z.2.cache = h.cache := by
  intro act; change AllSpec M_sess _ act; dsimp only [act, hooksFSMulti]
  rcases hvS : vp.vS with _ | (ss | sIdx)
  · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact AllSpec.pure ⟨rfl, rfl⟩
  · simp only [pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact AllSpec.pure ⟨rfl, rfl⟩
  · have hs_M : sIdx < M_sess := lt_of_lt_of_le (hvp sIdx hvS) hlen
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine (AllSpec.liftFSMultiRun hs_M h _).bind fun ⟨o, h1⟩ hh1 => ?_; dsimp only at hh1; rw [hh1]
      rcases o with _ | _
      · simp only [StateT.run_pure, pure_bind]; exact AllSpec.pure ⟨rfl, rfl⟩
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]; split_ifs <;> simp only [StateT.run_pure] <;> exact AllSpec.pure ⟨rfl, rfl⟩
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact AllSpec.pure ⟨rfl, rfl⟩

theorem vSend_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (h : FSMultiState T RSt K I E)
    (hvpS : ∀ sIdx, vp.vS = some (.inr sIdx) → sIdx < h.sessions.length)
    (hvpR : ∀ ep sIdx, vp.vR ep = some (.inr sIdx) → sIdx < h.sessions.length)
    (hcache : ∀ ep Tc σc k sIdx, h.cache ep = some (Tc, σc, k, some sIdx) → sIdx < h.sessions.length)
    (hlen : h.sessions.length + 1 ≤ M_sess) :
    let act := (vSend (hooksFSMulti cka prng fs Δcka mo false la) ctx P vp m pair r).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess act ∧
    ∀ z ∈ support act,
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      (∀ ep Tc σc k sIdx, z.2.cache ep = some (Tc, σc, k, some sIdx) → sIdx < z.2.sessions.length) ∧
      (∀ vp' c, z.1 = some (vp', c) →
        (∀ sIdx, vp'.vS = some (.inr sIdx) → sIdx < z.2.sessions.length) ∧
        (∀ ep sIdx, vp'.vR ep = some (.inr sIdx) → sIdx < z.2.sessions.length)) := by
  intro act; change AllSpec M_sess _ act; dsimp only [act, vSend]
  by_cases hsend : vp.id.sendsIn (vp.tcur + 1) = true
  · simp only [hsend, ↓reduceIte, StateT.run_bind]
    refine AllSpec.bind (startSend_fsm_spec (SS := SS) (RS := RS) (M := M) (M_sess := M_sess) cka prng fs Δcka mo la ctx P (vp.tcur + 1) vp.γ vp.root r h hcache)
      fun ⟨o, h1⟩ ⟨hl1, hl2, hss, hca⟩ => ?_
    rcases o with _ | ⟨γ', T', σ', ss⟩
    · simp only [pure_bind, StateT.run_pure]; exact AllSpec.pure ⟨hl1, hl2, hca, by rintro _ _ ⟨⟩⟩
    · simp only [pure_bind, StateT.run_bind]
      refine AllSpec.bind (fsSend_fsm_spec (M_sess := M_sess) cka prng fs Δcka mo la ctx P (vp.tcur + 1) ss (vp.tcur + 1, some T') m pair h1
        (fun sIdx hs' => hss _ rfl sIdx hs') (hl2.trans hlen)) fun ⟨res, h2⟩ ⟨hus, huc, hup⟩ => ?_
      rcases res with _ | ⟨v', e⟩ <;> simp only [StateT.run_pure]
      · exact AllSpec.pure ⟨hus ▸ hl1, hus ▸ hl2, fun ep Tc σc k sIdx hc => hus ▸ hca ep Tc σc k sIdx (huc ▸ hc), by rintro _ _ ⟨⟩⟩
      · exact AllSpec.pure ⟨hus ▸ hl1, hus ▸ hl2, fun ep Tc σc k sIdx hc => hus ▸ hca ep Tc σc k sIdx (huc ▸ hc), by
          rintro _ _ ⟨⟩; exact ⟨fun sIdx hs' => hup (v', e) rfl sIdx (Option.some.inj hs'), fun ep sIdx hr => hus ▸ lt_of_lt_of_le (hvpR ep sIdx hr) hl1⟩⟩
  · simp only [hsend, Bool.false_eq_true, ↓reduceIte, pure_bind]
    rcases hvS : vp.vS with _ | v
    · simp only [StateT.run_pure]
      exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, hcache, by rintro _ _ ⟨⟩; exact ⟨fun _ h' => by simp [hvS] at h', hvpR⟩⟩
    · simp only [StateT.run_bind]
      refine AllSpec.bind (fsSend_fsm_spec (M_sess := M_sess) cka prng fs Δcka mo la ctx P vp.tcur v (vp.tcur, vp.curCkaMsg) m pair h
        (fun sIdx hs' => hvpS sIdx (hvS.trans (congrArg some hs'))) (Nat.le_of_succ_le hlen)) fun ⟨res, h2⟩ ⟨hus, huc, hup⟩ => ?_
      rcases res with _ | ⟨v', e⟩ <;> simp only [StateT.run_pure]
      · exact AllSpec.pure ⟨by rw [hus], by rw [hus]; exact Nat.le_succ _, fun ep Tc σc k sIdx hc => hus ▸ hcache ep Tc σc k sIdx (huc ▸ hc), by rintro _ _ ⟨⟩⟩
      · exact AllSpec.pure ⟨by rw [hus], by rw [hus]; exact Nat.le_succ _, fun ep Tc σc k sIdx hc => hus ▸ hcache ep Tc σc k sIdx (huc ▸ hc), by
          rintro _ _ ⟨⟩; exact ⟨fun sIdx hs' => hup (v', e) rfl sIdx (Option.some.inj hs'), fun ep sIdx hr => hus ▸ hvpR ep sIdx hr⟩⟩

theorem vRecv_fsm_spec {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K] {M_sess : ℕ}
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka : ℕ) (mo : Mode) (la : Bool)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (c : Header T × E) (rec : Option (Record M (Header T × E)))
    (h : FSMultiState T RSt K I E)
    (hvpS : ∀ sIdx, vp.vS = some (.inr sIdx) → sIdx < h.sessions.length)
    (hvpR : ∀ ep sIdx, vp.vR ep = some (.inr sIdx) → sIdx < h.sessions.length)
    (hcache : ∀ ep Tc σc k sIdx, h.cache ep = some (Tc, σc, k, some sIdx) → sIdx < h.sessions.length)
    (hlen : h.sessions.length + 1 ≤ M_sess) :
    let act := (vRecv (hooksFSMulti cka prng fs Δcka mo false la) ctx P vp c rec).run h
    AllSessLt (SS := SS) (RS := RS) (T := T) (M := M) (E := E) M_sess act ∧
    ∀ z ∈ support act,
      h.sessions.length ≤ z.2.sessions.length ∧
      z.2.sessions.length ≤ h.sessions.length + 1 ∧
      z.2.cache = h.cache ∧
      (∀ vp' t' i' m', z.1 = some (some (vp', t', i', m')) →
        (∀ sIdx, vp'.vS = some (.inr sIdx) → sIdx < z.2.sessions.length) ∧
        (∀ ep sIdx, vp'.vR ep = some (.inr sIdx) → sIdx < z.2.sessions.length)) := by
  intro act; change AllSpec M_sess _ act; dsimp only [act, vRecv]
  by_cases hbad : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · simp only [hbad, ↓reduceIte, StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, rfl, by rintro _ _ _ _ ⟨⟩⟩
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    by_cases hnew : c.1.1 = vp.tcur + 1
    · simp only [hnew, ↓reduceIte]; rcases hc2 : c.1.2 with _ | Tn
      · simp only [pure_bind, StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, rfl, by rintro _ _ _ _ ⟨⟩⟩
      · simp only [StateT.run_bind]
        refine AllSpec.bind (startRecv_fsm_spec (SS := SS) (RS := RS) (M := M) (M_sess := M_sess) cka prng fs Δcka mo la ctx P (vp.tcur + 1) vp.γ vp.root Tn h hcache)
          fun ⟨o, h1⟩ ⟨hl1, hl2, hrs, hca⟩ => ?_
        rcases o with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [pure_bind, StateT.run_pure]; exact AllSpec.pure ⟨hl1, hl2, hca, by rintro _ _ _ _ ⟨⟩⟩
        · simp only [pure_bind, StateT.run_pure]; exact AllSpec.pure ⟨hl1, hl2, hca, by rintro _ _ _ _ ⟨⟩⟩
        · simp only [pure_bind, Function.update_self, StateT.run_bind]
          refine AllSpec.bind (fsRecv_fsm_spec (M_sess := M_sess) cka prng fs Δcka mo la ctx P (vp.tcur + 1) rs c.1 c.2 rec h1
            (fun sIdx hs' => hrs _ rfl sIdx hs') (hl2.trans hlen)) fun ⟨res, h2⟩ ⟨hus, huc, hup⟩ => ?_
          rcases res with _ | (_ | ⟨v', i', m'⟩) <;> simp only [StateT.run_pure]
          · exact AllSpec.pure ⟨hus ▸ hl1, hus ▸ hl2, huc.trans hca, by rintro _ _ _ _ ⟨⟩⟩
          · exact AllSpec.pure ⟨hus ▸ hl1, hus ▸ hl2, huc.trans hca, by rintro _ _ _ _ ⟨⟩⟩
          · refine AllSpec.pure ⟨hus ▸ hl1, hus ▸ hl2, huc.trans hca, ?_⟩
            rintro _ _ _ _ ⟨⟩; refine ⟨fun sIdx hs' => hus ▸ lt_of_lt_of_le (hvpS sIdx hs') hl1, fun ep sIdx hr => ?_⟩
            by_cases hep : ep = vp.tcur + 1
            · subst hep; simp only [Function.update_self, Option.some.injEq] at hr; exact hup (v', i', m') rfl sIdx hr
            · simp only [Function.update_of_ne hep] at hr; exact hus ▸ lt_of_lt_of_le (hvpR ep sIdx hr) hl1
    · simp only [hnew, ↓reduceIte, pure_bind]; rcases hvR : vp.vR c.1.1 with _ | v
      · simp only [StateT.run_pure]; exact AllSpec.pure ⟨le_rfl, Nat.le_succ _, rfl, by rintro _ _ _ _ ⟨⟩⟩
      · simp only [StateT.run_bind]
        refine AllSpec.bind (fsRecv_fsm_spec (M_sess := M_sess) cka prng fs Δcka mo la ctx P c.1.1 v c.1 c.2 rec h
          (fun sIdx hs' => hvpR c.1.1 sIdx (hvR.trans (congrArg some hs'))) (Nat.le_of_succ_le hlen)) fun ⟨res, h2⟩ ⟨hus, huc, hup⟩ => ?_
        rcases res with _ | (_ | ⟨v', i', m'⟩) <;> simp only [StateT.run_pure]
        · exact AllSpec.pure ⟨by rw [hus], by rw [hus]; exact Nat.le_succ _, huc, by rintro _ _ _ _ ⟨⟩⟩
        · exact AllSpec.pure ⟨by rw [hus], by rw [hus]; exact Nat.le_succ _, huc, by rintro _ _ _ _ ⟨⟩⟩
        · refine AllSpec.pure ⟨by rw [hus], by rw [hus]; exact Nat.le_succ _, huc, ?_⟩
          rintro _ _ _ _ ⟨⟩; refine ⟨fun sIdx hs' => hus ▸ hvpS sIdx hs', fun ep sIdx hr => ?_⟩
          by_cases hep : ep = c.1.1
          · subst hep; simp only [Function.update_self, Option.some.injEq] at hr; exact hup (v', i', m') rfl sIdx hr
          · simp only [Function.update_of_ne hep] at hr; exact hus ▸ hvpR ep sIdx hr

end

end Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
