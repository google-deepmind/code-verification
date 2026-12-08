/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3 -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.E2E.SessionAuthMultiRealBase
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt
import Computational.Proofs.E2E.SessionAuthLazy
import Computational.Proofs.E2E.SessionAuthFS
import Computational.Proofs.E2E.SessionAuthPubToAD
import Computational.Proofs.E2E.SessionAuthMultiPot
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Start
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.E2E.SessionAuthMultiEndBase
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect

import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
/-!
# Sub-lemmas for `SessionAuthMultiRealShiftedDir1`

Splits `localAuthDFShiftedPaper_le_multiSessRealWinProb` into four independent sub-lemmas:
1. `evalDist_localAuthDFShiftedPaper_eq_zero_of_qep_lt`: short-horizon (`qep + 1 < t`) zero bound.
2. `localAuthDFShiftedPaper_le_sampleVec`: lazy-to-eager session-key prefix hybrid.
3. `redFSAuthDFShiftedPaperMulti_offRange`: multi-session `sessOffRange q` query-bound `0`.
4. `localAuthPrefix_dir1_leAdd_pubFs`: per-`(ks, bs)` eager-keyed `LeAdd` simulation coupling.
-/

set_option autoImplicit false

namespace Computational.Proofs.E2E.SessionAuthMultiRealShiftedDir1Split

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.FSAEAD.Thm5 (hp hInit)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.SM.Engine (EState Ctx Hooks authOut)
open _root_.CryptoGames.SM.Construction (Header Mode sampleT realParty)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF implEDFShiftedPaper localAuthDFShiftedPaper)
open _root_.CryptoGames.SM.Construction.AuthL11 (nilSpec lImpl LState regSess regSessOf initLocal)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart dummyKey lFS lIdeal lAeadR
  lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.E2E.SessionAuthBridge (multiSessPubToAD)
open Computational.Proofs.E2E.SessionAuthPubToAD (multiSessPubToAD_offRange)
open Computational.Proofs.SessionCostedFig8.TopAssembly (multiSessRealWinProb)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
  (LeAdd sampleVec leAdd_bind leAdd_bind_dummy_loc multiFsEager_le_real
   pubFsMultiImpl simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (SessHSt)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (redFSAuthDFShiftedPaperMulti)

/-! ### Prefix-Keyed Local `H2` Game Definitions -/

private def lookupFLPrefix {T Sig K I : Type} [DecidableEq I] [SampleableType K]
    (r : ℕ) (ks : ℕ → K) (Ik : I) :
    StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) K := do
  let s ← get
  match s.table.lookup Ik with
  | some k => return k
  | none =>
    let k_draw ← StateT.lift (sampleT K)
    let k := if s.sessions.length < r then ks s.sessions.length else k_draw
    modify fun s => { s with table := (Ik, k) :: s.table }
    return k

private def rootLPrefix {KR Sig I K T : Type} [DecidableEq I] [SampleableType I] [SampleableType K]
    (prng : PRFPRNG KR Sig I K) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (t : ℕ) (Ik : I) (σ : Sig) :
    StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (Sig × K × Option I) := do
  if mo.tStar < t then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if t = mo.tStar then
    if mo.tL.isSome && t = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let k_draw ← StateT.lift (sampleT K)
      let s ← get
      let k := if Ir ∈ s.sessions then k_draw
        else if s.sessions.length < r then ks s.sessions.length else k_draw
      return ((prng.up σ Ir).1, k, some Ir)
    else
      let k ← lookupFLPrefix r ks Ik
      return ((prng.up σ Ik).1, k, some Ik)
  else if mo.tL.isSome && t = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

private def hooksLocalPrefix {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (r : ℕ) (ks : ℕ → K) :
    Hooks nilSpec (LState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig
      (SS × Option ℕ) (RS × Option ℕ) where
  startSend _ _ t γ σ rOpt := do
    let coins ← match rOpt with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, sid) ← rootLPrefix prng mo r ks t c.2.2 σ
    let idx? ← regSessOf sid
    modify fun s => { s with cache := Function.update s.cache t (some (c.2.1, σ', k, idx?)) }
    return some (c.1, c.2.1, σ', (fs.initSender k, idx?))
  startRecv _ _ t γ σ Tn := do
    let honest := match (← get).cache t with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none
    match honest with
    | some (σc, k, idx?) =>
      return some (some ((cka.receive γ Tn).1, σc, (fs.initReceiver k, idx?)))
    | none =>
      if mo.auth && t = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let k' ← lookupFLPrefix r ks kk.2
        let idx ← regSess kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else return some none
  fsSend _ _ _ ssv h m _ := do
    let o := fs.send ssv.1 h m
    return some ((o.1, ssv.2), o.2)
  fsRecv _ _ _ rsv h e _ := do
    match fs.receive rsv.1 h e with
    | none => return some none
    | some (rs', i, m) =>
      modify fun s => { s with lastIdx := rsv.2 }
      return some (some ((rs', rsv.2), i, m))
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    return some (realParty vp vp.γ vp.root (vp.vS.map Prod.fst) (fun t => (vp.vR t).map Prod.fst))

private def localAuthPrefix {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l : ℕ)
    (tL : Option ℕ) (t r : ℕ) (ks : ℕ → K)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← simulateQ lImpl ((initLocal cka prng fs lam mo).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E :=
      { st := fun P => match P with | .A => vA | .B => vB, b := false }
    let z ← simulateQ lImpl
      ((simulateQ (implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks) (2 + Δcka) qep
        fs.maxSkip mo.cfg mo.policy) A).run { g, h })
    return authOut (2 + Δcka) mo.policy z.2

namespace Sub123Helpers
set_option linter.unusedSectionVars false
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.SM (GameState Config authLosingConditionsAvoided healedBy)
open _root_.CryptoGames.SM.Engine (EState VP Ctx Policy Hooks vSend vRecv transmitE challE
  deliverE injectE commitE abortE liftH coinsE authOut)
open _root_.CryptoGames.SM.Construction (Header Mode PartyState mkParties sampleT
  FSMultiState FSMultiSpec initFSMultiRaw hooksFSMulti rootFSMulti regSessOptMulti)
open _root_.CryptoGames.SM.Construction.DeliverForge (SchemeAdversaryDF MakesAtMostQueriesDF
  specDF deliverForgeE corrEShiftedPaper afterCorrShifted implEDFShiftedPaper implEDFShiftedPaperGen
  localAuthDFShiftedPaper runLocDFShiftedPaper)
open _root_.CryptoGames.SM.Construction.AuthL11 (nilSpec lImpl LState EStateL lookupFL regSess
  regSessOf rootL hooksLocal initLocal ShiftLe TabSessInv tabSessInv_insert
  evalDist_bind_mono evalDist_bind_eq_zero evalDist_bind_congr_true simulateQ_lImpl_run_lift_sampleT)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessOffRange)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (AllSessLt MultiSessIdxInv
  vSend_fsm_spec vRecv_fsm_spec reveal_fsm_spec)

private theorem liftH_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv T Sv SSv RSv M E α : Type}
    (x : StateT HS (_root_.CryptoGames.SM.Engine.TComp tspec) α)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private theorem simulateQ_lImpl_coinsE_run {Γv T Sv SSv RSv M E HS : Type}
    (n : ℕ) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    simulateQ lImpl ((coinsE n).run es) =
      (query (spec := unifSpec) n >>= fun u => pure (u, es)) := by
  dsimp only [coinsE, StateT.lift, StateT.run]
  simp [lImpl, QueryImpl.add_apply_inl, QueryImpl.id'_apply]

private theorem epMgmt_st_eq {St Msg C : Type} {s s₁ : GameState St Msg C} {Δ qep : ℕ}
    {P : Party} {fl : Bool} (h : s.epMgmt Δ qep P fl = some s₁) : s₁.st = s.st := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> rfl

private theorem epMgmt_win_eq {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g s₁ : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (h : g.epMgmt Δ qep P bad = some s₁) : s₁.win = g.win := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> cases h <;> simp [GameState.leak]

section ShiftedDir1IdxInv

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

private theorem initFSMultiRaw_allSessLt_and_inv
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (q l t : ℕ) (ht0 : 0 < t) :
    let mo : Mode := ⟨true, some (l - 1), t⟩
    AllSessLt q (initFSMultiRaw (SS := SS) (RS := RS) (M := M) (E := E) cka prng fs lam mo false) ∧
    ∀ es₀ ∈ support (initFSMultiRaw (SS := SS) (RS := RS) (M := M) (E := E) cka prng fs lam mo false),
      MultiSessIdxInv q q es₀ := by
  intro mo
  have ht_ne : (0 : ℕ) ≠ mo.tStar := Nat.ne_of_lt ht0
  have htH_ne : (0 : ℕ) ≠ mo.tH := by simp [mo, Mode.tH, _root_.CryptoGames.SM.Construction.healEpoch]
  unfold initFSMultiRaw rootFSMulti regSessOptMulti
  simp only [Nat.not_lt_zero, ht_ne, htH_ne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    StateT.run_pure, pure_bind]
  refine ⟨AllSessLt.bind_support (AllSessLt.liftProbComp ($ᵗ KR : ProbComp KR)) fun _ _ =>
    AllSessLt.bind_support (AllSessLt.liftProbComp ($ᵗ KC : ProbComp KC)) fun _ _ => .pure _, fun es₀ hes₀ => ?_⟩
  rw [mem_support_bind_iff] at hes₀; obtain ⟨kr, _, hes₀⟩ := hes₀
  rw [mem_support_bind_iff] at hes₀; obtain ⟨kc, _, hes₀⟩ := hes₀
  simp only [support_pure, Set.mem_singleton_iff] at hes₀; subst hes₀
  refine ⟨fun P sIdx h => by cases P <;> simp [mkParties] at h,
    fun P ep sIdx h => by
      cases P <;> simp only [mkParties] at h
      · split at h <;> simp at h
      · simp at h,
    (fun ep Tc σc k sIdx h => by cases h), by simp⟩

private theorem stepFSMulti_allSessLt_and_inv
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l t M_sess rem : ℕ) (la : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (hinv : MultiSessIdxInv M_sess rem es)
    (qry : (unifSpec + specDF (PartyState Γ T RSt SS RS) M CCoins (Header T × E)).Domain)
    (hrem : qry.isRight = true → 0 < rem) :
    let mo : Mode := ⟨true, some (l - 1), t⟩
    let step := (implEDFShiftedPaper l (hooksFSMulti cka prng fs Δcka mo false la)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run es
    AllSessLt M_sess step ∧
    ∀ z ∈ support step, MultiSessIdxInv M_sess (if qry.isRight then rem - 1 else rem) z.2 := by
  intro mo; dsimp only
  have hcom : (hooksFSMulti cka prng fs Δcka mo false la).commit = fun _ _ _ new => pure (some new) := rfl
  have hpure_keep : ∀ {α : Type} (a : α) (es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)),
      es'.g.st = es.g.st → es'.h.sessions = es.h.sessions → es'.h.cache = es.h.cache → qry.isRight = true →
      AllSessLt M_sess (pure (a, es') : OracleComp (unifSpec + FSMultiSpec SS RS T M E) _) ∧
      ∀ z ∈ support (pure (a, es') : OracleComp (unifSpec + FSMultiSpec SS RS T M E) _),
        MultiSessIdxInv M_sess (rem - 1) z.2 := by
    intro α a es' hst hsess hca hinr
    have hpos := hrem hinr
    refine ⟨.pure _, fun z hz => ?_⟩
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨fun P sIdx h => by rw [hsess]; exact hinv.vS_lt P sIdx (by simpa [hst] using h),
      fun P ep sIdx h => by rw [hsess]; exact hinv.vR_lt P ep sIdx (by simpa [hst] using h),
      fun ep Tc σc k sIdx h => by rw [hsess]; exact hinv.cache_lt ep Tc σc k sIdx (by simpa [hca] using h),
      by rw [hsess]; have := hinv.len_le; omega⟩
  have hkeep_h : ∀ (h' : FSMultiState T RSt K I E) (g' : GameState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E))
      (ab : Bool), 0 < rem → es.h.sessions.length ≤ h'.sessions.length → h'.sessions.length ≤ es.h.sessions.length + 1 →
      (∀ ep Tc σc k sIdx, h'.cache ep = some (Tc, σc, k, some sIdx) → sIdx < h'.sessions.length) →
      g'.st = es.g.st → MultiSessIdxInv M_sess (rem - 1) { g := g', h := h', abort := ab } := by
    intro h' g' ab hpos hl1 hl2 hca hst
    exact ⟨fun Q sIdx h => lt_of_lt_of_le (hinv.vS_lt Q sIdx (by simpa [hst] using h)) hl1,
      fun Q ep sIdx h => lt_of_lt_of_le (hinv.vR_lt Q ep sIdx (by simpa [hst] using h)) hl1,
      hca, by dsimp only; have := hinv.len_le; omega⟩
  have hupd_h : ∀ (P : Party) (st' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (h' : FSMultiState T RSt K I E)
      (g' : GameState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)) (ab : Bool),
      0 < rem → es.h.sessions.length ≤ h'.sessions.length → h'.sessions.length ≤ es.h.sessions.length + 1 →
      (∀ ep Tc σc k sIdx, h'.cache ep = some (Tc, σc, k, some sIdx) → sIdx < h'.sessions.length) →
      (∀ sIdx, st'.vS = some (.inr sIdx) → sIdx < h'.sessions.length) →
      (∀ ep sIdx, st'.vR ep = some (.inr sIdx) → sIdx < h'.sessions.length) →
      g'.st = Function.update es.g.st P st' →
      MultiSessIdxInv M_sess (rem - 1) { g := g', h := h', abort := ab } := by
    intro P st' h' g' ab hpos hl1 hl2 hca hvpS hvpR hst
    refine ⟨fun Q sIdx h => ?_, fun Q ep sIdx h => ?_, hca, by dsimp only; have := hinv.len_le; omega⟩
    · rw [hst] at h; by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self] at h; exact hvpS sIdx h
      · simp only [Function.update_of_ne hQ] at h; exact lt_of_lt_of_le (hinv.vS_lt Q sIdx h) hl1
    · rw [hst] at h; by_cases hQ : Q = P
      · subst hQ; simp only [Function.update_self] at h; exact hvpR ep sIdx h
      · simp only [Function.update_of_ne hQ] at h; exact lt_of_lt_of_le (hinv.vR_lt Q ep sIdx h) hl1
  have hsend_step : ∀ (P : Party) (s₁ : GameState _ M (Header T × E)) (msg : M) (pair : Option (M × M))
      (r_c : Option CCoins) (ch : Bool)
      (post : Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × (Header T × E)) × FSMultiState T RSt K I E →
        OracleComp (unifSpec + FSMultiSpec SS RS T M E) (Option (Header T × E) × EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))),
      0 < rem → s₁.st = es.g.st →
      (∀ h', post (none, h') = pure (none, { es with h := h', abort := true })) →
      (∀ st' c_out h', post (some (st', c_out), h') =
        pure (some c_out, { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, msg, c_out⟩ ch, h := h' })) →
      let act := (vSend (hooksFSMulti cka prng fs Δcka mo false la) s₁ P (s₁.st P) msg pair r_c).run es.h >>= post
      AllSessLt M_sess act ∧ ∀ z ∈ support act, MultiSessIdxInv M_sess (rem - 1) z.2 := by
    intro P s₁ msg pair r_c ch post hpos hst1 hp_none hp_some
    have hlen1 : es.h.sessions.length + 1 ≤ M_sess := by have := hinv.len_le; omega
    obtain ⟨ha, hs⟩ := vSend_fsm_spec cka prng fs Δcka mo la s₁ P (s₁.st P) msg pair r_c es.h
      (by rw [hst1]; exact hinv.vS_lt P) (by rw [hst1]; exact hinv.vR_lt P) hinv.cache_lt hlen1
    refine ⟨ha.bind_support fun w _ => by
        rcases w with ⟨_ | ⟨st', c_out⟩, h'⟩
        · rw [hp_none]; exact .pure _
        · rw [hp_some]; exact .pure _,
      fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz; obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hl1, hl2, hca, hvp⟩ := hs w hw
    rcases hw1 : w with ⟨_ | ⟨st', c_out⟩, h'⟩
    · rw [hw1] at hl1 hl2 hca; rw [hw1, hp_none, support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact hkeep_h h' es.g true hpos hl1 hl2 hca rfl
    · rw [hw1] at hl1 hl2 hca hvp; rw [hw1, hp_some, support_pure, Set.mem_singleton_iff] at hz; subst hz
      obtain ⟨hvpS, hvpR⟩ := hvp st' c_out rfl
      exact hupd_h P st' h' _ es.abort hpos hl1 hl2 hca hvpS hvpR (by simp [GameState.record, hst1])
  have hrec_inj : ∀ (P : Party) (c_in : Header T × E) (badCond : ℕ → Bool)
      (post : Option (Option (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) × ℕ × ℕ × M)) × FSMultiState T RSt K I E →
        OracleComp (unifSpec + FSMultiSpec SS RS T M E) (Option (_root_.CryptoGames.SM.RecvResult M) × EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))),
      0 < rem →
      (∀ h', post (none, h') = pure (none, { es with h := h', abort := true })) →
      (∀ h', post (some none, h') = pure (some _root_.CryptoGames.SM.RecvResult.rejected, { es with h := h' })) →
      (∀ st' t' i' m' h', post (some (some (st', t', i', m')), h') =
        if badCond t' then pure (some _root_.CryptoGames.SM.RecvResult.rejected, { es with h := h' })
        else if es.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
          let s₂ := es.g.accept P st' ⟨P.other, t', i'⟩
          pure (some (_root_.CryptoGames.SM.RecvResult.accepted t' i' (some m')),
            { es with g := { s₂ with st := Function.update s₂.st P st' }, h := h' })
        else if (mo.cfg : Config M).injectFull t' then
          pure (some _root_.CryptoGames.SM.RecvResult.rejected, { es with g := { es.g with win := true }, h := h' })
        else pure (some _root_.CryptoGames.SM.RecvResult.rejected, { es with h := h' })) →
      let act := (vRecv (hooksFSMulti cka prng fs Δcka mo false la) es.g P (es.g.st P) c_in none).run es.h >>= post
      AllSessLt M_sess act ∧ ∀ z ∈ support act, MultiSessIdxInv M_sess (rem - 1) z.2 := by
    intro P c_in badCond post hpos hp0 hp1 hp2
    have hlen1 : es.h.sessions.length + 1 ≤ M_sess := by have := hinv.len_le; omega
    obtain ⟨ha, hs⟩ := vRecv_fsm_spec cka prng fs Δcka mo la es.g P (es.g.st P) c_in none es.h
      (hinv.vS_lt P) (hinv.vR_lt P) hinv.cache_lt hlen1
    refine ⟨ha.bind_support fun w _ => by
        rcases w with ⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩
        · rw [hp0]; exact .pure _
        · rw [hp1]; exact .pure _
        · rw [hp2]; split_ifs <;> exact .pure _,
      fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz; obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨hl1, hl2, hca_eq, hvp⟩ := hs w hw
    have hca : ∀ ep Tc σc k sIdx, w.2.cache ep = some (Tc, σc, k, some sIdx) → sIdx < w.2.sessions.length := by
      simpa [hca_eq] using fun ep Tc σc k sIdx hc => lt_of_lt_of_le (hinv.cache_lt ep Tc σc k sIdx hc) hl1
    rcases hw1 : w with ⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩
    · rw [hw1] at hl1 hl2 hca; rw [hw1, hp0, support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact hkeep_h h' es.g true hpos hl1 hl2 hca rfl
    · rw [hw1] at hl1 hl2 hca; rw [hw1, hp1, support_pure, Set.mem_singleton_iff] at hz; subst hz
      exact hkeep_h h' es.g es.abort hpos hl1 hl2 hca rfl
    · rw [hw1, hp2] at hz; obtain ⟨hvpS, hvpR⟩ := hvp st' t' i' m' (by rw [hw1])
      have hca' : ∀ ep Tc σc k sIdx, h'.cache ep = some (Tc, σc, k, some sIdx) → sIdx < h'.sessions.length := by simpa [hw1] using hca
      have hl1' : es.h.sessions.length ≤ h'.sessions.length := by simpa [hw1] using hl1
      have hl2' : h'.sessions.length ≤ es.h.sessions.length + 1 := by simpa [hw1] using hl2
      split at hz
      · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
        exact hkeep_h h' es.g es.abort hpos hl1' hl2' hca' rfl
      · split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
          exact hupd_h P st' h' _ es.abort hpos hl1' hl2' hca' (by simpa [hw1] using hvpS) (by simpa [hw1] using hvpR) (by simp [GameState.accept, GameState.delete, Function.update_idem])
        · split at hz <;> simp only [support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;>
            exact hkeep_h h' _ es.abort hpos hl1' hl2' hca' rfl
  rcases qry with n | (((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩)
  · simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, Bool.false_eq_true, ↓reduceIte, coinsE]
    dsimp only [StateT.lift, StateT.run]
    refine ⟨.coin n _ fun _ => .pure _, fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz; obtain ⟨_, _, hz⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hinv
  · simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      transmitE, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    cases hep : es.g.epMgmt (2 + Δcka) qep P r_c.isSome with
    | none => exact hpure_keep none es rfl rfl rfl rfl
    | some s₁ =>
      dsimp only; split
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
        exact hpure_keep none { es with abort := true } rfl rfl rfl rfl
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
        exact hsend_step P s₁ m none r_c false _ (hrem rfl) (epMgmt_st_eq hep)
          (fun h' => by simp [abortE, StateT.run_modify])
          (fun st' c_out h' => by simp [StateT.run_modify])
  · simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      challE, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    cases hep : es.g.epMgmt (2 + Δcka) qep P r_c.isSome with
    | none => exact hpure_keep none es rfl rfl rfl rfl
    | some s₁ =>
      dsimp only; split; · exact hpure_keep none es rfl rfl rfl rfl
      split
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
        exact hpure_keep none { es with abort := true } rfl rfl rfl rfl
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
        exact hsend_step P s₁ _ (some (m₀, m₁)) r_c true _ (hrem rfl) (epMgmt_st_eq hep)
          (fun h' => by simp [abortE, StateT.run_modify])
          (fun st' c_out h' => by simp [StateT.run_modify])
  · have hpos : 0 < rem := hrem rfl
    have hlen1 : es.h.sessions.length + 1 ≤ M_sess := by have := hinv.len_le; omega
    simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      deliverE, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    cases htr : es.g.inTransit P.other c with
    | none => exact hpure_keep none es rfl rfl rfl rfl
    | some rec =>
      simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
      obtain ⟨ha, hs⟩ := vRecv_fsm_spec cka prng fs Δcka mo la es.g P (es.g.st P) c (some rec) es.h
        (hinv.vS_lt P) (hinv.vR_lt P) hinv.cache_lt hlen1
      refine ⟨ha.bind_support fun w _ => by
          rcases w with ⟨_ | (_ | ⟨_, _, _, _⟩), _⟩
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact .pure _
          · dsimp only; split <;> [simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; skip] <;> exact .pure _
          · dsimp only; simp only [commitE, hcom, StateT.run_bind, liftH_run, StateT.run_modify,
              StateT.run_pure, bind_assoc, pure_bind]; exact .pure _,
        fun z hz => ?_⟩
      rw [mem_support_bind_iff] at hz; obtain ⟨w, hw, hz⟩ := hz
      obtain ⟨hl1, hl2, hca_eq, hvp⟩ := hs w hw
      have hca : ∀ ep Tc σc k sIdx, w.2.cache ep = some (Tc, σc, k, some sIdx) → sIdx < w.2.sessions.length := by
        simpa [hca_eq] using fun ep Tc σc k sIdx hc => lt_of_lt_of_le (hinv.cache_lt ep Tc σc k sIdx hc) hl1
      rcases hw1 : w.1 with _ | (_ | ⟨st', t', i', m'⟩)
      · simp only [hw1, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz
        exact hkeep_h w.2 es.g true hpos hl1 hl2 hca rfl
      · simp only [hw1] at hz
        split at hz <;>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;>
          exact hkeep_h w.2 _ es.abort hpos hl1 hl2 hca rfl
      · simp only [hw1, commitE, hcom, StateT.run_bind, liftH_run, StateT.run_modify, StateT.run_pure,
          bind_assoc, pure_bind, support_pure, Set.mem_singleton_iff] at hz; subst hz
        obtain ⟨hvpS, hvpR⟩ := hvp st' t' i' m' hw1
        exact hupd_h P st' w.2 _ es.abort hpos hl1 hl2 hca hvpS hvpR (by split_ifs <;> simp [GameState.accept, GameState.delete, Function.update_idem])
  · simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      injectE, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
    exact hrec_inj P c (fun t' => decide (qep + 1 < t')) _ (hrem rfl)
      (fun h' => by simp [abortE, StateT.run_modify])
      (fun h' => by simp [StateT.run_pure])
      (fun st' t' i' m' h' => by
        dsimp only; by_cases hgt : qep + 1 < t'
        · simp [hgt, StateT.run_pure]
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          split_ifs <;> simp [commitE, hcom, StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind])
  · have hpos : 0 < rem := hrem rfl
    simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
      corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    split
    · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
      exact hpure_keep none { es with abort := true } rfl rfl rfl rfl
    · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
      obtain ⟨ha, hs⟩ := reveal_fsm_spec (M_sess := M_sess) cka prng fs Δcka mo la es.g P (es.g.st P) es.h (hinv.vS_lt P) (by have := hinv.len_le; omega)
      refine ⟨ha.bind_support fun w _ => by
          rcases w with ⟨_ | _, _⟩ <;> simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;> exact .pure _,
        fun z hz => ?_⟩
      rw [mem_support_bind_iff] at hz; obtain ⟨w, hw, hz⟩ := hz; obtain ⟨hsess, hca⟩ := hs w hw
      have hca' : ∀ ep Tc σc k sIdx, w.2.cache ep = some (Tc, σc, k, some sIdx) → sIdx < w.2.sessions.length :=
        fun ep Tc σc k sIdx hc => by rw [hsess]; exact hinv.cache_lt ep Tc σc k sIdx (by simpa [hca] using hc)
      rcases hw1 : w.1 with _ | stOut <;>
        simp only [hw1, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
          pure_bind, support_pure, Set.mem_singleton_iff] at hz <;> subst hz
      · exact hkeep_h w.2 es.g true hpos (by rw [hsess]) (by rw [hsess]; omega) hca' rfl
      · exact hkeep_h w.2 _ es.abort hpos (by rw [hsess]) (by rw [hsess]; omega) hca' (by simp [afterCorrShifted, GameState.leak])
  · simp only [implEDFShiftedPaper, Sum.isRight, QueryImpl.add_apply_inr,
      deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte]
    split; · exact hpure_keep none es rfl rfl rfl rfl
    cases htr : es.g.inTransit P.other c₁ with
    | none => exact hpure_keep none es rfl rfl rfl rfl
    | some rec =>
      dsimp only; split; · exact hpure_keep none es rfl rfl rfl rfl
      simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind]
      exact hrec_inj P c₂ (fun t' => decide (qep + 1 < t') || (t' != rec.pos.epoch)) _ (hrem rfl)
        (fun h' => by simp [abortE, StateT.run_modify])
        (fun h' => by simp [StateT.run_pure])
        (fun st' t' i' m' h' => by
          dsimp only; split_ifs <;> simp [commitE, hcom, StateT.run_bind, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind])

private theorem redFSAuthDFShiftedPaperMulti_offRange
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q Δcka qep l t : ℕ) (ht0 : 0 < t) (la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    (redFSAuthDFShiftedPaperMulti cka prng fs lam Δcka qep l t la A).IsQueryBoundP
      (fun u => sessOffRange q u = true) 0 := by
  refine AllSessLt.to_isQueryBoundP ?_
  unfold redFSAuthDFShiftedPaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper
  have hImpl : implEDFShiftedPaperGen false l
      (hooksFSMulti cka prng fs Δcka ⟨true, some (l - 1), t⟩ false la)
      (2 + Δcka) qep fs.maxSkip t (⟨true, some (l - 1), t⟩ : Mode).cfg
      (⟨true, some (l - 1), t⟩ : Mode).policy =
    implEDFShiftedPaper l (hooksFSMulti cka prng fs Δcka ⟨true, some (l - 1), t⟩ false la)
      (2 + Δcka) qep fs.maxSkip (⟨true, some (l - 1), t⟩ : Mode).cfg
      (⟨true, some (l - 1), t⟩ : Mode).policy := rfl
  simp only [Bool.not_true, hImpl, bind_assoc]
  obtain ⟨hinit_all, hinit_inv⟩ := initFSMultiRaw_allSessLt_and_inv
    (SS := SS) (RS := RS) (M := M) (E := E) cka prng fs lam q l t ht0
  refine hinit_all.bind_support fun es₀ hes₀ => ?_
  suffices hloop : ∀ (oa : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) (rem : ℕ)
      (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)),
      MakesAtMostQueriesDF oa rem → MultiSessIdxInv q rem es →
      AllSessLt q ((simulateQ (implEDFShiftedPaper l
        (hooksFSMulti cka prng fs Δcka ⟨true, some (l - 1), t⟩ false la)
        (2 + Δcka) qep fs.maxSkip (⟨true, some (l - 1), t⟩ : Mode).cfg
        (⟨true, some (l - 1), t⟩ : Mode).policy) oa).run es >>=
        fun z => pure (if la then z.2.h.lfWin else authOut (2 + Δcka) (⟨true, some (l - 1), t⟩ : Mode).policy z.2)) from
    hloop A q es₀ hq (hinit_inv es₀ hes₀)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact .pure _
  | query_bind qry cont ih =>
    intro rem es hq_oa hinv
    rw [MakesAtMostQueriesDF, isQueryBoundP_query_bind_iff] at hq_oa
    rw [simulateQ_query_bind, StateT.run_bind, bind_assoc]
    have hrem : qry.isRight = true → 0 < rem := fun hinr => by
      rcases qry with n | q_df; · cases hinr
      exact hq_oa.1.resolve_left (by simp)
    obtain ⟨hstep_all, hstep_inv⟩ :=
      stepFSMulti_allSessLt_and_inv cka prng fs Δcka qep l t q rem la es hinv qry hrem
    refine hstep_all.bind_support fun z hz =>
      ih z.1 (if qry.isRight then rem - 1 else rem) z.2 ?_ (hstep_inv z hz)
    rcases qry with n | q_df <;> simpa [MakesAtMostQueriesDF, Sum.isRight] using hq_oa.2 z.1

end ShiftedDir1IdxInv

section PrefixKeying

variable {KC Γ CCoins T I KR Sig K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

private theorem hooksLocalPrefix_zero_eq
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (ks : ℕ → K) :
    hooksLocalPrefix (M := M) cka prng fs mo 0 ks = hooksLocal cka prng fs mo := by
  have hlk : ∀ (Ik : I) (s : LState T Sig K I),
      (lookupFLPrefix (T := T) (Sig := Sig) 0 ks Ik).run s = (@lookupFL T I Sig K _ _ Ik).run s := by
    intro Ik s; simp only [lookupFLPrefix, lookupFL, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.table.lookup Ik <;> simp
  have hrt : ∀ (t' : ℕ) (Ik : I) (σ : Sig),
      rootLPrefix (T := T) prng mo 0 ks t' Ik σ = @rootL T I KR Sig K _ _ _ prng mo t' Ik σ := by
    intro t' Ik σ; apply StateT.ext; intro s; unfold rootLPrefix rootL; split_ifs <;> simp [hlk, StateT.run_bind]
  unfold hooksLocalPrefix hooksLocal
  have hlk_ext : ∀ Ik : I, lookupFLPrefix (T := T) (Sig := Sig) 0 ks Ik = @lookupFL T I Sig K _ _ Ik :=
    fun Ik => StateT.ext (hlk Ik)
  simp only [hlk_ext]; congr 1; funext _ _ t' γ σ rOpt; cases rOpt <;> simp [hrt]

private theorem lookupFLPrefix_eq_and_sessions (r : ℕ) (ks : ℕ → K) (v : K) (Ik : I) (s : LState T Sig K I) :
    (r < s.sessions.length →
      (lookupFLPrefix (T := T) (Sig := Sig) (r + 1) (Function.update ks r v) Ik).run s =
        (lookupFLPrefix (T := T) (Sig := Sig) r ks Ik).run s) ∧
    (∀ z ∈ support (simulateQ lImpl ((lookupFLPrefix (T := T) (Sig := Sig) r ks Ik).run s)),
      z.2.sessions = s.sessions) := by
  refine ⟨fun hlt => ?_, fun z hz => ?_⟩
  · have hn1 : ¬ (s.sessions.length < r) := by omega
    have hn2 : ¬ (s.sessions.length < r + 1) := by omega
    simp only [lookupFLPrefix, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.table.lookup Ik <;> simp [hn1, hn2]
  · simp only [lookupFLPrefix, StateT.run_bind, StateT.run_get, pure_bind] at hz
    cases hlk : s.table.lookup Ik with
    | some _ => simp only [hlk, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    | none =>
      simp only [hlk, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
        simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, bind_assoc, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; rfl

private theorem rootLPrefix_eq_and_sessions (prng : PRFPRNG KR Sig I K) (mo : Mode) (r : ℕ) (ks : ℕ → K) (v : K)
    (t' : ℕ) (Ik : I) (σ : Sig) (s : LState T Sig K I) :
    (r < s.sessions.length →
      (rootLPrefix (T := T) prng mo (r + 1) (Function.update ks r v) t' Ik σ).run s =
        (rootLPrefix (T := T) prng mo r ks t' Ik σ).run s) ∧
    (∀ z ∈ support (simulateQ lImpl ((rootLPrefix (T := T) prng mo r ks t' Ik σ).run s)),
      z.2.sessions = s.sessions) := by
  obtain ⟨hlk_eq, hlk_s⟩ := lookupFLPrefix_eq_and_sessions (T := T) (Sig := Sig) r ks v Ik s
  refine ⟨fun hlt => ?_, fun z hz => ?_⟩
  · have hn1 : ¬ (s.sessions.length < r) := by omega
    have hn_le : ¬ (s.sessions.length ≤ r) := by omega
    unfold rootLPrefix; split_ifs
    · rfl
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind]
      dsimp only [StateT.lift, StateT.run]; simp [hn1, hn_le]
    · simp [hlk_eq hlt]
    · rfl
    · rfl
  · unfold rootLPrefix at hz; split_ifs at hz
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl
    · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, _, _, rfl⟩ := hz; rfl
    · simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨w, hw, rfl⟩ := hz; exact hlk_s w hw
    · simp only [StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz; rfl
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; rfl

private theorem regSess_sessions_le (Ik : I) (s : LState T Sig K I) :
    ∀ z ∈ support (simulateQ lImpl ((regSess (T := T) (Sig := Sig) (K := K) Ik).run s)),
      s.sessions.length ≤ z.2.sessions.length := by
  intro z hz; simp only [regSess, StateT.run_bind, StateT.run_get, pure_bind] at hz
  by_cases hmem : Ik ∈ s.sessions
  · simp only [hmem, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact le_rfl
  · simp only [hmem, ↓reduceIte] at hz; subst hz; simp

private theorem regSessOf_sessions_le (sid : Option I) (s : LState T Sig K I) :
    ∀ z ∈ support (simulateQ lImpl ((regSessOf (T := T) (Sig := Sig) (K := K) sid).run s)),
      s.sessions.length ≤ z.2.sessions.length := by
  intro z hz; cases sid with
  | none => simp only [regSessOf, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
  | some Ik =>
    simp only [regSessOf, StateT.run_map, simulateQ_map, support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz; exact regSess_sessions_le Ik s w hw

private theorem vSend_prefix_eq_and_mono (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (r : ℕ) (ks : ℕ → K) (v : K)
    (ctx : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E)
    (P : Party) (vp : VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (m : M) (pair : Option (M × M)) (rOpt : Option CCoins) (s : LState T Sig K I) :
    (r < s.sessions.length →
      (vSend (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r v)) ctx P vp m pair rOpt).run s =
      (vSend (hooksLocalPrefix cka prng fs mo r ks) ctx P vp m pair rOpt).run s) ∧
    (∀ z ∈ support (simulateQ lImpl ((vSend (hooksLocalPrefix cka prng fs mo r ks) ctx P vp m pair rOpt).run s)),
      s.sessions.length ≤ z.2.sessions.length) := by
  have hss_eq : ∀ coins : CCoins, r < s.sessions.length →
      ((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r v)).startSend
        ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s =
      ((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend
        ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s := by
    intro coins hlt
    have hrt := (rootLPrefix_eq_and_sessions prng mo r ks v (vp.tcur + 1) (cka.send vp.γ coins).2.2 vp.root s).1 hlt
    dsimp only [hooksLocalPrefix]; simp only [StateT.run_bind, StateT.run_pure, pure_bind, hrt]
  have hss_mono : ∀ coins : CCoins, ∀ w ∈ support (simulateQ lImpl
      (((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend
        ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s)),
      s.sessions.length ≤ w.2.sessions.length := by
    intro coins w hw
    simp only [hooksLocalPrefix, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
      simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
    obtain ⟨u, hu, u2, hu2, rfl⟩ := hw
    have hs1 := (rootLPrefix_eq_and_sessions prng mo r ks (ks 0) (vp.tcur + 1) (cka.send vp.γ coins).2.2 vp.root s).2 u hu
    simpa [hs1] using regSessOf_sessions_le u.1.2.2 u.2 u2 hu2
  refine ⟨fun hlt => ?_, fun z hz => ?_⟩
  · unfold vSend; split_ifs
    · cases rOpt with
      | some c => simp only [StateT.run_bind, hss_eq c hlt]; rfl
      | none =>
        have hnone : ∀ r' ks', ((hooksLocalPrefix (M := M) cka prng fs mo r' ks').startSend
            ctx P (vp.tcur + 1) vp.γ vp.root none).run s =
          ((StateT.lift (sampleT CCoins) : StateT _ _ CCoins).run s >>= fun p =>
            ((hooksLocalPrefix (M := M) cka prng fs mo r' ks').startSend
              ctx P (vp.tcur + 1) vp.γ vp.root (some p.1)).run p.2) := fun _ _ => rfl
        simp only [StateT.run_bind, hnone]
        have hcongr : ((StateT.lift (sampleT CCoins) : StateT _ _ CCoins).run s >>= fun p =>
            ((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r v)).startSend
              ctx P (vp.tcur + 1) vp.γ vp.root (some p.1)).run p.2) =
          ((StateT.lift (sampleT CCoins) : StateT _ _ CCoins).run s >>= fun p =>
            ((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend
              ctx P (vp.tcur + 1) vp.γ vp.root (some p.1)).run p.2) := by
          dsimp only [StateT.lift, StateT.run]; simp only [bind_assoc, pure_bind]
          exact bind_congr fun c => hss_eq c hlt
        rw [hcongr]; rfl
    · cases vp.vS <;> rfl
  · unfold vSend at hz; split_ifs at hz
    · simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hwl : s.sessions.length ≤ w.2.sessions.length := by
        cases rOpt with
        | some c => exact hss_mono c w hw
        | none =>
          have hnone : ((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend
              ctx P (vp.tcur + 1) vp.γ vp.root none).run s =
            ((StateT.lift (sampleT CCoins) : StateT _ _ CCoins).run s >>= fun p =>
              ((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend
                ctx P (vp.tcur + 1) vp.γ vp.root (some p.1)).run p.2) := rfl
          rw [hnone, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, bind_assoc, mem_support_bind_iff] at hw
          obtain ⟨c, _, hw⟩ := hw; exact hss_mono c w (by simpa only [pure_bind] using hw)
      rcases w with ⟨_ | ⟨γ', T', σ', ss⟩, s_w⟩ <;>
        simp only [hooksLocalPrefix, StateT.run_pure, pure_bind, simulateQ_pure,
          support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
    · simp only [pure_bind, hooksLocalPrefix] at hz
      cases hvs : vp.vS <;>
        simp only [hvs, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;>
        subst hz <;> exact le_rfl

private theorem vRecv_prefix_eq_and_mono (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (r : ℕ) (ks : ℕ → K) (v : K)
    (ctx : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E)
    (P : Party) (vp : VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (c : Header T × E) (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E))) (s : LState T Sig K I) :
    (r < s.sessions.length →
      (vRecv (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r v)) ctx P vp c rec).run s =
      (vRecv (hooksLocalPrefix cka prng fs mo r ks) ctx P vp c rec).run s) ∧
    (∀ z ∈ support (simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo r ks) ctx P vp c rec).run s)),
      s.sessions.length ≤ z.2.sessions.length) := by
  have hsr_eq : ∀ Tn : T, r < s.sessions.length →
      ((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r v)).startRecv
        ctx P c.1.1 vp.γ vp.root Tn).run s =
      ((hooksLocalPrefix (M := M) cka prng fs mo r ks).startRecv ctx P c.1.1 vp.γ vp.root Tn).run s := by
    intro Tn hlt
    have hlk := (lookupFLPrefix_eq_and_sessions (T := T) (Sig := Sig) r ks v (cka.receive vp.γ Tn).2 s).1 hlt
    simp only [hooksLocalPrefix, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.cache c.1.1 with
    | none => split_ifs <;> simp [StateT.run_bind, hlk]
    | some val =>
      rcases val with ⟨Tc, _, _, _⟩
      by_cases hTc : Tc = Tn
      · simp [hTc]
      · simp only [hTc, ↓reduceIte]; split_ifs <;> simp [StateT.run_bind, hlk]
  have hsr_mono : ∀ Tn : T, ∀ w ∈ support (simulateQ lImpl
      (((hooksLocalPrefix (M := M) cka prng fs mo r ks).startRecv ctx P c.1.1 vp.γ vp.root Tn).run s)),
      s.sessions.length ≤ w.2.sessions.length := by
    intro Tn w hw
    simp only [hooksLocalPrefix, StateT.run_bind, StateT.run_get, pure_bind] at hw
    have hbr : ∀ (h1 : (mo.auth && decide (c.1.1 = mo.tStar)) = true)
        (h2 : ¬ (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true),
        w ∈ support (simulateQ lImpl ((do
          let kk := cka.receive vp.γ Tn
          let k' ← lookupFLPrefix r ks kk.2
          let idx ← regSess kk.2
          return some (some (kk.1, (prng.up vp.root kk.2).1, (fs.initReceiver k', some idx)))).run s)) →
        s.sessions.length ≤ w.2.sessions.length := by
      intro _ _ hw'
      simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw'
      obtain ⟨u, hu, u2, hu2, rfl⟩ := hw'
      have hs1 := (lookupFLPrefix_eq_and_sessions (T := T) (Sig := Sig) r ks (ks 0) (cka.receive vp.γ Tn).2 s).2 u hu
      simpa [hs1] using regSess_sessions_le (cka.receive vp.γ Tn).2 u.2 u2 hu2
    cases hca : s.cache c.1.1 with
    | none =>
      simp only [hca] at hw; split_ifs at hw with h1 h2
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
      · exact hbr h1 h2 hw
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
    | some val =>
      rcases val with ⟨Tc, _, _, _⟩; simp only [hca] at hw
      by_cases hTc : Tc = Tn
      · simp only [hTc, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
      · simp only [hTc, ↓reduceIte] at hw; split_ifs at hw with h1 h2
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
        · exact hbr h1 h2 hw
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw; subst hw; exact le_rfl
  refine ⟨fun hlt => ?_, fun z hz => ?_⟩
  · unfold vRecv; dsimp only; split_ifs
    · rfl
    · cases c.1.2 with | none => rfl | some Tn => simp only [StateT.run_bind, hsr_eq Tn hlt]; rfl
    · rfl
  · unfold vRecv at hz; dsimp only at hz; split_ifs at hz
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
    · cases hc2 : c.1.2 with
      | none => simp only [hc2, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some Tn =>
        simp only [hc2, StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz; have hwl := hsr_mono Tn w hw
        rcases w with ⟨_ | (_ | ⟨γ', σ', rs⟩), s_w⟩
        · subst hz; exact hwl
        · subst hz; exact hwl
        · simp only [hooksLocalPrefix, Function.update_self, StateT.run_bind, pure_bind] at hz
          cases hfs : fs.receive rs.1 c.1 c.2 <;>
            simp only [hfs, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
    · simp only [pure_bind, hooksLocalPrefix] at hz
      cases hvR : vp.vR c.1.1 with
      | none => simp only [hvR, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some v0 =>
        simp only [hvR] at hz
        cases hfs : fs.receive v0.1 c.1 c.2 <;>
          simp only [hfs, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact le_rfl

private theorem stepLPrefix_eq_and_mono (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (r : ℕ) (ks : ℕ → K) (v : K)
    (qry : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) :
    (r < esL.h.sessions.length →
      simulateQ lImpl ((implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r v))
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL) =
      simulateQ lImpl ((implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL)) ∧
    (∀ z ∈ support (simulateQ lImpl ((implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL)),
      esL.h.sessions.length ≤ z.2.h.sessions.length) := by
  refine ⟨fun hlt => ?_, fun z hz => ?_⟩
  · apply congrArg (simulateQ lImpl)
    rcases qry with n | (((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩)
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        transmitE, StateT.run_bind, StateT.run_get, pure_bind]
      split; · rfl
      cases esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
      | none => rfl
      | some s₁ => dsimp only; split; · rfl
                   simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind,
                     (vSend_prefix_eq_and_mono cka prng fs mo r ks v s₁ P (s₁.st P) m none r_c esL.h).1 hlt]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        challE, StateT.run_bind, StateT.run_get, pure_bind]
      split; · rfl
      cases esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
      | none => rfl
      | some s₁ =>
        dsimp only
        split; · rfl
        split; · rfl
        simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind,
          (vSend_prefix_eq_and_mono cka prng fs mo r ks v s₁ P (s₁.st P) _ (some (m₀, m₁)) r_c esL.h).1 hlt]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        deliverE, StateT.run_bind, StateT.run_get, pure_bind]
      split; · rfl
      cases esL.g.inTransit P.other c with
      | none => rfl
      | some rec =>
        dsimp only
        simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind,
          (vRecv_prefix_eq_and_mono cka prng fs mo r ks v esL.g P (esL.g.st P) c (some rec) esL.h).1 hlt]
        simp only [commitE, hooksLocalPrefix]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        injectE, StateT.run_bind, StateT.run_get, pure_bind]
      split; · rfl
      simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind,
        (vRecv_prefix_eq_and_mono cka prng fs mo r ks v esL.g P (esL.g.st P) c none esL.h).1 hlt]
      simp only [commitE, hooksLocalPrefix]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, corrEShiftedPaper, hooksLocalPrefix]
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
      split; · rfl
      cases esL.g.inTransit P.other c₁ with
      | none => rfl
      | some rec =>
        dsimp only; split; · rfl
        simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind,
          (vRecv_prefix_eq_and_mono cka prng fs mo r ks v esL.g P (esL.g.st P) c₂ none esL.h).1 hlt]
        simp only [commitE, hooksLocalPrefix]
  · have h_inj_mono : ∀ (P : Party) (c_in : Header T × E) (badCond : ℕ → Bool)
        (z0 : Option (_root_.CryptoGames.SM.RecvResult M) × EStateL Γ T Sig SS RS M E K I),
        z0 ∈ support (simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo r ks) esL.g P (esL.g.st P) c_in none).run esL.h >>= fun w =>
          match w.1 with
          | none => pure (none, { esL with h := w.2, abort := true })
          | some none => pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := w.2 })
          | some (some (st', t', i', m')) =>
            if badCond t' then pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := w.2 })
            else if esL.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
              let s₂ := esL.g.accept P st' ⟨P.other, t', i'⟩
              pure (some (_root_.CryptoGames.SM.RecvResult.accepted t' i' (some m')),
                { esL with g := { s₂ with st := Function.update s₂.st P st' }, h := w.2 })
            else if (mo.cfg : Config M).injectFull t' then
              pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with g := { esL.g with win := true }, h := w.2 })
            else pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := w.2 }))) →
        esL.h.sessions.length ≤ z0.2.h.sessions.length := by
      intro P c_in badCond z0 hz'
      simp only [simulateQ_bind, mem_support_bind_iff] at hz'
      obtain ⟨w, hw, hz'⟩ := hz'
      have hwl := (vRecv_prefix_eq_and_mono cka prng fs mo r ks (ks 0) esL.g P (esL.g.st P) c_in none esL.h).2 w hw
      rcases w with ⟨_ | (_ | ⟨st', t', i', m'⟩), s_w⟩
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz'; subst hz'; exact hwl
      · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz'; subst hz'; exact hwl
      · dsimp only at hz'; split_ifs at hz' <;> simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz' <;> subst hz' <;> exact hwl
    rcases qry with n | (((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩)
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, coinsE] at hz
      dsimp only [StateT.lift, StateT.run] at hz; simp only [lImpl, simulateQ_bind, simulateQ_pure] at hz
      rw [mem_support_bind_iff] at hz; obtain ⟨_, _, hz⟩ := hz
      simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        transmitE, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      cases hep : esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
      | none => simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some s₁ =>
        simp only [hep] at hz; split at hz
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
        · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
          obtain ⟨w, hw, hz⟩ := hz
          have hwl := (vSend_prefix_eq_and_mono cka prng fs mo r ks (ks 0) s₁ P (s₁.st P) m none r_c esL.h).2 w hw
          rcases w with ⟨_ | ⟨_, _⟩, _⟩ <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind,
            StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        challE, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      cases hep : esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
      | none => simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some s₁ =>
        simp only [hep] at hz; split at hz
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
        · split at hz
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
          · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
            obtain ⟨w, hw, hz⟩ := hz
            have hwl := (vSend_prefix_eq_and_mono cka prng fs mo r ks (ks 0) s₁ P (s₁.st P) _ (some (m₀, m₁)) r_c esL.h).2 w hw
            rcases w with ⟨_ | ⟨_, _⟩, _⟩ <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind,
              StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        deliverE, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      cases htr : esL.g.inTransit P.other c with
      | none => simp only [htr, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some rec =>
        simp only [htr, StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
        obtain ⟨w, hw, hz⟩ := hz
        have hwl := (vRecv_prefix_eq_and_mono cka prng fs mo r ks (ks 0) esL.g P (esL.g.st P) c (some rec) esL.h).2 w hw
        rcases w with ⟨_ | (_ | ⟨st', t', i', m'⟩), s_w⟩
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
        · dsimp only at hz; split at hz <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
        · dsimp only at hz; simp only [commitE, hooksLocalPrefix, StateT.run_bind, liftH_run, StateT.run_pure,
            StateT.run_modify, bind_assoc, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; rcases hz with rfl; exact hwl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        injectE, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨w, hw, hz⟩ := hz
      have hwl := (vRecv_prefix_eq_and_mono cka prng fs mo r ks (ks 0) esL.g P (esL.g.st P) c none esL.h).2 w hw
      rcases w with ⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩
      · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
      · dsimp only at hz; split at hz
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
        · split at hz
          · simp only [commitE, hooksLocalPrefix, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify, bind_assoc, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; rcases hz with rfl; exact hwl
          · split at hz <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr,
        corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      split at hz <;> simp only [abortE, hooksLocalPrefix, StateT.run_bind, liftH_run, StateT.run_pure,
        StateT.run_modify, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact le_rfl
    · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind] at hz
      split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      cases htr : esL.g.inTransit P.other c₁ with
      | none => simp only [htr, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
      | some rec =>
        simp only [htr] at hz; split at hz
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact le_rfl
        · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
          obtain ⟨w, hw, hz⟩ := hz
          have hwl := (vRecv_prefix_eq_and_mono cka prng fs mo r ks (ks 0) esL.g P (esL.g.st P) c₂ none esL.h).2 w hw
          rcases w with ⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩
          · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
          · dsimp only at hz; split at hz
            · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hwl
            · split at hz
              · simp only [commitE, hooksLocalPrefix, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify, bind_assoc, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; rcases hz with rfl; exact hwl
              · split at hz <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz <;> exact hwl

private theorem evalDist_runLocPrefix_eq_of_lt (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (r : ℕ) (ks : ℕ → K) (v : K)
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (esL : EStateL Γ T Sig SS RS M E K I) (hlt : r < esL.h.sessions.length) :
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} =
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l
        (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r v))
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure _ => simp
  | query_bind qry cont ih =>
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, simulateQ_bind, bind_assoc]
    obtain ⟨heq, hmono⟩ := stepLPrefix_eq_and_mono cka prng fs Δcka qep l mo r ks v qry esL
    rw [heq hlt]
    exact evalDist_bind_congr_true _ _ _ fun z hz => ih z.1 z.2 (lt_of_lt_of_le hlt (hmono z hz))

private theorem shiftLe_lookupFLPrefix_regSess (mo : Mode) (r : ℕ) (ks : ℕ → K) (Ik : I) {s : LState T Sig K I}
    (hle : s.sessions.length ≤ r) (hinv : TabSessInv mo s) (hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH)) :
    ShiftLe mo r Prod.snd
      (simulateQ lImpl (((lookupFLPrefix r ks Ik >>= fun k => regSess Ik >>= fun idx => pure (k, idx)) :
        StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (K × ℕ)).run s))
      (fun k_fs => simulateQ lImpl
        (((lookupFLPrefix (r + 1) (Function.update ks r k_fs) Ik >>= fun k =>
          regSess Ik >>= fun idx => pure (k, idx)) :
            StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (K × ℕ)).run s)) := by
  have htab_iff := hinv hnot_th Ik
  simp only [lookupFLPrefix, regSess, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hmem : Ik ∈ s.sessions
  · have hsome : (s.table.lookup Ik).isSome = true := by simpa [hmem] using htab_iff
    obtain ⟨k₀, hlk⟩ := Option.isSome_iff_exists.mp hsome
    simp only [hlk, pure_bind, hmem, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact ShiftLe.pure mo ((k₀, s.sessions.idxOf Ik), s) hle hinv
  · have hnone : s.table.lookup Ik = none := by
      cases h : s.table.lookup Ik with
      | none => rfl
      | some _ => simp [h, hmem] at htab_iff
    simp only [hnone, StateT.run_bind, StateT.run_modify, pure_bind, hmem, ↓reduceIte, StateT.run_set,
      StateT.run_pure, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure, bind_assoc]
    by_cases hlen_eq : s.sessions.length = r
    · subst hlen_eq
      simp only [lt_irrefl, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Function.update_self]
      refine ShiftLe.transition (getH := Prod.snd) mo
        (fun k => ((k, s.sessions.length), { s with table := (Ik, k) :: s.table, sessions := s.sessions ++ [Ik] }))
        fun _ => by simp
    · have hlt : s.sessions.length < r := Nat.lt_of_le_of_ne hle hlen_eq
      have hlt1 : s.sessions.length < r + 1 := by omega
      simp only [hlt, hlt1, ↓reduceIte, Function.update_of_ne hlen_eq]
      exact ShiftLe.sample_bind mo ($ᵗ K) fun _ _ => ShiftLe.pure (getH := Prod.snd) mo
        ((ks s.sessions.length, s.sessions.length),
          { s with table := (Ik, ks s.sessions.length) :: s.table, sessions := s.sessions ++ [Ik] })
        (by dsimp only; rw [List.length_append, List.length_singleton]; omega)
        (tabSessInv_insert mo hinv Ik (ks s.sessions.length))

private theorem shiftLe_rootLPrefix_regSessOf (prng : PRFPRNG KR Sig I K) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (t' : ℕ) (Ik : I) (σ : Sig) {s : LState T Sig K I} (hle : s.sessions.length ≤ r) (hinv : TabSessInv mo s) :
    ShiftLe mo r Prod.snd
      (simulateQ lImpl (((rootLPrefix prng mo r ks t' Ik σ >>= fun (σ', k, sid) =>
        regSessOf sid >>= fun idx? => pure (σ', k, idx?)) :
          StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (Sig × K × Option ℕ)).run s))
      (fun k_fs => simulateQ lImpl
        (((rootLPrefix prng mo (r + 1) (Function.update ks r k_fs) t' Ik σ >>= fun (σ', k, sid) =>
          regSessOf sid >>= fun idx? => pure (σ', k, idx?)) :
            StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (Sig × K × Option ℕ)).run s)) := by
  unfold rootLPrefix
  by_cases hgt : mo.tStar < t'
  · simp only [hgt, ↓reduceIte, regSessOf, StateT.run_pure, pure_bind, simulateQ_pure]
    exact ShiftLe.pure (getH := Prod.snd) mo (((prng.up σ Ik).1, (prng.up σ Ik).2, none), s) hle hinv
  · simp only [hgt, ↓reduceIte]
    by_cases heq : t' = mo.tStar
    · subst heq; simp only [↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · simp only [hth, ↓reduceIte, regSessOf, regSess, StateT.run_bind, StateT.run_get, StateT.run_map,
          StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure, bind_assoc]
        have hinv_any : ∀ s' : LState T Sig K I, TabSessInv mo s' := fun _ hnot => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hth; exact False.elim (hnot hth)
        refine ShiftLe.sample_bind mo ($ᵗ I) fun Ir _ => ?_
        by_cases hmem : Ir ∈ s.sessions
        · simp only [hmem, ↓reduceIte, StateT.run_pure]
          exact ShiftLe.sample_bind mo ($ᵗ K) fun k _ =>
            ShiftLe.pure (getH := Prod.snd) mo (((prng.up σ Ir).1, k, some (s.sessions.idxOf Ir)), s) hle (hinv_any s)
        · simp only [hmem, ↓reduceIte]
          by_cases hlen_eq : s.sessions.length = r
          · subst hlen_eq
            simp only [lt_irrefl, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Function.update_self]
            exact ShiftLe.transition (getH := Prod.snd) mo
              (fun k => (((prng.up σ Ir).1, k, some s.sessions.length), { s with sessions := s.sessions ++ [Ir] }))
              fun _ => by simp
          · have hlt : s.sessions.length < r := Nat.lt_of_le_of_ne hle hlen_eq
            have hlt1 : s.sessions.length < r + 1 := by omega
            simp only [hlt, hlt1, ↓reduceIte, Function.update_of_ne hlen_eq]
            refine ShiftLe.sample_bind mo ($ᵗ K) fun _ _ => ShiftLe.pure (getH := Prod.snd) mo
              (((prng.up σ Ir).1, ks s.sessions.length, some s.sessions.length), { s with sessions := s.sessions ++ [Ir] })
              ?_ (hinv_any _)
            dsimp only; rw [List.length_append, List.length_singleton]; omega
      · simp only [hth, Bool.false_eq_true, ↓reduceIte]
        have hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) := fun ⟨h1, h2⟩ => by simp [h1, h2] at hth
        have hbind : ∀ r' ks', StateT.run (((lookupFLPrefix r' ks' Ik >>= fun k =>
            pure ((prng.up σ Ik).1, k, some Ik)) >>= fun x => regSessOf x.2.2 >>= fun idx? => pure (x.1, x.2.1, idx?)) :
              StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (Sig × K × Option ℕ)) s =
          (((lookupFLPrefix r' ks' Ik >>= fun k => regSess Ik >>= fun idx => pure (k, idx)) :
            StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (K × ℕ)).run s >>= fun res =>
              pure (((prng.up σ Ik).1, res.1.1, some res.1.2), res.2)) := fun _ _ => by
          simp only [regSessOf, StateT.run_bind, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
        simp only [hbind, simulateQ_bind, simulateQ_pure]
        refine (shiftLe_lookupFLPrefix_regSess mo r ks Ik hle hinv hnot_th).post mo _ fun a b hb => by
          simp only [support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
    · simp only [heq, ↓reduceIte]; split_ifs
      · simp only [regSessOf, StateT.run_bind, StateT.run_pure, pure_bind, simulateQ_bind,
          simulateQ_lImpl_run_lift_sampleT, simulateQ_pure, bind_assoc]
        exact ShiftLe.sample_bind mo ($ᵗ I) fun Ir _ =>
          ShiftLe.pure mo (((prng.up σ Ir).1, (prng.up σ Ir).2, none), s) hle hinv
      · simp only [regSessOf, StateT.run_pure, pure_bind, simulateQ_pure]
        exact ShiftLe.pure mo (((prng.up σ Ik).1, (prng.up σ Ik).2, none), s) hle hinv

private theorem shiftLe_vSend_prefix (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (ctx : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E)
    (P : Party) (vp : VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (m : M) (pair : Option (M × M)) (rOpt : Option CCoins) {s : LState T Sig K I}
    (hle : s.sessions.length ≤ r) (hinv : TabSessInv mo s) :
    ShiftLe mo r Prod.snd
      (simulateQ lImpl ((vSend (hooksLocalPrefix cka prng fs mo r ks) ctx P vp m pair rOpt).run s))
      (fun k_fs => simulateQ lImpl ((vSend (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs)) ctx P vp m pair rOpt).run s)) := by
  have hsome : ∀ coins : CCoins,
      ShiftLe mo r Prod.snd
        (simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s))
        (fun k_fs => simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r k_fs)).startSend ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s)) := by
    intro coins; let c := cka.send vp.γ coins
    have hbind : ∀ r' ks', ((hooksLocalPrefix (M := M) cka prng fs mo r' ks').startSend ctx P (vp.tcur + 1) vp.γ vp.root (some coins)).run s =
        (((rootLPrefix prng mo r' ks' (vp.tcur + 1) c.2.2 vp.root >>= fun (σ', k, sid) =>
          regSessOf sid >>= fun idx? => pure (σ', k, idx?)) :
            StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (Sig × K × Option ℕ)).run s >>=
          fun res => pure (some (c.1, c.2.1, res.1.1, (fs.initSender res.1.2.1, res.1.2.2)),
            ({ cache := Function.update res.2.cache (vp.tcur + 1) (some (c.2.1, res.1.1, res.1.2.1, res.1.2.2)),
               table := res.2.table, sessions := res.2.sessions, lastIdx := res.2.lastIdx } : LState T Sig K I))) :=
      fun _ _ => by simp [c, hooksLocalPrefix, StateT.run_bind, StateT.run_modify]
    simp only [hbind, simulateQ_bind, simulateQ_pure]
    exact (shiftLe_rootLPrefix_regSessOf prng mo r ks (vp.tcur + 1) c.2.2 vp.root hle hinv).post mo _ fun _ _ hb => by
      simp only [support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
  have hss : ∀ rOpt' : Option CCoins, ShiftLe mo r Prod.snd
      (simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo r ks).startSend ctx P (vp.tcur + 1) vp.γ vp.root rOpt').run s))
      (fun k_fs => simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r k_fs)).startSend ctx P (vp.tcur + 1) vp.γ vp.root rOpt').run s)) := by
    intro rOpt'; cases rOpt' with
    | some c => exact hsome c
    | none =>
      have hnone : ∀ r' ks', ((hooksLocalPrefix (M := M) cka prng fs mo r' ks').startSend ctx P (vp.tcur + 1) vp.γ vp.root none).run s =
          ((StateT.lift (sampleT CCoins) : StateT _ _ CCoins).run s >>= fun p =>
            ((hooksLocalPrefix (M := M) cka prng fs mo r' ks').startSend ctx P (vp.tcur + 1) vp.γ vp.root (some p.1)).run p.2) := fun _ _ => rfl
      rw [hnone r ks, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT]
      simp only [hnone (r + 1), simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, bind_assoc, pure_bind]
      exact ShiftLe.sample_bind mo ($ᵗ CCoins) fun c _ => hsome c
  unfold vSend; split_ifs
  · simp only [StateT.run_bind, simulateQ_bind]
    exact (hss rOpt).post mo _ fun a _ hb => by
      rcases a with ⟨_ | ⟨_, _, _, _⟩, _⟩ <;>
        simp only [hooksLocalPrefix, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;>
        subst hb <;> exact ⟨rfl, rfl⟩
  · simp only [pure_bind, hooksLocalPrefix]
    cases vp.vS <;> simp only [StateT.run_pure, simulateQ_pure] <;> exact ShiftLe.pure mo _ hle hinv

private theorem shiftLe_vRecv_prefix (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (ctx : Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E)
    (P : Party) (vp : VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (c : Header T × E) (rec : Option (_root_.CryptoGames.SM.Record M (Header T × E)))
    {s : LState T Sig K I} (hle : s.sessions.length ≤ r) (hinv : TabSessInv mo s) :
    ShiftLe mo r Prod.snd
      (simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo r ks) ctx P vp c rec).run s))
      (fun k_fs => simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs)) ctx P vp c rec).run s)) := by
  have hsr : ∀ Tn : T, ShiftLe mo r Prod.snd
      (simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo r ks).startRecv ctx P c.1.1 vp.γ vp.root Tn).run s))
      (fun k_fs => simulateQ lImpl (((hooksLocalPrefix (M := M) cka prng fs mo (r + 1) (Function.update ks r k_fs)).startRecv ctx P c.1.1 vp.γ vp.root Tn).run s)) := by
    intro Tn
    have hbranch : ShiftLe mo r Prod.snd
        (simulateQ lImpl ((if mo.auth && decide (c.1.1 = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive vp.γ Tn; let k' ← lookupFLPrefix r ks kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up vp.root kk.2).1, (fs.initReceiver k', some idx)))
        else pure (some none) : StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) _).run s))
        (fun k_fs => simulateQ lImpl ((if mo.auth && decide (c.1.1 = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive vp.γ Tn; let k' ← lookupFLPrefix (r + 1) (Function.update ks r k_fs) kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up vp.root kk.2).1, (fs.initReceiver k', some idx)))
        else pure (some none) : StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) _).run s)) := by
      split_ifs with h1 h2
      · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      · have hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) := fun ⟨ha, hb⟩ => by simp [ha, hb] at h2
        set kk := cka.receive vp.γ Tn
        have hbind : ∀ r' ks', ((do
            let k' ← lookupFLPrefix r' ks' kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up vp.root kk.2).1, (fs.initReceiver k', some idx))) :
              StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) _).run s) =
          (((lookupFLPrefix r' ks' kk.2 >>= fun k' => regSess kk.2 >>= fun idx => pure (k', idx)) :
            StateT (LState T Sig K I) (_root_.CryptoGames.SM.Engine.TComp nilSpec) (K × ℕ)).run s >>= fun res =>
              pure (some (some (kk.1, (prng.up vp.root kk.2).1, (fs.initReceiver res.1.1, some res.1.2))), res.2)) :=
          fun _ _ => by simp [StateT.run_bind]
        simp only [hbind, simulateQ_bind, simulateQ_pure]
        exact (shiftLe_lookupFLPrefix_regSess mo r ks kk.2 hle hinv hnot_th).post mo _ fun _ _ hb => by
          simp only [support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    simp only [hooksLocalPrefix, StateT.run_bind, StateT.run_get, pure_bind]
    cases s.cache c.1.1 with
    | none => exact hbranch
    | some val =>
      rcases val with ⟨Tc, _, _, _⟩; by_cases hTc : Tc = Tn
      · simp only [hTc, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      · simp only [hTc, ↓reduceIte]; exact hbranch
  unfold vRecv; dsimp only; split_ifs
  · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
  · cases c.1.2 with
    | none => simp only [pure_bind, StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some Tn =>
      simp only [StateT.run_bind, simulateQ_bind]
      refine (hsr Tn).post mo _ fun a _ hb => ?_
      rcases a with ⟨_ | (_ | ⟨γ', σ', rs⟩), _⟩
      · simp only [pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · simp only [pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · simp only [hooksLocalPrefix, pure_bind, Function.update_self] at hb
        cases hfs : fs.receive rs.1 c.1 c.2 <;>
          simp only [hfs, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
  · simp only [pure_bind, hooksLocalPrefix]
    cases vp.vR c.1.1 with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some v0 =>
      dsimp only
      cases fs.receive v0.1 c.1 c.2 <;>
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure] <;>
        exact ShiftLe.pure mo _ hle hinv

private theorem shiftLe_stepLPrefix (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (qry : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    {esL : EStateL Γ T Sig SS RS M E K I} (hle : esL.h.sessions.length ≤ r) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo r (fun z => z.2.h)
      (simulateQ lImpl ((implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL))
      (fun k_fs => simulateQ lImpl ((implEDFShiftedPaper l
        (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs))
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL)) := by
  have hpost_inj : ∀ (P : Party) (c_in : Header T × E) (badCond : ℕ → Bool),
      let mkPost := fun (a : Option (Option (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ) × ℕ × ℕ × M)) × LState T Sig K I) =>
        match a.1 with
        | none => pure (none, { esL with h := a.2, abort := true })
        | some none => pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := a.2 })
        | some (some (st', t', i', m')) =>
          if badCond t' then pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := a.2 })
          else if esL.g.trivial (2 + Δcka) ⟨P.other, t', i'⟩ then
            let s₂ := esL.g.accept P st' ⟨P.other, t', i'⟩
            pure (some (_root_.CryptoGames.SM.RecvResult.accepted t' i' (some m')),
              { esL with g := { s₂ with st := Function.update s₂.st P st' }, h := a.2 })
          else if (mo.cfg : Config M).injectFull t' then
            pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with g := { esL.g with win := true }, h := a.2 })
          else pure (some _root_.CryptoGames.SM.RecvResult.rejected, { esL with h := a.2 })
      ShiftLe mo r (fun z => z.2.h)
        (simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo r ks) esL.g P (esL.g.st P) c_in none).run esL.h) >>= mkPost)
        (fun k_fs => simulateQ lImpl ((vRecv (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs))
            esL.g P (esL.g.st P) c_in none).run esL.h) >>= mkPost) := by
    intro P c_in badCond mkPost
    refine (shiftLe_vRecv_prefix cka prng fs mo r ks esL.g P (esL.g.st P) c_in none hle hinv).post mo mkPost fun a _ hb => ?_
    rcases a with ⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩
    · simp only [mkPost, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
    · simp only [mkPost, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
    · dsimp only [mkPost] at hb; split_ifs at hb <;> simp only [support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
  rcases qry with n | (((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩)
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, coinsE]
    dsimp only [StateT.lift, StateT.run]; simp only [lImpl, simulateQ_bind, simulateQ_pure]
    refine ShiftLe.of_eq mo (fun _ => rfl) fun z hz => ?_
    rw [mem_support_bind_iff] at hz; obtain ⟨_, _, hz⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact ⟨hle, hinv⟩
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, transmitE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some s₁ =>
      dsimp only; split
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind]
        exact (shiftLe_vSend_prefix cka prng fs mo r ks s₁ P (s₁.st P) m none r_c hle hinv).post mo _ fun a _ hb => by
          rcases a with ⟨_ | ⟨_, _⟩, _⟩ <;> simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, challE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.epMgmt (2 + Δcka) qep P r_c.isSome with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some s₁ =>
      dsimp only; split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      split
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind]
        exact (shiftLe_vSend_prefix cka prng fs mo r ks s₁ P (s₁.st P) _ (some (m₀, m₁)) r_c hle hinv).post mo _ fun a _ hb => by
          rcases a with ⟨_ | ⟨_, _⟩, _⟩ <;> simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.inTransit P.other c with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some rec =>
      dsimp only; simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind]
      have hcom_eq : ∀ r' ks', (hooksLocalPrefix (M := M) cka prng fs mo r' ks').commit = fun _ _ _ new => pure (some new) := fun _ _ => rfl
      simp only [commitE, hcom_eq]
      refine (shiftLe_vRecv_prefix cka prng fs mo r ks esL.g P (esL.g.st P) c (some rec) hle hinv).post mo _ fun a _ hb => ?_
      rcases a with ⟨_ | (_ | ⟨st', t', i', m'⟩), _⟩
      · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · simp only [] at hb; split at hb <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
      · simp only [pure_bind, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify, bind_assoc,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; rcases hb with rfl; exact ⟨rfl, rfl⟩
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind]
    have hcom_eq : ∀ r' ks', (hooksLocalPrefix (M := M) cka prng fs mo r' ks').commit = fun _ _ _ new => pure (some new) := fun _ _ => rfl
    simp only [commitE, hcom_eq]
    refine (shiftLe_vRecv_prefix cka prng fs mo r ks esL.g P (esL.g.st P) c none hle hinv).post mo _ fun a _ hb => ?_
    rcases a with ⟨_ | (_ | ⟨st', t', i', m'⟩), _⟩
    · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
    · dsimp only at hb; split at hb
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · split at hb
        · simp only [pure_bind, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify, bind_assoc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; rcases hb with rfl; exact ⟨rfl, rfl⟩
        · split at hb <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    split <;> simp only [abortE, hooksLocalPrefix, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify,
      pure_bind, simulateQ_pure] <;> exact ShiftLe.pure mo _ hle hinv
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.inTransit P.other c₁ with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
    | some rec =>
      dsimp only; split; · simp only [StateT.run_pure, simulateQ_pure]; exact ShiftLe.pure mo _ hle hinv
      simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind]
      have hcom_eq : ∀ r' ks', (hooksLocalPrefix (M := M) cka prng fs mo r' ks').commit = fun _ _ _ new => pure (some new) := fun _ _ => rfl
      simp only [commitE, hcom_eq]
      refine (shiftLe_vRecv_prefix cka prng fs mo r ks esL.g P (esL.g.st P) c₂ none hle hinv).post mo _ fun a _ hb => ?_
      rcases a with ⟨_ | (_ | ⟨st', t', i', m'⟩), _⟩
      · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
      · dsimp only at hb; split at hb
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; subst hb; exact ⟨rfl, rfl⟩
        · split at hb
          · simp only [pure_bind, StateT.run_bind, liftH_run, StateT.run_pure, StateT.run_modify, bind_assoc, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb; rcases hb with rfl; exact ⟨rfl, rfl⟩
          · split at hb <;> simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hb <;> subst hb <;> exact ⟨rfl, rfl⟩

private theorem evalDist_runLocPrefix_le_succ (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δcka qep l : ℕ) (mo : Mode) (r : ℕ) (ks : ℕ → K)
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    {esL : EStateL Γ T Sig SS RS M E K I} (hle : esL.h.sessions.length ≤ r) (hinv : TabSessInv mo esL.h) :
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} ≤
    𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
      simulateQ lImpl ((simulateQ (implEDFShiftedPaper l
        (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs))
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure _ => simp
  | query_bind qry cont ih =>
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map,
      StateT.run_bind, simulateQ_bind, bind_assoc]
    exact shiftLe_stepLPrefix cka prng fs Δcka qep l mo r ks qry hle hinv
      (fun z => simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) (cont z.1)).run z.2) >>= fun w => pure (authOut (2 + Δcka) mo.policy w.2))
      (fun k_fs z => simulateQ lImpl ((simulateQ (implEDFShiftedPaper l
        (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r k_fs))
        (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) (cont z.1)).run z.2) >>= fun w => pure (authOut (2 + Δcka) mo.policy w.2))
      (fun z hlt k_fs => (evalDist_runLocPrefix_eq_of_lt cka prng fs Δcka qep l mo r ks k_fs (cont z.1) z.2 hlt).le)
      (fun z hle' hinv' => ih z.1 hle' hinv')

private theorem localAuthPrefix_step_le (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep l t r : ℕ) (ht0 : 0 < t)
    (ks : ℕ → K) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthPrefix cka prng fs lam Δcka qep l (some (l - 1)) t r ks A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun v =>
          localAuthPrefix cka prng fs lam Δcka qep l (some (l - 1)) t (r + 1) (Function.update ks r v) A] {true} := by
  let mo : Mode := ⟨true, some (l - 1), t⟩
  have ht_ne : (0 : ℕ) ≠ mo.tStar := Nat.ne_of_lt ht0
  have htH_ne : (0 : ℕ) ≠ mo.tH := by simp [mo, Mode.tH, _root_.CryptoGames.SM.Construction.healEpoch]
  have hinit_supp : ∀ z ∈ support (simulateQ lImpl ((initLocal cka prng fs lam mo).run ({} : LState T Sig K I))),
      z.2.sessions.length ≤ r ∧ TabSessInv mo z.2 := by
    intro z hz; unfold initLocal rootL regSessOf at hz
    simp only [Nat.not_lt_zero, ht_ne, htH_ne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT,
      simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, _, _, _, rfl⟩ := hz; exact ⟨Nat.zero_le r, fun _ _ => rfl⟩
  dsimp only [localAuthPrefix]
  refine (ShiftLe.of_eq (K := K) mo (j := r) (getH := Prod.snd)
      (mL := simulateQ lImpl ((initLocal cka prng fs lam mo).run ({} : LState T Sig K I)))
      (mF := fun _ => simulateQ lImpl ((initLocal cka prng fs lam mo).run ({} : LState T Sig K I)))
      (fun _ => rfl) hinit_supp)
    (fun z => match z.1 with
      | none => pure false
      | some (vA, vB) =>
        simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (hooksLocalPrefix cka prng fs mo r ks)
          (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run
          { g := { st := fun | .A => vA | .B => vB, b := false }, h := z.2 }) >>= fun w => pure (authOut (2 + Δcka) mo.policy w.2))
    (fun v z => match z.1 with
      | none => pure false
      | some (vA, vB) =>
        simulateQ lImpl ((simulateQ (implEDFShiftedPaper l
          (hooksLocalPrefix cka prng fs mo (r + 1) (Function.update ks r v))
          (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) A).run
          { g := { st := fun | .A => vA | .B => vB, b := false }, h := z.2 }) >>= fun w => pure (authOut (2 + Δcka) mo.policy w.2))
    (by rintro ⟨_ | ⟨vA, vB⟩, h⟩ hlt v; · exact le_rfl
        exact (evalDist_runLocPrefix_eq_of_lt cka prng fs Δcka qep l mo r ks v A _ hlt).le)
    (by rintro ⟨_ | ⟨vA, vB⟩, h⟩ hle hinv; · simp
        exact evalDist_runLocPrefix_le_succ cka prng fs Δcka qep l mo r ks A hle hinv)

private theorem localAuthDFShiftedPaper_le_sampleVec
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (k0 : K) (Δcka qep l t : ℕ) (ht0 : 0 < t)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (m : ℕ) :
    𝒟[localAuthDFShiftedPaper cka prng fs lam Δcka qep l (some (l - 1)) t A] {true} ≤
      𝒟[sampleVec ($ᵗ K : ProbComp K) k0 m >>= fun ks =>
          localAuthPrefix cka prng fs lam Δcka qep l (some (l - 1)) t m ks A] {true} := by
  induction m with
  | zero =>
    simp only [sampleVec, pure_bind, localAuthPrefix, hooksLocalPrefix_zero_eq,
      localAuthDFShiftedPaper, runLocDFShiftedPaper]; exact le_rfl
  | succ m ih =>
    refine ih.trans ?_; simp only [sampleVec, bind_assoc, pure_bind]
    exact evalDist_bind_mono _ _ _ fun ks _ => localAuthPrefix_step_le cka prng fs lam Δcka qep l t m ht0 ks A

end PrefixKeying

section LocInvZero

private theorem stepLoc_preserves_inv {Γ T Sig SS RS M CCoins E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hks : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ))
    (Δ qep maxSkip l : ℕ) (tL : Option ℕ) (t : ℕ)
    (Inv : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS → Prop)
    (h_h : ∀ es h', Inv es → Inv { es with h := h' })
    (h_ab : ∀ es h', Inv es → Inv { es with h := h', abort := true })
    (h_ep : ∀ es s₁ P fl, Inv es → es.g.epMgmt Δ qep P fl = some s₁ → Inv { es with g := s₁ })
    (h_rec : ∀ es P st' rec ch h', Inv es → Inv { es with g := es.g.record Δ P st' rec ch, h := h' })
    (h_acc : ∀ es P st' new' pos h', Inv es → Inv { es with g := { es.g.accept P st' pos with st := Function.update (es.g.accept P st' pos).st P new' }, h := h' })
    (h_corr : ∀ es P h', Inv es → Inv { es with g := afterCorrShifted l es.g P, h := h' })
    (h_win : ∀ es t' h', Inv es → ¬ (qep + 1 < t') → ((⟨true, tL, t⟩ : Mode).cfg : Config M).injectFull t' = true →
      Inv { es with g := { es.g with win := true }, h := h' })
    (qry : (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS)
    (hI : Inv es) :
    let mo : Mode := ⟨true, tL, t⟩
    ∀ z ∈ support (simulateQ lImpl ((implEDFShiftedPaper l hks Δ qep maxSkip mo.cfg mo.policy qry).run es)),
      Inv z.2 := by
  intro mo z hz
  rcases qry with n | (((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩)
  · dsimp only [implEDFShiftedPaper, QueryImpl.add_apply_inl] at hz
    rw [simulateQ_lImpl_coinsE_run, mem_support_bind_iff] at hz; obtain ⟨_, _, hz⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, transmitE, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    cases hep : es.g.epMgmt Δ qep P r_c.isSome with
    | none => simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    | some s₁ =>
      simp only [hep] at hz; split at hz
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es es.h hI
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨_ | ⟨st', c_out⟩, h'⟩, _, hz⟩ := hz <;>
          simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz
        · exact h_ab es h' hI
        · exact h_rec { es with g := s₁ } P st' _ false h' (h_ep es s₁ P r_c.isSome hI hep)
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, challE, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    cases hep : es.g.epMgmt Δ qep P r_c.isSome with
    | none => simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    | some s₁ =>
      simp only [hep] at hz; split at hz
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
      · split at hz
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es es.h hI
        · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨_ | ⟨st', c_out⟩, h'⟩, _, hz⟩ := hz <;>
            simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz
          · exact h_ab es h' hI
          · exact h_rec { es with g := s₁ } P st' _ true h' (h_ep es s₁ P r_c.isSome hI hep)
  · have hdw : (mo.cfg : Config M).deliverWin = false := rfl
    simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, deliverE, hdw,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    cases hit : es.g.inTransit P.other c with
    | none => simp only [hit, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    | some rec =>
      simp only [hit, StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩, _, hz⟩ := hz
      · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h' hI
      · dsimp only at hz; simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
      · dsimp only at hz; simp only [commitE, StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨_ | new', h''⟩, _, hz⟩ := hz
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h'' hI
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
          obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_acc es P st' new' rec.pos h'' hI
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, injectE, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩, _, hz⟩ := hz
    · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h' hI
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
    · dsimp only at hz; by_cases hlt : qep + 1 < t'
      · simp only [hlt, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
      · simp only [hlt, ↓reduceIte] at hz; split at hz
        · simp only [commitE, StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
          obtain ⟨⟨_ | new', h''⟩, _, hz⟩ := hz
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h'' hI
          · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
            obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_acc es P st' new' ⟨P.other, t', i'⟩ h'' hI
        · cases hif : (mo.cfg : Config M).injectFull t' with
          | true => simp only [hif, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_win es t' h' hI hlt hif
          | false => simp only [hif, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inl, QueryImpl.add_apply_inr, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    split at hz
    · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es es.h hI
    · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨_ | st, h'⟩, _, hz⟩ := hz <;>
        simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz <;> subst hz
      · exact h_ab es h' hI
      · exact h_corr es P h' hI
  · simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind] at hz
    split at hz; · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    cases hit : es.g.inTransit P.other c₁ with
    | none => simp only [hit, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
    | some rec =>
      simp only [hit] at hz; split at hz
      · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact hI
      · simp only [StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨_ | (_ | ⟨st', t', i', m'⟩), h'⟩, _, hz⟩ := hz
        · simp only [abortE, pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h' hI
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
        · dsimp only at hz; cases hbc : (decide (qep + 1 < t') || (t' != rec.pos.epoch)) with
          | true => simp only [hbc, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI
          | false =>
            have hlt : ¬ (qep + 1 < t') := decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hbc).1
            simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hz; split at hz
            · simp only [commitE, StateT.run_bind, liftH_run, bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hz
              obtain ⟨⟨_ | new', h''⟩, _, hz⟩ := hz
              · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_ab es h'' hI
              · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
                obtain ⟨_, rfl, hz⟩ := hz; simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_acc es P st' new' ⟨P.other, t', i'⟩ h'' hI
            · cases hif : (mo.cfg : Config M).injectFull t' with
              | true => simp only [hif, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_win es t' h' hI hlt hif
              | false => simp only [hif, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz; subst hz; exact h_h es h' hI

private theorem evalDist_loc_eq_zero_of_inv {Γ T Sig SS RS M CCoins E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hks : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ))
    (Δ qep maxSkip l : ℕ) (tL : Option ℕ) (t : ℕ)
    (Inv : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS → Prop)
    (hstep : ∀ qry es, Inv es → ∀ z ∈ support (simulateQ lImpl
      ((implEDFShiftedPaper l hks Δ qep maxSkip (⟨true, tL, t⟩ : Mode).cfg (⟨true, tL, t⟩ : Mode).policy qry).run es)), Inv z.2)
    (hout : ∀ es, Inv es → authOut Δ (⟨true, tL, t⟩ : Mode).policy es = false)
    (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (es : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS) (hI : Inv es) :
    let mo : Mode := ⟨true, tL, t⟩
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l hks Δ qep maxSkip mo.cfg mo.policy) oa).run es) >>=
      fun r => pure (authOut Δ mo.policy r.2)] {true} = 0 := by
  intro mo
  induction oa using OracleComp.inductionOn generalizing es with
  | pure _ => rw [simulateQ_pure, StateT.run_pure, simulateQ_pure, pure_bind, hout es hI]; simp
  | query_bind qry cont ih =>
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, bind_assoc]
    exact evalDist_bind_eq_zero _ _ fun z hz => ih z.1 z.2 (hstep qry es hI z hz)

private theorem evalDist_loc_eq_zero_of_qep_lt
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (Δcka qep l : ℕ) (tL : Option ℕ) (t : ℕ) (hqep_lt : qep + 1 < t)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthDFShiftedPaper cka prng fs lam Δcka qep l tL t A] {true} = 0 := by
  let mo : Mode := ⟨true, tL, t⟩
  unfold localAuthDFShiftedPaper runLocDFShiftedPaper
  refine evalDist_bind_eq_zero _ _ fun z _ => ?_
  rcases z with ⟨_ | ⟨vA, vB⟩, h⟩
  · simp
  · exact evalDist_loc_eq_zero_of_inv (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip l tL t
      (fun es => es.g.win = false)
      (fun qry es hI => stepLoc_preserves_inv (hooksLocal cka prng fs mo) (2 + Δcka) qep fs.maxSkip l tL t
        (fun es => es.g.win = false)
        (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ _ h hep => (epMgmt_win_eq hep).trans h)
        (fun _ _ _ _ _ _ h => by simpa [GameState.record] using h)
        (fun _ _ _ _ _ _ h => by simpa [GameState.accept, GameState.delete] using h)
        (fun _ _ _ h => by simpa [afterCorrShifted, GameState.leak] using h)
        (fun _ t' _ _ hle hif => by
          have : t' = t := by simpa [Mode.cfg, Config.auth, Config.injectFull] using hif
          omega)
        qry es hI)
      (fun es hI => by simp [authOut, hI]) A
      { g := { st := fun | .A => vA | .B => vB, b := false }, h := h } rfl

end LocInvZero

end Sub123Helpers

namespace Sub4Helpers
set_option linter.unusedSectionVars false
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run query_eq_liftM)
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult
  transmitQuery corruptSenderQuery deliverQuery injectQuery withPub)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt HState hInit hp DG SpecialOps
  transmitHWith corruptSenderH deliverH injectH)
open _root_.CryptoGames.SM (Config GameState Pos Record RecvResult authLosingConditionsAvoided
  healedBy ltOpt)
open _root_.CryptoGames.SM.Engine (Hooks EState Ctx VP Policy abortE commitE liftH
  vSend vRecv transmitE challE deliverE injectE coinsE authOut)
open _root_.CryptoGames.SM.Construction (Header Mode PartyState healEpoch sampleT realParty mkParties
  FSMultiSpec FSMultiBook FSMultiState
  lookupMultiF regSessMulti regSessOptMulti rootFSMulti hooksFSMulti initFSMultiRaw liftFSMulti)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF specDF deliverForgeE afterCorrShifted inTransit_mem_trans
  corrEShiftedPaper implEDFShiftedPaper localAuthDFShiftedPaper)
open _root_.CryptoGames.SM.Construction.AuthL11 (nilSpec lImpl LState EStateL lookupFL regSess
  regSessOf rootL hooksLocal initLocal eraseSt eraseSt_epoch eraseSt_idx eraseSt_tL eraseSt_trans
  eraseSt_chall eraseSt_comp eraseSt_maxAcc eraseSt_b eraseSt_win eraseSt_leaks eraseSt_corrs
  eraseSt_update_st eraseSt_safeCh eraseSt_safeInj eraseSt_inTransit eraseSt_trivial
  eraseSt_record eraseSt_accept eraseSt_leakDoom eraseSt_corrDoom eraseSt_authOK
  eraseSt_corrAllowedPaper epMgmt_sync corrDoom_true_of_ge
  simulateQ_lImpl_run_lift_sampleT evalDist_bind_mono evalDist_bind_eq_zero)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalRoundTripShort
  maxForwardJumps rustLenBound)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  dummyKey lFS lPubOf lIdeal lAeadR lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (sessLift multiSessSpec fwd)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec fsImpl)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow (
  LeOne leAdd_of_lhs_zero leAdd_of_le_main leAdd_of_la_one
  leOne_of_lhs_zero leOne_bind leOne_bind_dummy_loc
  lFS_initSender_eq lFS_initReceiver_eq lFS_send_eq lFS_receive_eq
  pubFsMultiImpl simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl
  pubFsMultiImpl_inl_run pubFsMultiImpl_transmit_run pubFsMultiImpl_corruptSender_run
  pubFsMultiImpl_deliver_some_run pubFsMultiImpl_inject_none_run pubFsMultiImpl_inject_some_run
  injectL_lookahead_some_accepted)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt (
  authLosingConditionsAvoided_congr SessHSt SessRState ActiveSessInvAt ActiveSessInv
  activeSessInv_init activeSessInv_to_phase2 activeSessInv_matched_iff
  activeSessInv_corruptSender activeSessInv_transmit activeSessInv_deliver
  activeSessInv_inject_phase2 activeSessInv_inject_phase1)

/-! #### Dir1 Type & Function Abbreviations -/

private abbrev DDHSt (Pt : Type) := _root_.CryptoGames.CKA.DDH.State (BitVec 256) Pt
private abbrev Dir1SS := RatchetSenderState (BitVec 256)
private abbrev Dir1RS := RatchetReceiverState (BitVec 256) (BitVec 256)
private abbrev Dir1M (ℓ : ℕ) := LibsignalMsgPublicPart × Plain ℓ
private abbrev Dir1E := ℕ × LibsignalCiphertextWithSalt32
private abbrev Dir1LocVP (Pt : Type) := VP (DDHSt Pt) Pt (BitVec 256) (Dir1SS × Option ℕ) (Dir1RS × Option ℕ)
private abbrev Dir1MultiVP (Pt : Type) := VP (DDHSt Pt) Pt (BitVec 256) (Dir1SS ⊕ ℕ) (Dir1RS ⊕ ℕ)
private abbrev Dir1LocH (Pt : Type) := LState Pt (BitVec 256) (BitVec 256) Pt
private abbrev Dir1MultiH (Pt : Type) := FSMultiState Pt (BitVec 256) (BitVec 256) Pt Dir1E
private abbrev Dir1LocES (Pt : Type) (ℓ : ℕ) := EState (Dir1LocVP Pt) (Dir1M ℓ) (Header Pt × Dir1E) (Dir1LocH Pt)
private abbrev Dir1MultiES (Pt : Type) (ℓ : ℕ) := EState (Dir1MultiVP Pt) (Dir1M ℓ) (Header Pt × Dir1E) (Dir1MultiH Pt)
private abbrev Dir1LocCtx (Pt : Type) (ℓ : ℕ) := Ctx (DDHSt Pt) Pt (BitVec 256) (Dir1SS × Option ℕ) (Dir1RS × Option ℕ) (Dir1M ℓ) Dir1E
private abbrev Dir1MultiCtx (Pt : Type) (ℓ : ℕ) := Ctx (DDHSt Pt) Pt (BitVec 256) (Dir1SS ⊕ ℕ) (Dir1RS ⊕ ℕ) (Dir1M ℓ) Dir1E
private abbrev Dir1ImplT (Pt : Type) (ℓ : ℕ) (σ : Type) :=
  QueryImpl (fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (StateT σ ProbComp)
private abbrev Dir1Qry (Pt : Type) (ℓ : ℕ) :=
  (unifSpec + specDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt)).Domain
private abbrev dir1Mo (l t : ℕ) : Mode := ⟨true, some (l - 1), t⟩
private abbrev dir1Fs {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
private abbrev dir1Impl {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
private abbrev dir1HkL {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (q l t : ℕ) (ks : ℕ → BitVec 256) :=
  hooksLocalPrefix (dhScheme Dh) (rootPRNG C.F encPt) (dir1Fs C ℓ encT idOf) (dir1Mo l t) q ks
private abbrev dir1HkM {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (Δcka l t : ℕ) (la : Bool) :=
  hooksFSMulti (dhScheme Dh) (rootPRNG C.F encPt) (dir1Fs C ℓ encT idOf) Δcka (dir1Mo l t) false la

/-! #### Generic Primitives -/

private theorem lFS_receive_eq_none_of_lPubOf_none {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (rs : Dir1RS) (h : Header Pt) (e : Dir1E) (hpub : lPubOf protoSignalCodec e.2 = none) :
    (dir1Fs C ℓ encT idOf).receive rs h e = none := by
  rw [lFS_receive_eq, hpub]

private theorem healedBy_leak_false {St Msg C : Type} {s : GameState St Msg C} {Δ t e_lk : ℕ}
    (hf : healedBy s.tL Δ t = false) : healedBy (s.leak e_lk).tL Δ t = false := by
  cases htL : s.tL with
  | none => simp [healedBy, htL] at hf
  | some _ => simp only [GameState.leak, healedBy, _root_.CryptoGames.SM.maxOpt, htL, decide_eq_false_iff_not] at hf ⊢; omega

private theorem healedBy_epMgmt_false {St Msg C : Type} {s s₁ : GameState St Msg C} {Δ qep t : ℕ} {P : Party} {bad : Bool}
    (hf : healedBy s.tL Δ t = false) (h : s.epMgmt Δ qep P bad = some s₁) : healedBy s₁.tL Δ t = false := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> [exact healedBy_leak_false hf; exact hf; exact hf]

private theorem healedBy_afterCorrShifted_false {St Msg C : Type} {s : GameState St Msg C} {l Δ t : ℕ} (P : Party)
    (hf : healedBy s.tL Δ t = false) : healedBy (afterCorrShifted l s P).tL Δ t = false :=
  healedBy_leak_false hf

private theorem healedBy_afterCorrShifted_at_epoch_false {St Msg C : Type} {s : GameState St Msg C} {l Δ t : ℕ} {P : Party}
    (hl : l < t) (hΔ : 1 ≤ Δ) (hep : t ≤ s.epoch P) : healedBy (afterCorrShifted l s P).tL Δ t = false := by
  have hnot : ¬ (max (s.epoch .A) (s.epoch .B) = l ∧ s.epoch P + 1 ≤ l) := by omega
  have hge : t ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp only [le_max_iff] <;> omega
  unfold afterCorrShifted
  simp only [hnot, ↓reduceIte, GameState.leak, healedBy, _root_.CryptoGames.SM.maxOpt, decide_eq_false_iff_not]
  cases s.tL <;> simp <;> omega

private theorem healedBy_false_of_safeCh_false {St Msg C : Type} {s : GameState St Msg C} {Δ t : ℕ} {P : Party}
    (hep : s.epoch P = t) (hnsafe : s.safeCh Δ P = false) : healedBy s.tL Δ t = false := by
  simpa [GameState.safeCh, hep] using hnsafe

private theorem liftH_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {Γv T Sv SSv RSv M E HS α : Type}
    (x : _root_.CryptoGames.SM.Engine.HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

private theorem simulateQ_lImpl_sampleT_run {X σ : Type} [SampleableType X] (s : σ) :
    simulateQ lImpl ((StateT.lift (sampleT X) : StateT σ (_root_.CryptoGames.SM.Engine.TComp nilSpec) X).run s) =
      (($ᵗ X : ProbComp X) >>= fun x => pure (x, s)) :=
  simulateQ_lImpl_run_lift_sampleT s

private theorem simulateQ_inl_sampleT_run {κ σ X : Type} [SampleableType X] {G : OracleSpec.{0, 0} κ}
    (impl : QueryImpl (unifSpec + G) (StateT σ ProbComp))
    (hInl : ∀ n s, (impl (.inl n)).run s = ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s)))
    (st : σ) : (simulateQ impl (sampleT (tspec := G) X)).run st = (($ᵗ X : ProbComp X) >>= fun x => pure (x, st)) := by
  unfold sampleT
  induction ($ᵗ X : ProbComp X) using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind n k ih =>
    change (simulateQ impl ((query (spec := unifSpec + G) (.inl n)) >>= fun u => liftComp (k u) (unifSpec + G))).run st =
      ((query (spec := unifSpec) n >>= k) >>= fun x => pure (x, st))
    rw [simulateQ_bind, StateT.run_bind, simulateQ_HasQuery_query, hInl n st]
    simp only [query_eq_liftM, bind_assoc, pure_bind]
    exact congrArg (liftM (OracleSpec.query (spec := unifSpec) n) >>= ·) (funext fun u => ih u st)

private theorem simulateQ_pubFsMulti_sampleT {Pt : Type} {ℓ : ℕ} {σ X : Type} [SampleableType X]
    (impl : Dir1ImplT Pt ℓ σ) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) (sampleT (tspec := FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) X)).run st =
      (($ᵗ X : ProbComp X) >>= fun x => pure (x, st)) :=
  simulateQ_inl_sampleT_run (pubFsMultiImpl impl) (pubFsMultiImpl_inl_run impl) st

private theorem simulateQ_pubFsMulti_sampleT_run {Pt : Type} {ℓ : ℕ} {σ HS X : Type} [SampleableType X]
    (impl : Dir1ImplT Pt ℓ σ) (s : HS) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      ((StateT.lift (sampleT (tspec := FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) X)).run s)).run st =
      (($ᵗ X : ProbComp X) >>= fun x => pure ((x, s), st)) := by
  rw [StateT.run_lift, simulateQ_bind, StateT.run_bind, simulateQ_pubFsMulti_sampleT]; simp

private theorem simulateQ_pubFsMulti_liftFSMulti_run {Pt : Type} {ℓ : ℕ} {σ RSt K I : Type}
    (impl : Dir1ImplT Pt ℓ σ) (sIdx : ℕ)
    (q_fs : (_root_.CryptoGames.FSAEAD.spec Dir1SS Dir1RS (Header Pt) (Dir1M ℓ) Dir1E).Domain)
    (s : FSMultiState Pt RSt K I Dir1E) (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      ((liftFSMulti sIdx (query (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec Dir1SS Dir1RS (Header Pt) (Dir1M ℓ) Dir1E) (.inr q_fs))).run s)).run st =
      ((pubFsMultiImpl impl (.inr ⟨sIdx, q_fs⟩)).run st >>= fun p => pure ((p.1, s), p.2)) := by
  unfold liftFSMulti; rw [StateT.run_lift, simulateQ_bind, StateT.run_bind]
  change (do
    let a ← (simulateQ (pubFsMultiImpl impl)
      (query (spec := unifSpec + FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) (.inr ⟨sIdx, q_fs⟩))).run st
    (simulateQ (pubFsMultiImpl impl) (pure (a.1, s))).run a.2) = _
  rw [simulateQ_HasQuery_query]; simp

private theorem list_idxOf_append_new {I : Type} [DecidableEq I] {xs : List I} {x : I}
    (hnot : x ∉ xs) : (xs ++ [x]).idxOf x = xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [show y ≠ x from fun h => hnot (by simp [h]), ih fun h => hnot (by simp [h])]

private theorem list_idxOf_append_mem {I : Type} [DecidableEq I] {xs : List I} {x y : I}
    (hmem : y ∈ xs) : (xs ++ [x]).idxOf y = xs.idxOf y := by
  induction xs with
  | nil => cases hmem
  | cons z zs ih =>
    by_cases hzy : z = y
    · subst hzy; simp
    · rcases List.mem_cons.mp hmem with rfl | hmem'; · exact absurd rfl hzy
      simp [hzy, ih hmem']

private theorem party_senderOf_sendsIn (ep : ℕ) : (Party.senderOf ep).sendsIn ep = true := by
  unfold Party.senderOf Party.sendsIn; split_ifs <;> simp_all

private theorem party_senderOf_sendsIn_add_two (ep : ℕ) : (Party.senderOf ep).sendsIn (ep + 2) = true := by
  unfold Party.senderOf Party.sendsIn; split_ifs <;> simp_all

private theorem party_eq_senderOf_of_sendsIn {P : Party} {ep : ℕ} (h : P.sendsIn ep = true) : P = Party.senderOf ep := by
  cases P <;> unfold Party.senderOf Party.sendsIn at * <;> split_ifs <;> simp_all

private theorem party_eq_receiverOf_of_not_sendsIn {P : Party} {ep : ℕ} (h : P.sendsIn ep = false) : P = Party.receiverOf ep := by
  cases P <;> unfold Party.receiverOf Party.senderOf Party.other Party.sendsIn at * <;> split_ifs <;> simp_all

private theorem simulateQ_lImpl_coinsE_run {Γv T Sv SSv RSv M E HS : Type}
    (n : ℕ) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    simulateQ lImpl ((coinsE n).run es) =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, es)) := by
  dsimp only [coinsE, StateT.lift, StateT.run]; simp [lImpl, QueryImpl.add_apply_inl, QueryImpl.id'_apply]

private theorem simulateQ_pubFsMulti_coinsE_run {Pt : Type} {ℓ : ℕ} {σ Γv Sv SSv RSv HS : Type}
    (impl : Dir1ImplT Pt ℓ σ) (n : ℕ) (es : EState (VP Γv Pt Sv SSv RSv) (Dir1M ℓ) (Header Pt × Dir1E) HS)
    (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl) ((coinsE (tspec := FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) n).run es)).run st =
      ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure ((u, es), st)) := by
  dsimp only [coinsE]; rw [StateT.run_lift, simulateQ_bind, StateT.run_bind]
  change (do
    let a ← (simulateQ (pubFsMultiImpl impl) (query (spec := unifSpec + FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) (.inl n))).run st
    (simulateQ (pubFsMultiImpl impl) (pure (a.1, es))).run a.2) = _
  rw [simulateQ_HasQuery_query, pubFsMultiImpl_inl_run]; simp

private theorem evalDist_pubFsMulti_eq_pure_of_frozen {KC Γ CCoins Pt I KR RSt σ : Type} {ℓ : ℕ}
    [DecidableEq Pt] [DecidableEq I] [SampleableType CCoins] [SampleableType I]
    (cka : CKAScheme KC Γ CCoins Pt I) (prng : PRFPRNG KR RSt I (BitVec 256))
    (fs : FSAEADScheme (BitVec 256) Dir1SS Dir1RS (Header Pt) (Dir1M ℓ) Dir1E)
    (Δcka qep l t : ℕ) (la : Bool) (impl : Dir1ImplT Pt ℓ σ)
    (oa : SchemeAdversaryDF Γ Pt RSt Dir1SS Dir1RS (Dir1M ℓ) CCoins Dir1E)
    (es : EState (VP Γ Pt RSt (Dir1SS ⊕ ℕ) (Dir1RS ⊕ ℕ)) (Dir1M ℓ) (Header Pt × Dir1E) (FSMultiState Pt RSt (BitVec 256) I Dir1E))
    (st : (ℕ → Bool) × (ℕ → σ)) (outFn : _ → Bool) (hfrz : (es.abort || es.g.win) = true) :
    let mo := dir1Mo l t
    let inner := (simulateQ (implEDFShiftedPaper l (hooksFSMulti cka prng fs Δcka mo false la)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run es >>= fun z => pure (outFn z.2)
    𝒟[Prod.fst <$> (simulateQ (pubFsMultiImpl impl) inner).run st] {true} = 𝒟[(pure (outFn es) : ProbComp Bool)] {true} := by
  intro mo; dsimp only
  induction oa using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind qry cont ih =>
    rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
    rcases qry with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · dsimp only [implEDFShiftedPaper, QueryImpl.add_apply_inl]; rw [simulateQ_pubFsMulti_coinsE_run]; simp only [bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), 𝒟[(pure (outFn es) : ProbComp Bool)] {true} ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => by
          simpa only [implEDFShiftedPaper, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, map_bind, map_pure, bind_assoc, pure_bind] using ih u st
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    all_goals
      rcases Bool.or_eq_true_iff.mp hfrz with h | h <;>
        simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
          transmitE, challE, deliverE, injectE, corrEShiftedPaper, deliverForgeE,
          StateT.run_bind, StateT.run_get, pure_bind, h, Bool.true_or, Bool.or_true, ↓reduceIte,
          StateT.run_pure, simulateQ_pure] <;>
        simpa only [implEDFShiftedPaper, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, map_bind, map_pure, bind_assoc, pure_bind] using ih none st

private theorem evalDist_loc_eq_pure_of_win {Γ T I Sig K SS RS M CCoins E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType CCoins] [SampleableType I] [SampleableType K]
    (hks : Hooks nilSpec (LState T Sig K I) Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ))
    (Δcka qep maxSkip l t : ℕ) (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (esLoc : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) (LState T Sig K I)) (hwin : esLoc.g.win = true) :
    let mo := dir1Mo l t
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l hks (2 + Δcka) qep maxSkip mo.cfg mo.policy) oa).run esLoc) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} =
      𝒟[(pure (authOut (2 + Δcka) mo.policy esLoc) : ProbComp Bool)] {true} := by
  intro mo
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind qry cont ih =>
    rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [StateT.run_bind, simulateQ_bind, bind_assoc]
    rcases qry with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · dsimp only [implEDFShiftedPaper, QueryImpl.add_apply_inl]; rw [simulateQ_lImpl_coinsE_run]; simp only [bind_assoc, pure_bind]
      rw [evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
      trans ∫⁻ (_ : Fin (n + 1)), 𝒟[(pure (authOut (2 + Δcka) mo.policy esLoc) : ProbComp Bool)] {true} ∂𝒟[(liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1)))]
      · exact MeasureTheory.lintegral_congr fun u => by
          simpa only [implEDFShiftedPaper, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using ih u
      · rw [MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]
    all_goals
      simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl,
        transmitE, challE, deliverE, injectE, corrEShiftedPaper, deliverForgeE,
        StateT.run_bind, StateT.run_get, pure_bind, hwin, Bool.or_true, Bool.true_or, ↓reduceIte,
        StateT.run_pure, simulateQ_pure]
      simpa only [implEDFShiftedPaper, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using ih none

private def LocDead {VPt M C HS : Type} (l t : ℕ) (es : EState VPt M C HS) : Prop :=
  es.abort = true ∨ ∃ lk ∈ es.g.leaks, ltOpt (some (l - 1)) lk = true ∧ lk < t

private theorem authOut_eq_false_of_locDead {VPt M C HS : Type} [DecidableEq M]
    (Δ l t : ℕ) (es : EState VPt M C HS) (hdead : LocDead l t es) :
    authOut Δ (dir1Mo l t).policy es = false := by
  rcases hdead with hab | ⟨lk, hmem, hgt, hlt⟩
  · simp [authOut, hab]
  · have hall : (es.g.leaks.all fun x => !(ltOpt (some (l - 1)) x && decide (x < t))) = false := by
      rw [Bool.eq_false_iff]; intro hall'; have hx := List.all_eq_true.mp hall' lk hmem; simp [hgt, hlt] at hx
    unfold authOut Mode.policy authLosingConditionsAvoided; rw [hall]; simp

private theorem epMgmt_mem_leaks {St Msg C : Type} {s s₁ : GameState St Msg C} {Δ qep lk : ℕ} {P : Party} {fl : Bool}
    (hmem : lk ∈ s.leaks) (h : s.epMgmt Δ qep P fl = some s₁) : lk ∈ s₁.leaks := by
  unfold GameState.epMgmt at h; split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [GameState.leak, hmem]

private theorem evalDist_loc_eq_zero_of_dead {Γ T Sig SS RS M CCoins E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hks : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ))
    (Δcka qep maxSkip l t : ℕ) (oa : SchemeAdversaryDF Γ T Sig SS RS M CCoins E)
    (es : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS) (hdead : LocDead l t es) :
    let mo := dir1Mo l t
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l hks (2 + Δcka) qep maxSkip mo.cfg mo.policy) oa).run es) >>=
      fun z => pure (authOut (2 + Δcka) mo.policy z.2)] {true} = 0 :=
  Sub123Helpers.evalDist_loc_eq_zero_of_inv hks (2 + Δcka) qep maxSkip l (some (l - 1)) t (LocDead l t)
    (fun qry es hI => Sub123Helpers.stepLoc_preserves_inv hks (2 + Δcka) qep maxSkip l (some (l - 1)) t (LocDead l t)
      (fun _ _ h => h) (fun _ _ _ => Or.inl rfl)
      (fun _ _ _ _ h hep => h.elim Or.inl fun ⟨lk, hm, h1, h2⟩ => Or.inr ⟨lk, epMgmt_mem_leaks hm hep, h1, h2⟩)
      (fun _ _ _ _ _ _ h => h.elim Or.inl fun ⟨lk, hm, h1, h2⟩ => Or.inr ⟨lk, by simpa [GameState.record] using hm, h1, h2⟩)
      (fun _ _ _ _ _ _ h => h.elim Or.inl fun ⟨lk, hm, h1, h2⟩ => Or.inr ⟨lk, by simpa [GameState.accept, GameState.delete] using hm, h1, h2⟩)
      (fun _ _ _ h => h.elim Or.inl fun ⟨lk, hm, h1, h2⟩ => Or.inr ⟨lk, by simp [afterCorrShifted, GameState.leak, hm], h1, h2⟩)
      (fun _ _ _ h _ _ => h) qry es hI)
    (fun es hI => authOut_eq_false_of_locDead (2 + Δcka) l t es hI) oa es hdead

private theorem evalDist_loc_eq_zero_of_rem_zero {Γ T Sig SS RS M CCoins E HS : Type}
    [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    (hks : Hooks nilSpec HS Γ T Sig SS RS M E CCoins Γ Sig (SS × Option ℕ) (RS × Option ℕ))
    (Δcka qep maxSkip l t : ℕ) {α : Type}
    (oa : _root_.CryptoGames.SM.Construction.DeliverForge.AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (hq : MakesAtMostQueriesDF oa 0) (es : EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS)
    (hwin : es.g.win = false)
    (post : α × EState (VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E) HS → ProbComp Bool)
    (hpost : ∀ a es', es'.g.win = false → 𝒟[post (a, es')] {true} = 0) :
    let mo := dir1Mo l t
    𝒟[simulateQ lImpl ((simulateQ (implEDFShiftedPaper l hks (2 + Δcka) qep maxSkip mo.cfg mo.policy) oa).run es) >>= post] {true} = 0 := by
  intro mo
  induction oa using OracleComp.inductionOn generalizing es with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind]; exact hpost a es hwin
  | query_bind q k ih =>
    rcases q with n | _
    · rw [MakesAtMostQueriesDF, isQueryBoundP_query_bind_iff] at hq
      rw [simulateQ_query_bind]; dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift, implEDFShiftedPaper, QueryImpl.add_apply_inl]
      rw [StateT.run_bind, simulateQ_bind, simulateQ_lImpl_coinsE_run, bind_assoc]
      refine evalDist_bind_eq_zero _ _ fun u hu => ?_
      rw [mem_support_bind_iff] at hu; rcases hu with ⟨v, _, hv⟩
      simp only [support_pure, Set.mem_singleton_iff] at hv; subst hv
      exact ih v (by simpa [MakesAtMostQueriesDF] using hq.2 v) es hwin
    · simp [MakesAtMostQueriesDF, isQueryBoundP_query_bind_iff] at hq

private def Dir1Rel (phase1 : Bool) (cLoc cM cL : ProbComp Bool) : Prop :=
  if phase1 then LeAdd cLoc cM cL else LeOne cLoc cM

private theorem dir1Rel_to_phase2 {phase1 : Bool} {cLoc cM cL : ProbComp Bool}
    (h : LeOne cLoc cM) : Dir1Rel phase1 cLoc cM cL := by
  cases phase1 <;> [exact h; exact leAdd_of_le_main h]

private theorem dir1Rel_of_lhs_zero {phase1 : Bool} {cLoc cM cL : ProbComp Bool}
    (h0 : 𝒟[cLoc] {true} = 0) : Dir1Rel phase1 cLoc cM cL := by
  cases phase1 <;> [exact leOne_of_lhs_zero h0; exact leAdd_of_lhs_zero h0]

private theorem dir1Rel_bind {α : Type} {phase1 : Bool} (mx : ProbComp α)
    (fLoc fM fL : α → ProbComp Bool) (h : ∀ x ∈ support mx, Dir1Rel phase1 (fLoc x) (fM x) (fL x)) :
    Dir1Rel phase1 (mx >>= fLoc) (mx >>= fM) (mx >>= fL) := by
  cases phase1 <;> [exact leOne_bind mx h; exact leAdd_bind mx h]

private theorem dir1Rel_mono_phase {phase1 phase1' : Bool} (himp : phase1' = true → phase1 = true)
    {cLoc cM cL cL' : ProbComp Bool} (hL : phase1' = true → cL = cL') (h : Dir1Rel phase1' cLoc cM cL') :
    Dir1Rel phase1 cLoc cM cL := by
  cases phase1' <;> [exact dir1Rel_to_phase2 h; (rw [himp rfl, hL rfl]; exact h)]

private theorem dir1Rel_bind_congr {α α' β β' γ γ' : Type} {phase1 : Bool}
    {mA : ProbComp α} {gA gA' : α → ProbComp α'} {fLoc : α' → ProbComp Bool}
    {mB : ProbComp β} {gB gB' : β → ProbComp β'} {fM : β' → ProbComp Bool}
    {mC : ProbComp γ} {gC gC' : γ → ProbComp γ'} {fL : γ' → ProbComp Bool}
    (hA : ∀ x, gA x = gA' x) (hB : ∀ x, gB x = gB' x) (hC : ∀ x, gC x = gC' x)
    (h : Dir1Rel phase1 ((mA >>= gA') >>= fLoc) ((mB >>= gB') >>= fM) ((mC >>= gC') >>= fL)) :
    Dir1Rel phase1 ((mA >>= gA) >>= fLoc) ((mB >>= gB) >>= fM) ((mC >>= gC) >>= fL) := by
  rw [funext hA, funext hB, funext hC]; exact h

private theorem activeSessInv_mono_phase {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {phase1 phase1' : Bool} (himp : phase1' = true → phase1 = true)
    {k : BitVec 256} {ssLoc : Dir1SS} {rsLoc : Dir1RS}
    {bk : FSMultiBook Pt Dir1E} {sM sL sL' : SessHSt Pt ℓ}
    (hL_eq : phase1' = true → sL' = sL) (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc bk sM sL) :
    ActiveSessInv C ℓ encT idOf phase1' k ssLoc rsLoc bk sM sL' := by
  cases phase1' with
  | false =>
    cases phase1 with
    | false => rcases hinv with ⟨stR, h⟩; exact ⟨stR, { h with syncRML := fun hp1 => Bool.noConfusion hp1 }⟩
    | true => exact activeSessInv_to_phase2 C ℓ encT idOf hinv
  | true => rw [← himp rfl, hL_eq rfl]; exact hinv

private theorem hdr_ct_beq_eq_decide {Pt : Type} [DecidableEq Pt]
    {inst : BEq (Header Pt × Dir1E)} [@LawfulBEq (Header Pt × Dir1E) inst] (x y : Header Pt × Dir1E) :
    @BEq.beq _ inst x y = decide (x = y) :=
  Bool.eq_iff_iff.2 (by simp [@beq_iff_eq _ inst _])

private theorem afterCorrShifted_props {StL StR Msg C : Type}
    (l : ℕ) (gL : GameState StL Msg C) (gR : GameState StR Msg C) (P : Party) (he : eraseSt gL = eraseSt gR) :
    (afterCorrShifted l gL P).win = gL.win ∧ (afterCorrShifted l gL P).st = gL.st ∧
    (afterCorrShifted l gL P).epoch = gL.epoch ∧ (afterCorrShifted l gL P).trans = gL.trans ∧
    eraseSt (afterCorrShifted l gL P) = eraseSt (afterCorrShifted l gR P) := by
  have he_ep : gL.epoch = gR.epoch := congrArg GameState.epoch he
  unfold afterCorrShifted; rw [he_ep]
  split_ifs <;> refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;>
    (rcases gL with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩; rcases gR with ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
     simp only [eraseSt, GameState.mk.injEq] at he
     rcases he with ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)

private theorem epMgmt_props {StL StR Msg C : Type} [DecidableEq Msg] [DecidableEq C] (Δ qep : ℕ)
    (gL : GameState StL Msg C) (gR : GameState StR Msg C) (P : Party) (fl : Bool) (he : eraseSt gL = eraseSt gR) :
    (gL.epMgmt Δ qep P fl = none ∧ gR.epMgmt Δ qep P fl = none) ∨
    ∃ s₁L s₁R, gL.epMgmt Δ qep P fl = some s₁L ∧ gR.epMgmt Δ qep P fl = some s₁R ∧
      eraseSt s₁L = eraseSt s₁R ∧ s₁L.st = gL.st ∧ s₁R.st = gR.st ∧
      s₁L.win = gL.win ∧ s₁R.win = gR.win ∧ s₁L.trans = gL.trans ∧
      (if P.sendsIn (gL.epoch P + 1) then
        s₁L.epoch = Function.update gL.epoch P (gL.epoch P + 1) ∧ s₁R.epoch = Function.update gR.epoch P (gR.epoch P + 1)
       else s₁L = gL ∧ s₁R = gR) := by
  have hep := eraseSt_epoch he; have htL := eraseSt_tL he
  unfold GameState.epMgmt GameState.safeCh; rw [hep, htL]
  by_cases hs : P.sendsIn (gR.epoch P + 1) = true
  · simp only [hs, ↓reduceIte]
    by_cases hq : qep < gR.epoch P + 1
    · simp [hq]
    · simp only [hq, ↓reduceIte]; right; refine ⟨_, _, rfl, rfl, ?_⟩
      split_ifs <;> simp [GameState.leak, eraseSt, hep, eraseSt_idx he, htL, eraseSt_trans he,
        eraseSt_chall he, eraseSt_comp he, eraseSt_maxAcc he, eraseSt_b he, eraseSt_win he, eraseSt_leaks he, eraseSt_corrs he]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hq : qep < gR.epoch P <;> simp [hq, he, eraseSt_win he]

private theorem makesAtMostQueriesDF_inl_step {St Msg Coins C : Type}
    (n : unifSpec.Domain)
    (mx : (unifSpec + specDF St Msg Coins C).Range (.inl n) → OracleComp (unifSpec + specDF St Msg Coins C) Bool)
    (rem : ℕ) (h : MakesAtMostQueriesDF (liftM (OracleSpec.query (spec := unifSpec + specDF St Msg Coins C) (.inl n)) >>= mx) rem) :
    ∀ u, MakesAtMostQueriesDF (mx u) rem := by
  unfold MakesAtMostQueriesDF at h ⊢; rw [isQueryBoundP_query_bind_iff] at h
  intro u; simpa using h.2 u

private theorem makesAtMostQueriesDF_inr_zero {St Msg Coins C : Type}
    (q_game : (specDF St Msg Coins C).Domain)
    (mx : (unifSpec + specDF St Msg Coins C).Range (.inr q_game) → OracleComp (unifSpec + specDF St Msg Coins C) Bool)
    (h : MakesAtMostQueriesDF (liftM (OracleSpec.query (spec := unifSpec + specDF St Msg Coins C) (.inr q_game)) >>= mx) 0) : False := by
  unfold MakesAtMostQueriesDF at h; rw [isQueryBoundP_query_bind_iff] at h; simpa using h.1

private theorem makesAtMostQueriesDF_inr_succ {St Msg Coins C : Type}
    (q_game : (specDF St Msg Coins C).Domain)
    (mx : (unifSpec + specDF St Msg Coins C).Range (.inr q_game) → OracleComp (unifSpec + specDF St Msg Coins C) Bool)
    (rem : ℕ) (h : MakesAtMostQueriesDF (liftM (OracleSpec.query (spec := unifSpec + specDF St Msg Coins C) (.inr q_game)) >>= mx) (rem + 1)) :
    ∀ u, MakesAtMostQueriesDF (mx u) rem := by
  unfold MakesAtMostQueriesDF at h ⊢; rw [isQueryBoundP_query_bind_iff] at h
  intro u; simpa using h.2 u

private theorem badSendMsgDF_query_bind_step {St Msg Coins C : Type} (ok : Msg → Bool)
    (qry : (unifSpec + specDF St Msg Coins C).Domain)
    (mx : (unifSpec + specDF St Msg Coins C).Range qry → OracleComp (unifSpec + specDF St Msg Coins C) Bool)
    (h : SendMsgsOkDF ok ((liftM (OracleSpec.query (spec := unifSpec + specDF St Msg Coins C) qry) >>= mx : OracleComp (unifSpec + specDF St Msg Coins C) Bool))) :
    _root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF ok qry = false ∧ ∀ u, SendMsgsOkDF ok (mx u) := by
  unfold SendMsgsOkDF at h ⊢; rw [isQueryBoundP_query_bind_iff] at h
  have hf : _root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF ok qry = false :=
    Bool.eq_false_iff.mpr (by simpa using h.1)
  exact ⟨hf, fun u => by simpa [hf] using h.2 u⟩

private theorem accept_update_st_self {St Msg C : Type} (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := Function.update (s.accept P st' pos).st P st' } = s.accept P st' pos := by
  suffices hst : Function.update (s.accept P st' pos).st P st' = (s.accept P st' pos).st by rw [hst]
  funext Q; by_cases h : Q = P <;> simp [GameState.accept, GameState.delete, h]

private theorem commitE_trivial_run {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γ T Sig SS RS M CCoins E HS Γv Sv SSv RSv : Type} [DecidableEq M] [DecidableEq T] [DecidableEq E] [Inhabited E]
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (hcom : ∀ s₁ P old new, hk.commit s₁ P old new = pure (some new))
    (s : Ctx Γv T Sv SSv RSv M E) (P : Party) (old new : VP Γv T Sv SSv RSv) (pos : Pos)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (commitE hk s P old new pos).run es = pure (some (s.accept P new pos), es) := by
  unfold commitE; simp only [StateT.run_bind, liftH_run, hcom, StateT.run_pure, pure_bind, accept_update_st_self]

private theorem inTransit_props {St Msg C : Type} [DecidableEq C]
    {s : GameState St Msg C} {Q : Party} {c : C} {r : Record Msg C} (h : s.inTransit Q c = some r) :
    r ∈ s.trans ∧ r.ct = c := by
  unfold GameState.inTransit at h
  have hpred := List.find?_some h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact ⟨List.mem_of_find?_eq_some h, hpred.2⟩

private theorem fst_map_simulateQ_pubFsMulti_bind {Pt σ α : Type} {ℓ : ℕ}
    (impl : Dir1ImplT Pt ℓ σ) (m : _root_.CryptoGames.SM.Engine.TComp (FSMultiSpec Dir1SS Dir1RS Pt (Dir1M ℓ) Dir1E) α)
    (f : α → Bool) (st : (ℕ → Bool) × (ℕ → σ)) :
    Prod.fst <$> (simulateQ (pubFsMultiImpl impl) (m >>= fun z => pure (f z))).run st =
      ((simulateQ (pubFsMultiImpl impl) m).run st >>= fun p => pure (f p.1)) := by
  simp [map_eq_bind_pure_comp, simulateQ_bind, StateT.run_bind]

private theorem lastLeakGuessAdmissible_dir1 (Δcka l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka)) :
    _root_.CryptoGames.SM.lastLeakGuessAdmissible (2 + Δcka) (dir1Mo l t).tL (dir1Mo l t).tStar = true := by
  simp only [_root_.CryptoGames.SM.lastLeakGuessAdmissible, healedBy, decide_eq_true_eq]; omega

/-! #### Structured Dir1 Invariants (`CacheSync`, `MatchVS`, `MatchVR`, `VPSync`, `HSync`, `SyncDir1`) -/

private def CacheSync {Pt : Type} (t : ℕ) (ks : ℕ → BitVec 256) (hLoc : Dir1LocH Pt) (hM : Dir1MultiH Pt) : Prop :=
  ∀ ep, match hLoc.cache ep, hM.cache ep with
    | none, none => True
    | some (TcL, σL, kL, idxL?), some (TcM, σM, kM, idxM?) =>
      TcL = TcM ∧ σL = σM ∧ idxL? = idxM? ∧
      match idxL? with
      | none => kL = kM ∧ ep ≠ t
      | some sIdx => ep = t ∧ sIdx < hLoc.sessions.length ∧ kL = ks sIdx
    | _, _ => False

private theorem cacheSync_mono {Pt : Type} {t : ℕ} {ks : ℕ → BitVec 256}
    {hLoc hLoc' : Dir1LocH Pt} {hM hM' : Dir1MultiH Pt}
    (hc : CacheSync t ks hLoc hM) (hcaL : hLoc'.cache = hLoc.cache) (hcaM : hM'.cache = hM.cache)
    (hlen : hLoc.sessions.length ≤ hLoc'.sessions.length) : CacheSync t ks hLoc' hM' := by
  intro ep; rw [hcaL, hcaM]; have h := hc ep
  cases hL : hLoc.cache ep with
  | none => cases hM0 : hM.cache ep <;> (rw [hL, hM0] at h; exact h)
  | some qL =>
    rcases qL with ⟨TcL, σL, kL, idxL?⟩
    cases hM0 : hM.cache ep with
    | none => rw [hL, hM0] at h; exact h
    | some qM =>
      rcases qM with ⟨TcM, σM, kM, idxM?⟩; rw [hL, hM0] at h
      rcases idxL? with _ | sIdx
      · exact h
      · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, lt_of_lt_of_le h.2.2.2.2.1 hlen, h.2.2.2.2.2⟩

private def MatchVS {Pt : Type} (t nSess : ℕ) (ssLoc : ℕ → Dir1SS) (Q : Party)
    (vpL : Dir1LocVP Pt) (vpM : Dir1MultiVP Pt) (stM : Party → Dir1MultiVP Pt) : Prop :=
  match vpL.vS, vpM.vS with
  | none, none => True
  | some (ss, none), some (.inl ssM) => ss = ssM
  | some (ss, some sIdx), some (.inr sIdxM) =>
    sIdx = sIdxM ∧ sIdx < nSess ∧ ss = ssLoc sIdx ∧ Q = Party.senderOf t ∧
    (vpL.tcur = t ∨ vpL.tcur = t + 1) ∧
    (∀ R sIdx', (stM R).vS = some (.inr sIdx') → R = Q ∧ sIdx' = sIdx)
  | _, _ => False

private def MatchVR (t nSess : ℕ) (rsLoc : ℕ → Dir1RS) (Q : Party) (tcurL ep : ℕ)
    (vRL : Option (Dir1RS × Option ℕ)) (vRM : Option (Dir1RS ⊕ ℕ)) : Prop :=
  match vRL, vRM with
  | none, none => True
  | some (rs, none), some (.inl rsM) => rs = rsM ∧ ep ≠ t
  | some (rs, some sIdx), some (.inr sIdxM) =>
    ep = t ∧ sIdx = sIdxM ∧ sIdx < nSess ∧ rs = rsLoc sIdx ∧ Q = Party.receiverOf t ∧ t ≤ tcurL
  | _, _ => False

private theorem matchVS_mono {Pt : Type} {t nSess nSess' : ℕ} {ssLoc ssLoc' : ℕ → Dir1SS} {Q : Party}
    {vpL vpL' : Dir1LocVP Pt} {vpM : Dir1MultiVP Pt} {stM stM' : Party → Dir1MultiVP Pt}
    (h : MatchVS t nSess ssLoc Q vpL vpM stM) (hvS : vpL'.vS = vpL.vS) (hlen : nSess ≤ nSess')
    (hss : ∀ j, j < nSess → ssLoc' j = ssLoc j)
    (htcur : (Q = Party.senderOf t → (vpL.tcur = t ∨ vpL.tcur = t + 1) → vpL'.tcur = t ∨ vpL'.tcur = t + 1))
    (huniq : ∀ sIdx, vpM.vS = some (.inr sIdx) → (∀ R idx', (stM R).vS = some (.inr idx') → R = Q ∧ idx' = sIdx) →
      ∀ R idx', (stM' R).vS = some (.inr idx') → R = Q ∧ idx' = sIdx) :
    MatchVS t nSess' ssLoc' Q vpL' vpM stM' := by
  unfold MatchVS at h ⊢; rw [hvS]
  cases hL : vpL.vS with
  | none => cases hM : vpM.vS <;> (rw [hL, hM] at h; exact h)
  | some p =>
    rcases p with ⟨ss, idxL?⟩
    cases hM : vpM.vS with
    | none => rcases idxL? with _ | sIdx <;> (rw [hL, hM] at h; exact h)
    | some x =>
      rw [hL, hM] at h
      rcases idxL? with _ | sIdx <;> rcases x with ssM | idxM
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1, lt_of_lt_of_le h.2.1 hlen, h.2.2.1.trans (hss sIdx h.2.1).symm,
          h.2.2.2.1, htcur h.2.2.2.1 h.2.2.2.2.1, fun R idx' hR =>
            have hu := huniq idxM hM (by simpa [h.1] using h.2.2.2.2.2) R idx' hR
            ⟨hu.1, hu.2.trans h.1.symm⟩⟩

private theorem matchVR_mono {t nSess nSess' : ℕ} {rsLoc rsLoc' : ℕ → Dir1RS} {Q : Party}
    {tcurL tcurL' ep : ℕ} {vRL : Option (Dir1RS × Option ℕ)} {vRM : Option (Dir1RS ⊕ ℕ)}
    (h : MatchVR t nSess rsLoc Q tcurL ep vRL vRM) (hlen : nSess ≤ nSess') (htcur : tcurL ≤ tcurL')
    (hrs : ∀ sIdx, ep = t → Q = Party.receiverOf t → sIdx < nSess → rsLoc' sIdx = rsLoc sIdx) :
    MatchVR t nSess' rsLoc' Q tcurL' ep vRL vRM := by
  unfold MatchVR at h ⊢
  cases hL : vRL with
  | none => cases hM : vRM <;> (rw [hL, hM] at h; exact h)
  | some p =>
    rcases p with ⟨rs, idxL?⟩
    cases hM : vRM with
    | none => rcases idxL? with _ | sIdx <;> (rw [hL, hM] at h; exact h)
    | some x =>
      rw [hL, hM] at h
      rcases idxL? with _ | sIdx <;> rcases x with rsM | idxM
      · exact h
      · exact h
      · exact h
      · exact ⟨h.1, h.2.1, lt_of_lt_of_le h.2.2.1 hlen, h.2.2.2.1.trans (hrs sIdx h.1 h.2.2.2.2.1 h.2.2.1).symm,
          h.2.2.2.2.1, le_trans h.2.2.2.2.2 htcur⟩

private abbrev VPSync {Pt : Type} (t nSess : ℕ) (ssLoc : ℕ → Dir1SS) (rsLoc : ℕ → Dir1RS)
    (stL : Party → Dir1LocVP Pt) (stM : Party → Dir1MultiVP Pt) : Prop :=
  ∀ Q, (stL Q).id = (stM Q).id ∧ (stL Q).tcur = (stM Q).tcur ∧ (stL Q).γ = (stM Q).γ ∧
    (stL Q).root = (stM Q).root ∧ (stL Q).curCkaMsg = (stM Q).curCkaMsg ∧
    MatchVS t nSess ssLoc Q (stL Q) (stM Q) stM ∧
    ∀ ep, MatchVR t nSess rsLoc Q (stL Q).tcur ep ((stL Q).vR ep) ((stM Q).vR ep)

private structure HSync {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q l t : ℕ) (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ)
    (stL : Party → Dir1LocVP Pt) (hLoc : Dir1LocH Pt) (hM : Dir1MultiH Pt)
    (tblM tblL : ℕ → SessHSt Pt ℓ) (ssLoc : ℕ → Dir1SS) (rsLoc : ℕ → Dir1RS) : Prop where
  hlf : phase1 = true → hM.lfWin = false
  hsessM : hM.sessions = hLoc.sessions
  hsess_nodup : hLoc.sessions.Nodup
  hsess_rem : hLoc.sessions.length + rem ≤ q
  hsess_tH : (dir1Mo l t).tStar = (dir1Mo l t).tH → (stL (Party.senderOf t)).tcur < t → hLoc.sessions = []
  htbl_loc : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH →
    ∀ Ik, hLoc.table.lookup Ik = if Ik ∈ hLoc.sessions then some (ks (hLoc.sessions.idxOf Ik)) else none
  htbl_M : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH →
    ∀ Ik, (hM.table.lookup Ik).isSome = decide (Ik ∈ hLoc.sessions)
  hcache : CacheSync t ks hLoc hM
  hcache_tcur : (stL (Party.senderOf t)).tcur < t → hLoc.cache t = none
  hbook_out : ∀ sIdx, hLoc.sessions.length ≤ sIdx → hM.book sIdx = none
  htbl_out : ∀ sIdx, hLoc.sessions.length ≤ sIdx →
    tblM sIdx = hInit (bs sIdx) (.seed (ks sIdx)) ∧ (phase1 = true → tblL sIdx = hInit (bs sIdx) (.seed (ks sIdx)))
  hact : ∀ sIdx, sIdx < hLoc.sessions.length →
    ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) (ssLoc sIdx) (rsLoc sIdx) ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)
  hss_init : (stL (Party.senderOf t)).tcur < t → ∀ sIdx, sIdx < hLoc.sessions.length →
    ssLoc sIdx = (dir1Fs C ℓ encT idOf).initSender (ks sIdx)
  hrs_init : (stL (Party.receiverOf t)).tcur < t → ∀ sIdx, sIdx < hLoc.sessions.length →
    rsLoc sIdx = (dir1Fs C ℓ encT idOf).initReceiver (ks sIdx)

private structure SyncDir1 {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (q Δcka l t : ℕ) (ks : ℕ → BitVec 256) (bs : ℕ → Bool) (phase1 : Bool) (rem : ℕ)
    (esLoc : Dir1LocES Pt ℓ) (esM esL : Dir1MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ) : Prop where
  habortL : esLoc.abort = false
  habortM : esM.abort = false
  habortLa : phase1 = true → esL.abort = false
  hwinL : esLoc.g.win = false
  hwinM : esM.g.win = false
  hwinLa : phase1 = true → esL.g.win = false
  heraseM : eraseSt esLoc.g = eraseSt esM.g
  heraseLa : phase1 = true → esL.g = esM.g
  hh_La : phase1 = true → esL.h = esM.h
  hhealed : healedBy esM.g.tL (2 + Δcka) t = phase1
  hginv : ∀ r ∈ esLoc.g.trans, r.ct.1.1 = r.pos.epoch
  hep_st : ∀ P, esLoc.g.epoch P = (esLoc.g.st P).tcur ∧ (esLoc.g.st P).id = P
  hstates : ∃ ssLoc rsLoc,
    HSync C ℓ encT idOf q l t ks bs phase1 rem esLoc.g.st esLoc.h esM.h tblM tblL ssLoc rsLoc ∧
    VPSync t esLoc.h.sessions.length ssLoc rsLoc esLoc.g.st esM.g.st

/-! #### Dir1 Coupling Section -/

section Dir1Coupling

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {ℓ : ℕ} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → List (BitVec 8)}
  {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {q Δcka qep l t : ℕ} {ks : ℕ → BitVec 256} {bs : ℕ → Bool}

private theorem hsync_mono_phase {phase1 phase1' : Bool} {rem rem' : ℕ}
    {stL stL' : Party → Dir1LocVP Pt} {hLoc : Dir1LocH Pt} {hM : Dir1MultiH Pt}
    {tblM tblL : ℕ → SessHSt Pt ℓ} {ssLoc : ℕ → Dir1SS} {rsLoc : ℕ → Dir1RS}
    (hhs : HSync C ℓ encT idOf q l t ks bs phase1 rem stL hLoc hM tblM tblL ssLoc rsLoc)
    (himp : phase1' = true → phase1 = true) (hrem : rem' ≤ rem)
    (htcur : ∀ Q, (stL Q).tcur ≤ (stL' Q).tcur) :
    HSync C ℓ encT idOf q l t ks bs phase1' rem' stL' hLoc hM tblM tblL ssLoc rsLoc :=
  { hlf := fun h => hhs.hlf (himp h), hsessM := hhs.hsessM, hsess_nodup := hhs.hsess_nodup
    hsess_rem := by have := hhs.hsess_rem; omega
    hsess_tH := fun heq hlt => hhs.hsess_tH heq (lt_of_le_of_lt (htcur _) hlt)
    htbl_loc := hhs.htbl_loc, htbl_M := hhs.htbl_M, hcache := hhs.hcache
    hcache_tcur := fun hlt => hhs.hcache_tcur (lt_of_le_of_lt (htcur _) hlt)
    hbook_out := hhs.hbook_out
    htbl_out := fun j hj => ⟨(hhs.htbl_out j hj).1, fun h => (hhs.htbl_out j hj).2 (himp h)⟩
    hact := fun j hj => activeSessInv_mono_phase C ℓ encT idOf himp (fun _ => rfl) (hhs.hact j hj)
    hss_init := fun hlt => hhs.hss_init (lt_of_le_of_lt (htcur _) hlt)
    hrs_init := fun hlt => hhs.hrs_init (lt_of_le_of_lt (htcur _) hlt) }

private theorem hsync_append_new {phase1 phase1' : Bool} {rem : ℕ}
    {stL : Party → Dir1LocVP Pt} {hLoc : Dir1LocH Pt} {hM : Dir1MultiH Pt}
    {tblM tblL : ℕ → SessHSt Pt ℓ} {ssLoc : ℕ → Dir1SS} {rsLoc : ℕ → Dir1RS}
    (hhs : HSync C ℓ encT idOf q l t ks bs phase1 (rem + 1) stL hLoc hM tblM tblL ssLoc rsLoc)
    (himp : phase1' = true → phase1 = true)
    (htH : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH) (x : Pt) (hnot : x ∉ hLoc.sessions) (k_draw : BitVec 256) :
    let sIdx := hLoc.sessions.length
    let hLoc1 : Dir1LocH Pt := { hLoc with table := (x, ks sIdx) :: hLoc.table, sessions := hLoc.sessions ++ [x] }
    let hM1 : Dir1MultiH Pt := { hM with table := (x, k_draw) :: hM.table, sessions := hLoc.sessions ++ [x] }
    let ssLoc1 := Function.update ssLoc sIdx ((dir1Fs C ℓ encT idOf).initSender (ks sIdx))
    let rsLoc1 := Function.update rsLoc sIdx ((dir1Fs C ℓ encT idOf).initReceiver (ks sIdx))
    HSync C ℓ encT idOf q l t ks bs phase1' rem stL hLoc1 hM1 tblM tblL ssLoc1 rsLoc1 := by
  intro sIdx hLoc1 hM1 ssLoc1 rsLoc1
  have hnodup1 : (hLoc.sessions ++ [x]).Nodup :=
    List.nodup_append.mpr ⟨hhs.hsess_nodup, List.nodup_singleton _, fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hnot ha⟩
  have hinv_new : ActiveSessInv C ℓ encT idOf phase1' (ks sIdx) ((dir1Fs C ℓ encT idOf).initSender (ks sIdx))
      ((dir1Fs C ℓ encT idOf).initReceiver (ks sIdx)) ((hM1.book sIdx).getD {}) (tblM sIdx) (tblL sIdx) := by
    have hbk0 : (hM1.book sIdx).getD {} = {} := by simp [hM1, hhs.hbook_out sIdx le_rfl]
    have htbl0 := hhs.htbl_out sIdx le_rfl
    rw [hbk0, htbl0.1]
    cases hp1' : phase1'
    · exact activeSessInv_to_phase2 C ℓ encT idOf (activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx))
    · rw [htbl0.2 (himp hp1')]; exact activeSessInv_init C ℓ encT idOf true (ks sIdx) (bs sIdx)
  refine
    { hlf := fun h => hhs.hlf (himp h), hsessM := rfl, hsess_nodup := hnodup1
      hsess_rem := by simp [hLoc1]; have := hhs.hsess_rem; omega
      hsess_tH := fun heq => False.elim (htH heq)
      htbl_loc := fun _ Ik => by
        dsimp only [hLoc1]; by_cases hIk : Ik = x
        · subst hIk; simp [list_idxOf_append_new hnot, sIdx]
        · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hIk, hhs.htbl_loc htH Ik]
          by_cases hmIk : Ik ∈ hLoc.sessions <;> simp [hmIk, hIk, list_idxOf_append_mem]
      htbl_M := fun _ Ik => by
        dsimp only [hM1, hLoc1]; by_cases hIk : Ik = x
        · subst hIk; simp
        · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hIk, hhs.htbl_M htH Ik]
          by_cases hmIk : Ik ∈ hLoc.sessions <;> simp [hmIk, hIk]
      hcache := cacheSync_mono hhs.hcache rfl rfl (by simp [hLoc1])
      hcache_tcur := hhs.hcache_tcur
      hbook_out := fun j hj => hhs.hbook_out j (by simp [hLoc1] at hj; omega)
      htbl_out := fun j hj =>
        have hj0 : hLoc.sessions.length ≤ j := by simp [hLoc1] at hj; omega
        ⟨(hhs.htbl_out j hj0).1, fun h => (hhs.htbl_out j hj0).2 (himp h)⟩
      hact := fun j hj => by
        by_cases hjeq : j = sIdx
        · subst hjeq; simpa [ssLoc1, rsLoc1] using hinv_new
        · have hj_lt : j < hLoc.sessions.length := by simp [hLoc1] at hj; omega
          simpa [ssLoc1, rsLoc1, Function.update_of_ne hjeq, hM1] using
            activeSessInv_mono_phase C ℓ encT idOf himp (fun _ => rfl) (hhs.hact j hj_lt)
      hss_init := fun hlt j hj => by
        by_cases hjeq : j = sIdx
        · subst hjeq; exact Function.update_self sIdx _ ssLoc
        · have hj_lt : j < hLoc.sessions.length := by simp [hLoc1] at hj; omega
          simpa [ssLoc1, Function.update_of_ne hjeq] using hhs.hss_init hlt j hj_lt
      hrs_init := fun hlt j hj => by
        by_cases hjeq : j = sIdx
        · subst hjeq; exact Function.update_self sIdx _ rsLoc
        · have hj_lt : j < hLoc.sessions.length := by simp [hLoc1] at hj; omega
          simpa [rsLoc1, Function.update_of_ne hjeq] using hhs.hrs_init hlt j hj_lt }

private theorem syncDir1_esL_eq_esM {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem esLoc esM esL tblM tblL) (hp1 : phase1 = true) :
    esL = esM := by
  cases esL; cases esM; simp only [EState.mk.injEq]
  exact ⟨hsync.heraseLa hp1, hsync.hh_La hp1, (hsync.habortLa hp1).trans hsync.habortM.symm⟩

private theorem syncDir1_lastIdx_rem {phase1 : Bool} {rem : ℕ} (lastIdx' : Option ℕ)
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL) :
    SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := { esLoc.h with lastIdx := lastIdx' } } esM esM tblM tblL := by
  rcases hsync.hstates with ⟨ssLoc, rsLoc, hhs, hvp⟩
  exact
    { habortL := hsync.habortL, habortM := hsync.habortM, habortLa := fun _ => hsync.habortM
      hwinL := hsync.hwinL, hwinM := hsync.hwinM, hwinLa := fun _ => hsync.hwinM
      heraseM := hsync.heraseM, heraseLa := fun _ => rfl, hh_La := fun _ => rfl
      hhealed := hsync.hhealed, hginv := hsync.hginv, hep_st := hsync.hep_st
      hstates := ⟨ssLoc, rsLoc, { hhs with hsess_rem := by dsimp only; have := hhs.hsess_rem; omega }, hvp⟩ }

private theorem syncDir1_unchanged_g {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    {ssLoc ssLoc' : ℕ → Dir1SS} {rsLoc rsLoc' : ℕ → Dir1RS}
    (hvp : VPSync t esLoc.h.sessions.length ssLoc rsLoc esLoc.g.st esM.g.st)
    {hLoc' : Dir1LocH Pt} {hM' : Dir1MultiH Pt} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hhs' : HSync C ℓ encT idOf q l t ks bs phase1 rem esLoc.g.st hLoc' hM' tblM' tblL' ssLoc' rsLoc')
    (hlen_le : esLoc.h.sessions.length ≤ hLoc'.sessions.length)
    (hss_keep : ∀ j, j < esLoc.h.sessions.length → ssLoc' j = ssLoc j)
    (hrs_keep : ∀ j, j < esLoc.h.sessions.length → rsLoc' j = rsLoc j) :
    SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL' :=
  { habortL := hsync.habortL, habortM := hsync.habortM, habortLa := fun _ => hsync.habortM
    hwinL := hsync.hwinL, hwinM := hsync.hwinM, hwinLa := fun _ => hsync.hwinM
    heraseM := hsync.heraseM, heraseLa := fun _ => rfl, hh_La := fun _ => rfl
    hhealed := hsync.hhealed, hginv := hsync.hginv, hep_st := hsync.hep_st
    hstates := ⟨ssLoc', rsLoc', hhs', fun Q =>
      have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hvp Q
      ⟨h1, h2, h3, h4, h5,
        matchVS_mono h6 rfl hlen_le hss_keep (fun _ h => h) (fun _ _ h => h),
        fun ep => matchVR_mono (h7 ep) hlen_le le_rfl (fun sIdx _ _ hs => hrs_keep sIdx hs)⟩⟩ }

private theorem syncDir1_record {phase1 phase1' : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (m : Dir1M ℓ) {s₁Loc : Dir1LocCtx Pt ℓ} {s₁M : Dir1MultiCtx Pt ℓ}
    (herase1 : eraseSt s₁Loc = eraseSt s₁M) (hst1L : s₁Loc.st = esLoc.g.st) (hst1M : s₁M.st = esM.g.st)
    (hwin1L : s₁Loc.win = false) (hwin1M : s₁M.win = false) (htr1L : s₁Loc.trans = esLoc.g.trans)
    (hep1_other : ∀ Q, Q ≠ P → s₁Loc.epoch Q = esLoc.g.epoch Q)
    (hhealed1 : healedBy s₁M.tL (2 + Δcka) t = phase1')
    {ssLoc ssLoc' : ℕ → Dir1SS} {rsLoc rsLoc' : ℕ → Dir1RS}
    (hvp : VPSync t esLoc.h.sessions.length ssLoc rsLoc esLoc.g.st esM.g.st)
    (vpL' : Dir1LocVP Pt) (vpM' : Dir1MultiVP Pt) (c_out : Header Pt × Dir1E)
    {hLoc' : Dir1LocH Pt} {hM' : Dir1MultiH Pt} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hhs' : HSync C ℓ encT idOf q l t ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc' hM' tblM' tblL' ssLoc' rsLoc')
    (hc_ep : c_out.1.1 = s₁Loc.epoch P) (hvpL_ep : vpL'.tcur = s₁Loc.epoch P ∧ vpL'.id = P)
    (hvp_ge : (esLoc.g.st P).tcur ≤ vpL'.tcur) (hlen_le : esLoc.h.sessions.length ≤ hLoc'.sessions.length)
    (hrs_keep : ∀ j, j < esLoc.h.sessions.length → rsLoc' j = rsLoc j)
    (hss_keep_or_sender : (P = Party.senderOf t) ∨
      ((∀ j, j < esLoc.h.sessions.length → ssLoc' j = ssLoc j) ∧ (∀ idx', vpM'.vS ≠ some (.inr idx'))))
    (hvpP_fields : vpL'.id = vpM'.id ∧ vpL'.tcur = vpM'.tcur ∧ vpL'.γ = vpM'.γ ∧
      vpL'.root = vpM'.root ∧ vpL'.curCkaMsg = vpM'.curCkaMsg ∧
      vpL'.vR = (esLoc.g.st P).vR ∧ vpM'.vR = (esM.g.st P).vR)
    (hvpP_vS : match vpL'.vS, vpM'.vS with
      | none, none => True | some (ss, none), some (.inl ssM) => ss = ssM
      | some (ss, some sIdx), some (.inr sIdxM) =>
        sIdx = sIdxM ∧ sIdx < hLoc'.sessions.length ∧ ss = ssLoc' sIdx ∧
        P = Party.senderOf t ∧ (vpL'.tcur = t ∨ vpL'.tcur = t + 1)
      | _, _ => False) :
    let recL : Record _ _ := ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, c_out⟩
    let recM : Record _ _ := ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩
    SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem
      { g := s₁Loc.record (2 + Δcka) P vpL' recL false, h := hLoc', abort := false }
      { g := s₁M.record (2 + Δcka) P vpM' recM false, h := hM', abort := false }
      { g := s₁M.record (2 + Δcka) P vpM' recM false, h := hM', abort := false } tblM' tblL' := by
  intro recL recM
  have hrec_eq : recL = recM := by simp only [recL, recM, eraseSt_epoch herase1, eraseSt_idx herase1]
  refine
    { habortL := rfl, habortM := rfl, habortLa := fun _ => rfl
      hwinL := by simp [GameState.record, hwin1L]
      hwinM := by simp [GameState.record, hwin1M]
      hwinLa := fun _ => by simp [GameState.record, hwin1M]
      heraseM := by rw [hrec_eq]; exact eraseSt_record herase1 (2 + Δcka) P vpL' vpM' recM false
      heraseLa := fun _ => rfl, hh_La := fun _ => rfl
      hhealed := by simpa [GameState.record] using hhealed1
      hginv := fun r hr => by
        simp only [GameState.record, htr1L, List.mem_cons] at hr
        exact hr.elim (fun h => h ▸ hc_ep) (hsync.hginv r)
      hep_st := fun Q => by
        simp only [GameState.record, hst1L]
        by_cases hQP : Q = P
        · subst hQP; simp [Function.update_self, hvpL_ep.1, hvpL_ep.2]
        · simp [Function.update_of_ne hQP, hep1_other Q hQP, hsync.hep_st Q]
      hstates := ?_ }
  refine ⟨ssLoc', rsLoc', by simpa [GameState.record, hst1L] using hhs', fun Q => ?_⟩
  simp only [GameState.record, hst1L, hst1M]
  by_cases hQP : Q = P
  · subst hQP; simp only [Function.update_self]
    refine ⟨hvpP_fields.1, hvpP_fields.2.1, hvpP_fields.2.2.1, hvpP_fields.2.2.2.1, hvpP_fields.2.2.2.2.1, ?_,
      fun ep => by rw [hvpP_fields.2.2.2.2.2.1, hvpP_fields.2.2.2.2.2.2]
                   exact matchVR_mono ((hvp Q).2.2.2.2.2.2 ep) hlen_le hvp_ge (fun sIdx _ _ hs => hrs_keep sIdx hs)⟩
    unfold MatchVS
    cases hL : vpL'.vS with
    | none => cases hM : vpM'.vS <;> (rw [hL, hM] at hvpP_vS; exact hvpP_vS)
    | some p =>
      rcases p with ⟨ss, idxL?⟩
      cases hM : vpM'.vS with
      | none => rcases idxL? with _ | sIdx <;> (rw [hL, hM] at hvpP_vS; exact hvpP_vS)
      | some x =>
        rw [hL, hM] at hvpP_vS
        rcases idxL? with _ | sIdx <;> rcases x with ssM | idxM
        · exact hvpP_vS
        · exact hvpP_vS
        · exact hvpP_vS
        · refine ⟨hvpP_vS.1, hvpP_vS.2.1, hvpP_vS.2.2.1, hvpP_vS.2.2.2.1, hvpP_vS.2.2.2.2, fun R idx' hR => ?_⟩
          by_cases hRQ : R = Q
          · subst hRQ; simp only [Function.update_self, hM, Option.some.injEq, Sum.inr.injEq] at hR
            exact ⟨rfl, hR.symm.trans hvpP_vS.1.symm⟩
          · simp only [Function.update_of_ne hRQ] at hR
            have hvSR := (hvp R).2.2.2.2.2.1; unfold MatchVS at hvSR; rw [hR] at hvSR
            cases hLR : (esLoc.g.st R).vS with
            | none => rw [hLR] at hvSR; exact False.elim hvSR
            | some pR =>
              rcases pR with ⟨_, _ | _⟩
              · rw [hLR] at hvSR; exact False.elim hvSR
              · rw [hLR] at hvSR; exact False.elim (hRQ (hvSR.2.2.2.1.trans hvpP_vS.2.2.2.1.symm))
  · simp only [Function.update_of_ne hQP]
    rcases hvp Q with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, h4, h5, ?_, fun ep => matchVR_mono (h7 ep) hlen_le le_rfl (fun sIdx _ _ hs => hrs_keep sIdx hs)⟩
    rcases hss_keep_or_sender with hPs | ⟨hss_keep, hno_inr⟩
    · unfold MatchVS at h6 ⊢
      cases hL : (esLoc.g.st Q).vS with
      | none => cases hM : (esM.g.st Q).vS <;> (rw [hL, hM] at h6; exact h6)
      | some p =>
        rcases p with ⟨ss, idxL?⟩
        cases hM : (esM.g.st Q).vS with
        | none => rcases idxL? with _ | sIdx <;> (rw [hL, hM] at h6; exact h6)
        | some x =>
          rw [hL, hM] at h6
          rcases idxL? with _ | sIdx <;> rcases x with ssM | idxM
          · exact h6
          · exact h6
          · exact h6
          · exact False.elim (hQP (h6.2.2.2.1.trans hPs.symm))
    · exact matchVS_mono h6 rfl hlen_le hss_keep (fun _ h => h) fun _ _ hu R idx' hR => by
        by_cases hRP : R = P
        · subst hRP; simp only [Function.update_self] at hR; exact False.elim (hno_inr idx' hR)
        · simp only [Function.update_of_ne hRP] at hR; exact hu R idx' hR

private theorem syncDir1_accept {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (ep : ℕ) (pos : Pos) (hpos_ep : pos.epoch = ep)
    (hsend_f : P.sendsIn ep = false) (hep_le : ep ≤ (esLoc.g.st P).tcur + 1)
    {ssLoc ssLoc' : ℕ → Dir1SS} {rsLoc rsLoc' : ℕ → Dir1RS}
    (hvp : VPSync t esLoc.h.sessions.length ssLoc rsLoc esLoc.g.st esM.g.st)
    (vpL' : Dir1LocVP Pt) (vpM' : Dir1MultiVP Pt) (rsvL' : Dir1RS × Option ℕ) (rsvM' : Dir1RS ⊕ ℕ)
    {hLoc' : Dir1LocH Pt} {hM' : Dir1MultiH Pt} {tblM' tblL' : ℕ → SessHSt Pt ℓ}
    (hhs' : HSync C ℓ encT idOf q l t ks bs phase1 rem (Function.update esLoc.g.st P vpL') hLoc' hM' tblM' tblL' ssLoc' rsLoc')
    (hvpL_ep : vpL'.tcur = max (esLoc.g.st P).tcur ep ∧ vpL'.id = P)
    (hlen_le : esLoc.h.sessions.length ≤ hLoc'.sessions.length)
    (hss_keep : ∀ j, j < esLoc.h.sessions.length → ssLoc' j = ssLoc j)
    (hrs_keep_ne_t : ep ≠ t → ∀ j, j < esLoc.h.sessions.length → rsLoc' j = rsLoc j)
    (hvpP_fields : vpL'.id = vpM'.id ∧ vpL'.tcur = vpM'.tcur ∧ vpL'.γ = vpM'.γ ∧
      vpL'.root = vpM'.root ∧ vpL'.curCkaMsg = vpM'.curCkaMsg ∧
      vpL'.vS = (esLoc.g.st P).vS ∧ vpM'.vS = (esM.g.st P).vS ∧
      vpL'.vR = Function.update (esLoc.g.st P).vR ep (some rsvL') ∧
      vpM'.vR = Function.update (esM.g.st P).vR ep (some rsvM'))
    (hvpP_vR_ep : MatchVR t hLoc'.sessions.length rsLoc' P vpL'.tcur ep (some rsvL') (some rsvM')) :
    SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
      { g := esLoc.g.accept P vpL' pos, h := hLoc', abort := false }
      { g := esM.g.accept P vpM' pos, h := hM', abort := false }
      { g := esM.g.accept P vpM' pos, h := hM', abort := false } tblM' tblL' := by
  have hvSM_all : ∀ R, (Function.update esM.g.st P vpM' R).vS = (esM.g.st R).vS := fun R => by
    by_cases hRP : R = P
    · subst hRP; simp [hvpP_fields.2.2.2.2.2.2.1]
    · simp [hRP]
  refine
    { habortL := rfl, habortM := rfl, habortLa := fun _ => rfl
      hwinL := by simp [GameState.accept, GameState.delete, hsync.hwinL]
      hwinM := by simp [GameState.accept, GameState.delete, hsync.hwinM]
      hwinLa := fun _ => by simp [GameState.accept, GameState.delete, hsync.hwinM]
      heraseM := eraseSt_accept hsync.heraseM P vpL' vpM' pos
      heraseLa := fun _ => rfl, hh_La := fun _ => rfl
      hhealed := by simpa [GameState.accept, GameState.delete] using hsync.hhealed
      hginv := fun r hr => by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hsync.hginv r hr.1
      hep_st := fun Q => by
        simp only [GameState.accept, GameState.delete]
        by_cases hQP : Q = P
        · subst hQP; simp [Function.update_self, (hsync.hep_st Q).1, hpos_ep, hvpL_ep.1, hvpL_ep.2]
        · simp [Function.update_of_ne hQP, hsync.hep_st Q]
      hstates := ?_ }
  refine ⟨ssLoc', rsLoc', by simpa [GameState.accept, GameState.delete] using hhs', fun Q => ?_⟩
  simp only [GameState.accept, GameState.delete]
  by_cases hQP : Q = P
  · subst hQP; simp only [Function.update_self]
    refine ⟨hvpP_fields.1, hvpP_fields.2.1, hvpP_fields.2.2.1, hvpP_fields.2.2.2.1, hvpP_fields.2.2.2.2.1, ?_, fun ep' => ?_⟩
    · have hvs0 : MatchVS t esLoc.h.sessions.length ssLoc Q (esLoc.g.st Q) vpM' esM.g.st := by
        simpa [MatchVS, hvpP_fields.2.2.2.2.2.2.1] using (hvp Q).2.2.2.2.2.1
      refine matchVS_mono hvs0 hvpP_fields.2.2.2.2.2.1 hlen_le hss_keep (fun hQs ht => ?_) (fun _ _ hu R idx' hR => hu R idx' (by rwa [hvSM_all R] at hR))
      rw [hvpL_ep.1]; rcases ht with ht0 | ht1
      · rw [ht0] at hep_le ⊢; omega
      · rw [ht1] at hep_le ⊢
        have hne2 : ep ≠ t + 2 := fun he2 => by have hs2 := party_senderOf_sendsIn_add_two t; rw [← hQs, ← he2, hsend_f] at hs2; cases hs2
        omega
    · rw [hvpP_fields.2.2.2.2.2.2.2.1, hvpP_fields.2.2.2.2.2.2.2.2]
      by_cases heq : ep' = ep
      · subst heq; simpa [Function.update_self] using hvpP_vR_ep
      · simp only [Function.update_of_ne heq]
        exact matchVR_mono ((hvp Q).2.2.2.2.2.2 ep') hlen_le (by rw [hvpL_ep.1]; exact le_max_left _ _)
          (fun sIdx hep'_t _ hs => hrs_keep_ne_t (fun ht => heq (hep'_t.trans ht.symm)) sIdx hs)
  · simp only [Function.update_of_ne hQP]
    rcases hvp Q with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h2, h3, h4, h5,
      matchVS_mono h6 rfl hlen_le hss_keep (fun _ h => h) (fun _ _ hu R idx' hR => hu R idx' (by rwa [hvSM_all R] at hR)),
      fun ep' => matchVR_mono (h7 ep') hlen_le le_rfl (fun sIdx _ hQr hs => by
        by_cases hep_t : ep = t
        · exact False.elim (hQP (hQr.trans (party_eq_receiverOf_of_not_sendsIn (hep_t ▸ hsend_f)).symm))
        · exact hrs_keep_ne_t hep_t sIdx hs)⟩

/-! #### Init, Root, StartSend, StartRecv, vRecv Run Lemmas -/

private theorem initLocal_lImpl_run (lam : Pt) (ht0 : 0 < t) :
    let cka := dhScheme Dh; let prng := rootPRNG C.F encPt; let fs := dir1Fs C ℓ encT idOf
    simulateQ lImpl ((initLocal cka prng fs lam (dir1Mo l t)).run ({} : Dir1LocH Pt)) =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kr => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kc =>
        let p := prng.up (prng.init kr) lam
        pure (some (mkParties (T := Pt) (cka.initA kc) (cka.initB kc) p.1 (fs.initSender p.2, none) (fs.initReceiver p.2, none)), {})) := by
  have ht_ne : (0 : ℕ) ≠ (dir1Mo l t).tStar := Nat.ne_of_lt ht0
  have htH_ne : (0 : ℕ) ≠ (dir1Mo l t).tH := by simp [Mode.tH, healEpoch]
  unfold initLocal rootL regSessOf
  simp only [Nat.not_lt_zero, ht_ne, htH_ne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_lImpl_sampleT_run, simulateQ_pure]

private theorem initFSMultiRaw_pubFsMulti_run {σ : Type} (lam : Pt) (ht0 : 0 < t)
    (impl : Dir1ImplT Pt ℓ σ) (st : (ℕ → Bool) × (ℕ → σ)) :
    let cka := dhScheme Dh; let prng := rootPRNG C.F encPt; let fs := dir1Fs C ℓ encT idOf
    (simulateQ (pubFsMultiImpl impl) (initFSMultiRaw (SS := Dir1SS) (RS := Dir1RS) (M := Dir1M ℓ) (E := Dir1E)
      cka prng fs lam (dir1Mo l t) false)).run st =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kr => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun kc =>
        let p := prng.up (prng.init kr) lam
        let pM := mkParties (T := Pt) (cka.initA kc) (cka.initB kc) p.1 (Sum.inl (fs.initSender p.2) : Dir1SS ⊕ ℕ) (Sum.inl (fs.initReceiver p.2) : Dir1RS ⊕ ℕ)
        pure ({ g := { st := fun | .A => pM.1 | .B => pM.2, b := false }, h := ({} : Dir1MultiH Pt) }, st)) := by
  have ht_ne : (0 : ℕ) ≠ (dir1Mo l t).tStar := Nat.ne_of_lt ht0
  have htH_ne : (0 : ℕ) ≠ (dir1Mo l t).tH := by simp [Mode.tH, healEpoch]
  unfold initFSMultiRaw rootFSMulti regSessOptMulti
  simp only [Nat.not_lt_zero, ht_ne, htH_ne, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind, simulateQ_bind, simulateQ_pubFsMulti_sampleT, simulateQ_pure]; rfl

private theorem syncDir1_init_state (lam : Pt) (ht2 : 2 ≤ t) (kr kc : BitVec 256) :
    let cka := dhScheme Dh; let prng := rootPRNG C.F encPt; let fs := dir1Fs C ℓ encT idOf
    let p := prng.up (prng.init kr) lam
    let pLoc := mkParties (T := Pt) (cka.initA kc) (cka.initB kc) p.1 (fs.initSender p.2, none) (fs.initReceiver p.2, none)
    let pM := mkParties (T := Pt) (cka.initA kc) (cka.initB kc) p.1 (Sum.inl (fs.initSender p.2) : Dir1SS ⊕ ℕ) (Sum.inl (fs.initReceiver p.2) : Dir1RS ⊕ ℕ)
    let esLoc : Dir1LocES Pt ℓ := { g := { st := fun | .A => pLoc.1 | .B => pLoc.2, b := false }, h := {} }
    let esM : Dir1MultiES Pt ℓ := { g := { st := fun | .A => pM.1 | .B => pM.2, b := false }, h := {} }
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    SyncDir1 C ℓ encT idOf q Δcka l t ks bs true q esLoc esM esM tbl0 tbl0 := by
  intro cka prng fs p pLoc pM esLoc esM tbl0
  refine
    { habortL := rfl, habortM := rfl, habortLa := fun _ => rfl
      hwinL := rfl, hwinM := rfl, hwinLa := fun _ => rfl
      heraseM := rfl, heraseLa := fun _ => rfl, hh_La := fun _ => rfl, hhealed := rfl
      hginv := fun _ hr => by cases hr
      hep_st := fun P => by cases P <;> simp [esLoc, pLoc, mkParties]
      hstates := ⟨fun i => fs.initSender (ks i), fun i => fs.initReceiver (ks i),
        { hlf := fun _ => rfl, hsessM := rfl, hsess_nodup := List.nodup_nil, hsess_rem := by simp [esLoc]
          hsess_tH := fun _ _ => rfl, htbl_loc := fun _ _ => rfl, htbl_M := fun _ _ => rfl
          hcache := fun _ => trivial, hcache_tcur := fun _ => rfl, hbook_out := fun _ _ => rfl
          htbl_out := fun _ _ => ⟨rfl, fun _ => rfl⟩, hact := fun _ hs => by simp [esLoc] at hs
          hss_init := fun _ _ _ => rfl, hrs_init := fun _ _ _ => rfl },
        ?_⟩ }
  intro P
  cases P <;> simp only [esLoc, esM, pLoc, pM, mkParties, MatchVS, MatchVR, true_and]
  · intro ep; by_cases hep0 : ep = 0
    · subst hep0; simp; omega
    · simp [hep0]
  · intro _; trivial

private theorem rootLPrefix_regSessOf_ne_run (mo : Mode) (ep : ℕ) (hne : ep ≠ mo.tStar) (Ik : Pt) (σ : BitVec 256) (hLoc : Dir1LocH Pt) :
    let prng := rootPRNG C.F encPt
    simulateQ lImpl (((rootLPrefix (T := Pt) prng mo q ks ep Ik σ >>= fun r => regSessOf r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hLoc) =
      if ep < mo.tStar ∧ mo.tL.isSome ∧ ep = mo.tH then
        (($ᵗ Pt : ProbComp Pt) >>= fun Ir => pure (((prng.up σ Ir).1, (prng.up σ Ir).2, none), hLoc))
      else pure (((prng.up σ Ik).1, (prng.up σ Ik).2, none), hLoc) := by
  unfold rootLPrefix regSessOf
  by_cases hgt : mo.tStar < ep
  · simp [hgt, show ¬ ep < mo.tStar by omega]
  · simp only [hgt, hne, ↓reduceIte, show ep < mo.tStar by omega, true_and]
    by_cases htH : mo.tL.isSome = true ∧ ep = mo.tH
    · simp [htH.1, htH.2]
    · have hc : (mo.tL.isSome && decide (ep = mo.tH)) = false := by rw [Bool.and_eq_false_iff]; by_cases h1 : mo.tL.isSome = true <;> simp_all
      simp [hc, htH]

private theorem rootFSMulti_regSessOptMulti_ne_run {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (mo : Mode) (ep : ℕ) (hne : ep ≠ mo.tStar)
    (Ik : Pt) (σ : BitVec 256) (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT)) :
    let prng := rootPRNG C.F encPt
    (simulateQ (pubFsMultiImpl impl) (((rootFSMulti (SS := Dir1SS) (RS := Dir1RS) (T := Pt) (M := Dir1M ℓ) (E := Dir1E)
      prng mo ep Ik σ >>= fun r => regSessOptMulti r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hM)).run st =
      if ep < mo.tStar ∧ mo.tL.isSome ∧ ep = mo.tH then
        (($ᵗ Pt : ProbComp Pt) >>= fun Ir => pure ((((prng.up σ Ir).1, (prng.up σ Ir).2, none), hM), st))
      else pure ((((prng.up σ Ik).1, (prng.up σ Ik).2, none), hM), st) := by
  unfold rootFSMulti regSessOptMulti
  by_cases hgt : mo.tStar < ep
  · simp [hgt, show ¬ ep < mo.tStar by omega]
  · simp only [hgt, hne, ↓reduceIte, show ep < mo.tStar by omega, true_and]
    by_cases htH : mo.tL.isSome = true ∧ ep = mo.tH
    · simp only [htH.1, htH.2, decide_true, Bool.and_self, and_self, ↓reduceIte, StateT.run_bind, bind_assoc,
        simulateQ_bind, simulateQ_pubFsMulti_sampleT_run, pure_bind, StateT.run_pure, simulateQ_pure]
    · have hc : (mo.tL.isSome && decide (ep = mo.tH)) = false := by rw [Bool.and_eq_false_iff]; by_cases h1 : mo.tL.isSome = true <;> simp_all
      simp [hc, htH]

private theorem rootLPrefix_regSessOf_tStar_tH_run (hq : 0 < q) (htH : (dir1Mo l t).tStar = (dir1Mo l t).tH)
    (Ik : Pt) (σ : BitVec 256) (hLoc : Dir1LocH Pt) (hnil : hLoc.sessions = []) :
    let prng := rootPRNG C.F encPt
    simulateQ lImpl (((rootLPrefix (T := Pt) prng (dir1Mo l t) q ks t Ik σ >>= fun r => regSessOf r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hLoc) =
      (($ᵗ Pt : ProbComp Pt) >>= fun Ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun _ =>
        pure (((prng.up σ Ir).1, ks 0, some 0), { hLoc with sessions := [Ir] })) := by
  have htH' : (dir1Mo l t).tH = t := htH.symm
  unfold rootLPrefix regSessOf regSess; simp [htH', dir1Mo, hnil, hq]

private theorem rootFSMulti_regSessOptMulti_tStar_tH_run {σT : Type} (impl : Dir1ImplT Pt ℓ σT)
    (htH : (dir1Mo l t).tStar = (dir1Mo l t).tH) (Ik : Pt) (σ : BitVec 256) (hM : Dir1MultiH Pt)
    (st : (ℕ → Bool) × (ℕ → σT)) (hnil : hM.sessions = []) :
    let prng := rootPRNG C.F encPt
    (simulateQ (pubFsMultiImpl impl) (((rootFSMulti (SS := Dir1SS) (RS := Dir1RS) (T := Pt) (M := Dir1M ℓ) (E := Dir1E)
      prng (dir1Mo l t) t Ik σ >>= fun r => regSessOptMulti r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hM)).run st =
      (($ᵗ Pt : ProbComp Pt) >>= fun Ir => ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun k_draw =>
        pure ((((prng.up σ Ir).1, k_draw, some 0), { hM with sessions := [Ir] }), st)) := by
  have htH' : (dir1Mo l t).tH = t := htH.symm
  unfold rootFSMulti regSessOptMulti regSessMulti
  simp only [Nat.lt_irrefl, htH', show (dir1Mo l t).tL.isSome = true from rfl,
    decide_true, Bool.and_self, ↓reduceIte, StateT.run_bind]
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, simulateQ_pubFsMulti_sampleT_run]
  simp only [bind_assoc, pure_bind]; congr 1; funext Ir
  rw [simulateQ_bind, StateT.run_bind, simulateQ_pubFsMulti_sampleT_run]; simp [hnil]

private theorem rootLPrefix_regSessOf_tStar_ne_run (hne_tH : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH)
    (Ik : Pt) (σ : BitVec 256) (hLoc : Dir1LocH Pt)
    (htbl : ∀ Ik', hLoc.table.lookup Ik' = if Ik' ∈ hLoc.sessions then some (ks (hLoc.sessions.idxOf Ik')) else none)
    (hlen : hLoc.sessions.length < q) :
    let prng := rootPRNG C.F encPt
    simulateQ lImpl (((rootLPrefix (T := Pt) prng (dir1Mo l t) q ks t Ik σ >>= fun r => regSessOf r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hLoc) =
      if Ik ∈ hLoc.sessions then pure (((prng.up σ Ik).1, ks (hLoc.sessions.idxOf Ik), some (hLoc.sessions.idxOf Ik)), hLoc)
      else (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun _ =>
        pure (((prng.up σ Ik).1, ks hLoc.sessions.length, some hLoc.sessions.length),
          { hLoc with table := (Ik, ks hLoc.sessions.length) :: hLoc.table, sessions := hLoc.sessions ++ [Ik] })) := by
  have hne : t ≠ (dir1Mo l t).tH := hne_tH
  unfold rootLPrefix regSessOf
  simp only [Nat.lt_irrefl, hne, show (dir1Mo l t).tL.isSome = true from rfl,
    decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hmem : Ik ∈ hLoc.sessions
  · have hlk := htbl Ik; simp [hmem] at hlk; simp [lookupFLPrefix, regSess, hlk, hmem]
  · have hlk : hLoc.table.lookup Ik = none := by simpa [hmem] using htbl Ik
    unfold lookupFLPrefix regSess
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set, StateT.run_pure, pure_bind, hlk, hlen, ↓reduceIte,
      hmem, map_eq_bind_pure_comp, Function.comp_apply, bind_assoc, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure]

private theorem rootFSMulti_regSessOptMulti_tStar_ne_run {σT : Type} (impl : Dir1ImplT Pt ℓ σT)
    (hne_tH : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH) (Ik : Pt) (σ : BitVec 256) (hM : Dir1MultiH Pt)
    (st : (ℕ → Bool) × (ℕ → σT)) (htbl : ∀ Ik', (hM.table.lookup Ik').isSome = decide (Ik' ∈ hM.sessions)) :
    let prng := rootPRNG C.F encPt
    (simulateQ (pubFsMultiImpl impl) (((rootFSMulti (SS := Dir1SS) (RS := Dir1RS) (T := Pt) (M := Dir1M ℓ) (E := Dir1E)
      prng (dir1Mo l t) t Ik σ >>= fun r => regSessOptMulti r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hM)).run st =
      if Ik ∈ hM.sessions then pure ((((prng.up σ Ik).1, (hM.table.lookup Ik).getD 0, some (hM.sessions.idxOf Ik)), hM), st)
      else (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun k_draw =>
        pure ((((prng.up σ Ik).1, k_draw, some hM.sessions.length),
          { hM with table := (Ik, k_draw) :: hM.table, sessions := hM.sessions ++ [Ik] }), st)) := by
  have hne : t ≠ (dir1Mo l t).tH := hne_tH
  unfold rootFSMulti regSessOptMulti
  simp only [Nat.lt_irrefl, hne, show (dir1Mo l t).tL.isSome = true from rfl,
    decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hmem : Ik ∈ hM.sessions
  · have his : (hM.table.lookup Ik).isSome = true := by rw [htbl]; simp [hmem]
    cases hlk : hM.table.lookup Ik with
    | none => rw [hlk] at his; cases his
    | some _ => simp [lookupMultiF, regSessMulti, hlk, hmem]
  · have hlk : hM.table.lookup Ik = none := Option.not_isSome_iff_eq_none.mp (by rw [htbl]; simp [hmem])
    unfold lookupMultiF regSessMulti
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hlk, bind_assoc]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_pubFsMulti_sampleT_run]; simp [hmem]

private theorem startSend_loc_none_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256) (hLoc : Dir1LocH Pt) :
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startSend ctx P ep γ σ none).run hLoc) =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins =>
        simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startSend ctx P ep γ σ (some coins)).run hLoc)) := by
  dsimp only [dir1HkL, hooksLocalPrefix]
  simp only [StateT.run_bind, simulateQ_bind, simulateQ_lImpl_sampleT_run, bind_assoc, pure_bind]

private theorem startSend_fsm_none_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256) (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT)) :
    (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startSend ctx P ep γ σ none).run hM)).run st =
      (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins =>
        (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startSend ctx P ep γ σ (some coins)).run hM)).run st) := by
  dsimp only [dir1HkM, hooksFSMulti]
  simp only [StateT.run_bind, simulateQ_bind, simulateQ_pubFsMulti_sampleT_run, bind_assoc, pure_bind, StateT.run_pure, simulateQ_pure]

private theorem startSend_loc_some_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ coins : BitVec 256) (hLoc : Dir1LocH Pt) :
    let c := (dhScheme Dh).send γ coins
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startSend ctx P ep γ σ (some coins)).run hLoc) =
      (simulateQ lImpl (((rootLPrefix (T := Pt) (rootPRNG C.F encPt) (dir1Mo l t) q ks ep c.2.2 σ >>= fun r =>
          regSessOf r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hLoc) >>= fun w =>
        pure (some (c.1, c.2.1, w.1.1, ((dir1Fs C ℓ encT idOf).initSender w.1.2.1, w.1.2.2)),
          { w.2 with cache := Function.update w.2.cache ep (some (c.2.1, w.1.1, w.1.2.1, w.1.2.2)) })) := by
  dsimp only [dir1HkL, hooksLocalPrefix]
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure]

private theorem startSend_fsm_some_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ coins : BitVec 256) (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT)) :
    let c := (dhScheme Dh).send γ coins
    (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startSend ctx P ep γ σ (some coins)).run hM)).run st =
      ((simulateQ (pubFsMultiImpl impl) (((rootFSMulti (SS := Dir1SS) (RS := Dir1RS) (T := Pt) (M := Dir1M ℓ) (E := Dir1E)
          (rootPRNG C.F encPt) (dir1Mo l t) ep c.2.2 σ >>= fun r =>
          regSessOptMulti r.2.2 >>= fun idx? => pure (r.1, r.2.1, idx?))).run hM)).run st >>= fun w =>
        let ssv : Dir1SS ⊕ ℕ := match w.1.1.2.2 with | none => .inl ((dir1Fs C ℓ encT idOf).initSender w.1.1.2.1) | some sIdx => .inr sIdx
        pure ((some (c.1, c.2.1, w.1.1.1, ssv),
          { w.1.2 with cache := Function.update w.1.2.cache ep (some (c.2.1, w.1.1.1, w.1.1.2.1, w.1.1.2.2)) }), w.2)) := by
  dsimp only [dir1HkM, hooksFSMulti]
  simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure]; congr 1

private theorem vRecv_guard_true_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (s : Dir1LocVP Pt) (c : Header Pt × Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1LocES Pt ℓ)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true) :
    simulateQ lImpl ((liftH (vRecv (dir1HkL C ℓ Dh encPt encT idOf q l t ks) ctx P s c rec?)).run es) = pure (some none, es) := by
  rw [liftH_run]; unfold vRecv; simp [hg, StateT.run_pure, simulateQ_pure]

private theorem vRecv_guard_true_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (s : Dir1MultiVP Pt) (c : Header Pt × Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1MultiES Pt ℓ) (st : (ℕ → Bool) × (ℕ → σT))
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true) :
    (simulateQ (pubFsMultiImpl impl) ((liftH (vRecv (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) ctx P s c rec?)).run es)).run st =
      pure ((some none, es), st) := by
  rw [liftH_run]; unfold vRecv; simp [hg, StateT.run_pure, simulateQ_pure]

private theorem vRecv_succ_none_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (s : Dir1LocVP Pt) (ep : ℕ) (e : Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1LocES Pt ℓ)
    (hg : (s.id.sendsIn ep || decide (s.tcur + 1 < ep)) = false) (hsucc : ep = s.tcur + 1) :
    simulateQ lImpl ((liftH (vRecv (dir1HkL C ℓ Dh encPt encT idOf q l t ks) ctx P s ((ep, none), e) rec?)).run es) = pure (some none, es) := by
  have _ := hg; rw [liftH_run]; unfold vRecv; simp [hsucc, StateT.run_pure, simulateQ_pure]

private theorem vRecv_succ_none_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (s : Dir1MultiVP Pt) (ep : ℕ) (e : Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1MultiES Pt ℓ) (st : (ℕ → Bool) × (ℕ → σT))
    (hg : (s.id.sendsIn ep || decide (s.tcur + 1 < ep)) = false) (hsucc : ep = s.tcur + 1) :
    (simulateQ (pubFsMultiImpl impl) ((liftH (vRecv (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) ctx P s ((ep, none), e) rec?)).run es)).run st =
      pure ((some none, es), st) := by
  have _ := hg; rw [liftH_run]; unfold vRecv; simp [hsucc, StateT.run_pure, simulateQ_pure]

private theorem vRecv_succ_some_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (s : Dir1LocVP Pt) (ep : ℕ) (Tn : Pt) (e : Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1LocES Pt ℓ)
    (hg : (s.id.sendsIn ep || decide (s.tcur + 1 < ep)) = false) (hsucc : ep = s.tcur + 1) :
    let hk := dir1HkL C ℓ Dh encPt encT idOf q l t ks
    simulateQ lImpl ((liftH (vRecv hk ctx P s ((ep, some Tn), e) rec?)).run es) =
      (simulateQ lImpl ((hk.startRecv ctx P ep s.γ s.root Tn).run es.h) >>= fun p =>
        match p.1 with
        | none => pure (none, { es with h := p.2 })
        | some none => pure (some none, { es with h := p.2 })
        | some (some (γ', σ', v)) =>
          simulateQ lImpl ((hk.fsRecv ctx P ep v (ep, some Tn) e rec?).run p.2) >>= fun q0 =>
            match q0.1 with
            | none => pure (none, { es with h := q0.2 })
            | some none => pure (some none, { es with h := q0.2 })
            | some (some (v', i', m')) =>
              pure (some (some ({ s with tcur := ep, γ := γ', root := σ', vR := Function.update s.vR ep (some v') }, ep, i', m')), { es with h := q0.2 })) := by
  intro hk; rw [liftH_run]; unfold vRecv; dsimp only
  rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte, hsucc, StateT.run_bind, pure_bind, simulateQ_bind, bind_assoc]
  congr 1; funext p; rcases p with ⟨_ | (_ | ⟨γ', σ', v⟩), h1⟩
  · simp [StateT.run_pure, simulateQ_pure]
  · simp [StateT.run_pure, simulateQ_pure]
  · simp only [Function.update_self, StateT.run_bind, simulateQ_bind, bind_assoc]
    congr 1; funext q0; rcases q0 with ⟨_ | (_ | ⟨v', i', m'⟩), h2⟩ <;> simp [StateT.run_pure, simulateQ_pure, Function.update_idem]

private theorem vRecv_succ_some_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (s : Dir1MultiVP Pt) (ep : ℕ) (Tn : Pt) (e : Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1MultiES Pt ℓ) (st : (ℕ → Bool) × (ℕ → σT))
    (hg : (s.id.sendsIn ep || decide (s.tcur + 1 < ep)) = false) (hsucc : ep = s.tcur + 1) :
    let hk := dir1HkM C ℓ Dh encPt encT idOf Δcka l t la
    (simulateQ (pubFsMultiImpl impl) ((liftH (vRecv hk ctx P s ((ep, some Tn), e) rec?)).run es)).run st =
      ((simulateQ (pubFsMultiImpl impl) ((hk.startRecv ctx P ep s.γ s.root Tn).run es.h)).run st >>= fun p =>
        match p.1.1 with
        | none => pure ((none, { es with h := p.1.2 }), p.2)
        | some none => pure ((some none, { es with h := p.1.2 }), p.2)
        | some (some (γ', σ', v)) =>
          (simulateQ (pubFsMultiImpl impl) ((hk.fsRecv ctx P ep v (ep, some Tn) e rec?).run p.1.2)).run p.2 >>= fun q0 =>
            match q0.1.1 with
            | none => pure ((none, { es with h := q0.1.2 }), q0.2)
            | some none => pure ((some none, { es with h := q0.1.2 }), q0.2)
            | some (some (v', i', m')) =>
              pure ((some (some ({ s with tcur := ep, γ := γ', root := σ', vR := Function.update s.vR ep (some v') }, ep, i', m')), { es with h := q0.1.2 }), q0.2)) := by
  intro hk; rw [liftH_run]; unfold vRecv; dsimp only
  rw [hg]; simp only [Bool.false_eq_true, ↓reduceIte, hsucc, StateT.run_bind, pure_bind, simulateQ_bind, bind_assoc]
  congr 1; funext p; rcases p with ⟨⟨_ | (_ | ⟨γ', σ', v⟩), h1⟩, st1⟩
  · simp [StateT.run_pure, simulateQ_pure]
  · simp [StateT.run_pure, simulateQ_pure]
  · simp only [Function.update_self, StateT.run_bind, simulateQ_bind, bind_assoc]
    congr 1; funext q0; rcases q0 with ⟨⟨_ | (_ | ⟨v', i', m'⟩), h2⟩, st2⟩ <;> simp [StateT.run_pure, simulateQ_pure, Function.update_idem]

private theorem vRecv_le_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (s : Dir1LocVP Pt) (c : Header Pt × Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1LocES Pt ℓ)
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false) (hnsucc : c.1.1 ≠ s.tcur + 1) :
    let hk := dir1HkL C ℓ Dh encPt encT idOf q l t ks
    simulateQ lImpl ((liftH (vRecv hk ctx P s c rec?)).run es) =
      match s.vR c.1.1 with
      | none => pure (some none, es)
      | some v =>
        simulateQ lImpl ((hk.fsRecv ctx P c.1.1 v c.1 c.2 rec?).run es.h) >>= fun q0 =>
          match q0.1 with
          | none => pure (none, { es with h := q0.2 })
          | some none => pure (some none, { es with h := q0.2 })
          | some (some (v', i', m')) =>
            pure (some (some ({ s with vR := Function.update s.vR c.1.1 (some v') }, c.1.1, i', m')), { es with h := q0.2 }) := by
  intro hk; rw [liftH_run]; unfold vRecv
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hnsucc, pure_bind, simulateQ_bind]
  cases s.vR c.1.1 with
  | none => simp [StateT.run_pure, simulateQ_pure]
  | some _ =>
    simp only [StateT.run_bind, simulateQ_bind, bind_assoc]; congr 1; funext q0
    rcases q0 with ⟨_ | (_ | ⟨_, _, _⟩), _⟩ <;> simp [StateT.run_pure, simulateQ_pure]

private theorem vRecv_le_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (s : Dir1MultiVP Pt) (c : Header Pt × Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (es : Dir1MultiES Pt ℓ) (st : (ℕ → Bool) × (ℕ → σT))
    (hg : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = false) (hnsucc : c.1.1 ≠ s.tcur + 1) :
    let hk := dir1HkM C ℓ Dh encPt encT idOf Δcka l t la
    (simulateQ (pubFsMultiImpl impl) ((liftH (vRecv hk ctx P s c rec?)).run es)).run st =
      match s.vR c.1.1 with
      | none => pure ((some none, es), st)
      | some v =>
        (simulateQ (pubFsMultiImpl impl) ((hk.fsRecv ctx P c.1.1 v c.1 c.2 rec?).run es.h)).run st >>= fun q0 =>
          match q0.1.1 with
          | none => pure ((none, { es with h := q0.1.2 }), q0.2)
          | some none => pure ((some none, { es with h := q0.1.2 }), q0.2)
          | some (some (v', i', m')) =>
            pure ((some (some ({ s with vR := Function.update s.vR c.1.1 (some v') }, c.1.1, i', m')), { es with h := q0.1.2 }), q0.2) := by
  intro hk; rw [liftH_run]; unfold vRecv
  simp only [hg, Bool.false_eq_true, ↓reduceIte, hnsucc, StateT.run_bind, pure_bind, simulateQ_bind]
  cases s.vR c.1.1 with
  | none => simp [StateT.run_pure, simulateQ_pure]
  | some _ =>
    simp only [StateT.run_bind, simulateQ_bind, bind_assoc]; congr 1; funext q0
    rcases q0 with ⟨⟨_ | (_ | ⟨_, _, _⟩), _⟩, _⟩ <;> simp [StateT.run_pure, simulateQ_pure]

private theorem startRecv_hit_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256)
    (Tn Tc : Pt) (σc k : BitVec 256) (idx? : Option ℕ) (hLoc : Dir1LocH Pt)
    (hc : hLoc.cache ep = some (Tc, σc, k, idx?)) (hTc : Tc = Tn) :
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startRecv ctx P ep γ σ Tn).run hLoc) =
      pure (some (some (((dhScheme Dh).receive γ Tn).1, σc, ((dir1Fs C ℓ encT idOf).initReceiver k, idx?))), hLoc) := by
  dsimp only [dir1HkL, hooksLocalPrefix]
  simp [hc, hTc, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]

private theorem startRecv_hit_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256)
    (Tn Tc : Pt) (σc k : BitVec 256) (idx? : Option ℕ) (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT))
    (hc : hM.cache ep = some (Tc, σc, k, idx?)) (hTc : Tc = Tn) :
    (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startRecv ctx P ep γ σ Tn).run hM)).run st =
      pure ((some (some (((dhScheme Dh).receive γ Tn).1, σc,
        match idx? with | none => .inl ((dir1Fs C ℓ encT idOf).initReceiver k) | some sIdx => .inr sIdx)), hM), st) := by
  dsimp only [dir1HkM, hooksFSMulti]
  cases idx? <;> simp [hc, hTc, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]

private theorem startRecv_miss_ne_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256) (Tn : Pt)
    (hLoc : Dir1LocH Pt) (hmiss : ∀ σc k idx?, hLoc.cache ep ≠ some (Tn, σc, k, idx?)) (hne : ep ≠ t) :
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startRecv ctx P ep γ σ Tn).run hLoc) = pure (some none, hLoc) := by
  dsimp only [dir1HkL, hooksLocalPrefix]
  rcases hc : hLoc.cache ep with _ | ⟨Tc, σc, k, idx?⟩
  · simp [hc, hne, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
  · simp [hc, show Tc ≠ Tn from fun heq => hmiss σc k idx? (heq ▸ hc), hne, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]

private theorem startRecv_miss_ne_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (ep : ℕ) (γ : DDHSt Pt) (σ : BitVec 256) (Tn : Pt)
    (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT))
    (hmiss : ∀ σc k idx?, hM.cache ep ≠ some (Tn, σc, k, idx?)) (hne : ep ≠ t) :
    (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startRecv ctx P ep γ σ Tn).run hM)).run st =
      pure ((some none, hM), st) := by
  dsimp only [dir1HkM, hooksFSMulti]
  rcases hc : hM.cache ep with _ | ⟨Tc, σc, k, idx?⟩
  · simp [hc, hne, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
  · simp [hc, show Tc ≠ Tn from fun heq => hmiss σc k idx? (heq ▸ hc), hne, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]

private theorem startRecv_miss_tH_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (γ : DDHSt Pt) (σ : BitVec 256) (Tn : Pt)
    (hLoc : Dir1LocH Pt) (hmiss : ∀ σc k idx?, hLoc.cache t ≠ some (Tn, σc, k, idx?))
    (htH : (dir1Mo l t).tStar = (dir1Mo l t).tH) :
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startRecv ctx P t γ σ Tn).run hLoc) = pure (none, hLoc) := by
  have htH' : (dir1Mo l t).tH = t := htH.symm
  dsimp only [dir1HkL, hooksLocalPrefix]
  rcases hc : hLoc.cache t with _ | ⟨Tc, σc, k, idx?⟩
  · simp [hc, htH', StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
  · simp [hc, show Tc ≠ Tn from fun heq => hmiss σc k idx? (heq ▸ hc), htH', StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]

private theorem startRecv_miss_ne_tH_loc_eq (ctx : Dir1LocCtx Pt ℓ) (P : Party) (γ : DDHSt Pt) (σ : BitVec 256) (Tn : Pt)
    (hLoc : Dir1LocH Pt) (hmiss : ∀ σc k idx?, hLoc.cache t ≠ some (Tn, σc, k, idx?))
    (htH : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH)
    (htbl : ∀ Ik', hLoc.table.lookup Ik' = if Ik' ∈ hLoc.sessions then some (ks (hLoc.sessions.idxOf Ik')) else none)
    (hlen : hLoc.sessions.length < q) :
    let kk := (dhScheme Dh).receive γ Tn; let prng := rootPRNG C.F encPt; let fs := dir1Fs C ℓ encT idOf
    simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startRecv ctx P t γ σ Tn).run hLoc) =
      if kk.2 ∈ hLoc.sessions then
        pure (some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver (ks (hLoc.sessions.idxOf kk.2)), some (hLoc.sessions.idxOf kk.2)))), hLoc)
      else (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun _ =>
        pure (some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver (ks hLoc.sessions.length), some hLoc.sessions.length))),
          { hLoc with table := (kk.2, ks hLoc.sessions.length) :: hLoc.table, sessions := hLoc.sessions ++ [kk.2] })) := by
  dsimp only; have hne : t ≠ (dir1Mo l t).tH := htH
  have hon_none : simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startRecv ctx P t γ σ Tn).run hLoc) =
      simulateQ lImpl ((do
        let kk := (dhScheme Dh).receive γ Tn; let k' ← lookupFLPrefix q ks kk.2; let idx ← regSess kk.2
        pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ kk.2).1, ((dir1Fs C ℓ encT idOf).initReceiver k', some idx))))).run hLoc) := by
    dsimp only [dir1HkL, hooksLocalPrefix]
    rcases hc : hLoc.cache t with _ | ⟨Tc, σc, k, idx?⟩
    · simp [hc, hne, StateT.run_bind, StateT.run_get]
    · simp [hc, show Tc ≠ Tn from fun heq => hmiss σc k idx? (heq ▸ hc), hne, StateT.run_bind, StateT.run_get]
  rw [hon_none]
  by_cases hmem : ((dhScheme Dh).receive γ Tn).2 ∈ hLoc.sessions
  · have hlk := htbl ((dhScheme Dh).receive γ Tn).2; simp [hmem] at hlk; simp [lookupFLPrefix, regSess, hlk, hmem]
  · have hlk : hLoc.table.lookup ((dhScheme Dh).receive γ Tn).2 = none := by simpa [hmem] using htbl ((dhScheme Dh).receive γ Tn).2
    unfold lookupFLPrefix regSess
    simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, StateT.run_set, StateT.run_pure, pure_bind, hlk, hlen, ↓reduceIte,
      hmem, bind_assoc, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, simulateQ_pure]

private theorem startRecv_miss_ne_tH_fsm_eq {σT : Type} (impl : Dir1ImplT Pt ℓ σT) (la : Bool)
    (ctx : Dir1MultiCtx Pt ℓ) (P : Party) (γ : DDHSt Pt) (σ : BitVec 256) (Tn : Pt)
    (hM : Dir1MultiH Pt) (st : (ℕ → Bool) × (ℕ → σT))
    (hmiss : ∀ σc k idx?, hM.cache t ≠ some (Tn, σc, k, idx?))
    (htH : (dir1Mo l t).tStar ≠ (dir1Mo l t).tH)
    (htbl : ∀ Ik', (hM.table.lookup Ik').isSome = decide (Ik' ∈ hM.sessions)) :
    let kk := (dhScheme Dh).receive γ Tn; let prng := rootPRNG C.F encPt
    (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startRecv ctx P t γ σ Tn).run hM)).run st =
      if kk.2 ∈ hM.sessions then pure ((some (some (kk.1, (prng.up σ kk.2).1, .inr (hM.sessions.idxOf kk.2))), hM), st)
      else (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun k_draw =>
        pure ((some (some (kk.1, (prng.up σ kk.2).1, .inr hM.sessions.length)),
          { hM with table := (kk.2, k_draw) :: hM.table, sessions := hM.sessions ++ [kk.2] }), st)) := by
  dsimp only; have hne : t ≠ (dir1Mo l t).tH := htH
  have hon_none : (simulateQ (pubFsMultiImpl impl) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startRecv ctx P t γ σ Tn).run hM)).run st =
      (simulateQ (pubFsMultiImpl impl) ((do
        let kk := (dhScheme Dh).receive γ Tn; let _ ← lookupMultiF kk.2; let idx ← regSessMulti kk.2
        pure (some (some (kk.1, ((rootPRNG C.F encPt).up σ kk.2).1, (Sum.inr idx : Dir1RS ⊕ ℕ))))).run hM)).run st := by
    dsimp only [dir1HkM, hooksFSMulti]
    rcases hc : hM.cache t with _ | ⟨Tc, σc, k, idx?⟩
    · simp [hc, hne, StateT.run_bind, StateT.run_get]
    · simp [hc, show Tc ≠ Tn from fun heq => hmiss σc k idx? (heq ▸ hc), hne, StateT.run_bind, StateT.run_get]
  rw [hon_none]
  by_cases hmem : ((dhScheme Dh).receive γ Tn).2 ∈ hM.sessions
  · have his : (hM.table.lookup ((dhScheme Dh).receive γ Tn).2).isSome = true := by rw [htbl]; simp [hmem]
    cases hlk : hM.table.lookup ((dhScheme Dh).receive γ Tn).2 with
    | none => rw [hlk] at his; cases his
    | some _ => simp [lookupMultiF, regSessMulti, hlk, hmem]
  · have hlk : hM.table.lookup ((dhScheme Dh).receive γ Tn).2 = none := Option.not_isSome_iff_eq_none.mp (by rw [htbl]; simp [hmem])
    unfold lookupMultiF regSessMulti
    simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, hlk, bind_assoc]
    rw [simulateQ_bind, StateT.run_bind, simulateQ_pubFsMulti_sampleT_run]; simp [hmem]

/-! #### `fsSend_dir1_inr` & `fsRecv_dir1_inr` -/

private theorem fsSend_dir1_inr (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    (phase1 : Bool) (ctxM : Dir1MultiCtx Pt ℓ) (P : Party) (hepoch : ctxM.epoch P = t)
    (hhealed : healedBy ctxM.tL (2 + Δcka) t = phase1) (sIdx : ℕ) (hdr : Header Pt) (pm : Dir1M ℓ) (hshort : pm.1.shortB = true)
    (k : BitVec 256) (ssLoc : Dir1SS) (rsLoc : Dir1RS) (hM : Dir1MultiH Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    let o := (dir1Fs C ℓ encT idOf).send ssLoc hdr pm
    ∃ (bk' : FSMultiBook Pt Dir1E) (sM' sL' : SessHSt Pt ℓ),
      let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsSend ctxM P t (.inr sIdx) hdr pm none).run hM)).run (fun _ => false, tblM) =
        pure ((some (.inr sIdx, o.2), hM'), (fun _ => false, Function.update tblM sIdx sM')) ∧
      (phase1 = true →
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
          (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsSend ctxM P t (.inr sIdx) hdr pm none).run hM)).run (fun _ => false, tblL) =
          pure ((some (.inr sIdx, o.2), hM'), (fun _ => false, Function.update tblL sIdx sL'))) ∧
      ActiveSessInv C ℓ encT idOf phase1 k o.1 rsLoc bk' sM' sL' := by
  intro o
  have hrun_tr : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
      (!(ctxM.safeCh (2 + Δcka) P) && !((hM.book sIdx).getD {}).sCorr) = false →
      (transmitHWith (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F)
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, pm.1), pm.2)).run (tbl sIdx) = pure (some o.2, s') →
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsSend ctxM P t (.inr sIdx) hdr pm none).run hM)).run (fun _ => false, tbl) =
        pure ((some (.inr sIdx, o.2), { hM with book := Function.update hM.book sIdx (some
          { (hM.book sIdx).getD {} with
            fsCount := ((hM.book sIdx).getD {}).fsCount + 1
            fsTrans := (((hM.book sIdx).getD {}).fsCount + 1, hdr, o.2) :: ((hM.book sIdx).getD {}).fsTrans }) }),
          (fun _ => false, Function.update tbl sIdx s')) := by
    intro la tbl s' hc_f htr
    dsimp only [dir1HkM, hooksFSMulti]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hc_f, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
    erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx hdr pm tbl htr]
    simp [o, dir1Fs]
  cases phase1 with
  | true =>
    have hsafe : ctxM.safeCh (2 + Δcka) P = true := by
      cases hs : ctxM.safeCh (2 + Δcka) P; · have hf := healedBy_false_of_safeCh_false hepoch hs; rw [hhealed] at hf; cases hf
      · rfl
    rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf hinv hdr pm hshort with ⟨sM', sL', htrM, htrL, hinv'⟩
    exact ⟨_, sM', sL', hrun_tr false tblM sM' (by simp [hsafe]) htrM, fun _ => hrun_tr true tblL sL' (by simp [hsafe]) (htrL rfl), hinv'⟩
  | false =>
    by_cases hc1 : (!(ctxM.safeCh (2 + Δcka) P) && !((hM.book sIdx).getD {}).sCorr) = true
    · rcases activeSessInv_corruptSender C ℓ encT idOf hinv with ⟨sM1, hcorrM, hinv1⟩
      rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf hinv1 hdr pm hshort with ⟨sM', sL', htrM, _, hinv'⟩
      let bk1 : FSMultiBook Pt Dir1E := { (hM.book sIdx).getD {} with sCorr := true }
      let bk' : FSMultiBook Pt Dir1E := { bk1 with fsCount := bk1.fsCount + 1, fsTrans := (bk1.fsCount + 1, hdr, o.2) :: bk1.fsTrans }
      refine ⟨bk', sM', sL', ?_, fun hp1 => Bool.noConfusion hp1, hinv'⟩
      dsimp only [dir1HkM, hooksFSMulti]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hc1, ↓reduceIte, Bool.false_eq_true, simulateQ_bind]
      erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tblM hcorrM]
      erw [bind_assoc, pure_bind, pure_bind]; dsimp only
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
      erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_transmit_run C ℓ encT idOf false sIdx hdr pm
        (Function.update tblM sIdx sM1) (by simpa [Function.update_self] using htrM)]
      simp [Function.update_idem, bk', bk1, o, dir1Fs]
    · rcases activeSessInv_transmit C hrt ℓ hℓ encT idOf hinv hdr pm hshort with ⟨sM', sL', htrM, _, hinv'⟩
      exact ⟨_, sM', sL', hrun_tr false tblM sM' (Bool.eq_false_iff.mpr hc1) htrM, fun hp1 => Bool.noConfusion hp1, hinv'⟩

private theorem fsRecv_dir1_inr (hD : ∀ k x, C.D k (C.E k x) = x) (hrt : SignalRoundTripShort protoSignalCodec)
    (hℓ : ℓ + 16 < rustLenBound) (phase1 : Bool) (ctxM : Dir1MultiCtx Pt ℓ) (P : Party)
    (hhealed : healedBy ctxM.tL (2 + Δcka) t = phase1) (sIdx : ℕ) (hdr : Header Pt) (e : Dir1E)
    (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (k : BitVec 256) (ssLoc : Dir1SS) (rsLoc : Dir1RS)
    (hM : Dir1MultiH Pt) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hinv : ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc ((hM.book sIdx).getD {}) (tblM sIdx) (tblL sIdx)) :
    let fs := dir1Fs C ℓ encT idOf
    (phase1 = true ∧ ∃ sL',
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblL) =
        pure ((none, { hM with lfWin := true }), (fun _ => false, Function.update tblL sIdx sL'))) ∨
    ∃ (hM' : Dir1MultiH Pt) (tblM' tblL' : ℕ → SessHSt Pt ℓ),
      hM'.sessions = hM.sessions ∧ hM'.cache = hM.cache ∧ hM'.table = hM.table ∧ hM'.lfWin = hM.lfWin ∧
      (∀ j, j ≠ sIdx → hM'.book j = hM.book j ∧ tblM' j = tblM j ∧ (phase1 = true → tblL' j = tblL j)) ∧
      match fs.receive rsLoc hdr e with
      | none =>
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
          (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblM) =
          pure ((some none, hM'), (fun _ => false, tblM')) ∧
        (phase1 = true →
          (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
            (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblL) =
            pure ((some none, hM'), (fun _ => false, tblL'))) ∧
        ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx)
      | some (rsLoc', idxOut, pmOut) =>
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
          (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblM) =
          pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblM')) ∧
        (phase1 = true →
          (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
            (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblL) =
            pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblL'))) ∧
        ActiveSessInv C ℓ encT idOf phase1 k ssLoc rsLoc' ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx) := by
  intro fs; let bk := (hM.book sIdx).getD {}
  have hinj_none_run : ∀ (la : Bool) (hM0 : Dir1MultiH Pt) (tbl : ℕ → SessHSt Pt ℓ),
      ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none →
      (healedBy ctxM.tL (2 + Δcka) t = true ∨ ((hM0.book sIdx).getD {}).sCorr = true) →
      lPubOf protoSignalCodec e.2 = none →
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM0)).run (fun _ => false, tbl) =
        pure ((some none, hM0), (fun _ => false, tbl)) := by
    intro la hM0 tbl hm0 hnc hpub; dsimp only [dir1HkM, hooksFSMulti]
    rcases hnc with h | h <;>
      (simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind, hm0,
        Option.isNone_none, Option.isSome_none, h, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
       erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx hdr e.1 e.2 hpub tbl]; simp)
  have hinj_some_rej : ∀ (la : Bool) (hM0 : Dir1MultiH Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart) (s' : SessHSt Pt ℓ),
      ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none →
      (healedBy ctxM.tL (2 + Δcka) t = true ∨ ((hM0.book sIdx).getD {}).sCorr = true) →
      lPubOf protoSignalCodec e.2 = some p →
      (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), e)).run (tbl sIdx) = pure (some .rejected, s') →
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM0)).run (fun _ => false, tbl) =
        pure ((some none, hM0), (fun _ => false, Function.update tbl sIdx s')) := by
    intro la hM0 tbl p s' hm0 hnc hpub hinj; dsimp only [dir1HkM, hooksFSMulti]
    rcases hnc with h | h <;>
      (simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind, hm0,
        Option.isNone_none, Option.isSome_none, h, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
       erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx hdr e.1 e.2 p hpub tbl hinj]
       simp [withPub])
  have hinj_some_acc : ∀ (la : Bool) (hM0 : Dir1MultiH Pt) (tbl : ℕ → SessHSt Pt ℓ) (p : LibsignalMsgPublicPart) (idxOut : ℕ) (msg : Plain ℓ) (s' : SessHSt Pt ℓ),
      ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none →
      (healedBy ctxM.tL (2 + Δcka) t = true ∨ ((hM0.book sIdx).getD {}).sCorr = true) →
      lPubOf protoSignalCodec e.2 = some p →
      (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), e)).run (tbl sIdx) = pure (some (.accepted idxOut (some msg)), s') →
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
        (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM0)).run (fun _ => false, tbl) =
        if la && (!((hM0.book sIdx).getD {}).sCorr && decide (((hM0.book sIdx).getD {}).fsCount < idxOut)) then
          pure ((none, { hM0 with lfWin := true }), (fun _ => false, Function.update tbl sIdx s'))
        else
          let bk' := { (hM0.book sIdx).getD {} with fsTrans := ((hM0.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
          pure ((some (some (.inr sIdx, idxOut, (p, msg))), { hM0 with book := Function.update hM0.book sIdx (some bk') }),
            (fun _ => false, Function.update tbl sIdx s')) := by
    intro la hM0 tbl p idxOut msg s' hm0 hnc hpub hinj; dsimp only [dir1HkM, hooksFSMulti]
    rcases hnc with h | h <;>
      (simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind, hm0,
        Option.isNone_none, Option.isSome_none, h, Bool.not_true, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
       erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx hdr e.1 e.2 p hpub tbl hinj]
       cases la <;> simp [withPub, h] <;> try split_ifs <;> simp)
  cases hmatch : bk.fsTrans.find? (fun x => x.2 == (hdr, e)) with
  | some mEntry =>
    have hmatch_dec : bk.fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = some mEntry := by simpa only [hdr_ct_beq_eq_decide] using hmatch
    right; rcases activeSessInv_deliver C hD hrt ℓ hℓ encT idOf hinv hdr e hmatch with ⟨p, hp_pub, hdel⟩
    have hdel_run_rej : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (s' : SessHSt Pt ℓ),
        (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), e)).run (tbl sIdx) = pure (some .rejected, s') →
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
          (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tbl) =
          pure ((some none, hM), (fun _ => false, Function.update tbl sIdx s')) := by
      intro la tbl s' hdel0; dsimp only [dir1HkM, hooksFSMulti]
      simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind, show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = some mEntry from hmatch_dec,
        Option.isNone_some, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, simulateQ_bind]
      erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx hdr e.1 e.2 p hp_pub tbl hdel0]
      simp [withPub]
    have hdel_run_acc : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) (idxOut : ℕ) (msg : Plain ℓ) (s' : SessHSt Pt ℓ),
        (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
          (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp)) ((hdr, p), e)).run (tbl sIdx) = pure (some (.accepted idxOut (some msg)), s') →
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la))
          (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tbl) =
          let bk' := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
          pure ((some (some (.inr sIdx, idxOut, (p, msg))), { hM with book := Function.update hM.book sIdx (some bk') }),
            (fun _ => false, Function.update tbl sIdx s')) := by
      intro la tbl idxOut msg s' hdel0; dsimp only [dir1HkM, hooksFSMulti]
      simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind, show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = some mEntry from hmatch_dec,
        Option.isNone_some, Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, simulateQ_bind]
      erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx hdr e.1 e.2 p hp_pub tbl hdel0]
      simp [withPub, bk]
    cases hrec : fs.receive rsLoc hdr e with
    | none =>
      dsimp only [fs] at hrec; rw [hrec] at hdel; rcases hdel with ⟨sM', sL', hdelM, hdelL, hinv'⟩
      refine ⟨hM, Function.update tblM sIdx sM', Function.update tblL sIdx sL', rfl, rfl, rfl, rfl,
        fun j hj => ⟨rfl, Function.update_of_ne hj _ _, fun _ => Function.update_of_ne hj _ _⟩, ?_⟩
      simp only [Function.update_self]
      exact ⟨hdel_run_rej false tblM sM' hdelM, fun hp1 => hdel_run_rej true tblL sL' (hdelL hp1), hinv'⟩
    | some rim =>
      rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [fs] at hrec; rw [hrec] at hdel
      rcases hdel with ⟨hm1, sM', sL', hdelM, hdelL, hp_eq, hinv'⟩
      have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
      let bk' : FSMultiBook Pt Dir1E := { bk with fsTrans := bk.fsTrans.filter (·.1 != mEntry.1) }
      let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
      refine ⟨hM', Function.update tblM sIdx sM', Function.update tblL sIdx sL', rfl, rfl, rfl, rfl,
        fun j hj => ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _, fun _ => Function.update_of_ne hj _ _⟩, ?_⟩
      simp only [hM', Function.update_self, Option.getD_some]
      exact ⟨by simpa [hm1, hpm, bk'] using hdel_run_acc false tblM idxOut pmOut.2 sM' hdelM,
        fun hp1 => by simpa [hm1, hpm, bk'] using hdel_run_acc true tblL idxOut pmOut.2 sL' (hdelL hp1), hinv'⟩
  | none =>
    have hmatch_dec : bk.fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none := by simpa only [hdr_ct_beq_eq_decide] using hmatch
    cases phase1 with
    | true =>
      cases hpub : lPubOf protoSignalCodec e.2 with
      | none =>
        right; have hrec : fs.receive rsLoc hdr e = none := lFS_receive_eq_none_of_lPubOf_none C ℓ encT idOf rsLoc hdr e hpub
        refine ⟨hM, tblM, tblL, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
        simp only [hrec]
        exact ⟨hinj_none_run false hM tblM hmatch_dec (Or.inl hhealed) hpub,
          fun _ => hinj_none_run true hM tblL hmatch_dec (Or.inl hhealed) hpub, hinv⟩
      | some p =>
        rcases activeSessInv_inject_phase1 C ℓ encT idOf hinv hdr e hmatch p hpub with
          ⟨msg, sL', hscorr_f, hlt_cnt, hinjL⟩ | hinj
        · left; refine ⟨rfl, sL', ?_⟩
          simpa [hscorr_f, hlt_cnt] using hinj_some_acc true hM tblL p e.1 msg sL' hmatch_dec (Or.inl hhealed) hpub hinjL
        · right
          cases hrec : fs.receive rsLoc hdr e with
          | none =>
            dsimp only [fs] at hrec; rw [hrec] at hinj; rcases hinj with ⟨sM', sL', hinjM, hinjL, hinv'⟩
            refine ⟨hM, Function.update tblM sIdx sM', Function.update tblL sIdx sL', rfl, rfl, rfl, rfl,
              fun j hj => ⟨rfl, Function.update_of_ne hj _ _, fun _ => Function.update_of_ne hj _ _⟩, ?_⟩
            simp only [Function.update_self]
            exact ⟨hinj_some_rej false hM tblM p sM' hmatch_dec (Or.inl hhealed) hpub hinjM,
              fun _ => hinj_some_rej true hM tblL p sL' hmatch_dec (Or.inl hhealed) hpub hinjL, hinv'⟩
          | some rim =>
            rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [fs] at hrec; rw [hrec] at hinj
            rcases hinj with ⟨sM', sL', hinjM, hinjL, hle_cnt, hp_eq, hinv'⟩
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            have hcondL : (!bk.sCorr && decide (bk.fsCount < idxOut)) = false := by
              cases hsc : bk.sCorr
              · have hle := hle_cnt hsc; dsimp only [bk] at hle ⊢; simp [Nat.not_lt_of_ge hle]
              · rfl
            let bk' : FSMultiBook Pt Dir1E := { bk with fsTrans := bk.fsTrans.filter (·.1 != idxOut) }
            let hM' := { hM with book := Function.update hM.book sIdx (some bk') }
            refine ⟨hM', Function.update tblM sIdx sM', Function.update tblL sIdx sL', rfl, rfl, rfl, rfl,
              fun j hj => ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _, fun _ => Function.update_of_ne hj _ _⟩, ?_⟩
            simp only [hM', Function.update_self, Option.getD_some]
            exact ⟨by simpa [hpm, bk', bk] using hinj_some_acc false hM tblM p idxOut pmOut.2 sM' hmatch_dec (Or.inl hhealed) hpub hinjM,
              fun _ => by simpa [hpm, hcondL, bk', bk] using hinj_some_acc true hM tblL p idxOut pmOut.2 sL' hmatch_dec (Or.inl hhealed) hpub hinjL, hinv'⟩
    | false =>
      right
      have hphase2 : ∀ (hM0 : Dir1MultiH Pt) (tblM0 : ℕ → SessHSt Pt ℓ)
          (hsess0 : hM0.sessions = hM.sessions) (hca0 : hM0.cache = hM.cache)
          (htab0 : hM0.table = hM.table) (hlf0 : hM0.lfWin = hM.lfWin)
          (hoth0 : ∀ j, j ≠ sIdx → hM0.book j = hM.book j ∧ tblM0 j = tblM j)
          (hm0 : ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => x.2 == (hdr, e)) = none)
          (hsc0 : ((hM0.book sIdx).getD {}).sCorr = true)
          (hinv0 : ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc ((hM0.book sIdx).getD {}) (tblM0 sIdx) (tblL sIdx))
          (hrun_eq : (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
              (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblM) =
            (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
              (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM0)).run (fun _ => false, tblM0)),
          ∃ (hM' : Dir1MultiH Pt) (tblM' tblL' : ℕ → SessHSt Pt ℓ),
            hM'.sessions = hM.sessions ∧ hM'.cache = hM.cache ∧ hM'.table = hM.table ∧ hM'.lfWin = hM.lfWin ∧
            (∀ j, j ≠ sIdx → hM'.book j = hM.book j ∧ tblM' j = tblM j ∧ (false = true → tblL' j = tblL j)) ∧
            match fs.receive rsLoc hdr e with
            | none =>
              (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
                (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblM) =
                pure ((some none, hM'), (fun _ => false, tblM')) ∧
              (false = true →
                (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
                  (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblL) =
                  pure ((some none, hM'), (fun _ => false, tblL'))) ∧
              ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx)
            | some (rsLoc', idxOut, pmOut) =>
              (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false))
                (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblM) =
                pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblM')) ∧
              (false = true →
                (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true))
                  (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv ctxM P t (.inr sIdx) hdr e rec?).run hM)).run (fun _ => false, tblL) =
                  pure ((some (some (.inr sIdx, idxOut, pmOut)), hM'), (fun _ => false, tblL'))) ∧
              ActiveSessInv C ℓ encT idOf false k ssLoc rsLoc' ((hM'.book sIdx).getD {}) (tblM' sIdx) (tblL' sIdx) := by
        intro hM0 tblM0 hsess0 hca0 htab0 hlf0 hoth0 hm0 hsc0 hinv0 hrun_eq
        have hm0_dec : ((hM0.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none := by
          simpa only [hdr_ct_beq_eq_decide] using hm0
        cases hpub : lPubOf protoSignalCodec e.2 with
        | none =>
          have hrec : fs.receive rsLoc hdr e = none := lFS_receive_eq_none_of_lPubOf_none C ℓ encT idOf rsLoc hdr e hpub
          refine ⟨hM0, tblM0, tblL, hsess0, hca0, htab0, hlf0,
            fun j hj => ⟨(hoth0 j hj).1, (hoth0 j hj).2, fun h => Bool.noConfusion h⟩, ?_⟩
          simp only [hrec]
          exact ⟨hrun_eq.trans (hinj_none_run false hM0 tblM0 hm0_dec (Or.inr hsc0) hpub), fun h => Bool.noConfusion h, hinv0⟩
        | some p =>
          have hinj := activeSessInv_inject_phase2 C ℓ encT idOf hinv0 hsc0 hdr e hm0 p hpub
          cases hrec : fs.receive rsLoc hdr e with
          | none =>
            dsimp only [fs] at hrec; rw [hrec] at hinj; rcases hinj with ⟨sM', hinjM, hinv'⟩
            refine ⟨hM0, Function.update tblM0 sIdx sM', tblL, hsess0, hca0, htab0, hlf0,
              fun j hj => ⟨(hoth0 j hj).1, (Function.update_of_ne hj _ _).trans (hoth0 j hj).2, fun h => Bool.noConfusion h⟩, ?_⟩
            simp only [Function.update_self]
            exact ⟨hrun_eq.trans (hinj_some_rej false hM0 tblM0 p sM' hm0_dec (Or.inr hsc0) hpub hinjM),
              fun h => Bool.noConfusion h, hinv'⟩
          | some rim =>
            rcases rim with ⟨rsLoc', idxOut, pmOut⟩; dsimp only [fs] at hrec; rw [hrec] at hinj
            rcases hinj with ⟨sM', hinjM, hp_eq, hinv'⟩
            have hpm : (p, pmOut.2) = pmOut := Prod.ext hp_eq.symm rfl
            let bk' : FSMultiBook Pt Dir1E := { (hM0.book sIdx).getD {} with fsTrans := ((hM0.book sIdx).getD {}).fsTrans.filter (·.1 != idxOut) }
            let hM' := { hM0 with book := Function.update hM0.book sIdx (some bk') }
            refine ⟨hM', Function.update tblM0 sIdx sM', tblL, hsess0, hca0, htab0, hlf0,
              fun j hj => ⟨(Function.update_of_ne hj _ _).trans (hoth0 j hj).1,
                (Function.update_of_ne hj _ _).trans (hoth0 j hj).2, fun h => Bool.noConfusion h⟩, ?_⟩
            simp only [hM', Function.update_self, Option.getD_some]
            exact ⟨hrun_eq.trans (by simpa [hpm, bk'] using hinj_some_acc false hM0 tblM0 p idxOut pmOut.2 sM' hm0_dec (Or.inr hsc0) hpub hinjM),
              fun h => Bool.noConfusion h, hinv'⟩
      cases hsc : bk.sCorr with
      | true => exact hphase2 hM tblM rfl rfl rfl rfl (fun _ _ => ⟨rfl, rfl⟩) hmatch hsc hinv rfl
      | false =>
        rcases activeSessInv_corruptSender C ℓ encT idOf hinv with ⟨sM1, hcorrM, hinv1⟩
        let bk1 : FSMultiBook Pt Dir1E := { bk with sCorr := true }
        let hM1 := { hM with book := Function.update hM.book sIdx (some bk1) }
        refine hphase2 hM1 (Function.update tblM sIdx sM1) rfl rfl rfl rfl
          (fun j hj => ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩)
          (by simpa [hM1, bk1] using hmatch) (by simp [hM1, bk1])
          (by simpa [hM1, Function.update_self] using hinv1) ?_
        dsimp only [dir1HkM, hooksFSMulti]
        simp only [hdr_ct_beq_eq_decide, StateT.run_bind, StateT.run_get, pure_bind,
          show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none from hmatch_dec,
          Option.isNone_none, Option.isSome_none, hhealed, show ((hM.book sIdx).getD {}).sCorr = false from hsc,
          Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, simulateQ_bind]
        erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tblM hcorrM]
        erw [bind_assoc, pure_bind, pure_bind]; dsimp only
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, hM1, bk1, bk, Function.update_self, Option.getD_some,
          show ((hM.book sIdx).getD {}).fsTrans.find? (fun x => decide (x.2 = (hdr, e))) = none from hmatch_dec,
          Option.isNone_none, Option.isSome_none, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-! #### Per-Query Step Lemmas (`coinsE`, `challE`, `corrE`, `transmitE`) -/

private abbrev dir1StepRel {phase1 : Bool} (qry : Dir1Qry Pt ℓ)
    (esLoc : Dir1LocES Pt ℓ) (esM esL : Dir1MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (kLoc : (unifSpec + specDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt)).Range qry → Dir1LocES Pt ℓ → ProbComp Bool)
    (kM kL : (unifSpec + specDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt)).Range qry → Dir1MultiES Pt ℓ → ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) → ProbComp Bool) : Prop :=
  let mo := dir1Mo l t; let fs := dir1Fs C ℓ encT idOf
  Dir1Rel phase1
    (simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esLoc) >>= fun z => kLoc z.1 z.2)
    ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esM)).run (fun _ => false, tblM) >>= fun z => kM z.1.1 z.1.2 z.2)
    ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esL)).run (fun _ => false, tblL) >>= fun z => kL z.1.1 z.1.2 z.2)

private theorem step_coinsE_dir1 {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (_hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem esLoc esM esL tblM tblL)
    (n : unifSpec.Domain) (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hk : ∀ u, Dir1Rel phase1 (kLoc u esLoc) (kM u esM (fun _ => false, tblM)) (kL u esL (fun _ => false, tblL))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1) (.inl n) esLoc esM esL tblM tblL kLoc kM kL := by
  dsimp only [dir1StepRel, implEDFShiftedPaper, QueryImpl.add_apply_inl]
  rw [simulateQ_lImpl_coinsE_run, simulateQ_pubFsMulti_coinsE_run, simulateQ_pubFsMulti_coinsE_run]
  simp only [bind_assoc, pure_bind]; exact dir1Rel_bind _ _ _ _ fun u _ => hk u

private theorem step_challE_dir1 {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (m₀ m₁ : Dir1M ℓ) (r_c : Option (BitVec 256))
    (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hk : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem esLoc esM esM tblM tblL →
      Dir1Rel phase1 (kLoc none esLoc) (kM none esM (fun _ => false, tblM)) (kL none esM (fun _ => false, tblL))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r_c))))))) esLoc esM esL tblM tblL kLoc kM kL := by
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  have hchall : ∀ ep, ((dir1Mo l t).cfg (M := Dir1M ℓ)).challAllowedIn ep = false := fun _ => rfl
  have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r_c)))))))).run esLoc) = pure (none, esLoc) := by
    simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, challE, hsync.habortL, hsync.hwinL, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases esLoc.g.epMgmt (2 + Δcka) qep P r_c.isSome <;> simp [hchall, StateT.run_pure, simulateQ_pure]
  have hFM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
      (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r_c)))))))).run esM)).run (fun _ => false, tbl) = pure ((none, esM), (fun _ => false, tbl)) := by
    intro la tbl
    simp only [implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, challE, hsync.habortM, hsync.hwinM, Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases esM.g.epMgmt (2 + Δcka) qep P r_c.isSome <;> simp [hchall, StateT.run_pure, simulateQ_pure]
  rw [hloc, hFM false tblM, hFM true tblL]; simp only [pure_bind]
  exact hk (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)

private theorem step_corrE_dir1 (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hdead : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0)
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL'))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inl (.inr P))) esLoc esM esL tblM tblL kLoc kM kL := by
  let qry : Dir1Qry Pt ℓ := .inr (.inl (.inr P))
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  have hall_eq : esLoc.g.corrAllowedPaper P = esM.g.corrAllowedPaper P := eraseSt_corrAllowedPaper hsync.heraseM P
  cases hallow : esM.g.corrAllowedPaper P with
  | false =>
    have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esLoc) = pure (none, esLoc) := by
      simp [qry, implEDFShiftedPaper, corrEShiftedPaper, hsync.habortL, hsync.hwinL, hall_eq, hallow, StateT.run_pure, simulateQ_pure]
    have hFM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esM)).run (fun _ => false, tbl) = pure ((none, esM), (fun _ => false, tbl)) := fun la tbl => by
      simp [qry, implEDFShiftedPaper, corrEShiftedPaper, hsync.habortM, hsync.hwinM, hallow, StateT.run_pure, simulateQ_pure]
    rw [hloc, hFM false tblM, hFM true tblL]; simp only [pure_bind]
    exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  | true =>
    let s₁Loc := afterCorrShifted l esLoc.g P; let s₁M := afterCorrShifted l esM.g P
    rcases afterCorrShifted_props l esLoc.g esM.g P hsync.heraseM with ⟨hwin1L, hst1L, hep1L, htr1L, herase1⟩
    rcases afterCorrShifted_props l esM.g esLoc.g P hsync.heraseM.symm with ⟨hwin1M, hst1M, _, _, _⟩
    have hdoom_eq : ((dir1Mo l t).policy.leakDoom esLoc.g s₁Loc || (dir1Mo l t).policy.corrDoom esLoc.g P) =
        ((dir1Mo l t).policy.leakDoom esM.g s₁M || (dir1Mo l t).policy.corrDoom esM.g P) := by
      rw [eraseSt_leakDoom hsync.heraseM herase1, eraseSt_corrDoom hsync.heraseM]
    cases hdoom : ((dir1Mo l t).policy.leakDoom esM.g s₁M || (dir1Mo l t).policy.corrDoom esM.g P) with
    | true =>
      have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esLoc) = pure (none, { esLoc with abort := true }) := by
        simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEShiftedPaper,
          hsync.habortL, hsync.hwinL, hall_eq, hallow, Bool.or_self, Bool.not_true, StateT.run_bind, StateT.run_get, pure_bind]
        change simulateQ lImpl ((if ((dir1Mo l t).policy.leakDoom esLoc.g s₁Loc || (dir1Mo l t).policy.corrDoom esLoc.g P) = true then abortE >>= fun _ => pure none else _).run esLoc) = _
        rw [hdoom_eq, hdoom]; simp [abortE, StateT.run_modify, simulateQ_pure]
      rw [hloc, pure_bind]; exact dir1Rel_of_lhs_zero (hdead none _ (Or.inl rfl))
    | false =>
      have hcorr_f : (dir1Mo l t).policy.corrDoom esM.g P = false := by revert hdoom; cases (dir1Mo l t).policy.leakDoom esM.g s₁M <;> simp
      rcases hsync.hstates with ⟨ssLoc, rsLoc, hhs, hvp⟩
      rcases hvp P with ⟨hidP, htcurP, hγP, hrootP, hcurP, hvSP, hvRP⟩
      have hno_inr : ∀ ep sIdx', (esM.g.st P).vR ep ≠ some (.inr sIdx') := fun ep sIdx' hvr => by
        have hvp_ep := hvRP ep; unfold MatchVR at hvp_ep; rw [hvr] at hvp_ep
        cases hvRL : (esLoc.g.st P).vR ep with
        | none => rw [hvRL] at hvp_ep; exact hvp_ep
        | some p =>
          rcases p with ⟨_, _ | _⟩; · rw [hvRL] at hvp_ep; exact hvp_ep
          rw [hvRL] at hvp_ep; dsimp only at hvp_ep
          have htle : t ≤ esM.g.epoch P := by rw [← congrFun (eraseSt_epoch hsync.heraseM) P, (hsync.hep_st P).1]; exact hvp_ep.2.2.2.2.2
          have hc_true : (dir1Mo l t).policy.corrDoom esM.g P = true :=
            hvp_ep.2.2.2.2.1 ▸ corrDoom_true_of_ge (Δcka := Δcka) (mo := dir1Mo l t) rfl (lastLeakGuessAdmissible_dir1 Δcka l t ht3 hl) esM.g (hvp_ep.2.2.2.2.1 ▸ htle)
          rw [hcorr_f] at hc_true; cases hc_true
      have hvRM_cases : ∀ ep, ((esLoc.g.st P).vR ep = none ∧ (esM.g.st P).vR ep = none) ∨
          ∃ rs, (esLoc.g.st P).vR ep = some (rs, none) ∧ (esM.g.st P).vR ep = some (.inl rs) := fun ep => by
        have hvp_ep := hvRP ep; unfold MatchVR at hvp_ep
        cases hvRL : (esLoc.g.st P).vR ep with
        | none => cases hvRM : (esM.g.st P).vR ep <;> (rw [hvRL, hvRM] at hvp_ep; first | exact Or.inl ⟨rfl, rfl⟩ | exact False.elim hvp_ep)
        | some pL =>
          rcases pL with ⟨rsL, idxL?⟩
          cases hvRM : (esM.g.st P).vR ep with
          | none => rcases idxL? with _ | _ <;> (rw [hvRL, hvRM] at hvp_ep; exact False.elim hvp_ep)
          | some s =>
            rcases s with rsM | idxM
            · rcases idxL? with _ | _ <;> (rw [hvRL, hvRM] at hvp_ep)
              · exact Or.inr ⟨rsL, rfl, congrArg (some ∘ Sum.inl) hvp_ep.1.symm⟩
              · exact False.elim hvp_ep
            · exact False.elim (hno_inr ep idxM hvRM)
      -- Unified handler for non-inr vS (`none` and `some (ss, none)`)
      have hplain : ∀ (vSopt : Option Dir1SS),
          (esLoc.g.st P).vS = vSopt.map (·, none) → (esM.g.st P).vS = vSopt.map Sum.inl →
          dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1) qry esLoc esM esM tblM tblL kLoc kM kL := by
        intro vSopt hvSL hvSM
        let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root vSopt (fun ep => ((esLoc.g.st P).vR ep).map Prod.fst)
        let phase1' := healedBy s₁M.tL (2 + Δcka) t
        have hp_imp : phase1' = true → phase1 = true := fun hp1' => by
          cases hp1 : phase1; · have hf := healedBy_afterCorrShifted_false (l := l) P (hsync.hhealed.trans hp1); dsimp only [phase1', s₁M] at hp1'; rw [hf] at hp1'; cases hp1'
          · rfl
        have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esLoc) =
            pure (some stOut, { esLoc with g := s₁Loc }) := by
          simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEShiftedPaper,
            hsync.habortL, hsync.hwinL, hall_eq, hallow, Bool.or_self, Bool.not_true, StateT.run_bind, StateT.run_get, pure_bind]
          change simulateQ lImpl ((if ((dir1Mo l t).policy.leakDoom esLoc.g s₁Loc || (dir1Mo l t).policy.corrDoom esLoc.g P) = true then abortE >>= fun _ => pure none else _).run esLoc) = _
          rw [hdoom_eq, hdoom]; cases vSopt <;> simp [dir1HkL, hooksLocalPrefix, hvSL, stOut, s₁Loc, hsync.habortL, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
        have hFM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
            (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esM)).run (fun _ => false, tbl) =
            pure ((some stOut, { esM with g := s₁M }), (fun _ => false, tbl)) := by
          intro la tbl
          simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEShiftedPaper,
            hsync.habortM, hsync.hwinM, hallow, Bool.or_self, Bool.not_true, StateT.run_bind, StateT.run_get, pure_bind]
          change (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((if ((dir1Mo l t).policy.leakDoom esM.g s₁M || (dir1Mo l t).policy.corrDoom esM.g P) = true then abortE >>= fun _ => pure none else _).run esM)).run (fun _ => false, tbl) = _
          rw [hdoom]; simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftH_run, simulateQ_bind]; dsimp only [dir1HkM, hooksFSMulti]
          rcases hvRM_cases (dir1Mo l t).tStar with ⟨_, hvRt⟩ | ⟨_, _, hvRt⟩ <;> cases vSopt <;>
          · simp only [hvSM, hvRt, Option.map_none, Option.map_some, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure, s₁M, hsync.habortM]
            refine congrArg pure (Prod.ext (Prod.ext (congrArg some ?_) rfl) rfl)
            simp only [realParty, stOut, hidP, htcurP, hγP, hrootP, hcurP]; congr 1; funext ep
            rcases hvRM_cases ep with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ <;> simp [h1, h2]
        dsimp only [dir1StepRel]; rw [hloc, hFM false tblM, hFM true tblL]; simp only [pure_bind]
        refine dir1Rel_mono_phase hp_imp (fun _ => rfl) (hk (some stOut) phase1' _ _ _ _ _
          { habortL := hsync.habortL, habortM := hsync.habortM, habortLa := fun _ => hsync.habortM
            hwinL := hwin1L.trans hsync.hwinL, hwinM := hwin1M.trans hsync.hwinM, hwinLa := fun _ => hwin1M.trans hsync.hwinM
            heraseM := herase1, heraseLa := fun _ => rfl, hh_La := fun _ => rfl, hhealed := rfl
            hginv := by dsimp only; rw [htr1L]; exact hsync.hginv
            hep_st := fun Q => by dsimp only; rw [hep1L, hst1L]; exact hsync.hep_st Q
            hstates := ⟨ssLoc, rsLoc, by rw [hst1L]; exact hsync_mono_phase hhs hp_imp (Nat.le_succ _) (fun _ => le_rfl),
              by rw [hst1L, hst1M]; exact hvp⟩ })
      cases hvSL : (esLoc.g.st P).vS with
      | none =>
        refine hplain none hvSL ?_
        cases hm : (esM.g.st P).vS; · rfl
        unfold MatchVS at hvSP; rw [hvSL, hm] at hvSP; cases hvSP
      | some pS =>
        rcases pS with ⟨ss, _ | sIdx⟩
        · refine hplain (some ss) hvSL ?_
          unfold MatchVS at hvSP; cases hm : (esM.g.st P).vS with
          | none => rw [hvSL, hm] at hvSP; cases hvSP
          | some x =>
            rcases x with ssM | _
            · rw [hvSL, hm] at hvSP; exact congrArg (some ∘ Sum.inl) hvSP.symm
            · rw [hvSL, hm] at hvSP; exact False.elim hvSP
        · unfold MatchVS at hvSP
          have ⟨hvSM, hs_lt, hss_eq, htcur_or⟩ : (esM.g.st P).vS = some (.inr sIdx) ∧ sIdx < esLoc.h.sessions.length ∧
              ss = ssLoc sIdx ∧ ((esLoc.g.st P).tcur = t ∨ (esLoc.g.st P).tcur = t + 1) := by
            cases hm : (esM.g.st P).vS with
            | none => rw [hvSL, hm] at hvSP; cases hvSP
            | some x =>
              rcases x with _ | idxM
              · rw [hvSL, hm] at hvSP; exact False.elim hvSP
              · rw [hvSL, hm] at hvSP; exact ⟨by rw [hvSP.1], hvSP.2.1, hvSP.2.2.1, hvSP.2.2.2.2.1⟩
          have htle : t ≤ esM.g.epoch P := by rw [← congrFun (eraseSt_epoch hsync.heraseM) P, (hsync.hep_st P).1]; omega
          have hhealed_f := healedBy_afterCorrShifted_at_epoch_false (l := l) (Δ := 2 + Δcka) (by omega) (by omega) htle
          have hinv0 := activeSessInv_mono_phase C ℓ encT idOf (phase1' := false) (sL' := tblL sIdx) (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (hhs.hact sIdx hs_lt)
          rcases activeSessInv_corruptSender C ℓ encT idOf hinv0 with ⟨sM', hcorrM, hinv'⟩
          let bk' : FSMultiBook Pt Dir1E := { (esM.h.book sIdx).getD {} with sCorr := true }
          let hM' := { esM.h with book := Function.update esM.h.book sIdx (some bk') }
          let stOut := realParty (esLoc.g.st P) (esLoc.g.st P).γ (esLoc.g.st P).root (some (ssLoc sIdx)) (fun ep => ((esLoc.g.st P).vR ep).map Prod.fst)
          have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esLoc) =
              pure (some stOut, { esLoc with g := s₁Loc }) := by
            simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEShiftedPaper,
              hsync.habortL, hsync.hwinL, hall_eq, hallow, Bool.or_self, Bool.not_true, StateT.run_bind, StateT.run_get, pure_bind]
            change simulateQ lImpl ((if ((dir1Mo l t).policy.leakDoom esLoc.g s₁Loc || (dir1Mo l t).policy.corrDoom esLoc.g P) = true then abortE >>= fun _ => pure none else _).run esLoc) = _
            rw [hdoom_eq, hdoom]; simp [dir1HkL, hooksLocalPrefix, hvSL, hss_eq, stOut, s₁Loc, hsync.habortL, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
          have hM_run : (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (2 + Δcka) qep (dir1Fs C ℓ encT idOf).maxSkip (dir1Mo l t).cfg (dir1Mo l t).policy qry).run esM)).run (fun _ => false, tblM) =
              pure ((some stOut, { esM with g := s₁M, h := hM' }), (fun _ => false, Function.update tblM sIdx sM')) := by
            simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrEShiftedPaper,
              hsync.habortM, hsync.hwinM, hallow, Bool.or_self, Bool.not_true, StateT.run_bind, StateT.run_get, pure_bind]
            change (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((if ((dir1Mo l t).policy.leakDoom esM.g s₁M || (dir1Mo l t).policy.corrDoom esM.g P) = true then abortE >>= fun _ => pure none else _).run esM)).run (fun _ => false, tblM) = _
            rw [hdoom]; simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, liftH_run, simulateQ_bind]; dsimp only [dir1HkM, hooksFSMulti]
            simp only [hvSM, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, simulateQ_bind]
            erw [simulateQ_pubFsMulti_liftFSMulti_run, pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tblM hcorrM]
            erw [bind_assoc, pure_bind, pure_bind]; dsimp only
            rcases hvRM_cases (dir1Mo l t).tStar with ⟨_, hvRt⟩ | ⟨_, _, hvRt⟩ <;>
            · simp only [hvRt, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure,
                pure_bind, simulateQ_pure, hM', bk', s₁M, hsync.habortM]
              refine congrArg pure (Prod.ext (Prod.ext (congrArg some ?_) rfl) rfl)
              simp only [realParty, stOut, hidP, htcurP, hγP, hrootP, hcurP]; congr 1; funext ep
              rcases hvRM_cases ep with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ <;> simp [h1, h2]
          rw [hloc, hM_run, pure_bind, pure_bind]
          refine dir1Rel_to_phase2 (hk (some stOut) false _ _ esL _ _
            { habortL := hsync.habortL, habortM := hsync.habortM, habortLa := fun h => Bool.noConfusion h
              hwinL := hwin1L.trans hsync.hwinL, hwinM := hwin1M.trans hsync.hwinM, hwinLa := fun h => Bool.noConfusion h
              heraseM := herase1, heraseLa := fun h => Bool.noConfusion h, hh_La := fun h => Bool.noConfusion h
              hhealed := hhealed_f, hginv := by dsimp only; rw [htr1L]; exact hsync.hginv
              hep_st := fun Q => by dsimp only; rw [hep1L, hst1L]; exact hsync.hep_st Q
              hstates := ⟨ssLoc, rsLoc,
                { hlf := fun h => Bool.noConfusion h, hsessM := hhs.hsessM, hsess_nodup := hhs.hsess_nodup
                  hsess_rem := by dsimp only; have := hhs.hsess_rem; omega
                  hsess_tH := by rw [hst1L]; exact hhs.hsess_tH, htbl_loc := hhs.htbl_loc, htbl_M := hhs.htbl_M
                  hcache := hhs.hcache, hcache_tcur := by rw [hst1L]; exact hhs.hcache_tcur
                  hbook_out := fun j hj => by dsimp only [hM'] at hj ⊢; rw [Function.update_of_ne (by omega)]; exact hhs.hbook_out j hj
                  htbl_out := fun j hj => by dsimp only at hj; exact ⟨(Function.update_of_ne (by omega) _ _).trans (hhs.htbl_out j hj).1, fun h => Bool.noConfusion h⟩
                  hact := fun j hj => by
                    by_cases hjeq : j = sIdx
                    · subst hjeq; simpa [hM', bk', Function.update_self] using hinv'
                    · dsimp only [hM']; rw [Function.update_of_ne hjeq, Function.update_of_ne hjeq]
                      exact activeSessInv_mono_phase C ℓ encT idOf (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (hhs.hact j hj)
                  hss_init := by rw [hst1L]; exact hhs.hss_init, hrs_init := by rw [hst1L]; exact hhs.hrs_init },
                by rw [hst1L, hst1M]; exact hvp⟩ })

private theorem step_transmitE_dir1 (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    (hq_pos : 0 < q) {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (m : Dir1M ℓ) (hshort : m.1.shortB = true) (r_c : Option (BitVec 256))
    (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hdead : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0)
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL'))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inl (.inl (.inl (.inl (.inl (P, m, r_c))))))) esLoc esM esL tblM tblL kLoc kM kL := by
  let qry : Dir1Qry Pt ℓ := .inr (.inl (.inl (.inl (.inl (.inl (P, m, r_c))))))
  let cka := dhScheme Dh; let prng := rootPRNG C.F encPt; let fs := dir1Fs C ℓ encT idOf; let mo := dir1Mo l t
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  rcases epMgmt_props (2 + Δcka) qep esLoc.g esM.g P r_c.isSome hsync.heraseM with
    ⟨hepL, hepM⟩ | ⟨s₁Loc, s₁M, hepL, hepM, herase1, hst1L, hst1M, hwin1L, hwin1M, htr1L, hep_if⟩
  · have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esLoc) = pure (none, esLoc) := by
      simp [qry, implEDFShiftedPaper, transmitE, hsync.habortL, hsync.hwinL, hepL, StateT.run_pure, simulateQ_pure]
    have hFM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esM)).run (fun _ => false, tbl) = pure ((none, esM), (fun _ => false, tbl)) := fun la tbl => by
      simp [qry, implEDFShiftedPaper, transmitE, hsync.habortM, hsync.hwinM, hepM, StateT.run_pure, simulateQ_pure]
    rw [hloc, hFM false tblM, hFM true tblL]; simp only [pure_bind]
    exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  · have hwin1L_f := hwin1L.trans hsync.hwinL; have hwin1M_f := hwin1M.trans hsync.hwinM
    have hld_eq : mo.policy.leakDoom esLoc.g s₁Loc = mo.policy.leakDoom esM.g s₁M := eraseSt_leakDoom hsync.heraseM herase1 mo.policy
    cases hld : mo.policy.leakDoom esM.g s₁M with
    | true =>
      have hloc : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esLoc) = pure (none, { esLoc with abort := true }) := by
        simp [qry, implEDFShiftedPaper, transmitE, hsync.habortL, hsync.hwinL, hepL, hld_eq, hld, abortE, StateT.run_modify, simulateQ_pure]
      rw [hloc, pure_bind]; exact dir1Rel_of_lhs_zero (hdead none _ (Or.inl rfl))
    | false =>
      let phase1' := healedBy s₁M.tL (2 + Δcka) t
      have hp_imp : phase1' = true → phase1 = true := fun hp1' => by
        cases hp1 : phase1; · have hf := healedBy_epMgmt_false (hsync.hhealed.trans hp1) hepM; dsimp only [phase1'] at hp1'; rw [hf] at hp1'; cases hp1'
        · rfl
      refine dir1Rel_mono_phase hp_imp (fun _ => rfl) ?_
      rcases hsync.hstates with ⟨ssLoc, rsLoc, hhs, hvp⟩
      rcases hvp P with ⟨hidP, htcurP, hγP, hrootP, hcurP, hvSP, hvRP⟩
      have hidL : (esLoc.g.st P).id = P := (hsync.hep_st P).2
      have hidM : (esM.g.st P).id = P := hidP.symm.trans hidL
      have htcur_ep : (esLoc.g.st P).tcur = esLoc.g.epoch P := (hsync.hep_st P).1.symm
      have hloc_step : simulateQ lImpl ((implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esLoc) =
          (simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) s₁Loc P (esLoc.g.st P) m none r_c).run esLoc.h) >>= fun w =>
            match w.1 with
            | none => pure (none, { esLoc with h := w.2, abort := true })
            | some (st', c_out) => pure (some c_out, { g := s₁Loc.record (2 + Δcka) P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, c_out⟩ false, h := w.2, abort := false })) := by
        simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, transmitE, hsync.habortL, hsync.hwinL,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hepL, hld_eq, hld, liftH_run, hst1L, bind_assoc, simulateQ_bind]
        congr 1; funext w; rcases w with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [abortE, StateT.run_modify, simulateQ_pure]
      have hFM_step : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
          (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy qry).run esM)).run (fun _ => false, tbl) =
          ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) s₁M P (esM.g.st P) m none r_c).run esM.h)).run (fun _ => false, tbl) >>= fun w =>
            match w.1.1 with
            | none => pure ((none, { esM with h := w.1.2, abort := true }), w.2)
            | some (st', c_out) => pure ((some c_out, { g := s₁M.record (2 + Δcka) P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩ false, h := w.1.2, abort := false }), w.2)) := by
        intro la tbl
        simp only [qry, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, transmitE, hsync.habortM, hsync.hwinM,
          Bool.or_self, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hepM, hld, liftH_run, hst1M, bind_assoc, simulateQ_bind]
        congr 1; funext w; rcases w with ⟨⟨_ | ⟨_, _⟩, _⟩, _⟩ <;> simp [abortE, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      rw [hloc_step, hFM_step false tblM, hFM_step true tblL, bind_assoc, bind_assoc, bind_assoc]
      -- Shared finish for all 4 `.inr sIdx` transmit branches!
      have hfin_inr : ∀ (sIdx : ℕ) (hdr : Header Pt) (ss0 : Dir1SS) (hLoc1 : Dir1LocH Pt) (hM1 : Dir1MultiH Pt)
          (ssLoc1 : ℕ → Dir1SS) (rsLoc1 : ℕ → Dir1RS) (vpL' : Dir1LocVP Pt) (vpM' : Dir1MultiVP Pt),
          let o := fs.send ss0 hdr m
          s₁M.epoch P = t → hdr.1 = s₁Loc.epoch P →
          (∀ Q, Q ≠ P → s₁Loc.epoch Q = esLoc.g.epoch Q) →
          P = Party.senderOf t → vpL'.tcur = t → vpL'.tcur = s₁Loc.epoch P ∧ vpL'.id = P → (esLoc.g.st P).tcur ≤ vpL'.tcur →
          sIdx < hLoc1.sessions.length → ss0 = ssLoc1 sIdx → esLoc.h.sessions.length ≤ hLoc1.sessions.length →
          HSync C ℓ encT idOf q l t ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM1 tblM tblL ssLoc1 rsLoc1 →
          (∀ j, j < esLoc.h.sessions.length → rsLoc1 j = rsLoc j) →
          (vpL'.id = vpM'.id ∧ vpL'.tcur = vpM'.tcur ∧ vpL'.γ = vpM'.γ ∧ vpL'.root = vpM'.root ∧
            vpL'.curCkaMsg = vpM'.curCkaMsg ∧ vpL'.vR = (esLoc.g.st P).vR ∧ vpM'.vR = (esM.g.st P).vR) →
          vpL'.vS = some (o.1, some sIdx) → vpM'.vS = some (.inr sIdx) →
          Dir1Rel phase1'
            (kLoc (some (hdr, o.2)) { g := s₁Loc.record (2 + Δcka) P vpL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, (hdr, o.2)⟩ false, h := hLoc1, abort := false })
            ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsSend s₁M P t (.inr sIdx) hdr m none).run hM1)).run (fun _ => false, tblM) >>= fun v =>
              (match v.1.1 with
              | none => pure ((none, v.1.2), v.2)
              | some (ssv', e_out) => pure ((some ({ vpM' with vS := some ssv' }, (hdr, e_out)), v.1.2), v.2)) >>= fun w =>
                (match w.1.1 with
                | none => pure ((none, { esM with h := w.1.2, abort := true }), w.2)
                | some (st', c_out) => pure ((some c_out, { g := s₁M.record (2 + Δcka) P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩ false, h := w.1.2, abort := false }), w.2)) >>= fun z => kM z.1.1 z.1.2 z.2)
            ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsSend s₁M P t (.inr sIdx) hdr m none).run hM1)).run (fun _ => false, tblL) >>= fun v =>
              (match v.1.1 with
              | none => pure ((none, v.1.2), v.2)
              | some (ssv', e_out) => pure ((some ({ vpM' with vS := some ssv' }, (hdr, e_out)), v.1.2), v.2)) >>= fun w =>
                (match w.1.1 with
                | none => pure ((none, { esM with h := w.1.2, abort := true }), w.2)
                | some (st', c_out) => pure ((some c_out, { g := s₁M.record (2 + Δcka) P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩ false, h := w.1.2, abort := false }), w.2)) >>= fun z => kL z.1.1 z.1.2 z.2) := by
        intro sIdx hdr ss0 hLoc1 hM1 ssLoc1 rsLoc1 vpL' vpM' o hs1M_t hhdr_ep hep1_oth hPs hvpt hvpL_ep hge hs_lt hss0 hlen_le hhs1 hrs_keep hfields hvSL' hvSM'
        have hinv0 : ActiveSessInv C ℓ encT idOf phase1' (ks sIdx) ss0 (rsLoc1 sIdx) ((hM1.book sIdx).getD {}) (tblM sIdx) (tblL sIdx) := hss0 ▸ hhs1.hact sIdx hs_lt
        rcases fsSend_dir1_inr (Dh := Dh) (encPt := encPt) (Δcka := Δcka) (l := l) (t := t) hrt hℓ phase1' s₁M P hs1M_t rfl sIdx hdr m hshort (ks sIdx) ss0 (rsLoc1 sIdx) hM1 tblM tblL hinv0 with
          ⟨bk', sM', sL', hfsM, hfsL, hinv'⟩
        let hM' := { hM1 with book := Function.update hM1.book sIdx (some bk') }
        have hvpM'_upd : { vpM' with vS := some (.inr sIdx) } = vpM' := by cases vpM'; simp at hvSM' ⊢; exact hvSM'.symm
        have hhs' : HSync C ℓ encT idOf q l t ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM'
            (Function.update tblM sIdx sM') (Function.update tblL sIdx sL') (Function.update ssLoc1 sIdx o.1) rsLoc1 :=
          { hlf := hhs1.hlf, hsessM := hhs1.hsessM, hsess_nodup := hhs1.hsess_nodup, hsess_rem := hhs1.hsess_rem
            hsess_tH := hhs1.hsess_tH, htbl_loc := hhs1.htbl_loc, htbl_M := hhs1.htbl_M
            hcache := hhs1.hcache, hcache_tcur := hhs1.hcache_tcur
            hbook_out := fun j hj => by dsimp only [hM']; rw [Function.update_of_ne (by omega)]; exact hhs1.hbook_out j hj
            htbl_out := fun j hj => ⟨(Function.update_of_ne (by omega) _ _).trans (hhs1.htbl_out j hj).1,
              fun hp1' => (Function.update_of_ne (by omega) _ _).trans ((hhs1.htbl_out j hj).2 hp1')⟩
            hact := fun j hj => by
              by_cases hjeq : j = sIdx
              · subst hjeq; simpa [hM', Function.update_self] using hinv'
              · dsimp only [hM']; rw [Function.update_of_ne hjeq, Function.update_of_ne hjeq, Function.update_of_ne hjeq, Function.update_of_ne hjeq]
                exact hhs1.hact j hj
            hss_init := fun hlt => by rw [← hPs, Function.update_self, hvpt] at hlt; omega
            hrs_init := hhs1.hrs_init }
        have hsync' := syncDir1_record hsync P m herase1 hst1L hst1M hwin1L_f hwin1M_f htr1L hep1_oth rfl hvp vpL' vpM' (hdr, o.2) hhs'
          hhdr_ep hvpL_ep hge hlen_le hrs_keep (Or.inl hPs) hfields (by rw [hvSL', hvSM']; exact ⟨rfl, hs_lt, by simp, hPs, Or.inl hvpt⟩)
        rw [hfsM, pure_bind, pure_bind, pure_bind]; dsimp only; rw [hvpM'_upd]
        cases hp1' : phase1' with
        | false =>
          rw [show healedBy s₁M.tL (2 + Δcka) t = false from hp1'] at hsync'
          exact dir1Rel_to_phase2 (hk (some (hdr, o.2)) false _ _ _ _ _ hsync')
        | true =>
          rw [hfsL hp1', pure_bind, pure_bind, pure_bind]; dsimp only; rw [hvpM'_upd]
          rw [show healedBy s₁M.tL (2 + Δcka) t = true from hp1'] at hsync'
          exact hk (some (hdr, o.2)) true _ _ _ _ _ hsync'
      by_cases hsend : P.sendsIn (esLoc.g.epoch P + 1) = true
      · simp only [hsend, ↓reduceIte] at hep_if; rcases hep_if with ⟨hep1L, hep1M⟩
        let ep := (esLoc.g.st P).tcur + 1
        have hep_eq : esLoc.g.epoch P + 1 = ep := by dsimp only [ep]; rw [htcur_ep]
        have hs1L_epP : s₁Loc.epoch P = ep := by rw [hep1L, Function.update_self, hep_eq]
        have hs1M_epP : s₁M.epoch P = ep := by rw [hep1M, Function.update_self, ← congrFun (eraseSt_epoch hsync.heraseM) P, hep_eq]
        have hep1_other : ∀ Q, Q ≠ P → s₁Loc.epoch Q = esLoc.g.epoch Q := fun Q hQP => by rw [hep1L, Function.update_of_ne hQP]
        have hsendL : (esLoc.g.st P).id.sendsIn ((esLoc.g.st P).tcur + 1) = true := by rw [hidL, htcur_ep]; exact hsend
        have hsendM : (esM.g.st P).id.sendsIn ep = true := by dsimp only [ep]; rw [hidM, htcur_ep]; exact hsend
        have hvSend_loc : ∀ rOpt, simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) s₁Loc P (esLoc.g.st P) m none rOpt).run esLoc.h) =
            (simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).startSend s₁Loc P ep (esLoc.g.st P).γ (esLoc.g.st P).root rOpt).run esLoc.h) >>= fun u =>
              match u.1 with
              | none => pure (none, u.2)
              | some (γ', T', σ', ssv) =>
                let o := fs.send ssv.1 (ep, some T') m
                pure (some ({ esLoc.g.st P with tcur := ep, γ := γ', curCkaMsg := some T', root := σ', vS := some (o.1, ssv.2) }, ((ep, some T'), o.2)), u.2)) := fun rOpt => by
          unfold vSend; simp only [hsendL, ↓reduceIte, StateT.run_bind, simulateQ_bind]; congr 1; funext u
          rcases u with ⟨_ | ⟨γ', T', σ', ssv⟩, _⟩ <;> simp [dir1HkL, hooksLocalPrefix, ep, fs, StateT.run_pure, pure_bind, simulateQ_pure]
        have hvSend_fsm : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ) rOpt,
            (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) s₁M P (esM.g.st P) m none rOpt).run esM.h)).run (fun _ => false, tbl) =
            ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).startSend s₁M P ep (esLoc.g.st P).γ (esLoc.g.st P).root rOpt).run esM.h)).run (fun _ => false, tbl) >>= fun u =>
              match u.1.1 with
              | none => pure ((none, u.1.2), u.2)
              | some (γ', T', σ', ssv) =>
                ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsSend s₁M P ep ssv (ep, some T') m none).run u.1.2)).run u.2 >>= fun v =>
                  match v.1.1 with
                  | none => pure ((none, v.1.2), v.2)
                  | some (ssv', e_out) => pure ((some ({ esM.g.st P with tcur := ep, γ := γ', curCkaMsg := some T', root := σ', vS := some ssv' }, ((ep, some T'), e_out)), v.1.2), v.2))) := fun la tbl rOpt => by
          unfold vSend; simp only [show (esM.g.st P).tcur + 1 = ep by dsimp only [ep]; rw [← htcurP], hsendM, ↓reduceIte, ← hγP, ← hrootP, StateT.run_bind, simulateQ_bind]
          congr 1; funext u; rcases u with ⟨⟨_ | ⟨_, _, _, _⟩, _⟩, _⟩
          · simp [StateT.run_pure, simulateQ_pure]
          · simp only [pure_bind, StateT.run_bind, simulateQ_bind]; congr 1; funext v; rcases v with ⟨⟨_ | ⟨_, _⟩, _⟩, _⟩ <;> simp [StateT.run_pure, simulateQ_pure]
        suffices hcoins : ∀ coins : BitVec 256,
            Dir1Rel phase1'
              (simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) s₁Loc P (esLoc.g.st P) m none (some coins)).run esLoc.h) >>= fun w =>
                (match w.1 with
                | none => pure (none, { esLoc with h := w.2, abort := true })
                | some (st', c_out) => pure (some c_out, { g := s₁Loc.record (2 + Δcka) P st' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, c_out⟩ false, h := w.2, abort := false })) >>= fun z => kLoc z.1 z.2)
              ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) s₁M P (esM.g.st P) m none (some coins)).run esM.h)).run (fun _ => false, tblM) >>= fun w =>
                (match w.1.1 with
                | none => pure ((none, { esM with h := w.1.2, abort := true }), w.2)
                | some (st', c_out) => pure ((some c_out, { g := s₁M.record (2 + Δcka) P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩ false, h := w.1.2, abort := false }), w.2)) >>= fun z => kM z.1.1 z.1.2 z.2)
              ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) s₁M P (esM.g.st P) m none (some coins)).run esM.h)).run (fun _ => false, tblL) >>= fun w =>
                (match w.1.1 with
                | none => pure ((none, { esM with h := w.1.2, abort := true }), w.2)
                | some (st', c_out) => pure ((some c_out, { g := s₁M.record (2 + Δcka) P st' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, c_out⟩ false, h := w.1.2, abort := false }), w.2)) >>= fun z => kL z.1.1 z.1.2 z.2) by
          cases r_c with
          | some coins => exact hcoins coins
          | none =>
            have hvL_n : simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) s₁Loc P (esLoc.g.st P) m none none).run esLoc.h) =
                (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins => simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) s₁Loc P (esLoc.g.st P) m none (some coins)).run esLoc.h)) := by
              rw [hvSend_loc none, startSend_loc_none_eq, bind_assoc]; congr 1; funext coins; rw [hvSend_loc (some coins)]
            have hvM_n : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
                (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) s₁M P (esM.g.st P) m none none).run esM.h)).run (fun _ => false, tbl) =
                (($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun coins => (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) s₁M P (esM.g.st P) m none (some coins)).run esM.h)).run (fun _ => false, tbl)) := fun la tbl => by
              rw [hvSend_fsm la tbl none, startSend_fsm_none_eq, bind_assoc]; congr 1; funext coins; rw [hvSend_fsm la tbl (some coins)]
            rw [hvL_n, hvM_n false tblM, hvM_n true tblL, bind_assoc, bind_assoc, bind_assoc]
            exact dir1Rel_bind ($ᵗ (BitVec 256)) _ _ _ fun coins _ => hcoins coins
        intro coins
        rw [hvSend_loc, hvSend_fsm false tblM, hvSend_fsm true tblL, startSend_loc_some_eq, startSend_fsm_some_eq, startSend_fsm_some_eq]
        let c := cka.send (esLoc.g.st P).γ coins
        have htcur_mono : ∀ (vpL' : Dir1LocVP Pt), vpL'.tcur = ep → ∀ Q, (esLoc.g.st Q).tcur ≤ (Function.update esLoc.g.st P vpL' Q).tcur := fun vpL' hvp Q => by
          by_cases hQP : Q = P
          · subst hQP; simp [hvp, ep]
          · simp [hQP]
        by_cases hep_t : ep = t
        · have hP_send : P = Party.senderOf t := party_eq_senderOf_of_sendsIn (by rw [← hep_t, ← hep_eq]; exact hsend)
          have htcur_lt : (esLoc.g.st (Party.senderOf t)).tcur < t := by rw [← hP_send]; omega
          subst hep_t
          by_cases htH : mo.tStar = mo.tH
          · have hnilL := hhs.hsess_tH htH htcur_lt; have hnilM := hhs.hsessM.trans hnilL
            rw [rootLPrefix_regSessOf_tStar_tH_run hq_pos htH c.2.2 (esLoc.g.st P).root esLoc.h hnilL,
              rootFSMulti_regSessOptMulti_tStar_tH_run (dir1Impl C ℓ encT idOf false) htH c.2.2 (esLoc.g.st P).root esM.h _ hnilM,
              rootFSMulti_regSessOptMulti_tStar_tH_run (dir1Impl C ℓ encT idOf true) htH c.2.2 (esLoc.g.st P).root esM.h _ hnilM]
            simp only [bind_assoc, pure_bind]
            refine dir1Rel_bind ($ᵗ Pt) _ _ _ fun Ir _ => dir1Rel_bind ($ᵗ (BitVec 256)) _ _ _ fun k_draw _ => ?_
            let σ' := (prng.up (esLoc.g.st P).root Ir).1; let hdr : Header Pt := (ep, some c.2.1); let o := fs.send (fs.initSender (ks 0)) hdr m
            let hLoc1 : Dir1LocH Pt := { esLoc.h with sessions := [Ir], cache := Function.update esLoc.h.cache ep (some (c.2.1, σ', ks 0, some 0)) }
            let hM1 : Dir1MultiH Pt := { esM.h with sessions := [Ir], cache := Function.update esM.h.cache ep (some (c.2.1, σ', k_draw, some 0)) }
            let vpL' : Dir1LocVP Pt := { esLoc.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (o.1, some 0) }
            let vpM' : Dir1MultiVP Pt := { esM.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (.inr 0) }
            have hinv0 : ActiveSessInv C ℓ encT idOf phase1' (ks 0) (fs.initSender (ks 0)) (fs.initReceiver (ks 0)) ((hM1.book 0).getD {}) (tblM 0) (tblL 0) := by
              have htbl0 := hhs.htbl_out 0 (by simp [hnilL]); rw [show (hM1.book 0).getD {} = {} by simp [hM1, hhs.hbook_out 0 (by simp [hnilL])], htbl0.1]
              cases hp1' : phase1'
              · exact activeSessInv_to_phase2 C ℓ encT idOf (activeSessInv_init C ℓ encT idOf true (ks 0) (bs 0))
              · rw [htbl0.2 (hp_imp hp1')]; exact activeSessInv_init C ℓ encT idOf true (ks 0) (bs 0)
            have hhs1 : HSync C ℓ encT idOf q l ep ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM1 tblM tblL
                (Function.update ssLoc 0 (fs.initSender (ks 0))) (Function.update rsLoc 0 (fs.initReceiver (ks 0))) :=
              { hlf := fun h => hhs.hlf (hp_imp h), hsessM := rfl, hsess_nodup := List.nodup_singleton Ir
                hsess_rem := by simp [hLoc1]; have := hhs.hsess_rem; omega
                hsess_tH := fun _ hlt => by rw [← hP_send, Function.update_self] at hlt; dsimp only [vpL'] at hlt; omega
                htbl_loc := fun hne => False.elim (hne htH), htbl_M := fun hne => False.elim (hne htH)
                hcache := fun ep' => by
                  by_cases heq : ep' = ep
                  · subst heq; simp [hLoc1, hM1]
                  · dsimp only [hLoc1, hM1]; rw [Function.update_of_ne heq, Function.update_of_ne heq]
                    have hc := hhs.hcache ep'
                    cases h1 : esLoc.h.cache ep' with
                    | none =>
                      cases h2 : esM.h.cache ep' with
                      | none => trivial
                      | some _ => rw [h1, h2] at hc; exact hc
                    | some a =>
                      cases h2 : esM.h.cache ep' with
                      | none => rw [h1, h2] at hc; exact hc
                      | some b =>
                        rcases a with ⟨_, _, _, _ | _⟩ <;> rcases b with ⟨_, _, _, _ | _⟩ <;>
                          (rw [h1, h2] at hc; dsimp only at hc ⊢; first | exact hc | exact False.elim (heq hc.2.2.2.1))
                hcache_tcur := fun hlt => by rw [← hP_send, Function.update_self] at hlt; dsimp only [vpL'] at hlt; omega
                hbook_out := fun j hj => hhs.hbook_out j (by simp [hnilL])
                htbl_out := fun j hj => ⟨(hhs.htbl_out j (by simp [hnilL])).1, fun h => (hhs.htbl_out j (by simp [hnilL])).2 (hp_imp h)⟩
                hact := fun j hj => by
                  have hj0 : j = 0 := by simp [hLoc1] at hj; omega
                  subst hj0; simpa using hinv0
                hss_init := fun hlt => by rw [← hP_send, Function.update_self] at hlt; dsimp only [vpL'] at hlt; omega
                hrs_init := fun _ j hj => by
                  have hj0 : j = 0 := by simp [hLoc1] at hj; omega
                  subst hj0; simp [fs] }
            exact hfin_inr 0 hdr (fs.initSender (ks 0)) hLoc1 hM1 _ _ vpL' vpM' hs1M_epP hs1L_epP.symm hep1_other hP_send rfl
              ⟨hs1L_epP.symm, hidL⟩ (Nat.le_succ _) (by simp [hLoc1]) (by simp) (by simp [hnilL]) hhs1
              (fun _ hj => by simp [hnilL] at hj) ⟨hidP, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
          · have hlen_lt : esLoc.h.sessions.length < q := by have := hhs.hsess_rem; omega
            rw [rootLPrefix_regSessOf_tStar_ne_run htH c.2.2 (esLoc.g.st P).root esLoc.h (hhs.htbl_loc htH) hlen_lt,
              rootFSMulti_regSessOptMulti_tStar_ne_run (dir1Impl C ℓ encT idOf false) htH c.2.2 (esLoc.g.st P).root esM.h _ (by simpa only [hhs.hsessM] using hhs.htbl_M htH),
              rootFSMulti_regSessOptMulti_tStar_ne_run (dir1Impl C ℓ encT idOf true) htH c.2.2 (esLoc.g.st P).root esM.h _ (by simpa only [hhs.hsessM] using hhs.htbl_M htH),
              hhs.hsessM]
            by_cases hmem : c.2.2 ∈ esLoc.h.sessions
            · simp only [hmem, ↓reduceIte, bind_assoc, pure_bind]
              let sIdx := esLoc.h.sessions.idxOf c.2.2; have hs_lt := List.idxOf_lt_length_of_mem hmem
              let σ' := (prng.up (esLoc.g.st P).root c.2.2).1; let hdr : Header Pt := (ep, some c.2.1); let o := fs.send (fs.initSender (ks sIdx)) hdr m
              let hLoc1 : Dir1LocH Pt := { esLoc.h with cache := Function.update esLoc.h.cache ep (some (c.2.1, σ', ks sIdx, some sIdx)) }
              let hM1 : Dir1MultiH Pt := { esM.h with cache := Function.update esM.h.cache ep (some (c.2.1, σ', (esM.h.table.lookup c.2.2).getD 0, some sIdx)) }
              let vpL' : Dir1LocVP Pt := { esLoc.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (o.1, some sIdx) }
              let vpM' : Dir1MultiVP Pt := { esM.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (.inr sIdx) }
              have hhs0 := hsync_mono_phase hhs hp_imp (Nat.le_succ _) (htcur_mono vpL' rfl)
              have hhs1 : HSync C ℓ encT idOf q l ep ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM1 tblM tblL ssLoc rsLoc :=
                { hhs0 with
                  hcache := fun ep' => by
                    by_cases heq : ep' = ep
                    · subst heq; simp [hLoc1, hM1]; exact hs_lt
                    · dsimp only [hLoc1, hM1]; rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hhs0.hcache ep'
                  hcache_tcur := fun hlt => by rw [← hP_send, Function.update_self] at hlt; dsimp only [vpL'] at hlt; omega }
              exact hfin_inr sIdx hdr (fs.initSender (ks sIdx)) hLoc1 hM1 ssLoc rsLoc vpL' vpM' hs1M_epP hs1L_epP.symm hep1_other hP_send rfl
                ⟨hs1L_epP.symm, hidL⟩ (Nat.le_succ _) hs_lt (hhs.hss_init htcur_lt sIdx hs_lt).symm le_rfl hhs1
                (fun _ _ => rfl) ⟨hidP, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
            · simp only [hmem, ↓reduceIte, bind_assoc, pure_bind]
              refine dir1Rel_bind ($ᵗ (BitVec 256)) _ _ _ fun k_draw _ => ?_
              let sIdx := esLoc.h.sessions.length; let σ' := (prng.up (esLoc.g.st P).root c.2.2).1; let hdr : Header Pt := (ep, some c.2.1); let o := fs.send (fs.initSender (ks sIdx)) hdr m
              let hLoc0 : Dir1LocH Pt := { esLoc.h with table := (c.2.2, ks sIdx) :: esLoc.h.table, sessions := esLoc.h.sessions ++ [c.2.2] }
              let hM0 : Dir1MultiH Pt := { esM.h with table := (c.2.2, k_draw) :: esM.h.table, sessions := esLoc.h.sessions ++ [c.2.2] }
              let hLoc1 : Dir1LocH Pt := { hLoc0 with cache := Function.update esLoc.h.cache ep (some (c.2.1, σ', ks sIdx, some sIdx)) }
              let hM1 : Dir1MultiH Pt := { hM0 with cache := Function.update esM.h.cache ep (some (c.2.1, σ', k_draw, some sIdx)) }
              let vpL' : Dir1LocVP Pt := { esLoc.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (o.1, some sIdx) }
              let vpM' : Dir1MultiVP Pt := { esM.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (.inr sIdx) }
              have hhs0 := hsync_mono_phase (hsync_append_new hhs hp_imp htH c.2.2 hmem k_draw) id le_rfl (htcur_mono vpL' rfl)
              have hhs1 : HSync C ℓ encT idOf q l ep ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM1 tblM tblL
                  (Function.update ssLoc sIdx (fs.initSender (ks sIdx))) (Function.update rsLoc sIdx (fs.initReceiver (ks sIdx))) :=
                { hhs0 with
                  hcache := fun ep' => by
                    by_cases heq : ep' = ep
                    · subst heq; simp [hLoc1, hM1, hLoc0, sIdx]
                    · dsimp only [hLoc1, hM1]; rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hhs0.hcache ep'
                  hcache_tcur := fun hlt => by rw [← hP_send, Function.update_self] at hlt; dsimp only [vpL'] at hlt; omega }
              exact hfin_inr sIdx hdr (fs.initSender (ks sIdx)) hLoc1 hM1 _ _ vpL' vpM' hs1M_epP hs1L_epP.symm hep1_other hP_send rfl
                ⟨hs1L_epP.symm, hidL⟩ (Nat.le_succ _) (by simp [hLoc1, hLoc0, sIdx]) (by simp) (by simp [hLoc1, hLoc0]) hhs1
                (fun j hj => Function.update_of_ne (by dsimp only [sIdx]; omega) _ _) ⟨hidP, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
        · rw [rootLPrefix_regSessOf_ne_run mo ep hep_t c.2.2 (esLoc.g.st P).root esLoc.h,
            rootFSMulti_regSessOptMulti_ne_run (dir1Impl C ℓ encT idOf false) mo ep hep_t c.2.2 (esLoc.g.st P).root esM.h _,
            rootFSMulti_regSessOptMulti_ne_run (dir1Impl C ℓ encT idOf true) mo ep hep_t c.2.2 (esLoc.g.st P).root esM.h _]
          suffices hA1 : ∀ (σ' k : BitVec 256),
              let o := fs.send (fs.initSender k) (ep, some c.2.1) m
              let hLoc1 : Dir1LocH Pt := { esLoc.h with cache := Function.update esLoc.h.cache ep (some (c.2.1, σ', k, none)) }
              let hM1 : Dir1MultiH Pt := { esM.h with cache := Function.update esM.h.cache ep (some (c.2.1, σ', k, none)) }
              let vpL' : Dir1LocVP Pt := { esLoc.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (o.1, none) }
              let vpM' : Dir1MultiVP Pt := { esM.g.st P with tcur := ep, γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (.inl o.1) }
              Dir1Rel phase1'
                (kLoc (some ((ep, some c.2.1), o.2)) { g := s₁Loc.record (2 + Δcka) P vpL' ⟨⟨P, s₁Loc.epoch P, s₁Loc.idx P + 1⟩, m, ((ep, some c.2.1), o.2)⟩ false, h := hLoc1, abort := false })
                (kM (some ((ep, some c.2.1), o.2)) { g := s₁M.record (2 + Δcka) P vpM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ((ep, some c.2.1), o.2)⟩ false, h := hM1, abort := false } (fun _ => false, tblM))
                (kL (some ((ep, some c.2.1), o.2)) { g := s₁M.record (2 + Δcka) P vpM' ⟨⟨P, s₁M.epoch P, s₁M.idx P + 1⟩, m, ((ep, some c.2.1), o.2)⟩ false, h := hM1, abort := false } (fun _ => false, tblL)) by
            split_ifs
            · simp only [bind_assoc, pure_bind]; refine dir1Rel_bind ($ᵗ Pt) _ _ _ fun Ir _ => ?_
              dsimp only [dir1HkM, hooksFSMulti]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hA1 _ _
            · dsimp only [dir1HkM, hooksFSMulti]; simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hA1 _ _
          intro σ' k o hLoc1 hM1 vpL' vpM'
          have hhs0 := hsync_mono_phase hhs hp_imp (Nat.le_succ _) (htcur_mono vpL' rfl)
          have hhs1 : HSync C ℓ encT idOf q l t ks bs phase1' rem (Function.update esLoc.g.st P vpL') hLoc1 hM1 tblM tblL ssLoc rsLoc :=
            { hhs0 with
              hcache := fun ep' => by
                by_cases heq : ep' = ep
                · subst heq; simp [hLoc1, hM1, hep_t]
                · dsimp only [hLoc1, hM1]; rw [Function.update_of_ne heq, Function.update_of_ne heq]; exact hhs0.hcache ep'
              hcache_tcur := fun hlt => by dsimp only [hLoc1]; rw [Function.update_of_ne (Ne.symm hep_t)]; exact hhs0.hcache_tcur hlt }
          exact hk _ phase1' _ _ _ _ _ (syncDir1_record hsync P m herase1 hst1L hst1M hwin1L_f hwin1M_f htr1L hep1_other rfl hvp vpL' vpM' ((ep, some c.2.1), o.2) hhs1
            hs1L_epP.symm ⟨hs1L_epP.symm, hidL⟩ (Nat.le_succ _) le_rfl (fun _ _ => rfl) (Or.inr ⟨fun _ _ => rfl, by simp [vpM']⟩)
            ⟨hidP, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [vpL', vpM']))
      · have hsend_f := Bool.eq_false_iff.mpr hsend; simp only [hsend_f, Bool.false_eq_true, ↓reduceIte] at hep_if; rcases hep_if with ⟨rfl, rfl⟩
        have hsendL_f : (esLoc.g.st P).id.sendsIn ((esLoc.g.st P).tcur + 1) = false := by rw [hidL, htcur_ep]; exact hsend_f
        have hsendM_f : (esM.g.st P).id.sendsIn ((esM.g.st P).tcur + 1) = false := by rw [hidM, ← htcurP, htcur_ep]; exact hsend_f
        let hdr : Header Pt := ((esLoc.g.st P).tcur, (esLoc.g.st P).curCkaMsg)
        have hhdrM : ((esM.g.st P).tcur, (esM.g.st P).curCkaMsg) = hdr := by simp [hdr, htcurP, hcurP]
        have hkeep_rec : ∀ (vpL' : Dir1LocVP Pt) (vpM' : Dir1MultiVP Pt) (e_out : Dir1E),
            vpL'.tcur = (esLoc.g.st P).tcur → vpL'.id = P →
            (vpL'.id = vpM'.id ∧ vpL'.tcur = vpM'.tcur ∧ vpL'.γ = vpM'.γ ∧ vpL'.root = vpM'.root ∧
              vpL'.curCkaMsg = vpM'.curCkaMsg ∧ vpL'.vR = (esLoc.g.st P).vR ∧ vpM'.vR = (esM.g.st P).vR) →
            (∀ idx', vpM'.vS ≠ some (.inr idx')) →
            (match vpL'.vS, vpM'.vS with | none, none => True | some (ss, none), some (.inl ssM) => ss = ssM | _, _ => False) →
            SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem
              { g := esLoc.g.record (2 + Δcka) P vpL' ⟨⟨P, esLoc.g.epoch P, esLoc.g.idx P + 1⟩, m, (hdr, e_out)⟩ false, h := esLoc.h, abort := false }
              { g := esM.g.record (2 + Δcka) P vpM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, e_out)⟩ false, h := esM.h, abort := false }
              { g := esM.g.record (2 + Δcka) P vpM' ⟨⟨P, esM.g.epoch P, esM.g.idx P + 1⟩, m, (hdr, e_out)⟩ false, h := esM.h, abort := false } tblM tblL := by
          intro vpL' vpM' e_out htc hid hfl hno hvSm
          have hhs1 := hsync_mono_phase (stL' := Function.update esLoc.g.st P vpL') hhs hp_imp (Nat.le_succ _) (fun Q => if hQP : Q = P then by subst hQP; simp [htc] else by simp [hQP])
          exact syncDir1_record hsync P m hsync.heraseM rfl rfl hsync.hwinL hsync.hwinM rfl (fun _ _ => rfl) rfl hvp vpL' vpM' (hdr, e_out) hhs1
            htcur_ep ⟨htc.trans htcur_ep, hid⟩ (by rw [htc]) le_rfl (fun _ _ => rfl) (Or.inr ⟨fun _ _ => rfl, hno⟩) hfl (by
              cases h1 : vpL'.vS with
              | none => cases h2 : vpM'.vS with | none => trivial | some _ => rw [h1, h2] at hvSm; exact False.elim hvSm
              | some p =>
                rcases p with ⟨ss, _ | sIdx⟩ <;> cases h2 : vpM'.vS with
                | none => rw [h1, h2] at hvSm; exact False.elim hvSm
                | some x => rcases x with _ | _ <;> (rw [h1, h2] at hvSm; first | exact hvSm | exact False.elim hvSm))
        cases hvSL : (esLoc.g.st P).vS with
        | none =>
          have hvSM : (esM.g.st P).vS = none := by
            unfold MatchVS at hvSP
            cases hm : (esM.g.st P).vS with
            | none => rfl
            | some _ => rw [hvSL, hm] at hvSP; exact False.elim hvSP
          have hvL : simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) esLoc.g P (esLoc.g.st P) m none r_c).run esLoc.h) = pure (some (esLoc.g.st P, (hdr, default)), esLoc.h) := by
            unfold vSend; simp [hsendL_f, hvSL, hdr, StateT.run_pure, simulateQ_pure]
          have hvM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
              (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) esM.g P (esM.g.st P) m none r_c).run esM.h)).run (fun _ => false, tbl) = pure ((some (esM.g.st P, (hdr, default)), esM.h), (fun _ => false, tbl)) := fun la tbl => by
            unfold vSend; simp [hsendM_f, hvSM, hhdrM, StateT.run_pure, simulateQ_pure]
          rw [hvL, hvM false tblM, hvM true tblL]; simp only [pure_bind]
          exact hk _ phase1' _ _ _ _ _ (hkeep_rec (esLoc.g.st P) (esM.g.st P) default rfl hidL ⟨hidP, htcurP, hγP, hrootP, hcurP, rfl, rfl⟩ (by simp [hvSM]) (by simp [hvSL, hvSM]))
        | some pS =>
          rcases pS with ⟨ss, _ | sIdx⟩
          · have hvSM : (esM.g.st P).vS = some (.inl ss) := by
              unfold MatchVS at hvSP; cases hm : (esM.g.st P).vS with
              | none => rw [hvSL, hm] at hvSP; exact False.elim hvSP
              | some x =>
                rcases x with _ | _
                · rw [hvSL, hm] at hvSP; exact congrArg (some ∘ Sum.inl) hvSP.symm
                · rw [hvSL, hm] at hvSP; exact False.elim hvSP
            let o := fs.send ss hdr m
            let vpL' : Dir1LocVP Pt := { esLoc.g.st P with vS := some (o.1, none) }
            let vpM' : Dir1MultiVP Pt := { esM.g.st P with vS := some (.inl o.1) }
            have hvL : simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) esLoc.g P (esLoc.g.st P) m none r_c).run esLoc.h) = pure (some (vpL', (hdr, o.2)), esLoc.h) := by
              unfold vSend; simp [hsendL_f, hvSL, dir1HkL, hooksLocalPrefix, hdr, o, fs, vpL', StateT.run_pure, pure_bind, simulateQ_pure]
            have hvM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
                (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) esM.g P (esM.g.st P) m none r_c).run esM.h)).run (fun _ => false, tbl) = pure ((some (vpM', (hdr, o.2)), esM.h), (fun _ => false, tbl)) := fun la tbl => by
              unfold vSend; dsimp only [dir1HkM, hooksFSMulti]; simp [hsendM_f, hvSM, hhdrM, o, fs, vpM', StateT.run_pure, pure_bind, simulateQ_pure]
            rw [hvL, hvM false tblM, hvM true tblL]; simp only [pure_bind]
            exact hk _ phase1' _ _ _ _ _ (hkeep_rec vpL' vpM' o.2 rfl hidL ⟨hidP, htcurP, hγP, hrootP, hcurP, rfl, rfl⟩ (by simp [vpM']) (by simp [vpL', vpM']))
          · unfold MatchVS at hvSP
            have ⟨hvSM, hs_lt, hss_eq, hP_send, htcur_or⟩ : (esM.g.st P).vS = some (.inr sIdx) ∧ sIdx < esLoc.h.sessions.length ∧
                ss = ssLoc sIdx ∧ P = Party.senderOf t ∧ ((esLoc.g.st P).tcur = t ∨ (esLoc.g.st P).tcur = t + 1) := by
              cases hm : (esM.g.st P).vS with
              | none => rw [hvSL, hm] at hvSP; exact False.elim hvSP
              | some x => rcases x with _ | _ <;> (rw [hvSL, hm] at hvSP; try exact False.elim hvSP)
                          exact ⟨by rw [hvSP.1], hvSP.2.1, hvSP.2.2.1, hvSP.2.2.2.1, hvSP.2.2.2.2.1⟩
            have htcur_eq_t : (esLoc.g.st P).tcur = t := htcur_or.elim id fun h => by
              have hs2 := party_senderOf_sendsIn_add_two t; rw [← htcur_ep, h, hP_send] at hsend_f; rw [hsend_f] at hs2; cases hs2
            have hepochM_t : esM.g.epoch P = t := by rw [← congrFun (eraseSt_epoch hsync.heraseM) P, ← htcur_ep, htcur_eq_t]
            let o := fs.send (ssLoc sIdx) hdr m
            let vpL' := { esLoc.g.st P with vS := some (o.1, some sIdx) }
            let vpM' : Dir1MultiVP Pt := { esM.g.st P with vS := some (.inr sIdx) }
            have hvL : simulateQ lImpl ((vSend (dir1HkL C ℓ Dh encPt encT idOf q l t ks) esLoc.g P (esLoc.g.st P) m none r_c).run esLoc.h) = pure (some (vpL', (hdr, o.2)), esLoc.h) := by
              unfold vSend; simp [hsendL_f, hvSL, hss_eq, dir1HkL, hooksLocalPrefix, hdr, o, fs, vpL', StateT.run_pure, pure_bind, simulateQ_pure]
            have hvM : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
                (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) ((vSend (dir1HkM C ℓ Dh encPt encT idOf Δcka l t la) esM.g P (esM.g.st P) m none r_c).run esM.h)).run (fun _ => false, tbl) =
                ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsSend esM.g P t (.inr sIdx) hdr m none).run esM.h)).run (fun _ => false, tbl) >>= fun v =>
                  match v.1.1 with
                  | none => pure ((none, v.1.2), v.2)
                  | some (ssv', e_out) => pure ((some ({ esM.g.st P with vS := some ssv' }, (hdr, e_out)), v.1.2), v.2)) := fun la tbl => by
              unfold vSend; have htcurM_t : (esM.g.st P).tcur = t := htcurP.symm.trans htcur_eq_t
              have hsendM_f' : (esM.g.st P).id.sendsIn (t + 1) = false := by simpa [htcurM_t] using hsendM_f
              have hhdr_eq : (t, (esM.g.st P).curCkaMsg) = hdr := by rw [← htcurM_t, hhdrM]
              simp only [htcurM_t, hsendM_f', Bool.false_eq_true, ↓reduceIte, hvSM, hhdr_eq, StateT.run_bind, simulateQ_bind, pure_bind]
              congr 1; funext v; rcases v with ⟨⟨_ | ⟨_, _⟩, _⟩, _⟩ <;> simp [StateT.run_pure, simulateQ_pure]
            rw [hvL, hvM false tblM, hvM true tblL]; simp only [bind_assoc, pure_bind]
            have hhs1 := hsync_mono_phase (stL' := Function.update esLoc.g.st P vpL') hhs hp_imp (Nat.le_succ _) (fun Q => if hQP : Q = P then by subst hQP; simp [vpL'] else by simp [hQP])
            exact hfin_inr sIdx hdr (ssLoc sIdx) esLoc.h esM.h ssLoc rsLoc vpL' vpM' hepochM_t htcur_ep (fun _ _ => rfl) hP_send htcur_eq_t
              ⟨htcur_ep, hidL⟩ le_rfl hs_lt rfl le_rfl hhs1 (fun _ _ => rfl) ⟨hidP, htcurP, hγP, hrootP, hcurP, rfl, rfl⟩ rfl rfl

/-! #### Receive CPS & `deliverE` / `injectE` / `deliverForgeE` Step Lemmas -/

private theorem fsRecv_inr_vRecv_tail_cps (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    {ssLoc ssLoc1 : ℕ → Dir1SS} {rsLoc rsLoc1 : ℕ → Dir1RS}
    (hvp : VPSync t esLoc.h.sessions.length ssLoc rsLoc esLoc.g.st esM.g.st)
    (P : Party) (hsend_f : P.sendsIn t = false) (ht_le : t ≤ (esLoc.g.st P).tcur + 1)
    (Topt : Option Pt) (e : Dir1E) (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E)))
    (vpBaseL : Dir1LocVP Pt) (vpBaseM : Dir1MultiVP Pt)
    (hvpBase_ep : vpBaseL.tcur = max (esLoc.g.st P).tcur t ∧ vpBaseL.id = P)
    (hvpBase_fields : vpBaseL.id = vpBaseM.id ∧ vpBaseL.tcur = vpBaseM.tcur ∧ vpBaseL.γ = vpBaseM.γ ∧
      vpBaseL.root = vpBaseM.root ∧ vpBaseL.curCkaMsg = vpBaseM.curCkaMsg ∧
      vpBaseL.vS = (esLoc.g.st P).vS ∧ vpBaseM.vS = (esM.g.st P).vS)
    (sIdx : ℕ) (rs0 : Dir1RS) (hLoc1 : Dir1LocH Pt) (hM1 : Dir1MultiH Pt)
    (hs_lt : sIdx < hLoc1.sessions.length) (hrs0 : rs0 = rsLoc1 sIdx)
    (hlen_le1 : esLoc.h.sessions.length ≤ hLoc1.sessions.length)
    (hhs1 : HSync C ℓ encT idOf q l t ks bs phase1 rem esLoc.g.st hLoc1 hM1 tblM tblL ssLoc1 rsLoc1)
    (hss_keep1 : ∀ j, j < esLoc.h.sessions.length → ssLoc1 j = ssLoc j)
    (hrs_keep1 : ∀ j, j < esLoc.h.sessions.length → rsLoc1 j = rsLoc j)
    (fLoc : _ → ProbComp Bool) (fM fL : (_ × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) → ProbComp Bool)
    (habort_lf : phase1 = true → ∀ hM' tblL', hM'.lfWin = true → 𝒟[fL ((none, { esM with h := hM' }), (fun _ => false, tblL'))] {true} = 1)
    (hrej : ∀ hLoc' hM' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL' →
      Dir1Rel phase1 (fLoc (some none, { esLoc with h := hLoc' })) (fM ((some none, { esM with h := hM' }), (fun _ => false, tblM'))) (fL ((some none, { esM with h := hM' }), (fun _ => false, tblL'))))
    (hacc : ∀ vpL' vpM' i' m' hLoc' hM' tblM' tblL',
      (∀ pos : Pos, pos.epoch = t → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
        { g := esLoc.g.accept P vpL' pos, h := hLoc', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } tblM' tblL') →
      Dir1Rel phase1 (fLoc (some (some (vpL', t, i', m')), { esLoc with h := hLoc' }))
        (fM ((some (some (vpM', t, i', m')), { esM with h := hM' }), (fun _ => false, tblM')))
        (fL ((some (some (vpM', t, i', m')), { esM with h := hM' }), (fun _ => false, tblL')))) :
    Dir1Rel phase1
      ((simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P t (rs0, some sIdx) (t, Topt) e rec?).run hLoc1) >>= fun q0 =>
        match q0.1 with
        | none => pure (none, { esLoc with h := q0.2 })
        | some none => pure (some none, { esLoc with h := q0.2 })
        | some (some (v', i', m')) => pure (some (some ({ vpBaseL with vR := Function.update (esLoc.g.st P).vR t (some v') }, t, i', m')), { esLoc with h := q0.2 })) >>= fLoc)
      (((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv esM.g P t (.inr sIdx) (t, Topt) e rec?).run hM1)).run (fun _ => false, tblM) >>= fun q0 =>
        match q0.1.1 with
        | none => pure ((none, { esM with h := q0.1.2 }), q0.2)
        | some none => pure ((some none, { esM with h := q0.1.2 }), q0.2)
        | some (some (v', i', m')) => pure ((some (some ({ vpBaseM with vR := Function.update (esM.g.st P).vR t (some v') }, t, i', m')), { esM with h := q0.1.2 }), q0.2)) >>= fM)
      (((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv esM.g P t (.inr sIdx) (t, Topt) e rec?).run hM1)).run (fun _ => false, tblL) >>= fun q0 =>
        match q0.1.1 with
        | none => pure ((none, { esM with h := q0.1.2 }), q0.2)
        | some none => pure ((some none, { esM with h := q0.1.2 }), q0.2)
        | some (some (v', i', m')) => pure ((some (some ({ vpBaseM with vR := Function.update (esM.g.st P).vR t (some v') }, t, i', m')), { esM with h := q0.1.2 }), q0.2)) >>= fL) := by
  have hP_recv : P = Party.receiverOf t := party_eq_receiverOf_of_not_sendsIn hsend_f
  have hP_ne_send : P ≠ Party.senderOf t := fun heq => by rw [heq, party_senderOf_sendsIn] at hsend_f; cases hsend_f
  have hinv0 : ActiveSessInv C ℓ encT idOf phase1 (ks sIdx) (ssLoc1 sIdx) rs0 ((hM1.book sIdx).getD {}) (tblM sIdx) (tblL sIdx) := hrs0 ▸ hhs1.hact sIdx hs_lt
  rcases fsRecv_dir1_inr (Dh := Dh) (encPt := encPt) (Δcka := Δcka) (l := l) (t := t) hD hrt hℓ phase1 esM.g P hsync.hhealed sIdx (t, Topt) e rec? (ks sIdx) (ssLoc1 sIdx) rs0 hM1 tblM tblL hinv0 with
    ⟨hp1, sL', hfsL⟩ | ⟨hM', tblM', tblL', hsess_eq, hcache_eq, htbl_eq, hlf_eq, hother, hres⟩
  · subst hp1; apply leAdd_of_la_one; rw [bind_assoc, hfsL]; simp only [pure_bind]
    exact habort_lf rfl { hM1 with lfWin := true } (Function.update tblL sIdx sL') rfl
  · cases hrcv : (dir1Fs C ℓ encT idOf).receive rs0 (t, Topt) e with
    | none =>
      rw [hrcv] at hres; rcases hres with ⟨hfsM, hfsL, hinv'⟩
      have hloc_run : simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P t (rs0, some sIdx) (t, Topt) e rec?).run hLoc1) = pure (some none, hLoc1) := by
        dsimp only [dir1HkL, hooksLocalPrefix]; simp [hrcv, StateT.run_pure, simulateQ_pure]
      have hhs_rej : HSync C ℓ encT idOf q l t ks bs phase1 rem esLoc.g.st hLoc1 hM' tblM' tblL' ssLoc1 rsLoc1 :=
        { hlf := fun hp1 => hlf_eq.trans (hhs1.hlf hp1), hsessM := hsess_eq.trans hhs1.hsessM
          hsess_nodup := hhs1.hsess_nodup, hsess_rem := hhs1.hsess_rem, hsess_tH := hhs1.hsess_tH
          htbl_loc := hhs1.htbl_loc, htbl_M := fun hne Ik => by rw [htbl_eq]; exact hhs1.htbl_M hne Ik
          hcache := cacheSync_mono hhs1.hcache rfl hcache_eq le_rfl, hcache_tcur := hhs1.hcache_tcur
          hbook_out := fun j hj => by rw [(hother j (by omega)).1]; exact hhs1.hbook_out j hj
          htbl_out := fun j hj => ⟨(hother j (by omega)).2.1.trans (hhs1.htbl_out j hj).1, fun hp1 => ((hother j (by omega)).2.2 hp1).trans ((hhs1.htbl_out j hj).2 hp1)⟩
          hact := fun j hj => by
            by_cases hjeq : j = sIdx; · subst hjeq; rw [← hrs0]; exact hinv'
            · rw [(hother j hjeq).1, (hother j hjeq).2.1]
              exact activeSessInv_mono_phase C ℓ encT idOf id (fun hp1 => (hother j hjeq).2.2 hp1) (hhs1.hact j hj)
          hss_init := hhs1.hss_init, hrs_init := hhs1.hrs_init }
      rw [bind_assoc, hloc_run, bind_assoc, hfsM]; simp only [pure_bind]
      refine dir1Rel_mono_phase id (fun hp1 => by rw [bind_assoc, hfsL hp1]; simp only [pure_bind])
        (hrej hLoc1 hM' tblM' tblL' (syncDir1_unchanged_g hsync hvp hhs_rej hlen_le1 hss_keep1 hrs_keep1))
    | some trio =>
      rcases trio with ⟨rs', i', m'⟩; rw [hrcv] at hres; rcases hres with ⟨hfsM, hfsL, hinv'⟩
      let hLoc' := { hLoc1 with lastIdx := some sIdx }
      let vpL' := { vpBaseL with vR := Function.update (esLoc.g.st P).vR t (some (rs', some sIdx)) }
      let vpM' := { vpBaseM with vR := Function.update (esM.g.st P).vR t (some (.inr sIdx)) }
      have hloc_run : simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P t (rs0, some sIdx) (t, Topt) e rec?).run hLoc1) =
          pure (some (some ((rs', some sIdx), i', m')), hLoc') := by
        dsimp only [dir1HkL, hooksLocalPrefix]; simp [hrcv, hLoc', StateT.run_modify, simulateQ_pure]
      have ht_le_vpL : t ≤ vpL'.tcur := by rw [hvpBase_ep.1]; exact Nat.le_max_right _ _
      have hsender_tcur : (Function.update esLoc.g.st P vpL' (Party.senderOf t)).tcur = (esLoc.g.st (Party.senderOf t)).tcur := by
        rw [Function.update_of_ne hP_ne_send.symm]
      have hhs_acc : HSync C ℓ encT idOf q l t ks bs phase1 rem (Function.update esLoc.g.st P vpL') hLoc' hM' tblM' tblL' ssLoc1 (Function.update rsLoc1 sIdx rs') :=
        { hlf := fun hp1 => hlf_eq.trans (hhs1.hlf hp1), hsessM := hsess_eq.trans hhs1.hsessM
          hsess_nodup := hhs1.hsess_nodup, hsess_rem := hhs1.hsess_rem
          hsess_tH := fun heq hlt => hhs1.hsess_tH heq (by rwa [hsender_tcur] at hlt)
          htbl_loc := hhs1.htbl_loc, htbl_M := fun hne Ik => by rw [htbl_eq]; exact hhs1.htbl_M hne Ik
          hcache := cacheSync_mono hhs1.hcache rfl hcache_eq le_rfl
          hcache_tcur := fun hlt => hhs1.hcache_tcur (by rwa [hsender_tcur] at hlt)
          hbook_out := fun j hj => by rw [(hother j (by dsimp only [hLoc'] at hj; omega)).1]; exact hhs1.hbook_out j hj
          htbl_out := fun j hj => ⟨(hother j (by dsimp only [hLoc'] at hj; omega)).2.1.trans (hhs1.htbl_out j hj).1,
            fun hp1 => ((hother j (by dsimp only [hLoc'] at hj; omega)).2.2 hp1).trans ((hhs1.htbl_out j hj).2 hp1)⟩
          hact := fun j hj => by
            by_cases hjeq : j = sIdx; · subst hjeq; simpa [Function.update_self] using hinv'
            · rw [Function.update_of_ne hjeq, (hother j hjeq).1, (hother j hjeq).2.1]
              exact activeSessInv_mono_phase C ℓ encT idOf id (fun hp1 => (hother j hjeq).2.2 hp1) (hhs1.hact j hj)
          hss_init := fun hlt => hhs1.hss_init (by rwa [hsender_tcur] at hlt)
          hrs_init := fun hlt => by rw [← hP_recv, Function.update_self] at hlt; exact False.elim (Nat.not_lt.mpr ht_le_vpL hlt) }
      rw [bind_assoc, hloc_run, bind_assoc, hfsM]; simp only [pure_bind]
      refine dir1Rel_mono_phase id (fun hp1 => by rw [bind_assoc, hfsL hp1]; simp only [pure_bind]; rfl)
        (hacc vpL' vpM' i' m' hLoc' hM' tblM' tblL' fun pos hpos_ep =>
          syncDir1_accept hsync P t pos hpos_ep hsend_f ht_le hvp vpL' vpM' (rs', some sIdx) (.inr sIdx) hhs_acc
            hvpBase_ep hlen_le1 hss_keep1 (fun hne => False.elim (hne rfl))
            ⟨hvpBase_fields.1, hvpBase_fields.2.1, hvpBase_fields.2.2.1, hvpBase_fields.2.2.2.1,
              hvpBase_fields.2.2.2.2.1, hvpBase_fields.2.2.2.2.2.1, hvpBase_fields.2.2.2.2.2.2, rfl, rfl⟩
            ⟨rfl, rfl, hs_lt, (Function.update_self sIdx rs' rsLoc1).symm, hP_recv, ht_le_vpL⟩)

private theorem fsRecv_inl_vRecv_tail_cps {phase1 : Bool} {rem : ℕ}
    {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (ep : ℕ) (hne_t : ep ≠ t) (hsend_f : P.sendsIn ep = false) (hep_le : ep ≤ (esLoc.g.st P).tcur + 1)
    (Topt : Option Pt) (e : Dir1E) (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E))) (rs0 : Dir1RS)
    (vpBaseL : Dir1LocVP Pt) (vpBaseM : Dir1MultiVP Pt)
    (hvpBase_ep : vpBaseL.tcur = max (esLoc.g.st P).tcur ep ∧ vpBaseL.id = P)
    (hvpBase_fields : vpBaseL.id = vpBaseM.id ∧ vpBaseL.tcur = vpBaseM.tcur ∧ vpBaseL.γ = vpBaseM.γ ∧
      vpBaseL.root = vpBaseM.root ∧ vpBaseL.curCkaMsg = vpBaseM.curCkaMsg ∧
      vpBaseL.vS = (esLoc.g.st P).vS ∧ vpBaseM.vS = (esM.g.st P).vS)
    (fLoc : _ → ProbComp Bool) (fM fL : (_ × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) → ProbComp Bool)
    (hrej : ∀ hLoc' hM' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL' →
      Dir1Rel phase1 (fLoc (some none, { esLoc with h := hLoc' })) (fM ((some none, { esM with h := hM' }), (fun _ => false, tblM'))) (fL ((some none, { esM with h := hM' }), (fun _ => false, tblL'))))
    (hacc : ∀ vpL' vpM' i' m' hLoc' hM' tblM' tblL',
      (∀ pos : Pos, pos.epoch = ep → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
        { g := esLoc.g.accept P vpL' pos, h := hLoc', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } tblM' tblL') →
      (ep ≠ t → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL') →
      Dir1Rel phase1 (fLoc (some (some (vpL', ep, i', m')), { esLoc with h := hLoc' }))
        (fM ((some (some (vpM', ep, i', m')), { esM with h := hM' }), (fun _ => false, tblM')))
        (fL ((some (some (vpM', ep, i', m')), { esM with h := hM' }), (fun _ => false, tblL')))) :
    Dir1Rel phase1
      ((simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P ep (rs0, none) (ep, Topt) e rec?).run esLoc.h) >>= fun q0 =>
        match q0.1 with
        | none => pure (none, { esLoc with h := q0.2 })
        | some none => pure (some none, { esLoc with h := q0.2 })
        | some (some (v', i', m')) => pure (some (some ({ vpBaseL with vR := Function.update (esLoc.g.st P).vR ep (some v') }, ep, i', m')), { esLoc with h := q0.2 })) >>= fLoc)
      (((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t false).fsRecv esM.g P ep (.inl rs0) (ep, Topt) e rec?).run esM.h)).run (fun _ => false, tblM) >>= fun q0 =>
        match q0.1.1 with
        | none => pure ((none, { esM with h := q0.1.2 }), q0.2)
        | some none => pure ((some none, { esM with h := q0.1.2 }), q0.2)
        | some (some (v', i', m')) => pure ((some (some ({ vpBaseM with vR := Function.update (esM.g.st P).vR ep (some v') }, ep, i', m')), { esM with h := q0.1.2 }), q0.2)) >>= fM)
      (((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t true).fsRecv esM.g P ep (.inl rs0) (ep, Topt) e rec?).run esM.h)).run (fun _ => false, tblL) >>= fun q0 =>
        match q0.1.1 with
        | none => pure ((none, { esM with h := q0.1.2 }), q0.2)
        | some none => pure ((some none, { esM with h := q0.1.2 }), q0.2)
        | some (some (v', i', m')) => pure ((some (some ({ vpBaseM with vR := Function.update (esM.g.st P).vR ep (some v') }, ep, i', m')), { esM with h := q0.1.2 }), q0.2)) >>= fL) := by
  rcases hsync.hstates with ⟨ssLoc, rsLoc, hhs, hvp⟩
  cases hrcv : (dir1Fs C ℓ encT idOf).receive rs0 (ep, Topt) e with
  | none =>
    have hloc : simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P ep (rs0, none) (ep, Topt) e rec?).run esLoc.h) = pure (some none, esLoc.h) := by
      dsimp only [dir1HkL, hooksLocalPrefix]; simp [hrcv, StateT.run_pure, simulateQ_pure]
    have hfsm : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv esM.g P ep (.inl rs0) (ep, Topt) e rec?).run esM.h)).run (fun _ => false, tbl) = pure ((some none, esM.h), (fun _ => false, tbl)) := fun la tbl => by
      dsimp only [dir1HkM, hooksFSMulti]; simp [hrcv, StateT.run_pure, simulateQ_pure]
    rw [bind_assoc, hloc, bind_assoc, hfsm false tblM, bind_assoc, hfsm true tblL]; simp only [pure_bind]
    exact hrej esLoc.h esM.h tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  | some trio =>
    rcases trio with ⟨rs', i', m'⟩
    let hLoc' := { esLoc.h with lastIdx := none }
    let vpL' := { vpBaseL with vR := Function.update (esLoc.g.st P).vR ep (some (rs', none)) }
    let vpM' := { vpBaseM with vR := Function.update (esM.g.st P).vR ep (some (.inl rs')) }
    have hloc : simulateQ lImpl (((dir1HkL C ℓ Dh encPt encT idOf q l t ks).fsRecv esLoc.g P ep (rs0, none) (ep, Topt) e rec?).run esLoc.h) = pure (some (some ((rs', none), i', m')), hLoc') := by
      dsimp only [dir1HkL, hooksLocalPrefix]; simp [hrcv, hLoc', StateT.run_modify, simulateQ_pure]
    have hfsm : ∀ (la : Bool) (tbl : ℕ → SessHSt Pt ℓ),
        (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf la)) (((dir1HkM C ℓ Dh encPt encT idOf Δcka l t la).fsRecv esM.g P ep (.inl rs0) (ep, Topt) e rec?).run esM.h)).run (fun _ => false, tbl) = pure ((some (some (.inl rs', i', m')), esM.h), (fun _ => false, tbl)) := fun la tbl => by
      dsimp only [dir1HkM, hooksFSMulti]; simp [hrcv, StateT.run_pure, simulateQ_pure]
    have htcur_mono : ∀ Q, (esLoc.g.st Q).tcur ≤ (Function.update esLoc.g.st P vpL' Q).tcur := fun Q =>
      if hQP : Q = P then by subst hQP; simp [vpL', hvpBase_ep.1] else by simp [hQP]
    have hhs' : HSync C ℓ encT idOf q l t ks bs phase1 rem (Function.update esLoc.g.st P vpL') hLoc' esM.h tblM tblL ssLoc rsLoc :=
      { hsync_mono_phase hhs id (Nat.le_succ _) htcur_mono with }
    rw [bind_assoc, hloc, bind_assoc, hfsm false tblM, bind_assoc, hfsm true tblL]; simp only [pure_bind]
    exact hacc vpL' vpM' i' m' hLoc' esM.h tblM tblL
      (fun pos hpos_ep => syncDir1_accept hsync P ep pos hpos_ep hsend_f hep_le hvp vpL' vpM' (rs', none) (.inl rs') hhs'
        hvpBase_ep le_rfl (fun _ _ => rfl) (fun _ _ _ => rfl)
        ⟨hvpBase_fields.1, hvpBase_fields.2.1, hvpBase_fields.2.2.1, hvpBase_fields.2.2.2.1,
          hvpBase_fields.2.2.2.2.1, hvpBase_fields.2.2.2.2.2.1, hvpBase_fields.2.2.2.2.2.2, rfl, rfl⟩ ⟨rfl, hne_t⟩)
      (fun _ => syncDir1_lastIdx_rem none hsync)

private theorem vRecv_dir1_cps (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (c : Header Pt × Dir1E) (rec? : Option (Record (Dir1M ℓ) (Header Pt × Dir1E)))
    (fLoc : _ → ProbComp Bool) (fM fL : (_ × ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ))) → ProbComp Bool)
    (habort_loc : ∀ hLoc', 𝒟[fLoc (none, { esLoc with h := hLoc' })] {true} = 0)
    (habort_lf : phase1 = true → ∀ hM' tblL', hM'.lfWin = true → 𝒟[fL ((none, { esM with h := hM' }), (fun _ => false, tblL'))] {true} = 1)
    (hrej : ∀ hLoc' hM' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL' →
      Dir1Rel phase1 (fLoc (some none, { esLoc with h := hLoc' })) (fM ((some none, { esM with h := hM' }), (fun _ => false, tblM'))) (fL ((some none, { esM with h := hM' }), (fun _ => false, tblL'))))
    (hacc : ∀ vpL' vpM' i' m' hLoc' hM' tblM' tblL',
      (∀ pos : Pos, pos.epoch = c.1.1 → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
        { g := esLoc.g.accept P vpL' pos, h := hLoc', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } { g := esM.g.accept P vpM' pos, h := hM', abort := false } tblM' tblL') →
      (c.1.1 ≠ t → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL') →
      Dir1Rel phase1 (fLoc (some (some (vpL', c.1.1, i', m')), { esLoc with h := hLoc' }))
        (fM ((some (some (vpM', c.1.1, i', m')), { esM with h := hM' }), (fun _ => false, tblM')))
        (fL ((some (some (vpM', c.1.1, i', m')), { esM with h := hM' }), (fun _ => false, tblL')))) :
    Dir1Rel phase1
      (simulateQ lImpl ((liftH (vRecv (dir1HkL C ℓ Dh encPt encT idOf q l t ks) esLoc.g P (esLoc.g.st P) c rec?)).run esLoc) >>= fLoc)
      ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((liftH (vRecv (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) esM.g P (esM.g.st P) c rec?)).run esM)).run (fun _ => false, tblM) >>= fM)
      ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) ((liftH (vRecv (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) esM.g P (esM.g.st P) c rec?)).run esM)).run (fun _ => false, tblL) >>= fL) := by
  have hsync_rem := syncDir1_lastIdx_rem esLoc.h.lastIdx hsync
  rcases hsync.hstates with ⟨ssLoc, rsLoc, hhs, hvp⟩
  rcases hvp P with ⟨hid_eq, htcur_eq, hγ_eq, hroot_eq, hcka_eq, hvS_P, hvR_P⟩
  have hidL : (esLoc.g.st P).id = P := (hsync.hep_st P).2
  cases hgL : ((esLoc.g.st P).id.sendsIn c.1.1 || decide ((esLoc.g.st P).tcur + 1 < c.1.1)) with
  | true =>
    have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = true := by rw [← hid_eq, ← htcur_eq]; exact hgL
    rw [vRecv_guard_true_loc_eq _ _ _ _ _ _ hgL, vRecv_guard_true_fsm_eq _ _ _ _ _ _ _ _ _ hgM, vRecv_guard_true_fsm_eq _ _ _ _ _ _ _ _ _ hgM]
    simp only [pure_bind]; exact hrej esLoc.h esM.h tblM tblL hsync_rem
  | false =>
    have hgM : ((esM.g.st P).id.sendsIn c.1.1 || decide ((esM.g.st P).tcur + 1 < c.1.1)) = false := by rw [← hid_eq, ← htcur_eq]; exact hgL
    have hsend_f : P.sendsIn c.1.1 = false := by rw [← hidL]; exact (Bool.or_eq_false_iff.mp hgL).1
    have hep_le : c.1.1 ≤ (esLoc.g.st P).tcur + 1 := Nat.le_of_not_lt (decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hgL).2)
    by_cases hsuccL : c.1.1 = (esLoc.g.st P).tcur + 1
    · have hsuccM : c.1.1 = (esM.g.st P).tcur + 1 := by rw [← htcur_eq]; exact hsuccL
      rcases c with ⟨⟨ep, _ | Tn⟩, e⟩
      · dsimp only at hgL hgM hsend_f hep_le hsuccL hsuccM hacc ⊢
        rw [vRecv_succ_none_loc_eq _ _ _ _ _ _ _ hgL hsuccL, vRecv_succ_none_fsm_eq _ _ _ _ _ _ _ _ _ _ hgM hsuccM, vRecv_succ_none_fsm_eq _ _ _ _ _ _ _ _ _ _ hgM hsuccM]
        simp only [pure_bind]; exact hrej esLoc.h esM.h tblM tblL hsync_rem
      · dsimp only at hgL hgM hsend_f hep_le hsuccL hsuccM hacc ⊢
        rw [vRecv_succ_some_loc_eq _ _ _ _ _ _ _ _ hgL hsuccL, vRecv_succ_some_fsm_eq _ _ _ _ _ _ _ _ _ _ _ hgM hsuccM, vRecv_succ_some_fsm_eq _ _ _ _ _ _ _ _ _ _ _ hgM hsuccM]
        have hc_rel := hhs.hcache ep
        by_cases hhit : ∃ σc kL idxL?, esLoc.h.cache ep = some (Tn, σc, kL, idxL?)
        · rcases hhit with ⟨σc, kL, idxL?, hcL⟩
          rcases hcM : esM.h.cache ep with _ | ⟨TcM, σM, kM, idxM?⟩
          · rw [hcL, hcM] at hc_rel; exact False.elim hc_rel
          · rw [hcL, hcM] at hc_rel; rcases hc_rel with ⟨rfl, rfl, rfl, hrest⟩
            rw [bind_assoc, startRecv_hit_loc_eq _ _ _ _ _ _ _ _ _ _ _ hcL rfl,
              bind_assoc, startRecv_hit_fsm_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcM rfl,
              bind_assoc, startRecv_hit_fsm_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcM rfl]
            simp only [pure_bind, ← hγ_eq]
            rcases idxL? with _ | sIdx
            · rcases hrest with ⟨rfl, hne_t⟩; dsimp only
              exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                (fsRecv_inl_vRecv_tail_cps hsync P ep hne_t hsend_f hep_le (some Tn) e rec? ((dir1Fs C ℓ encT idOf).initReceiver kL)
                  { esLoc.g.st P with tcur := ep, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tn).1, root := σc }
                  { esM.g.st P with tcur := ep, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tn).1, root := σc }
                  ⟨by dsimp only; omega, hidL⟩ ⟨hid_eq, rfl, rfl, rfl, hcka_eq, rfl, rfl⟩ fLoc fM fL hrej hacc)
            · rcases hrest with ⟨rfl, hs_lt, hk_eq⟩; dsimp only
              have hlt_recv : (esLoc.g.st (Party.receiverOf ep)).tcur < ep := by rw [← party_eq_receiverOf_of_not_sendsIn hsend_f]; omega
              exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                (fsRecv_inr_vRecv_tail_cps hD hrt hℓ hsync hvp P hsend_f hep_le (some Tn) e rec?
                  { esLoc.g.st P with tcur := ep, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tn).1, root := σc }
                  { esM.g.st P with tcur := ep, γ := ((dhScheme Dh).receive (esLoc.g.st P).γ Tn).1, root := σc }
                  ⟨by dsimp only; omega, hidL⟩ ⟨hid_eq, rfl, rfl, rfl, hcka_eq, rfl, rfl⟩ sIdx ((dir1Fs C ℓ encT idOf).initReceiver kL)
                  esLoc.h esM.h hs_lt (by rw [hk_eq, hhs.hrs_init hlt_recv sIdx hs_lt]) le_rfl (hsync_mono_phase hhs id (Nat.le_succ _) (fun _ => le_rfl))
                  (fun _ _ => rfl) (fun _ _ => rfl) fLoc fM fL habort_lf hrej
                  (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom => hacc vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom (fun hne => False.elim (hne rfl))))
        · have hmissL : ∀ σc k idx?, esLoc.h.cache ep ≠ some (Tn, σc, k, idx?) := fun σc k idx? hc => hhit ⟨σc, k, idx?, hc⟩
          have hmissM : ∀ σc k idx?, esM.h.cache ep ≠ some (Tn, σc, k, idx?) := fun σc k idx? hcM => by
            rcases hcL : esLoc.h.cache ep with _ | ⟨TcL, σL, kL, idxL?⟩ <;> (rw [hcL, hcM] at hc_rel; first | exact hc_rel | exact hhit ⟨σL, kL, idxL?, hc_rel.1 ▸ hcL⟩)
          by_cases hep_t : ep = t
          · subst hep_t
            by_cases htH : (dir1Mo l ep).tStar = (dir1Mo l ep).tH
            · rw [bind_assoc, startRecv_miss_tH_loc_eq _ _ _ _ _ _ hmissL htH]; simp only [pure_bind]
              exact dir1Rel_of_lhs_zero (habort_loc esLoc.h)
            · have hlen_lt : esLoc.h.sessions.length < q := by have := hhs.hsess_rem; omega
              have htblM_htH : ∀ Ik', (esM.h.table.lookup Ik').isSome = decide (Ik' ∈ esM.h.sessions) := by simpa only [hhs.hsessM] using hhs.htbl_M htH
              rw [bind_assoc, startRecv_miss_ne_tH_loc_eq _ _ _ _ _ _ hmissL htH (hhs.htbl_loc htH) hlen_lt,
                bind_assoc, startRecv_miss_ne_tH_fsm_eq _ _ _ _ _ _ _ _ _ hmissM htH htblM_htH,
                bind_assoc, startRecv_miss_ne_tH_fsm_eq _ _ _ _ _ _ _ _ _ hmissM htH htblM_htH]
              simp only [← hγ_eq, ← hroot_eq, hhs.hsessM]
              let kk := (dhScheme Dh).receive (esLoc.g.st P).γ Tn
              have hlt_recv : (esLoc.g.st (Party.receiverOf ep)).tcur < ep := by rw [← party_eq_receiverOf_of_not_sendsIn hsend_f]; omega
              by_cases hmem : kk.2 ∈ esLoc.h.sessions
              · simp only [kk, hmem, ↓reduceIte, pure_bind]
                let sIdx := esLoc.h.sessions.idxOf kk.2; have hs_lt := List.idxOf_lt_length_of_mem hmem
                exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                  (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                  (fsRecv_inr_vRecv_tail_cps hD hrt hℓ hsync hvp P hsend_f hep_le (some Tn) e rec?
                    { esLoc.g.st P with tcur := ep, γ := kk.1, root := ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1 }
                    { esM.g.st P with tcur := ep, γ := kk.1, root := ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1 }
                    ⟨by dsimp only; omega, hidL⟩ ⟨hid_eq, rfl, rfl, rfl, hcka_eq, rfl, rfl⟩ sIdx ((dir1Fs C ℓ encT idOf).initReceiver (ks sIdx))
                    esLoc.h esM.h hs_lt (hhs.hrs_init hlt_recv sIdx hs_lt).symm le_rfl (hsync_mono_phase hhs id (Nat.le_succ _) (fun _ => le_rfl))
                    (fun _ _ => rfl) (fun _ _ => rfl) fLoc fM fL habort_lf hrej
                    (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom => hacc vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom (fun hne => False.elim (hne rfl))))
              · simp only [kk, hmem, ↓reduceIte, bind_assoc]
                refine dir1Rel_bind ($ᵗ (BitVec 256)) _ _ _ fun k_draw _ => ?_; simp only [pure_bind]
                let sIdx := esLoc.h.sessions.length
                exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                  (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
                  (fsRecv_inr_vRecv_tail_cps (ssLoc1 := Function.update ssLoc sIdx ((dir1Fs C ℓ encT idOf).initSender (ks sIdx)))
                    (rsLoc1 := Function.update rsLoc sIdx ((dir1Fs C ℓ encT idOf).initReceiver (ks sIdx))) hD hrt hℓ hsync hvp P hsend_f hep_le (some Tn) e rec?
                    { esLoc.g.st P with tcur := ep, γ := kk.1, root := ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1 }
                    { esM.g.st P with tcur := ep, γ := kk.1, root := ((rootPRNG C.F encPt).up (esLoc.g.st P).root kk.2).1 }
                    ⟨by dsimp only; omega, hidL⟩ ⟨hid_eq, rfl, rfl, rfl, hcka_eq, rfl, rfl⟩ sIdx ((dir1Fs C ℓ encT idOf).initReceiver (ks sIdx))
                    { esLoc.h with table := (kk.2, ks sIdx) :: esLoc.h.table, sessions := esLoc.h.sessions ++ [kk.2] }
                    { esM.h with table := (kk.2, k_draw) :: esM.h.table, sessions := esLoc.h.sessions ++ [kk.2] }
                    (by simp [sIdx]) (by simp) (by simp) (hsync_append_new hhs id htH kk.2 hmem k_draw)
                    (fun j hj => Function.update_of_ne (by dsimp only [sIdx]; omega) _ _) (fun j hj => Function.update_of_ne (by dsimp only [sIdx]; omega) _ _)
                    fLoc fM fL habort_lf hrej
                    (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom => hacc vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom (fun hne => False.elim (hne rfl))))
          · rw [bind_assoc, startRecv_miss_ne_loc_eq _ _ _ _ _ _ _ hmissL hep_t,
              bind_assoc, startRecv_miss_ne_fsm_eq _ _ _ _ _ _ _ _ _ _ hmissM hep_t,
              bind_assoc, startRecv_miss_ne_fsm_eq _ _ _ _ _ _ _ _ _ _ hmissM hep_t]
            simp only [pure_bind]; exact hrej esLoc.h esM.h tblM tblL hsync_rem
    · have hnsuccM : c.1.1 ≠ (esM.g.st P).tcur + 1 := by rw [← htcur_eq]; exact hsuccL
      have hep_le_tcur : c.1.1 ≤ (esLoc.g.st P).tcur := by omega
      rw [vRecv_le_loc_eq _ _ _ _ _ _ hgL hsuccL, vRecv_le_fsm_eq _ _ _ _ _ _ _ _ _ hgM hnsuccM, vRecv_le_fsm_eq _ _ _ _ _ _ _ _ _ hgM hnsuccM]
      have hvR_ep := hvR_P c.1.1; unfold MatchVR at hvR_ep
      rcases hvRL : (esLoc.g.st P).vR c.1.1 with _ | ⟨rs, _ | sIdx⟩
      · rcases hvRM : (esM.g.st P).vR c.1.1 with _ | _
        · simp only [pure_bind]; exact hrej esLoc.h esM.h tblM tblL hsync_rem
        · rw [hvRL, hvRM] at hvR_ep; exact False.elim hvR_ep
      · rcases hvRM : (esM.g.st P).vR c.1.1 with _ | ⟨rsM | _⟩ <;> (rw [hvRL, hvRM] at hvR_ep; try exact False.elim hvR_ep)
        rcases hvR_ep with ⟨rfl, hne_t⟩; rcases c with ⟨⟨ep, Topt⟩, e⟩; dsimp only at hne_t hsend_f hep_le hep_le_tcur hacc ⊢
        exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
          (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
          (fsRecv_inl_vRecv_tail_cps hsync P ep hne_t hsend_f hep_le Topt e rec? rs (esLoc.g.st P) (esM.g.st P)
            ⟨(Nat.max_eq_left hep_le_tcur).symm, hidL⟩ ⟨hid_eq, htcur_eq, hγ_eq, hroot_eq, hcka_eq, rfl, rfl⟩ fLoc fM fL hrej hacc)
      · rcases hvRM : (esM.g.st P).vR c.1.1 with _ | ⟨_ | sIdxM⟩ <;> (rw [hvRL, hvRM] at hvR_ep; try exact False.elim hvR_ep)
        rcases hvR_ep with ⟨hep_t, rfl, hs_lt, hrs_eq, _, ht_le_tcur⟩; rcases c with ⟨⟨ep, Topt⟩, e⟩; dsimp only at hep_t hsend_f hep_le ht_le_tcur hacc ⊢; subst hep_t
        exact dir1Rel_bind_congr (fun ⟨q1, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
          (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl) (fun ⟨⟨q1, _⟩, _⟩ => by rcases q1 with _ | _ | ⟨_, _, _⟩ <;> rfl)
          (fsRecv_inr_vRecv_tail_cps hD hrt hℓ hsync hvp P hsend_f hep_le Topt e rec? (esLoc.g.st P) (esM.g.st P)
            ⟨(Nat.max_eq_left ht_le_tcur).symm, hidL⟩ ⟨hid_eq, htcur_eq, hγ_eq, hroot_eq, hcka_eq, rfl, rfl⟩ sIdx rs
            esLoc.h esM.h hs_lt hrs_eq le_rfl (hsync_mono_phase hhs id (Nat.le_succ _) (fun _ => le_rfl))
            (fun _ _ => rfl) (fun _ _ => rfl) fLoc fM fL habort_lf hrej
            (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom => hacc vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom (fun hne => False.elim (hne rfl))))

private theorem step_deliverE_dir1 (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (c : Header Pt × Dir1E) (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hdead : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0)
    (hlf_term : phase1 = true → ∀ esL' tblL', esL'.abort = true → esL'.h.lfWin = true → 𝒟[kL none esL' (fun _ => false, tblL')] {true} = 1)
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL'))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inl (.inl (.inl (.inr (P, c)))))) esLoc esM esL tblM tblL kLoc kM kL := by
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  have htr_eq := eraseSt_inTransit hsync.heraseM P.other c
  dsimp only [dir1StepRel, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold deliverE
  cases htrM : esM.g.inTransit P.other c with
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, htr_eq.trans htrM, htrM, StateT.run_pure, simulateQ_pure]
    exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  | some r =>
    have htrL := htr_eq.trans htrM; rcases inTransit_props htrL with ⟨hrmem, hrct⟩
    have hpos_ep : r.pos.epoch = c.1.1 := by rw [← hsync.hginv r hrmem, hrct]
    have hchall_eq := eraseSt_chall hsync.heraseM
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, htrL, htrM, simulateQ_bind, bind_assoc]
    refine vRecv_dir1_cps hD hrt hℓ hsync P c (some r) _ _ _
      (fun hLoc' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hdead none _ (Or.inl rfl))
      (fun hp1 hM' tblL' hlf' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hlf_term hp1 _ tblL' rfl hlf')
      (fun hLoc' hM' tblM' tblL' hsync_rej => by
        have hdw : ((dir1Mo l t).cfg (M := Dir1M ℓ)).deliverWin = false := rfl
        simp only [hdw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
        exact hk (some .rejected) phase1 _ _ _ tblM' tblL' hsync_rej)
      (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom_sync _ => by
        have hdw : ((dir1Mo l t).cfg (M := Dir1M ℓ)).deliverWin = false := rfl
        have hcomL := commitE_trivial_run (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (fun _ _ _ _ => rfl) esLoc.g P (esLoc.g.st P) vpL' r.pos { esLoc with h := hLoc' }
        have hcomM0 := commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (fun _ _ _ _ => rfl) esM.g P (esM.g.st P) vpM' r.pos { esM with h := hM' }
        have hcomM1 := commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (fun _ _ _ _ => rfl) esM.g P (esM.g.st P) vpM' r.pos { esM with h := hM' }
        simp only [StateT.run_bind, hcomL, hcomM0, hcomM1, pure_bind, hdw, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure, simulateQ_pure, hchall_eq]
        rw [show EState.mk (esLoc.g.accept P vpL' r.pos) hLoc' esLoc.abort = EState.mk _ hLoc' false by rw [hsync.habortL],
          show EState.mk (esM.g.accept P vpM' r.pos) hM' esM.abort = EState.mk _ hM' false by rw [hsync.habortM]]
        exact hk (some (.accepted c.1.1 i' (if esM.g.chall.contains r.pos then none else some m'))) phase1 _ _ _ tblM' tblL' (hcom_sync r.pos hpos_ep))

private theorem injectTail_dir1_acc (ht_qep : t ≤ qep + 1)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (c : Header Pt × Dir1E) (badCond : Bool) (hbad_iff : badCond = true ↔ qep + 1 < c.1.1)
    (vpL' : Dir1LocVP Pt) (vpM' : Dir1MultiVP Pt) (i' : ℕ) (m' : Dir1M ℓ)
    (hLoc' : Dir1LocH Pt) (hM' : Dir1MultiH Pt) (tblM' tblL' : ℕ → SessHSt Pt ℓ)
    (hcom_sync : ∀ pos : Pos, pos.epoch = c.1.1 →
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
        { g := esLoc.g.accept P vpL' pos, h := hLoc', abort := false }
        { g := esM.g.accept P vpM' pos, h := hM', abort := false }
        { g := esM.g.accept P vpM' pos, h := hM', abort := false } tblM' tblL')
    (hne_sync : c.1.1 ≠ t → SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem
      { esLoc with h := hLoc' } { esM with h := hM' } { esM with h := hM' } tblM' tblL')
    (kLoc : Option (RecvResult (Dir1M ℓ)) → Dir1LocES Pt ℓ → ProbComp Bool)
    (kM kL : Option (RecvResult (Dir1M ℓ)) → Dir1MultiES Pt ℓ → ((ℕ → Bool) × (ℕ → SessHSt Pt ℓ)) → ProbComp Bool)
    (hwin_term : ∀ res esLoc' esM' tblM' cL', esLoc'.g.win = true → esM'.g.win = true →
      authOut (2 + Δcka) (dir1Mo l t).policy esLoc' = authOut (2 + Δcka) (dir1Mo l t).policy esM' →
      Dir1Rel phase1 (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) cL')
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL')))
    (cLoc cM cL : ProbComp Bool)
    (hredL : cLoc = (if badCond = true then kLoc (some .rejected) { esLoc with h := hLoc' }
      else if esLoc.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ then
        kLoc (some (.accepted c.1.1 i' (some m'))) { g := esLoc.g.accept P vpL' ⟨P.other, c.1.1, i'⟩, h := hLoc', abort := false }
      else if ((dir1Mo l t).cfg (M := Dir1M ℓ)).injectFull c.1.1 then
        kLoc (some .rejected) { g := { esLoc.g with win := true }, h := hLoc', abort := false }
      else kLoc (some .rejected) { esLoc with h := hLoc' }))
    (hredM : cM = (if badCond = true then kM (some .rejected) { esM with h := hM' } (fun _ => false, tblM')
      else if esM.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ then
        kM (some (.accepted c.1.1 i' (some m'))) { g := esM.g.accept P vpM' ⟨P.other, c.1.1, i'⟩, h := hM', abort := false } (fun _ => false, tblM')
      else if ((dir1Mo l t).cfg (M := Dir1M ℓ)).injectFull c.1.1 then
        kM (some .rejected) { g := { esM.g with win := true }, h := hM', abort := false } (fun _ => false, tblM')
      else kM (some .rejected) { esM with h := hM' } (fun _ => false, tblM')))
    (hredL' : cL = (if badCond = true then kL (some .rejected) { esM with h := hM' } (fun _ => false, tblL')
      else if esM.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ then
        kL (some (.accepted c.1.1 i' (some m'))) { g := esM.g.accept P vpM' ⟨P.other, c.1.1, i'⟩, h := hM', abort := false } (fun _ => false, tblL')
      else if ((dir1Mo l t).cfg (M := Dir1M ℓ)).injectFull c.1.1 then
        kL (some .rejected) { g := { esM.g with win := true }, h := hM', abort := false } (fun _ => false, tblL')
      else kL (some .rejected) { esM with h := hM' } (fun _ => false, tblL'))) :
    Dir1Rel phase1 cLoc cM cL := by
  rw [hredL, hredM, hredL']
  cases hbc : badCond with
  | true =>
    have hgt : qep + 1 < c.1.1 := hbad_iff.mp hbc
    simp only [↓reduceIte]
    exact hk (some .rejected) phase1 _ _ _ tblM' tblL' (hne_sync (by omega))
  | false =>
    let pos : Pos := ⟨P.other, c.1.1, i'⟩
    have htriv_eq := eraseSt_trivial hsync.heraseM (2 + Δcka) pos
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases htrivM : esM.g.trivial (2 + Δcka) pos with
    | true =>
      simp only [pos, htriv_eq.trans htrivM, ↓reduceIte]
      exact hk (some (.accepted c.1.1 i' (some m'))) phase1 _ _ _ tblM' tblL' (hcom_sync pos rfl)
    | false =>
      simp only [pos, htriv_eq.trans htrivM, Bool.false_eq_true, ↓reduceIte]
      by_cases hep_t : c.1.1 = t
      · have hinjF : ((dir1Mo l t).cfg (M := Dir1M ℓ)).injectFull c.1.1 = true := by simp [Mode.cfg, Config.auth, hep_t]
        simp only [hinjF, ↓reduceIte]
        have hout : authOut (2 + Δcka) (dir1Mo l t).policy { g := { esLoc.g with win := true }, h := hLoc', abort := false } =
            authOut (2 + Δcka) (dir1Mo l t).policy { g := { esM.g with win := true }, h := hM', abort := false } := by
          simp only [authOut, authLosingConditionsAvoided, _root_.CryptoGames.SM.canon, eraseSt_leaks hsync.heraseM, eraseSt_corrs hsync.heraseM]
        exact hwin_term (some .rejected) _ _ tblM' _ rfl rfl hout
      · have hinjF : ((dir1Mo l t).cfg (M := Dir1M ℓ)).injectFull c.1.1 = false := by simp [Mode.cfg, Config.auth, hep_t]
        simp only [hinjF, Bool.false_eq_true, ↓reduceIte]
        exact hk (some .rejected) phase1 _ _ _ tblM' tblL' (hne_sync hep_t)

private theorem step_injectE_dir1 (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound) (ht_qep : t ≤ qep + 1)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (c : Header Pt × Dir1E) (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hdead : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0)
    (hlf_term : phase1 = true → ∀ esL' tblL', esL'.abort = true → esL'.h.lfWin = true → 𝒟[kL none esL' (fun _ => false, tblL')] {true} = 1)
    (hwin_term : ∀ res esLoc' esM' tblM' cL', esLoc'.g.win = true → esM'.g.win = true →
      authOut (2 + Δcka) (dir1Mo l t).policy esLoc' = authOut (2 + Δcka) (dir1Mo l t).policy esM' →
      Dir1Rel phase1 (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) cL')
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL'))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inl (.inl (.inr (P, c))))) esLoc esM esL tblM tblL kLoc kM kL := by
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  have hg_eq : ((esLoc.g.inTransit P.other c).isSome || !(esLoc.g.safeInj (2 + Δcka))) = ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj (2 + Δcka))) := by
    rw [eraseSt_inTransit hsync.heraseM P.other c, eraseSt_safeInj hsync.heraseM (2 + Δcka)]
  dsimp only [dir1StepRel, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold injectE
  cases hguardM : ((esM.g.inTransit P.other c).isSome || !(esM.g.safeInj (2 + Δcka))) with
  | true =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
      Bool.false_or, hg_eq.trans hguardM, hguardM, ↓reduceIte, StateT.run_pure, simulateQ_pure]
    exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  | false =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
      Bool.false_or, hg_eq.trans hguardM, hguardM, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, bind_assoc]
    refine vRecv_dir1_cps hD hrt hℓ hsync P c none _ _ _
      (fun hLoc' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hdead none _ (Or.inl rfl))
      (fun hp1 hM' tblL' hlf' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hlf_term hp1 _ tblL' rfl hlf')
      (fun hLoc' hM' tblM' tblL' hsync_rej => by simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hk (some .rejected) phase1 _ _ _ tblM' tblL' hsync_rej)
      (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom_sync hne_sync =>
        injectTail_dir1_acc ht_qep hsync P c (decide (qep + 1 < c.1.1)) decide_eq_true_iff
          vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom_sync hne_sync kLoc kM kL hwin_term hk _ _ _
          (by dsimp only; by_cases hgt : qep + 1 < c.1.1; · simp [hgt, StateT.run_pure, pure_bind, simulateQ_pure]
              · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [commitE_trivial_run (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortL])
          (by dsimp only; by_cases hgt : qep + 1 < c.1.1; · simp [hgt, StateT.run_pure, pure_bind, simulateQ_pure]
              · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortM])
          (by dsimp only; by_cases hgt : qep + 1 < c.1.1; · simp [hgt, StateT.run_pure, pure_bind, simulateQ_pure]
              · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortM]))

private theorem step_deliverForgeE_dir1 (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound) (ht_qep : t ≤ qep + 1)
    {phase1 : Bool} {rem : ℕ} {esLoc : Dir1LocES Pt ℓ} {esM esL : Dir1MultiES Pt ℓ} {tblM tblL : ℕ → SessHSt Pt ℓ}
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 (rem + 1) esLoc esM esL tblM tblL)
    (P : Party) (c₁ c₂ : Header Pt × Dir1E) (kLoc : _ → _ → ProbComp Bool) (kM kL : _ → _ → _ → ProbComp Bool)
    (hdead : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0)
    (hlf_term : phase1 = true → ∀ esL' tblL', esL'.abort = true → esL'.h.lfWin = true → 𝒟[kL none esL' (fun _ => false, tblL')] {true} = 1)
    (hwin_term : ∀ res esLoc' esM' tblM' cL', esLoc'.g.win = true → esM'.g.win = true →
      authOut (2 + Δcka) (dir1Mo l t).policy esLoc' = authOut (2 + Δcka) (dir1Mo l t).policy esM' →
      Dir1Rel phase1 (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) cL')
    (hk : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
      SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem esLoc' esM' esL' tblM' tblL' →
      Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL'))) :
    dir1StepRel (C := C) (ℓ := ℓ) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf) (q := q) (Δcka := Δcka) (qep := qep) (l := l) (t := t) (ks := ks) (phase1 := phase1)
      (.inr (.inr (P, c₁, c₂))) esLoc esM esL tblM tblL kLoc kM kL := by
  refine dir1Rel_mono_phase id (fun hp1 => by rw [syncDir1_esL_eq_esM hsync hp1]) ?_
  have htr1_eq := eraseSt_inTransit hsync.heraseM P.other c₁
  dsimp only [dir1StepRel, implEDFShiftedPaper, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]; unfold deliverForgeE
  cases htr1M : esM.g.inTransit P.other c₁ with
  | none =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, htr1_eq.trans htr1M, htr1M, StateT.run_pure, simulateQ_pure]
    exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
  | some r =>
    have htr1L := htr1_eq.trans htr1M; rcases inTransit_props htr1L with ⟨hrmem, hrct⟩
    have hg2_eq : ((esLoc.g.inTransit P.other c₂).isSome || esLoc.g.comp.contains r.pos || (c₁.1 != c₂.1)) =
        ((esM.g.inTransit P.other c₂).isSome || esM.g.comp.contains r.pos || (c₁.1 != c₂.1)) := by
      rw [eraseSt_inTransit hsync.heraseM P.other c₂, eraseSt_comp hsync.heraseM]
    cases hg2M : ((esM.g.inTransit P.other c₂).isSome || esM.g.comp.contains r.pos || (c₁.1 != c₂.1)) with
    | true =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, htr1L, htr1M, hg2_eq.trans hg2M, hg2M, StateT.run_pure, simulateQ_pure]
      exact hk none phase1 esLoc esM esM tblM tblL (syncDir1_lastIdx_rem esLoc.h.lastIdx hsync)
    | false =>
      have hc12 : c₁.1 = c₂.1 := beq_iff_eq.mp (by simpa [bne] using (Bool.or_eq_false_iff.mp hg2M).2)
      have hpos_ep : (c₂.1.1 != r.pos.epoch) = false := by simp [show c₂.1.1 = r.pos.epoch by rw [← hc12, ← hrct, hsync.hginv r hrmem]]
      simp only [StateT.run_bind, StateT.run_get, pure_bind, hsync.habortL, hsync.hwinL, hsync.habortM, hsync.hwinM,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte, htr1L, htr1M, hg2_eq.trans hg2M, hg2M, simulateQ_bind, bind_assoc]
      refine vRecv_dir1_cps hD hrt hℓ hsync P c₂ none _ _ _
        (fun hLoc' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hdead none _ (Or.inl rfl))
        (fun hp1 hM' tblL' hlf' => by simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]; exact hlf_term hp1 _ tblL' rfl hlf')
        (fun hLoc' hM' tblM' tblL' hsync_rej => by simp only [StateT.run_pure, simulateQ_pure, pure_bind]; exact hk (some .rejected) phase1 _ _ _ tblM' tblL' hsync_rej)
        (fun vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom_sync hne_sync =>
          injectTail_dir1_acc ht_qep hsync P c₂ (decide (qep + 1 < c₂.1.1) || (c₂.1.1 != r.pos.epoch)) (by simp [hpos_ep])
            vpL' vpM' i' m' hLoc' hM' tblM' tblL' hcom_sync hne_sync kLoc kM kL hwin_term hk _ _ _
            (by dsimp only; split_ifs <;> simp [commitE_trivial_run (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortL])
            (by dsimp only; split_ifs <;> simp [commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortM])
            (by dsimp only; split_ifs <;> simp [commitE_trivial_run (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (fun _ _ _ _ => rfl), StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, map_eq_bind_pure_comp, Function.comp_apply, simulateQ_pure, hsync.habortM]))

/-! #### Main Inductive Coupling & Sub-Lemma 4 -/

private theorem simulateQ_dir1Rel (hD : ∀ k x, C.D k (C.E k x) = x)
    (hrt : SignalRoundTripShort protoSignalCodec) (hℓ : ℓ + 16 < rustLenBound)
    (hq_pos : 0 < q) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka)) (ht_qep : t ≤ qep + 1)
    (oa : AdversaryDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt))
    (rem : ℕ) (hq : MakesAtMostQueriesDF oa rem)
    (hsh : SendMsgsOkDF (fun m : Dir1M ℓ => atomicShortPubB m.1) oa)
    (phase1 : Bool) (esLoc : Dir1LocES Pt ℓ) (esM esL : Dir1MultiES Pt ℓ) (tblM tblL : ℕ → SessHSt Pt ℓ)
    (hsync : SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1 rem esLoc esM esL tblM tblL) :
    let mo := dir1Mo l t; let fs := dir1Fs C ℓ encT idOf
    Dir1Rel phase1
      (simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esLoc) >>= fun z => pure (authOut (2 + Δcka) mo.policy z.2))
      ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((simulateQ (implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esM)).run (fun _ => false, tblM) >>= fun z => pure (authOut (2 + Δcka) mo.policy z.1.2))
      ((simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) ((simulateQ (implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)).run (fun _ => false, tblL) >>= fun z => pure z.1.2.h.lfWin) := by
  intro mo fs
  induction oa using OracleComp.inductionOn generalizing rem phase1 esLoc esM esL tblM tblL with
  | pure _ => rw [simulateQ_pure, StateT.run_pure, simulateQ_pure, pure_bind]; exact dir1Rel_of_lhs_zero (by simp [authOut, hsync.hwinL])
  | query_bind qry k ih =>
    rcases badSendMsgDF_query_bind_step (fun m : Dir1M ℓ => atomicShortPubB m.1) qry k hsh with ⟨hbad_f, hsh_k⟩
    let kLoc := fun res es' => simulateQ lImpl ((simulateQ (implEDFShiftedPaper l (dir1HkL C ℓ Dh encPt encT idOf q l t ks) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) (k res)).run es') >>= fun z => pure (authOut (2 + Δcka) mo.policy z.2)
    let kM := fun res es' st' => (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf false)) ((simulateQ (implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t false) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) (k res)).run es')).run st' >>= fun z => pure (authOut (2 + Δcka) mo.policy z.1.2)
    let kL := fun res es' st' => (simulateQ (pubFsMultiImpl (dir1Impl C ℓ encT idOf true)) ((simulateQ (implEDFShiftedPaper l (dir1HkM C ℓ Dh encPt encT idOf Δcka l t true) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) (k res)).run es')).run st' >>= fun z => pure z.1.2.h.lfWin
    rw [simulateQ_query_bind, StateT.run_bind, simulateQ_bind, bind_assoc,
      simulateQ_query_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, bind_assoc,
      simulateQ_query_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
    rcases qry with n | q_game
    · exact step_coinsE_dir1 hsync n kLoc kM kL fun u => ih u rem (makesAtMostQueriesDF_inl_step n k rem hq u) (hsh_k u) phase1 esLoc esM esL tblM tblL hsync
    · cases rem with
      | zero => exact False.elim (makesAtMostQueriesDF_inr_zero q_game k hq)
      | succ rem' =>
        have hq_u := makesAtMostQueriesDF_inr_succ q_game k rem' hq
        have hdead_k : ∀ res esLoc', LocDead l t esLoc' → 𝒟[kLoc res esLoc'] {true} = 0 :=
          fun res esLoc' hd => evalDist_loc_eq_zero_of_dead (dir1HkL C ℓ Dh encPt encT idOf q l t ks) Δcka qep fs.maxSkip l t (k res) esLoc' hd
        have hlf_k : ∀ (res_none : (unifSpec + specDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt)).Range (.inr q_game)),
            ∀ esL' tblL', esL'.abort = true → esL'.h.lfWin = true → 𝒟[kL res_none esL' (fun _ => false, tblL')] {true} = 1 :=
          fun res_none esL' tblL' hab hlf => by
            have h1 := evalDist_pubFsMulti_eq_pure_of_frozen (dhScheme Dh) (rootPRNG C.F encPt) fs Δcka qep l t true (dir1Impl C ℓ encT idOf true) (k res_none) esL' (fun _ => false, tblL') (fun z => z.h.lfWin) (by simp [hab])
            dsimp only at h1; rw [fst_map_simulateQ_pubFsMulti_bind] at h1; dsimp only [kL]; simpa [hlf] using h1
        have hwin_k : ∀ res esLoc' esM' tblM' cL', esLoc'.g.win = true → esM'.g.win = true →
            authOut (2 + Δcka) mo.policy esLoc' = authOut (2 + Δcka) mo.policy esM' →
            Dir1Rel phase1 (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) cL' :=
          fun res esLoc' esM' tblM' cL' hwL hwM hout => dir1Rel_to_phase2 (by
            unfold LeOne
            have hL1 := evalDist_loc_eq_pure_of_win (dir1HkL C ℓ Dh encPt encT idOf q l t ks) Δcka qep fs.maxSkip l t (k res) esLoc' hwL
            have hM1 := evalDist_pubFsMulti_eq_pure_of_frozen (dhScheme Dh) (rootPRNG C.F encPt) fs Δcka qep l t false (dir1Impl C ℓ encT idOf false) (k res) esM' (fun _ => false, tblM') (authOut (2 + Δcka) mo.policy) (by simp [hwM])
            dsimp only at hM1; rw [fst_map_simulateQ_pubFsMulti_bind] at hM1; rw [hL1, hM1, hout])
        have hih_k : ∀ res phase1' esLoc' esM' esL' tblM' tblL',
            SyncDir1 C ℓ encT idOf q Δcka l t ks bs phase1' rem' esLoc' esM' esL' tblM' tblL' →
            Dir1Rel phase1' (kLoc res esLoc') (kM res esM' (fun _ => false, tblM')) (kL res esL' (fun _ => false, tblL')) :=
          fun res phase1' esLoc' esM' esL' tblM' tblL' hsync' => ih res rem' (hq_u res) (hsh_k res) phase1' esLoc' esM' esL' tblM' tblL' hsync'
        rcases q_game with ((((⟨P, m, r_c⟩ | ⟨P, m₀, m₁, r_c⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c₁, c₂⟩
        · exact step_transmitE_dir1 hrt hℓ hq_pos hsync P m
            (atomicShortPubB_imp_shortB (by simpa [_root_.CryptoVerification.LibsignalSession.HeadlineV1.badSendMsgDF] using hbad_f)) r_c kLoc kM kL hdead_k hih_k
        · exact step_challE_dir1 hsync P m₀ m₁ r_c kLoc kM kL fun hsync' => ih none rem' (hq_u none) (hsh_k none) phase1 esLoc esM esM tblM tblL hsync'
        · exact step_deliverE_dir1 hD hrt hℓ hsync P c kLoc kM kL hdead_k (fun _ => hlf_k none) hih_k
        · exact step_injectE_dir1 hD hrt hℓ ht_qep hsync P c kLoc kM kL hdead_k (fun _ => hlf_k none) hwin_k hih_k
        · exact step_corrE_dir1 ht3 hl hsync P kLoc kM kL hdead_k hih_k
        · exact step_deliverForgeE_dir1 hD hrt hℓ ht_qep hsync P c₁ c₂ kLoc kM kL hdead_k (fun _ => hlf_k none) hwin_k hih_k

end Dir1Coupling

private theorem localAuthPrefix_dir1_leAdd_pubFs
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (_hinj : Function.Injective encT) (_hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka)) (ht_qep : t ≤ qep + 1)
    (ks : ℕ → BitVec 256) (bs : ℕ → Bool)
    (A : AdversaryDF (Fig8St Pt) (Dir1M ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q) (hsh : SendMsgsOkDF (fun m : Dir1M ℓ => atomicShortPubB m.1) A) :
    let cka0 := dhScheme Dh; let prng0 := rootPRNG C.F encPt; let fs0 := dir1Fs C ℓ encT idOf
    let impl := dir1Impl C ℓ encT idOf
    let tbl0 : ℕ → SessHSt Pt ℓ := fun i => hInit (bs i) (.seed (ks i))
    LeAdd (localAuthPrefix cka0 prng0 fs0 lam Δcka qep l (some (l - 1)) t q ks A)
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl false)) (redFSAuthDFShiftedPaperMulti cka0 prng0 fs0 lam Δcka qep l t false A)).run (fun _ => false, tbl0))
      (Prod.fst <$> (simulateQ (pubFsMultiImpl (impl true)) (redFSAuthDFShiftedPaperMulti cka0 prng0 fs0 lam Δcka qep l t true A)).run (fun _ => false, tbl0)) := by
  intro cka0 prng0 fs0 impl tbl0
  have hrt : SignalRoundTripShort protoSignalCodec := CryptoVerification.LibsignalSession.signalRoundTripShort_proto
  have hℓ_rust : ℓ + 16 < rustLenBound := by simp only [rustLenBound]; omega
  have ht2 : 2 ≤ t := by omega
  have ht0 : 0 < t := by omega
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · apply leAdd_of_lhs_zero; unfold localAuthPrefix; dsimp only
    rw [initLocal_lImpl_run (Dh := Dh) (encPt := encPt) (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (l := l) lam ht0]
    simp only [bind_assoc, pure_bind]
    refine evalDist_bind_eq_zero _ _ fun kr _ => evalDist_bind_eq_zero _ _ fun kc _ => ?_
    exact evalDist_loc_eq_zero_of_rem_zero _ Δcka qep fs0.maxSkip l t A hq _ rfl _ (fun _ es' hw => by simp [authOut, hw])
  · change Dir1Rel true _ _ _
    unfold localAuthPrefix redFSAuthDFShiftedPaperMulti Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGen
      Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.runFSMultiDFShiftedPaper
    simp only [Bool.not_true, ↓reduceIte, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]
    rw [initLocal_lImpl_run (Dh := Dh) (encPt := encPt) (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (l := l) lam ht0]
    erw [initFSMultiRaw_pubFsMulti_run (Dh := Dh) (encPt := encPt) (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (l := l) lam ht0 (impl false) (fun _ => false, tbl0),
      initFSMultiRaw_pubFsMulti_run (Dh := Dh) (encPt := encPt) (C := C) (ℓ := ℓ) (encT := encT) (idOf := idOf) (l := l) lam ht0 (impl true) (fun _ => false, tbl0)]
    simp only [bind_assoc, pure_bind]
    exact leAdd_bind _ fun kr _ => leAdd_bind _ fun kc _ =>
      simulateQ_dir1Rel hD hrt hℓ_rust hq_pos ht3 hl ht_qep A q hq hsh true _ _ _ tbl0 tbl0
        (syncDir1_init_state lam ht2 kr kc)

end Sub4Helpers

/-! ### Glue Theorem (`localAuthDFShiftedPaper_le_multiSessRealWinProb_split`) -/

/-- Glue theorem for `SessionAuthMultiRealShiftedDir1.localAuthDFShiftedPaper_le_multiSessRealWinProb`. -/
theorem localAuthDFShiftedPaper_le_multiSessRealWinProb_split
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (hD : ∀ k x, C.D k (C.E k x) = x)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey)
    (idOf : Party → IdentityKey) (lam : Pt) (hℓ : ℓ < 10 ^ 6)
    (q Δcka qep l t : ℕ) (ht3 : 2 + Δcka ≤ t) (hl : l = t - (1 + Δcka))
    (A : AdversaryDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (hq : MakesAtMostQueriesDF A q)
    (hsh : SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    let Adv := fun la =>
      multiSessPubToAD protoSignalCodec
        (redFSAuthDFShiftedPaperMulti (dhScheme Dh) (rootPRNG C.F encPt)
          (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l t la A)
    𝒟[localAuthDFShiftedPaper (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l (some (l - 1)) t A] {true} ≤
      multiSessRealWinProb C ℓ encT idOf Adv false +
        multiSessRealWinProb C ℓ encT idOf Adv true := by
  intro Adv
  by_cases hqep_lt : qep + 1 < t
  · rw [Sub123Helpers.evalDist_loc_eq_zero_of_qep_lt (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam Δcka qep l (some (l - 1)) t hqep_lt A]
    simp
  · refine (Sub123Helpers.localAuthDFShiftedPaper_le_sampleVec (dhScheme Dh) (rootPRNG C.F encPt)
      (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps) lam 0 Δcka qep l t (by omega) A q).trans ?_
    let cka0 := dhScheme Dh
    let prng0 := rootPRNG C.F encPt
    let fs0 := lFS C protoSignalCodec ℓ encT idOf maxForwardJumps
    let impl := fun la => fsImpl (lIdeal C protoSignalCodec ℓ encT)
      (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps (hp 0 0 la)
    have hK : ∀ (ks : ℕ → BitVec 256) (bs : ℕ → Bool),
        LeAdd (localAuthPrefix cka0 prng0 fs0 lam Δcka qep l (some (l - 1)) t q ks A)
          (Prod.fst <$> (simulateQ (sessLift (impl false)) (Adv false)).run (fun i => hInit (bs i) (.seed (ks i))))
          (Prod.fst <$> (simulateQ (sessLift (impl true)) (Adv true)).run (fun i => hInit (bs i) (.seed (ks i)))) := fun ks bs => by
      dsimp only [Adv, impl]
      rw [simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl,
        simulateQ_sessLift_multiSessPubToAD_eq_pubFsMultiImpl]
      exact Sub4Helpers.localAuthPrefix_dir1_leAdd_pubFs C Dh hD encPt encT hinj hdum idOf lam hℓ
        q Δcka qep l t ht3 hl (Nat.le_of_not_lt hqep_lt) ks bs A hq hsh
    exact (leAdd_bind (sampleVec ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) 0 q) fun ks _ =>
      leAdd_bind_dummy_loc (sampleVec ($ᵗ Bool : ProbComp Bool) false q) fun bs _ => hK ks bs).trans
      (add_le_add
        (multiFsEager_le_real _ _ _ maxForwardJumps q 0 false (Adv false)
          (multiSessPubToAD_offRange _ _ _ (Sub123Helpers.redFSAuthDFShiftedPaperMulti_offRange
            cka0 prng0 fs0 lam q Δcka qep l t (by omega) false A hq)))
        (multiFsEager_le_real _ _ _ maxForwardJumps q 0 true (Adv true)
          (multiSessPubToAD_offRange _ _ _ (Sub123Helpers.redFSAuthDFShiftedPaperMulti_offRange
            cka0 prng0 fs0 lam q Δcka qep l t (by omega) true A hq))))

end

end Computational.Proofs.E2E.SessionAuthMultiRealShiftedDir1Split
