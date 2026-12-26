/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.CompCli.Defs
public import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound -- proof-setup: allow-public-import TargetHonestSendCoins appears in public signature
import Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Multi-Session Honest-Send-Coins SPQR V1 Bound for HNDL (`bhE2EHndlExpWithKi`)

**Checked by Lean.** Lifts `HonestCoinsMultiSessionBound.boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta`
to the HNDL model experiment (`bhE2EHndlExpWithKi` / `cliHndlE2EExpWithKiCoinLogged`) without
duplicating the supermartingale proof: `.revealDhSecrets` and the end-of-game
`allTestedSessionsFreshHndl` freshness check are faithfully routed through tagged `.roQuery` slots
(which pass `bhDrvKiQueryOk`, leave `bhE2EMirror` unchanged, and contribute `0` DR queries and `0`
adversary-chosen send coins).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.CompCli.KeygenHndlHonestCoins

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHE2EDrvState Bytes Encaps1Total allTestedSessionsFresh
  bhDrvKiQueryOk bhE2EDrvImplWith bhE2EDrvWon bhE2EExpWithKi bhE2EMirror bhKiRefusedByInstMeta
  bhTargetGameSpec)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (SessionHaltTracker bhClassifyTarget
  bhE2EDrvImplWithSessionTracked bhE2EExpWithKiSessionTracked)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound (TargetHonestSendCoins
  bhTargetChoosesCoins boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (CoinLogM forgetCoinW forgetCoinW_bind
  forgetCoinW_liftM forgetCoinW_bhE2EStepLocalSmCoinLogged forgetCoinS1 forgetCoinS1_bind
  forgetCoinS1_get forgetCoinS1_ite forgetCoinS1_lift forgetCoinS1_liftM_prob forgetCoinS1_pure
  forgetCoinS1_run forgetCoinS1_set forgetCoinS1_simulateQ)
open Computational.Proofs.Hndl.CompCli.Defs (allTestedSessionsFreshHndl
  bhE2EHndlDrvImplWithSessionTracked bhE2EHndlExpWithKiSessionTracked bhHndlDrvKiQueryOk
  cliHndlE2EDrvImplWith cliHndlE2EDrvImplWithCoinLogged cliHndlE2EExpWithKiCoinLogged)

/-- Model-state HNDL E2E experiment (without coin logging), corresponding to
`Prod.fst <$> cliHndlE2EExpWithKiCoinLogged`. -/
@[expose] def bhE2EHndlExpWithKi (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) : ProbComp Bool := do
  let b ← $ᵗ Bool
  let (b', σ) ←
    (simulateQ (cliHndlE2EDrvImplWith P ki C K qep decT encT) B).run
      { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
  if !allTestedSessionsFreshHndl P σ.st then $ᵗ Bool
  else return (b' == b || bhE2EDrvWon σ b)

private def syncFreshState {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (st : SignalPqxdh.KeyIndState S) : SignalPqxdh.KeyIndState S :=
  if allTestedSessionsFreshHndl P st then
    { st with sessions := [], respSessions := [] }
  else
    { st with
      sessions := st.sessions.map (fun s => { s with revealed := true })
      respSessions := st.respSessions.map (fun r => { r with revealed := true }) }

private theorem allTestedSessionsFresh_syncFreshState {S : SignalPqxdh.Setup}
    (P : SignalPqxdh.Primitives) (st : SignalPqxdh.KeyIndState S) :
    allTestedSessionsFresh P (syncFreshState P st) = allTestedSessionsFreshHndl P st := by
  unfold syncFreshState
  cases h : allTestedSessionsFreshHndl P st with
  | true =>
      simp [allTestedSessionsFresh]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold allTestedSessionsFreshHndl at h
      unfold allTestedSessionsFresh
      rw [Bool.and_eq_false_iff] at h ⊢
      rcases h with hs | hr
      · left
        rw [List.all_eq_false] at hs ⊢
        rcases hs with ⟨s, hmem, hs'⟩
        cases ht : s.tested <;> simp [ht] at hs'
        exact ⟨{ s with revealed := true }, List.mem_map_of_mem hmem,
          by simp [ht, SignalPqxdh.isKeyIndInitStillFresh]⟩
      · right
        rw [List.all_eq_false] at hr ⊢
        rcases hr with ⟨r, hmem, hr'⟩
        cases ht : r.tested <;> simp [ht] at hr'
        exact ⟨{ r with revealed := true }, List.mem_map_of_mem hmem,
          by simp [ht, SignalPqxdh.isKeyIndRespStillFresh]⟩

private def hndlToClassicalKi {S : SignalPqxdh.Setup} (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp)) :
    QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp) where
  toFun
  | .roQuery [0] => ki .revealDhSecrets
  | .roQuery [1] => do
      let st ← get
      set (syncFreshState P st)
      return .noneResp
  | .roQuery (2 :: s) => ki (.roQuery s)
  | q => ki q

private def hndlToClassicalStep {S : SignalPqxdh.Setup} {ℓ : ℕ} :
    QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
      (OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512))) where
  toFun
  | .inr (.inl (.inl .revealDhSecrets)) =>
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inr (.inl (.inl (.roQuery [0]))))
  | .inr (.inl (.inl (.roQuery s))) =>
      query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        (.inr (.inl (.inl (.roQuery (2 :: s)))))
  | q => query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) q

private def hndlToClassicalAdv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool := do
  let b' ← simulateQ hndlToClassicalStep B
  let _ ← query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
    (.inr (.inl (.inl (.roQuery [1]))))
  return b'

private theorem isQueryBoundP_hndlToClassicalAdv {S : SignalPqxdh.Setup} {ℓ : ℕ}
    (p : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain → Prop) [DecidablePred p]
    (hpKi : ∀ kq, ¬ p (.inr (.inl (.inl kq))))
    {n : ℕ} (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool)
    (hB : B.IsQueryBoundP p n) :
    (hndlToClassicalAdv B).IsQueryBoundP p n := by
  have hSim : ∀ {α : Type} (c : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      {m : ℕ}, c.IsQueryBoundP p m → (simulateQ hndlToClassicalStep c).IsQueryBoundP p m := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _ _; simp
    | query_bind q k ih =>
        intro m hm
        rw [isQueryBoundP_query_bind_iff] at hm
        rw [simulateQ_query_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
        rcases q with u | ((kq | cq) | sm)
        · change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (.inl u)) >>=
              fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨hm.1, fun r => ih r (hm.2 r)⟩
        · have hpq : ¬ p (.inr (.inl (.inl kq))) := hpKi kq
          cases kq with
          | revealDhSecrets =>
              change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                  (.inr (.inl (.inl (.roQuery [0]))))) >>=
                fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inl (hpKi _), fun r => by simpa [hpKi, hpq] using ih r (by simpa [hpq] using hm.2 r)⟩
          | roQuery s =>
              change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                  (.inr (.inl (.inl (.roQuery (2 :: s)))))) >>=
                fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨Or.inl (hpKi _), fun r => by simpa [hpKi, hpq] using ih r (by simpa [hpq] using hm.2 r)⟩
          | _ =>
              change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
                  (.inr (.inl (.inl _)))) >>=
                fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
              rw [isQueryBoundP_query_bind_iff]
              exact ⟨hm.1, fun r => ih r (hm.2 r)⟩
        · change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
              (.inr (.inl (.inr cq)))) >>=
            fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨hm.1, fun r => ih r (hm.2 r)⟩
        · change (liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
              (.inr (.inr sm))) >>=
            fun r => simulateQ hndlToClassicalStep (k r)).IsQueryBoundP p m
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨hm.1, fun r => ih r (hm.2 r)⟩
  have hTail : ∀ {α : Type} (c : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      {m : ℕ}, c.IsQueryBoundP p m →
      (c >>= fun b' =>
        query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inl (.inl (.roQuery [1])))) >>= fun _ => pure b').IsQueryBoundP p m := by
    intro α c m hc
    have h0 : ∀ b' : α,
        ((query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
          (.inr (.inl (.inl (.roQuery [1])))) : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>=
            fun _ => pure b').IsQueryBoundP p 0 := fun b' => by
      change ((liftM (OracleSpec.query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        (.inr (.inl (.inl (.roQuery [1]))))) : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) _) >>=
        fun _ => pure b').IsQueryBoundP p 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (hpKi _), fun _ => by simp⟩
    simpa using isQueryBoundP_bind hc fun b' _ => h0 b'
  exact hTail _ (hSim B hB)

private theorem bhDrv_hndlToClassical_step_eq {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) (σ : BHE2EDrvState S ℓ) :
    (simulateQ (bhE2EDrvImplWith P (hndlToClassicalKi P ki) C K qep decT encT)
      (hndlToClassicalStep q)).run σ =
    (cliHndlE2EDrvImplWith P ki C K qep decT encT q).run σ := by
  rcases q with u | ((kq | cq) | sm)
  · simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith]
  · cases kq with
    | revealDhSecrets =>
        simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith, hndlToClassicalKi,
          bhDrvKiQueryOk, bhHndlDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
          CryptoVerification.E2E.bhBaseMirror]
    | roQuery s =>
        simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith, hndlToClassicalKi,
          bhDrvKiQueryOk, bhHndlDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
          CryptoVerification.E2E.bhBaseMirror]
    | _ =>
        simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith, hndlToClassicalKi,
          bhDrvKiQueryOk, bhHndlDrvKiQueryOk]
  · cases cq
    simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith,
      CryptoVerification.E2E.compositionLocalStart, hndlToClassicalKi]
  · rcases sm with ⟨i, sq⟩
    simp [hndlToClassicalStep, bhE2EDrvImplWith, cliHndlE2EDrvImplWith]

private theorem bhDrvTracked_hndlToClassical_step_eq {τ : Type} {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
      CryptoVerification.E2E.SampledSessionKey τ)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain)
    (σH : BHE2EDrvState S ℓ × List τ) :
    (simulateQ (bhE2EDrvImplWithSessionTracked T P (hndlToClassicalKi P ki) C K qep decT encT)
      (hndlToClassicalStep q)).run σH =
    (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT q).run σH := by
  rcases q with u | ((kq | cq) | sm)
  · simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked, bhE2EHndlDrvImplWithSessionTracked]
  · cases kq with
    | revealDhSecrets =>
        simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked,
          bhE2EHndlDrvImplWithSessionTracked, hndlToClassicalKi, bhDrvKiQueryOk,
          bhHndlDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
          CryptoVerification.E2E.bhBaseMirror]
    | roQuery s =>
        simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked,
          bhE2EHndlDrvImplWithSessionTracked, hndlToClassicalKi, bhDrvKiQueryOk,
          bhHndlDrvKiQueryOk, bhKiRefusedByInstMeta, bhE2EMirror,
          CryptoVerification.E2E.bhBaseMirror]
    | _ =>
        simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked,
          bhE2EHndlDrvImplWithSessionTracked, hndlToClassicalKi, bhDrvKiQueryOk,
          bhHndlDrvKiQueryOk]
  · cases cq
    simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked, bhE2EHndlDrvImplWithSessionTracked,
      Computational.Proofs.LibsignalCli.MainHaltedPrefixCore.bhE2ELocalStartSessionTracked,
      hndlToClassicalKi]
  · rcases sm with ⟨i, sq⟩
    simp [hndlToClassicalStep, bhE2EDrvImplWithSessionTracked, bhE2EHndlDrvImplWithSessionTracked]

private theorem bhE2EExpWithKi_hndlToClassical_eq (secb : Bool) (S : SignalPqxdh.Setup)
    (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhE2EExpWithKi secb S P (hndlToClassicalKi P ki) C K ℓ qep decT encT (hndlToClassicalAdv B) =
      bhE2EHndlExpWithKi secb S P ki C K ℓ qep decT encT B := by
  unfold bhE2EExpWithKi bhE2EHndlExpWithKi hndlToClassicalAdv
  refine bind_congr fun b => ?_
  have hSim : ∀ {α : Type} (c : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (σ : BHE2EDrvState S ℓ),
      (simulateQ (bhE2EDrvImplWith P (hndlToClassicalKi P ki) C K qep decT encT)
        (simulateQ hndlToClassicalStep c)).run σ =
      (simulateQ (cliHndlE2EDrvImplWith P ki C K qep decT encT) c).run σ := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q k ih =>
        intro σ
        rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_query_bind,
          StateT.run_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftM, monadLift,
          MonadLiftT.monadLift]
        rw [bhDrv_hndlToClassical_step_eq P ki C K qep decT encT q σ]
        exact bind_congr fun ⟨r, σ'⟩ => ih r σ'
  simp only [simulateQ_bind, StateT.run_bind, hSim, bind_assoc]
  refine bind_congr fun ⟨b', σ⟩ => ?_
  have hRo1 : (simulateQ (bhE2EDrvImplWith P (hndlToClassicalKi P ki) C K qep decT encT)
      (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        (.inr (.inl (.inl (.roQuery [1])))))).run σ =
      pure (.noneResp, { σ with st := syncFreshState P σ.st }) := by
    simp [bhE2EDrvImplWith, bhDrvKiQueryOk, bhKiRefusedByInstMeta, hndlToClassicalKi,
      bhE2EMirror, CryptoVerification.E2E.bhBaseMirror]
  simp only [hRo1, pure_bind, simulateQ_pure, StateT.run_pure,
    allTestedSessionsFresh_syncFreshState, bhE2EDrvWon]

private theorem bhE2EExpWithKiSessionTracked_hndlToClassical_eq {τ : Type} {ℓ : ℕ}
    (T : SessionHaltTracker (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes
      CryptoVerification.E2E.SampledSessionKey τ)
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    bhE2EExpWithKiSessionTracked T secb S P (hndlToClassicalKi P ki) C K qep decT encT
        (hndlToClassicalAdv B) =
      bhE2EHndlExpWithKiSessionTracked T secb S P ki C K qep decT encT B := by
  unfold bhE2EExpWithKiSessionTracked bhE2EHndlExpWithKiSessionTracked hndlToClassicalAdv
  refine bind_congr fun b => ?_
  have hSim : ∀ {α : Type} (c : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) α)
      (σH : BHE2EDrvState S ℓ × List τ),
      (simulateQ (bhE2EDrvImplWithSessionTracked T P (hndlToClassicalKi P ki) C K qep decT encT)
        (simulateQ hndlToClassicalStep c)).run σH =
      (simulateQ (bhE2EHndlDrvImplWithSessionTracked T P ki C K qep decT encT) c).run σH := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind q k ih =>
        intro σH
        rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_query_bind,
          StateT.run_bind]
        dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, liftM, monadLift,
          MonadLiftT.monadLift]
        rw [bhDrvTracked_hndlToClassical_step_eq T P ki C K qep decT encT q σH]
        exact bind_congr fun ⟨r, σH'⟩ => ih r σH'
  simp only [simulateQ_bind, StateT.run_bind, hSim, bind_assoc]
  refine bind_congr fun ⟨b', σH⟩ => ?_
  have hRo1 : (simulateQ (bhE2EDrvImplWithSessionTracked T P (hndlToClassicalKi P ki) C K qep decT encT)
      (query (spec := unifSpec + bhTargetGameSpec S ℓ (BitVec 512))
        (.inr (.inl (.inl (.roQuery [1])))))).run σH =
      pure (.noneResp, ({ σH.1 with st := syncFreshState P σH.1.st }, σH.2)) := by
    simp [bhE2EDrvImplWithSessionTracked, bhDrvKiQueryOk, bhKiRefusedByInstMeta, hndlToClassicalKi,
      bhE2EMirror, CryptoVerification.E2E.bhBaseMirror]
  simp only [hRo1, pure_bind, simulateQ_pure, StateT.run_pure,
    allTestedSessionsFresh_syncFreshState, bhE2EDrvWon]

private theorem forgetCoinS1_cliHndlE2EDrvImplWithCoinLogged {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type} (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (q : (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).Domain) :
    forgetCoinS1 (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT q) =
      cliHndlE2EDrvImplWith P ki C K qep decT encT q := by
  rcases q with n | ((kq | ⟨sid⟩) | ⟨i, sq⟩)
  · exact forgetCoinS1_liftM_prob (query (spec := unifSpec) n)
  · unfold cliHndlE2EDrvImplWithCoinLogged cliHndlE2EDrvImplWith
    simp only [forgetCoinS1_bind, forgetCoinS1_get, forgetCoinS1_ite, forgetCoinS1_pure,
      forgetCoinS1_set, forgetCoinS1_lift, forgetCoinW_liftM]
    rfl
  · unfold cliHndlE2EDrvImplWithCoinLogged cliHndlE2EDrvImplWith
    simp only [forgetCoinS1_bind, forgetCoinS1_get]
    congr 1; funext σ
    simp only [forgetCoinS1_lift, forgetCoinW_liftM]
    rfl
  · unfold cliHndlE2EDrvImplWithCoinLogged cliHndlE2EDrvImplWith
    simp only [forgetCoinS1_bind, forgetCoinS1_get]
    congr 1; funext σ
    simp only [forgetCoinS1_lift, forgetCoinW_bhE2EStepLocalSmCoinLogged]
    rfl

/-- Projecting `cliHndlE2EExpWithKiCoinLogged` onto its `Bool` outcome recovers
`bhE2EHndlExpWithKi`. -/
theorem fst_cliHndlE2EExpWithKiCoinLogged_eq_bhE2EHndlExpWithKi
    (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) (ℓ qep : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) :
    Prod.fst <$> cliHndlE2EExpWithKiCoinLogged secb S P ki C K ℓ qep decT encT B =
      bhE2EHndlExpWithKi secb S P ki C K ℓ qep decT encT B := by
  change forgetCoinW (do
      let b ← liftM ($ᵗ Bool : ProbComp Bool)
      let (b', σ) ← (simulateQ (cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT) B).run
        { b := b, st := SignalPqxdh.KeyIndState.empty S secb }
      if !allTestedSessionsFreshHndl P σ.st then liftM ($ᵗ Bool : ProbComp Bool)
      else return (b' == b || bhE2EDrvWon σ b)) =
    bhE2EHndlExpWithKi secb S P ki C K ℓ qep decT encT B
  unfold bhE2EHndlExpWithKi
  simp only [forgetCoinW_bind, forgetCoinW_liftM]
  congr 1; funext b
  rw [← forgetCoinS1_run, forgetCoinS1_simulateQ
    (forgetCoinS1_cliHndlE2EDrvImplWithCoinLogged P ki C K qep decT encT) B]
  congr 1; funext ⟨b', σ⟩
  split_ifs <;> simp

/-- **Multi-session honest-send-coins SPQR V1 coupling for HNDL (`bhE2EHndlExpWithKi` →
`bhE2EHndlExpWithKiSessionTracked`):** replaces `2 * Pr[KemFailBad]` with the linear,
adversary-independent `2 * (qDR * δ_spqr)`. -/
theorem boolBias_bhE2EHndlExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta
    {ℓ : ℕ} (secb : Bool) (S : SignalPqxdh.Setup) (P : SignalPqxdh.Primitives)
    (ki : QueryImpl (SignalPqxdh.keyIndSpec S) (StateT (SignalPqxdh.KeyIndState S) ProbComp))
    (C : Crypto) (K : MlKem) {δ : ℝ≥0∞}
    (hK : CryptoVerification.E2E.Encaps1Total K) (hSpqr : K.CorrectWith δ)
    (qep : ℕ) {Pt : Type} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (B : OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Bool) {qDR : ℕ}
    (hDR : B.IsQueryBoundP
      (fun q => bhClassifyTarget (fun _ => false) (fun _ => false) (fun _ => true) q = true) qDR)
    (hHC : TargetHonestSendCoins B) :
    𝒟[bhE2EHndlExpWithKi secb S P ki C K ℓ qep decT encT B].boolBias ≤
      𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker C.F K) secb S P ki C K qep decT encT
          B].boolBias +
        2 * ((qDR : ℝ≥0∞) * δ) := by
  rw [← bhE2EExpWithKi_hndlToClassical_eq secb S P ki C K ℓ qep decT encT B,
      ← bhE2EExpWithKiSessionTracked_hndlToClassical_eq (kemFailCoreTracker C.F K) secb S P ki C K
        qep decT encT B]
  exact boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta secb S P
    (hndlToClassicalKi P ki) C K hK hSpqr qep decT encT (hndlToClassicalAdv B)
    (isQueryBoundP_hndlToClassicalAdv _ (fun _ => by
      simp [bhClassifyTarget, LibsignalCli.MainHaltedPrefixCore.bhClassifyTargetOnly]) B hDR)
    (isQueryBoundP_hndlToClassicalAdv _ (fun _ => by simp [bhTargetChoosesCoins]) B hHC)

end Computational.Proofs.Hndl.CompCli.KeygenHndlHonestCoins
