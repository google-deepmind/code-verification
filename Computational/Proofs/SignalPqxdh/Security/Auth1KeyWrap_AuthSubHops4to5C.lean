/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5
import Computational.Proofs.SignalPqxdh.Security.FgGapDhC
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
public import VCVio.CryptoFoundations.SecExp.Measure
public import VCVio.EvalDist.Monad.Basic
import Computational.Proofs.SignalPqxdh.Security.AuthSubHops4to5C
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyHybrid
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_AuthSubHops4to5
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_Collisions
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_CollisionsB
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrap_TwoKeyAndAuthStatements
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyWrapBase
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyShallowSims -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# One-Key `Auth` `IND-CPA` Cutoff Telescoping

Adapts the session-cutoff and creation-order slot-cutoff `IND-CPA` hybrid experiments and
telescoping bound (`abs_sub_authCpaCutoffExp_le_mul_aeadIndCpa1Key`) from `AuthSubHops4to5C`
to the single-scalar `Auth` oracle `pqxdhAuthImpl1KeyG`.
-/

public section

set_option autoImplicit false
set_option maxHeartbeats 400000

open Classical
open OracleSpec OracleComp MeasureTheory ENNReal BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh
open _root_.Proofs.SignalPqxdh.Security
open _root_.Proofs.SignalPqxdh.Security.FgGapDh
  (initSessionSlotIdx initSessionSlotIdx_sendOPK_lt initSessionSlotIdx_sendNoOPK_lt
   initSessionSlotIdx_inj_of_lt RelProbUpToBad simulateQ_relProbUpToBad
   evalDist_simulateQ_eq_of_step_or_bad)

@[simp]
theorem stepUntilAuthCpaChallengeFixedPrim_query_inl1Key (idx : Nat) (S : Setup) {α : Type}
    (defaultVal : α) (n : Nat)
    (cont : (unifSpec + authSpec S).Range (Sum.inl n) → OracleComp (unifSpec + authSpec S) α)
    (fuel : Nat) (hst : AuthHybridStateFixed S) :
    stepUntilAuthCpaChallengeFixedPrim1Key idx S defaultVal
        (liftM (OracleSpec.query (Sum.inl n)) >>= cont) fuel hst =
      (liftM (OracleSpec.query (spec := PrimBaseSpec) (Sum.inl n)) >>=
        fun u => stepUntilAuthCpaChallengeFixedPrim1Key idx S defaultVal (cont u) fuel hst) := rfl

theorem aeadCpaReductionAuthFixed_prim_queries1Key (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (aeadCpaReductionAuthFixed1Key S b A).q_prim ≤ primQueryBudget S b := by
  unfold aeadCpaReductionAuthFixed1Key perQueryAuthPrimBudget primQueryBudget
  dsimp only
  nlinarith

/-- Session-cutoff `Auth` experiment over `PrimBaseSpec` (`cut = 0` encrypts `m1` on all fresh
    challenge sessions; `cut = S.N_send_tot` encrypts `m0` on all fresh challenge sessions). -/
@[expose] def authCpaCutoffExp1Key (cut : Nat) (S : Setup) (P : Primitives) (A : AuthAdversary S) :
    ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', finalSt) ←
      runWithPrimStep (stepAuthCpaCutoffPrim1Key cut S) A.run (AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def cpaAfterStepUntil1Key (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) : AuthCpaPauseResult S Bool → ProbComp Bool
  | .done b' hst =>
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState)
  | .paused ad m0 m1 p hst cont => do
    let mk ← sampleMessageKeys80
    let (adOut, m0Out, m1Out) :=
      if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
    let ct := P.aeadEnc mk adOut (if secb then m1Out else m0Out)
    let (resp, hst') := finishAuthCpaSendFixedPure true true p ct hst
    let (b', finalSt) ← simulateQ (primBaseImpl P)
      (runWithPrimStepFuel false (stepAuthCpaCutoffPrim1Key idx S) (cont resp) fuel hst')
    simulateQ (primBaseImpl P)
      (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)

/-- 1-step `IND-CPA` simulation world at fixed `(idx, secb)` before comparing `== secb`. -/
def cpaStepWorld1Key (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P)
    (stepUntilAuthCpaChallengeFixedPrim1Key idx S false A.run fuel
      (AuthHybridStateFixed.empty S true)) >>=
    cpaAfterStepUntil1Key idx S P secb fuel

/-- Creation-order session-cutoff `Auth` experiment over `PrimBaseSpec`. -/
@[expose] def authCpaSlotCutoffExp1Key (cut : Nat) (S : Setup) (P : Primitives)
    (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P) do
    let (b', (_, finalSt)) ←
      runWithPrimStep (stepAuthCpaCutoffSlotPrim1Key cut S) A.run
        (0, AuthHybridStateFixed.empty S true)
    finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState

@[expose] def cpaSlotAfterStepUntil1Key (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) : AuthCpaSlotPauseResult S Bool → ProbComp Bool
  | .done b' (_, hst) =>
    simulateQ (primBaseImpl P) (finalizeAeadCpaGameNoAuthPrim S b' hst.toAuthHybridState)
  | .paused ad m0 m1 p (_, hst) cont => do
    let mk ← sampleMessageKeys80
    let (adOut, m0Out, m1Out) :=
      if m0.length == m1.length then (ad, m0, m1) else ([], [0], [0])
    let ct := P.aeadEnc mk adOut (if secb then m1Out else m0Out)
    let (resp, hst') := finishAuthCpaSendFixedPure true true p ct hst
    let (b', (_, finalSt)) ← simulateQ (primBaseImpl P)
      (runWithPrimStepFuel false (stepAuthCpaCutoffSlotPrim1Key idx S) (cont resp) fuel (idx + 1, hst'))
    simulateQ (primBaseImpl P)
      (finalizeAeadCpaGameNoAuthPrim S b' finalSt.toAuthHybridState)

/-- 1-step creation-order `IND-CPA` simulation world at fixed `(idx, secb)` before `== secb`. -/
@[expose] def cpaSlotStepWorld1Key (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) : ProbComp Bool :=
  simulateQ (primBaseImpl P)
    (stepUntilAuthCpaChallengeSlotPrim1Key idx S false A.run fuel
      (0, AuthHybridStateFixed.empty S true)) >>=
    cpaSlotAfterStepUntil1Key idx S P secb fuel

private theorem stepAuthCpaCutoffPrim1Key_eq_gen (cut : Nat) (S : Setup) :
    stepAuthCpaCutoffPrim1Key cut S = stepAuthCpaCutoffGen (stepAuthCpaNonSendPrim1Key S) cut := by
  funext q hst; cases q <;> rfl

private theorem stepAuthCpaCutoffSlotPrim1Key_eq_gen (cut : Nat) (S : Setup) :
    stepAuthCpaCutoffSlotPrim1Key cut S =
      stepAuthCpaCutoffSlotGen (stepAuthCpaNonSendPrim1Key S) cut := by
  funext q shst; cases q <;> rfl

private theorem stepUntilAuthCpaChallengeSlotPrim1Key_eq_gen (idx : Nat) (S : Setup) {α : Type}
    (d : α) :
    stepUntilAuthCpaChallengeSlotPrim1Key idx S d =
      stepUntilAuthCpaChallengeSlotGen (stepAuthCpaNonSendPrim1Key S) idx d := by
  funext mx fuel shst
  unfold stepUntilAuthCpaChallengeSlotPrim1Key stepUntilAuthCpaChallengeSlotGen
  refine congrFun (congrFun (congrFun (congrArg
    (OracleComp.construct
      (C := fun _ => Nat → AuthCpaSlotState S → OracleComp PrimBaseSpec (AuthCpaSlotPauseResult S α))
      (fun a _ s => pure (.done a s))) ?_) mx) fuel) shst
  funext q cont r f s
  cases q with
  | inl _ => rfl
  | inr gq => cases f with | zero => rfl | succ f' => cases gq <;> rfl

private theorem cpaSlotStepWorld1Key_eq_gen (idx : Nat) (S : Setup) (P : Primitives)
    (secb : Bool) (fuel : Nat) (A : AuthAdversary S) :
    cpaSlotStepWorld1Key idx S P secb fuel A =
      cpaSlotStepWorldGen (stepAuthCpaNonSendPrim1Key S) idx P secb fuel A := by
  have hAfter : cpaSlotAfterStepUntil1Key idx S P secb fuel =
      cpaSlotAfterStepUntilGen (stepAuthCpaNonSendPrim1Key S) idx P secb fuel := by
    funext res; cases res <;> simp [cpaSlotAfterStepUntil1Key, cpaSlotAfterStepUntilGen,
      stepAuthCpaCutoffSlotPrim1Key_eq_gen]
  simp only [cpaSlotStepWorld1Key, cpaSlotStepWorldGen,
    stepUntilAuthCpaChallengeSlotPrim1Key_eq_gen, hAfter]

private theorem aeadCpaReductionAuthFixed1Key_eq_gen (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    aeadCpaReductionAuthFixed1Key S b A =
      aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim1Key S) b A := by
  have hC : aeadCpaReductionAuthSlotChoose1Key S b.q_total A.1 =
      (aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim1Key S) b A).choose := by
    unfold aeadCpaReductionAuthSlotChoose1Key aeadCpaReductionAuthSlotAtChoose1Key aeadCpaReductionAuthFixedGen
    simp only [stepUntilAuthCpaChallengeSlotPrim1Key_eq_gen, bind_assoc]
    refine bind_congr fun idx => bind_congr fun res => ?_
    cases res with
    | done _ _ => simp only [pure_bind]
    | paused _ _ _ _ _ _ => dsimp only; split <;> simp only [pure_bind]
  have hD : aeadCpaReductionAuthSlotDist1Key S b.q_total =
      (aeadCpaReductionAuthFixedGen (stepAuthCpaNonSendPrim1Key S) b A).dist := by
    funext ⟨idx, res⟩ ct; unfold aeadCpaReductionAuthSlotDist1Key resumeAuthCpaAfterChallengeSlotPrim1Key
      aeadCpaReductionAuthFixedGen
    cases res <;> simp only [stepAuthCpaCutoffSlotPrim1Key_eq_gen]
  unfold aeadCpaReductionAuthFixed1Key; rw [hC, hD]; rfl

theorem evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixed_eq1Key
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[aeadIndCpaExp P (aeadCpaReductionAuthFixed1Key S b A)] =
      𝒟[(do
        let secb ← $ᵗ Bool
        let z ← if secb then
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorld1Key idx S P true b.q_total A.1)
        else
          (sampleIndexRange (min b.q_total S.N_send_tot) >>=
            fun idx => cpaSlotStepWorld1Key idx S P false b.q_total A.1)
        return (secb == z))] := by
  rw [aeadCpaReductionAuthFixed1Key_eq_gen]
  simpa only [cpaSlotStepWorld1Key_eq_gen] using
    evalDist_aeadIndCpaExp_aeadCpaReductionAuthFixedGen_eq (stepAuthCpaNonSendPrim1Key S) P b A

/-- Sum/average telescoping identity for `authCpaCutoffExp1Key` (`0 .. S.N_send_tot`) via
    creation-order fresh-send slot clamp `min b.q_total S.N_send_tot`. -/
theorem abs_sub_authCpaCutoffExp_eq_mul_aeadIndCpa1Key
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    |(𝒟[authCpaCutoffExp1Key 0 S P A.1] {true}).toReal -
     (𝒟[authCpaCutoffExp1Key S.N_send_tot S P A.1] {true}).toReal| =
      ((min b.q_total S.N_send_tot : Nat) : ℝ) *
        AeadIndCpaReal P (aeadCpaReductionAuthFixed1Key S b A) := by
  have hExp : ∀ cut, authCpaCutoffExp1Key cut S P A.1 =
      authCpaCutoffExpGen (stepAuthCpaNonSendPrim1Key S) cut P A.1 := fun cut => by
    simp only [authCpaCutoffExp1Key, authCpaCutoffExpGen, stepAuthCpaCutoffPrim1Key_eq_gen]
  rw [hExp 0, hExp S.N_send_tot, aeadCpaReductionAuthFixed1Key_eq_gen]
  exact abs_sub_authCpaCutoffExpGen_eq_mul_aeadIndCpa (stepAuthCpaNonSendPrim1Key S) P b A

end SignalPqxdh.Security
