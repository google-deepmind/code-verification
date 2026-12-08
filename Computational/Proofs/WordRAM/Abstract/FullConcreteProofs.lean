/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.HeadlineConcrete
public import Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs -- proof-setup: allow-public-import
public import Computational.Specifications.Composition.HeadlineClean
public import Computational.Specifications.LibsignalCli.ConcreteProfiles
public import Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Session.HeadlineClean
import Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs

/-!
# Unconditionally Proved Concrete `(t, ε) → (t', ε')` Corollaries & Million-User PQXDH Showcase

**Checked by Lean.** Untrusted proof-side companion (`Computational/Proofs/`, zero `sorry`,
strictly standard Lean kernel foundations `propext`, `Classical.choice`, `Quot.sound`, zero
`native_decide`, strictly disjoint from `CliElfLib`). Discharges the security premises of
`Computational/Specifications/Complexity/HeadlineConcrete.lean` via the unconditionally proved
clean headlines of `CleanHeadlineProofs.lean`, and instantiates concrete numerical profiles.

## Contents

1. **Section 1 — Unconditional General `(t, ε) → (t', ε')` & Contrapositive Refutation:**
   * **Lemma 1b (`PqxdhAuth1KeySecure`):** `pqxdh_auth1Key_concrete_secure_proved` and
     `pqxdh_auth1Key_attack_breaks_assumption_proved` (explicitly separating Signal's
     protocol-inherent 8-byte MAC forgery floor `pqxdhAuthMacForgeryTerm S = 2 * S.N_recv_tot / 2 ^ 64`).
   * **Lemma 2 (`SessionSecure`):** `session_concrete_secure_proved` and
     `session_attack_breaks_assumption_proved`.
   * **Lemma 3 (`ModelSecure`, Clauses 1 & 2):** `model_concrete_secure_clause1_proved`,
     `model_attack_breaks_clause1_proved`, `model_concrete_secure_clause2_proved`,
     `model_attack_breaks_clause2_proved`, and `model_attack_breaks_clause2_or_roSound_proved`.
   *(Note: the pure-spec HNDL combinators live in `Complexity/HeadlineConcrete.lean`; the native
   Word-RAM proofs of `PqxdhHndlKeyIndSecure` and the unconditional end-to-end Word-RAM HNDL CLI
   binary headline live in `Computational/Proofs/Hndl/WordRAM/Pqxdh/HeadlineClosed.lean` and
   `Computational/Proofs/Hndl/WordRAM/CompCli/EndToEndHeadline.lean`.)*
2. **Section 2 — Million-User (`N_id = 2 ^ 20`) Moderate-Query PQXDH `KeyInd` Showcase:**
   * `millionUserSetup` (`N_id = 2 ^ 20 = 1,048,576` principals, matching `deploymentSetup`:
     `32` bundles/user, `32` OPKs + `32` no-OPK per bundle, `512` OPK + `512` no-OPK sends/user)
     at moderate query budget (`q_on = 2 ^ 16`, `q_ro = 2 ^ 20`, `q_total = 2 ^ 20`, `n = 2 ^ 16`,
     `T_A = 2 ^ 50`, `D_A = 2 ^ 20`, `w = 128`).
   * Kernel-checked exact reduction time `T_H = 1,993,340,305,286,633,366,528 < 2 ^ 71`
     (`≈ 2 ^ 70.76`) and DDH budget `q_ddh = 288,872,071,168 < 2 ^ 39` (`≈ 2 ^ 38.07`), where
     Curve25519 Pollard-rho / generic-group advantage sits at
     `(T_H ^ 2 + q_ddh) / 2 ^ 252 ≈ 2 ^ -110.49` (over `22` bits below `epsGapDh = epsSig = 2 ^ -88`)
     and 256-bit generic KEM collision at `2 * T_H ≈ 2 ^ 71.76` sits at
     `(2 * T_H) ^ 2 / 2 ^ 256 ≈ 2 ^ -112.49` (over `16` bits below `epsKemShCr = 2 ^ -96`), yielding
     end-to-end concrete security `≤ 1 / 2 ^ 50` (for `δ_kem ≤ 1 / 2 ^ 110`, compatible with the
     rigorous `1 / 2 ^ 112 + ε` Kyber-1024 bound of `Kyber1024Delta.lean`).
3. **Section 3 — Concrete `w = 64` `Auth1Key` & Single-Session (`SessionSecure`) Showcases:**
   * `w = 64` `Auth1Key` at `smallSetup` (`n = 2 ^ 19 = authWireMin`, `T_A = 2 ^ 20`, `D_A = 2 ^ 20`,
     `q_ro = q_roRoot = q_on = 1, q_total = 2`) proving `sc.auth1KeyAdvantage A.1 ≤ 1 / 2 ^ 62 +
     pqxdhAuthMacForgeryTerm smallSetup` (with `pqxdhAuthMacForgeryTerm smallSetup = 1 / 2 ^ 59`
     kept visibly separate from the `1 / 2 ^ 62` cryptographic + collision tail).
   * `w = 64` single-session `SessionSecure` at `ℓ = 64, qep = 1, q = 1, n = 2 ^ 16, T_A = 2 ^ 20,
     D_A = 2 ^ 20`, proving `sc.advantage A ≤ 1 / 2 ^ 40` and its contrapositive attack refutation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Abstract.FullConcreteProofs

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK linkOverhead ramQueryIOK ramTime ramTime0
  ramTimeK ramWireMax)
open _root_.MainSecurity.Complexity (AdmissibleBudget CompositionAdvice PqxdhAdvice SessionAdvice
  ramWidthOK_iff_lt_pow)
open _root_.MainSecurity.Complexity.HeadlineConcrete (modelKeyIndRealMPrimClaim)
open Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs (ModelPqxdhMPrimAssumptions
  ModelSessionMPrimAssumptions PqxdhAuthConcreteAssumptions SessionConcreteAssumptions
  model_attack_breaks_clause1 model_attack_breaks_clause2
  model_attack_breaks_clause2_or_roSound model_concrete_secure_clause1
  model_concrete_secure_clause2 pqxdhAuth1Key_attack_breaks_assumption
  pqxdhAuth1Key_concrete_secure pqxdhAuthAeadCpaCoeff pqxdhAuthGapDhCoeff pqxdhAuthKemShCrCoeff
  pqxdhAuthMacForgeryTerm pqxdhAuthPrfCkCoeff pqxdhAuthPrfHmacCoeff pqxdhAuthPrfMsgKeysCoeff
  pqxdhAuthSigCoeff pqxdhAuthStatTail session_attack_breaks_assumption session_concrete_secure)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv KeyIndAdversary QueryBudget Setup activeDhCount
  activeIdCount activeOpkCount activeSendCount activeSendOpkCount activeSpkCount authMaxWireLen
  authSpec gdhQueryBudget keyIndSpec pqxdhKeyIndBoundActive rootKdfRoTerm)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm kemDecapsFailureTermActive
  pqxdhKeyIndAdvantageBoundActiveδ stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.Abstract (PqxdhScenario SetupFits32 pqxdhAddrBudget
  pqxdhAuthMachineReq pqxdhAuthOverhead pqxdhKeyIndMachineReq pqxdhKeyIndOverhead pqxdhTimeH)
open CryptoGames.SM (MakesAtMostQueries)
open CryptoGames.LibsignalSession (GhostState maxForwardJumps)
open CryptoVerification.E2E (Bytes ModelHonestSendCoins SMHonestSendCoins composedSpec modelAdvRun)
open CryptoVerification.E2E.Abstract (BhGA CompositionScenario MultiSessionQueryProfile SessAdvA
  SessGA SessionQueryProfile SessionScenario fsRatchetCostBudgetA ratchetCostBudgetA
  ratchetFsAdapterBudgetA sessionAnsSlack sessionCostSum sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionStepTimeMax sessionTimeH spkHopBudgetA spkLeakRedUBudgetA)
open Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs (PqxdhConcreteAssumptions
  pqxdhAddrBudget_le_unsplit ramWidthOK_mono_steps smallSetup)
open Computational.Proofs.WordRAM.Abstract.CleanHeadlineProofs
  (ennreal_nat_div_pow_le ennreal_nat_mul_one_div_pow_le ennreal_sum6_le_pow_div
   model_secure_clean pqxdh_auth1Key_secure_clean pqxdh_keyInd_attack_breaks_assumption_proved
   pqxdh_keyInd_concrete_secure_proved session_secure_clean)

/-! ## §1. Unconditionally Proved General `(t, ε) → (t', ε')` & Contrapositive Refutations -/

/-! ### 1.1. Lemma 1b — PQXDH First-Message Authentication (`PqxdhAuth1KeySecure`) -/

/-- **Unconditional Lemma 1b forward concrete `(t, ε) → (t', ε')` theorem (`PqxdhAuth1KeySecure`):**
supplying concrete primitive hardness for all 7 standalone primitives (`GapSig`, `KemShCr`,
`GapDh`, `PrfCk`, `PrfMsgKeys`, `AeadCpa`, `PrfHmac`) at `PqxdhAdvice.default.auth` (`2 ^ 30`),
with Signal's protocol-inherent 8-byte MAC forgery floor `pqxdhAuthMacForgeryTerm S =
2 * S.N_recv_tot / 2 ^ 64` kept explicit, every admissible Word-RAM `AuthAdversary` achieves
`sc.auth1KeyAdvantage A.1 ≤ epsTarget`. -/
theorem pqxdh_auth1Key_concrete_secure_proved {S : Setup}
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhAuthConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc b res (pqxdhAuthOverhead PqxdhAdvice.default.auth S b res))
    (hBudget : assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget) :
    ∀ (A : BoundedAdv (AuthAdversary S) b),
      res.Realizes (authSpec S) res.n b.q_total A.1.run →
      sc.auth1KeyAdvantage A.1 ≤ epsTarget :=
  pqxdhAuth1Key_concrete_secure (pqxdh_auth1Key_secure_clean S) sc b res hWire assump hHolds
    hBudget

/-- **Unconditional Lemma 1b contrapositive refutation theorem (`PqxdhAuth1KeySecure`):**
any admissible Word-RAM `AuthAdversary` strictly beating `epsTarget` (dominating
`assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S`) witnesses an explicit admissible Word-RAM
adversary breaking one of the 7 standalone primitives beyond its claimed `ε_i`. -/
theorem pqxdh_auth1Key_attack_breaks_assumption_proved {S : Setup}
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhAuthConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget)
    (A : BoundedAdv (AuthAdversary S) b)
    (hRAM : res.Realizes (authSpec S) res.n b.q_total A.1.run)
    (hAttack : epsTarget < sc.auth1KeyAdvantage A.1) :
    assump.AnyBroken sc b res (pqxdhAuthOverhead PqxdhAdvice.default.auth S b res) :=
  pqxdhAuth1Key_attack_breaks_assumption (pqxdh_auth1Key_secure_clean S) sc b res hWire assump
    hBudget A hRAM hAttack

/-! ### 1.2. Lemma 2 — Single-Session Double Ratchet + SPQR V1 (`SessionSecure`) -/

/-- **Unconditional Lemma 2 forward concrete `(t, ε) → (t', ε')` theorem (`SessionSecure`):**
at `SessionAdvice.default` (`2 ^ 33`), if all 8 standalone Session primitive assumptions hold and
`assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget`, then `sc.advantage A ≤ epsTarget`. -/
theorem session_concrete_secure_proved {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ)
    (hQ : MakesAtMostQueries A qp.q)
    (hHC : SMHonestSendCoins A)
    (hRAM : res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A)
    (assump : SessionConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc qp res.w (sc.overhead SessionAdvice.default qp res))
    (hBudget : assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget) :
    sc.advantage A ≤ epsTarget :=
  session_concrete_secure (session_secure_clean (Pt := Pt) ℓ) sc qp res A hQ hHC hRAM assump hHolds
    hBudget

/-- **Unconditional Lemma 2 contrapositive refutation theorem (`SessionSecure`):**
any admissible Word-RAM single-session adversary `A` strictly beating `epsTarget` witnesses an
explicit admissible Word-RAM adversary breaking one of the 8 standalone Session primitives beyond
its claimed `ε_i`. -/
theorem session_attack_breaks_assumption_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ)
    (hQ : MakesAtMostQueries A qp.q)
    (hHC : SMHonestSendCoins A)
    (hRAM : res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A)
    (assump : SessionConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget)
    (hAttack : epsTarget < sc.advantage A) :
    assump.AnyBroken sc qp res.w (sc.overhead SessionAdvice.default qp res) :=
  session_attack_breaks_assumption (session_secure_clean (Pt := Pt) ℓ) sc qp res A hQ hHC hRAM assump
    hBudget hAttack

/-! ### 1.3. Lemma 3 — Multi-Session Composed Model (`ModelSecure`, Clauses 1 & 2) -/

/-- **Unconditional Lemma 3 Clause 1 (standard model) forward concrete `(t, ε) → (t', ε')`
theorem** at `CompositionAdvice.default` (zero random-oracle heuristic). -/
theorem model_concrete_secure_clause1_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : ModelSessionMPrimAssumptions)
    (hKeyInd :
      let ov := sc.overhead CompositionAdvice.default qp res
      (modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n
        ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds)
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead CompositionAdvice.default qp res))
    (hBudget :
      2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    sc.composedAdvantage A ≤ epsTarget :=
  model_concrete_secure_clause1 (model_secure_clean (Pt := Pt) S ℓ) sc qp res A hBnd hHC hRAM
    sessAssump hKeyInd hSess hBudget

/-- **Unconditional Lemma 3 Clause 1 (standard model) contrapositive refutation theorem** at
`CompositionAdvice.default` (zero random-oracle caveat). -/
theorem model_attack_breaks_clause1_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : ModelSessionMPrimAssumptions)
    (hBudget :
      2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget)
    (hAttack : epsTarget < sc.composedAdvantage A) :
    let ov := sc.overhead CompositionAdvice.default qp res
    (modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n
      ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
    sessAssump.AnyBroken sc qp res.w ov :=
  model_attack_breaks_clause1 (model_secure_clean (Pt := Pt) S ℓ) sc qp res A hBnd hHC hRAM
    sessAssump hBudget hAttack

/-- **Unconditional Lemma 3 Clause 2 (shared lazy RO, `DEV-CLI16`) forward concrete
`(t, ε) → (t', ε')` theorem** at `CompositionAdvice.default`. -/
theorem model_concrete_secure_clause2_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions)
    (sessAssump : ModelSessionMPrimAssumptions)
    (hRoSound : (sc.overhead CompositionAdvice.default qp res).sharedRoSound ε_ro)
    (hPq : pqAssump.Holds sc qp res.w (sc.overhead CompositionAdvice.default qp res))
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead CompositionAdvice.default qp res))
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    sc.composedAdvantage A ≤ epsTarget :=
  model_concrete_secure_clause2 (model_secure_clean (Pt := Pt) S ℓ) sc qp res hWire A hBnd hHC hRAM
    pqAssump sessAssump hRoSound hPq hSess hBudget

/-- **Unconditional Lemma 3 Clause 2 contrapositive refutation theorem (given `sharedRoSound`)**
at `CompositionAdvice.default`. -/
theorem model_attack_breaks_clause2_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions)
    (sessAssump : ModelSessionMPrimAssumptions)
    (hRoSound : (sc.overhead CompositionAdvice.default qp res).sharedRoSound ε_ro)
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget)
    (hAttack : epsTarget < sc.composedAdvantage A) :
    let ov := sc.overhead CompositionAdvice.default qp res
    pqAssump.AnyBroken sc qp res.w ov ∨ sessAssump.AnyBroken sc qp res.w ov :=
  model_attack_breaks_clause2 (model_secure_clean (Pt := Pt) S ℓ) sc qp res hWire A hBnd hHC hRAM
    pqAssump sessAssump hRoSound hBudget hAttack

/-- **Unconditional Lemma 3 Clause 2 contrapositive refutation theorem (with explicit
`¬ ov.sharedRoSound ε_ro` disjunct)** at `CompositionAdvice.default`. -/
theorem model_attack_breaks_clause2_or_roSound_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {ℓ : ℕ}
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq CompositionAdvice.default qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions)
    (sessAssump : ModelSessionMPrimAssumptions)
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget)
    (hAttack : epsTarget < sc.composedAdvantage A) :
    let ov := sc.overhead CompositionAdvice.default qp res
    ¬ ov.sharedRoSound ε_ro ∨
      pqAssump.AnyBroken sc qp res.w ov ∨
      sessAssump.AnyBroken sc qp res.w ov :=
  model_attack_breaks_clause2_or_roSound (model_secure_clean (Pt := Pt) S ℓ) sc qp res hWire A
    hBnd hHC hRAM pqAssump sessAssump hBudget hAttack

/-! ## §2. Arithmetic Helpers & Million-User (`N_id = 2 ^ 20`) PQXDH `KeyInd` Showcase -/

private theorem nat_log2_eq {n k : ℕ} (hLo : 2 ^ k ≤ n) (hHi : n < 2 ^ (k + 1)) :
    Nat.log 2 n = k :=
  (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨hLo, hHi⟩

/-- Million-user PQXDH deployment setup (`N_id = 2 ^ 20 = 1,048,576` principals, matching
`deploymentSetup`: `32` SPK/PQSPK bundles per user, `32` OPKs + `32` no-OPK receives per bundle,
`512` OPK sends + `512` no-OPK sends per user; `N_spk_tot = 2 ^ 25`, `N_send_tot = 2 ^ 30`,
`N_recv_tot = 2 ^ 31`, `N_sess_tot = 3 * 2 ^ 30`, `N_dh = 2,182,086,656 ≈ 2 ^ 31.02`). -/
@[expose] def millionUserSetup : Setup :=
  ⟨2 ^ 20, 32, 32, 32, 512, 512⟩

theorem millionUserSetup_fits32 : SetupFits32 millionUserSetup := by
  dsimp [SetupFits32, millionUserSetup]
  omega

/-- Moderate-query budget for the million-user showcase (`q_ro = 2 ^ 20`, `q_roRoot = 0`,
`q_total = 2 ^ 20`, `q_on = 2 ^ 16`). -/
@[expose] def millionUserQueryBudget : QueryBudget :=
  ⟨2 ^ 20, 0, 2 ^ 20, 2 ^ 16⟩

/-- Transdichotomous addressability witness for Lemma 1a (`KeyInd`) at `millionUserSetup`
(`w = 128`, `n = 2 ^ 16`, `T_A = 2 ^ 50`; `16 * pqxdhAddrBudget ≈ 2 ^ 82.49`, leaving `> 38` bits
of word-width headroom). -/
theorem millionUserPqxdh_widthOK128 :
    RAMWidthOK 128
      (16 * pqxdhAddrBudget millionUserSetup millionUserQueryBudget (2 ^ 50) (2 ^ 16 + 2 ^ 18))
      (2 ^ 16 + 2 ^ 18) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (pqxdhAddrBudget_le_unsplit millionUserSetup millionUserQueryBudget
      (2 ^ 50) (2 ^ 16 + 2 ^ 18))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLogDh : Nat.log 2 millionUserSetup.N_dh = 31 :=
    nat_log2_eq (by dsimp [millionUserSetup, Setup.N_dh, Setup.N_spk_tot, Setup.N_opk_tot,
        Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]; norm_num)
      (by dsimp [millionUserSetup, Setup.N_dh, Setup.N_spk_tot, Setup.N_opk_tot,
        Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]; norm_num)
  have hLogSess : Nat.log 2 millionUserSetup.N_sess_tot = 31 :=
    nat_log2_eq (by dsimp [millionUserSetup, Setup.N_sess_tot, Setup.N_send_tot,
        Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_recv_tot, Setup.N_opk_tot,
        Setup.N_no_opk_tot, Setup.N_spk_tot]; norm_num)
      (by dsimp [millionUserSetup, Setup.N_sess_tot, Setup.N_send_tot,
        Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_recv_tot, Setup.N_opk_tot,
        Setup.N_no_opk_tot, Setup.N_spk_tot]; norm_num)
  dsimp only [stepCostBudgetRAM, ramTime, ramTimeK, ramQueryIOK, ramTime0,
    linkOverhead, authMaxWireLen]
  rw [hLogDh, hLogSess]
  dsimp only [millionUserSetup, millionUserQueryBudget, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh]
  norm_num

/-- Concrete `w = 128` Word-RAM budget for Lemma 1a (`KeyInd`) at `millionUserSetup`
(`1,048,576` principals, `q_on = 2 ^ 16`, `q_ro = 2 ^ 20`, `q_total = 2 ^ 20`, `n = 2 ^ 16`,
`T_A = 2 ^ 50`, `D_A = 2 ^ 20`). -/
@[expose] def millionUserPqxdhBudget128 :
    AdmissibleBudget (pqxdhKeyIndMachineReq millionUserSetup millionUserQueryBudget) where
  w := 128
  n := 2 ^ 16
  steps := 2 ^ 50
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := millionUserPqxdh_widthOK128
  hAdviceFits := by
    dsimp [Fits, pqxdhKeyIndMachineReq]
    norm_num

/-- Kernel-checked exact reduction step budget `T_H = 1,993,340,305,286,633,366,528 < 2 ^ 71`
(`≈ 2 ^ 70.76`) for the million-user moderate-query showcase (`stepCostBudgetSplitRAM` wins over
the uniform quadratic budget by a factor of `≈ 2 ^ 7.73`). -/
theorem millionUserPqxdh_timeH_eq :
    (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd millionUserSetup millionUserQueryBudget
      millionUserPqxdhBudget128).primSteps = 1993340305286633366528 := by
  have hLogDh : Nat.log 2 millionUserSetup.N_dh = 31 :=
    nat_log2_eq (by dsimp [millionUserSetup, Setup.N_dh, Setup.N_spk_tot, Setup.N_opk_tot,
        Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]; norm_num)
      (by dsimp [millionUserSetup, Setup.N_dh, Setup.N_spk_tot, Setup.N_opk_tot,
        Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]; norm_num)
  have hLogSess : Nat.log 2 millionUserSetup.N_sess_tot = 31 :=
    nat_log2_eq (by dsimp [millionUserSetup, Setup.N_sess_tot, Setup.N_send_tot,
        Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_recv_tot, Setup.N_opk_tot,
        Setup.N_no_opk_tot, Setup.N_spk_tot]; norm_num)
      (by dsimp [millionUserSetup, Setup.N_sess_tot, Setup.N_send_tot,
        Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_recv_tot, Setup.N_opk_tot,
        Setup.N_no_opk_tot, Setup.N_spk_tot]; norm_num)
  have hLogMix : Nat.log 2 (2 ^ 20 + 2 * 2 ^ 16 + 1) = 20 :=
    nat_log2_eq (by norm_num) (by norm_num)
  dsimp only [pqxdhKeyIndOverhead, pqxdhTimeH, stepCostBudgetRAM, stepCostBudgetSplitRAM,
    ramTime, ramTimeK, ramQueryIOK, ramTime0, linkOverhead, authMaxWireLen,
    millionUserPqxdhBudget128, AdmissibleBudget.ioBits, pqxdhKeyIndMachineReq]
  rw [hLogDh, hLogSess]
  dsimp only [millionUserSetup, millionUserQueryBudget, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh]
  have hMin1 : min (2 ^ 20 : ℕ) (2 ^ 20) = 2 ^ 20 := min_self _
  have hMin2 : min (2 ^ 16 : ℕ) (2 ^ 20) = 2 ^ 16 := min_eq_left (by norm_num)
  rw [hMin1, hMin2, hLogMix]
  norm_num

/-- Strict power-of-2 ceiling on the million-user reduction step budget: `T_H < 2 ^ 71`
(`2 * T_H < 2 ^ 72` on two-stage `KemShCr`). -/
theorem millionUserPqxdh_timeH_lt :
    (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd millionUserSetup millionUserQueryBudget
      millionUserPqxdhBudget128).primSteps < 2 ^ 71 := by
  rw [millionUserPqxdh_timeH_eq]
  norm_num

/-- Kernel-checked exact DDH oracle query budget `q_ddh = 288,872,071,168 < 2 ^ 39` (`≈ 2 ^ 38.07`)
for the million-user moderate-query showcase. Together with `T_H < 2 ^ 71`, the Curve25519
Pollard-rho / generic-group attack ratio satisfies `(T_H ^ 2 + q_ddh) / 2 ^ 252 ≈ 2 ^ -110.49`,
more than `22` bits below `epsGapDh = epsSig = 1 / 2 ^ 88`. -/
theorem millionUserPqxdh_gdhQueries_eq :
    gdhQueryBudget millionUserSetup millionUserQueryBudget = 288872071168 := by
  dsimp only [gdhQueryBudget, millionUserSetup, millionUserQueryBudget, Setup.N_spk_tot,
    Setup.N_opk_tot, Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot,
    Setup.N_send_no_opk_tot, Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh]
  norm_num

/-- Realistic concrete primitive hardness thresholds for the million-user (`N_id = 2 ^ 20`)
moderate-query PQXDH `KeyInd` showcase:
* `epsSig = 1 / 2 ^ 88` and `epsGapDh = 1 / 2 ^ 88` — over `22` bits more conservative than
  Curve25519 Pollard-rho / generic-group `(T_H ^ 2 + q_ddh) / 2 ^ 252 ≈ 2 ^ -110.49` at the actual
  derived reduction budget `T_H = 1,993,340,305,286,633,366,528 ≈ 2 ^ 70.76`,
  `q_ddh = 288,872,071,168 ≈ 2 ^ 38.07`.
* `epsKemShCr = 1 / 2 ^ 96` — over `16` bits more conservative than the generic 256-bit birthday
  collision bound `(2 * T_H) ^ 2 / 2 ^ 256 ≈ 2 ^ -112.49` at `2 * T_H ≈ 2 ^ 71.76`. -/
@[expose] noncomputable def millionUserPqxdhAssumptions128 : PqxdhConcreteAssumptions where
  epsSig := 1 / (2 : ℝ≥0∞) ^ 88
  epsKemShCr := 1 / (2 : ℝ≥0∞) ^ 96
  epsGapDh := 1 / (2 : ℝ≥0∞) ^ 88

private theorem millionUserPqxdh_totalBound_le {sc : PqxdhScenario millionUserSetup}
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110) :
    millionUserPqxdhAssumptions128.totalBound sc millionUserQueryBudget ≤ 1 / (2 : ℝ≥0∞) ^ 50 := by
  have hId : activeIdCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeIdCount, millionUserSetup, millionUserQueryBudget]; norm_num
  have hSpk : activeSpkCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeSpkCount, millionUserSetup, millionUserQueryBudget, Setup.N_spk_tot]; norm_num
  have hOpk : activeOpkCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeOpkCount, millionUserSetup, millionUserQueryBudget, Setup.N_opk_tot,
      Setup.N_spk_tot]
    norm_num
  have hSend : activeSendCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeSendCount, millionUserSetup, millionUserQueryBudget, Setup.N_send_tot,
      Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]
    norm_num
  have hSendOpk : activeSendOpkCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeSendOpkCount, millionUserSetup, millionUserQueryBudget, Setup.N_send_opk_tot]
    norm_num
  have hDh : activeDhCount millionUserSetup millionUserQueryBudget.q_on = 2 ^ 16 := by
    dsimp [activeDhCount, millionUserSetup, millionUserQueryBudget, Setup.N_dh, Setup.N_spk_tot,
      Setup.N_opk_tot, Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]
    norm_num
  have hSendTot : millionUserSetup.N_send_tot = 2 ^ 30 := by
    dsimp [millionUserSetup, Setup.N_send_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot]
  have hSpkTot : millionUserSetup.N_spk_tot = 2 ^ 25 := by
    dsimp [millionUserSetup, Setup.N_spk_tot]
  dsimp only [PqxdhConcreteAssumptions.totalBound, millionUserPqxdhAssumptions128,
    pqxdhKeyIndAdvantageBoundActiveδ, pqxdhKeyIndBoundActive, kemDecapsFailureTermActive]
  rw [hId, hSpk, hOpk, hSend, hSendOpk, hDh]
  refine ennreal_sum6_le_pow_div (k := 50) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ennreal_nat_mul_one_div_pow_le (c := 2 ^ 16) (k := 88) (m := 53) (by omega) (by norm_num)
  · exact ennreal_nat_div_pow_le (c := 2 ^ 16 * (2 ^ 16 - 1) + 2 ^ 16 * (2 ^ 16 - 1))
      (k := 251) (m := 53) (by omega) (by norm_num)
  · have hmul : ((2 ^ 16 : ℕ) : ℝ≥0∞) * ((2 ^ 16 : ℕ) : ℝ≥0∞) = ((2 ^ 32 : ℕ) : ℝ≥0∞) := by
      norm_num
    rw [hmul]
    exact ennreal_nat_mul_one_div_pow_le (c := 2 ^ 32) (k := 96) (m := 53) (by omega) (by norm_num)
  · exact ennreal_nat_div_pow_le (c := 2 ^ 16 * (2 ^ 16 - 1)) (k := 256) (m := 53)
      (by omega) (by norm_num)
  · have hcoef :
        (2 : ℝ≥0∞) *
            (((2 ^ 16 : ℕ) : ℝ≥0∞) * (((2 ^ 16 : ℕ) : ℝ≥0∞) + ((2 ^ 16 : ℕ) : ℝ≥0∞)) +
              ((2 ^ 16 : ℕ) : ℝ≥0∞) * ((2 ^ 16 : ℕ) : ℝ≥0∞) +
              ((2 ^ 16 : ℕ) : ℝ≥0∞) * ((2 ^ 16 : ℕ) : ℝ≥0∞)) =
          ((2 ^ 35 : ℕ) : ℝ≥0∞) := by norm_num
    rw [hcoef]
    exact ennreal_nat_mul_one_div_pow_le (c := 2 ^ 35) (k := 88) (m := 53) (by omega) (by norm_num)
  · have hcoef :
        ((2 ^ 16 : ℕ) : ℝ≥0∞) * ((2 ^ 16 : ℕ) : ℝ≥0∞) = ((2 ^ 32 : ℕ) : ℝ≥0∞) := by
      norm_num
    rw [hcoef]
    calc
      ((2 ^ 32 : ℕ) : ℝ≥0∞) * sc.δ_kem ≤ ((2 ^ 32 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 110) := by
        gcongr
      _ ≤ 1 / (2 : ℝ≥0∞) ^ 53 :=
        ennreal_nat_mul_one_div_pow_le (c := 2 ^ 32) (k := 110) (m := 53) (by omega) (by norm_num)

/-- **Million-user (`N_id = 2 ^ 20`) moderate-query concrete PQXDH `KeyInd` security theorem:**
at `millionUserSetup` (`1,048,576` principals, `w = 128`, `n = 2 ^ 16`, `T_A = 2 ^ 50`,
`D_A = 2 ^ 20`, `q_on = 2 ^ 16`, `q_ro = 2 ^ 20`, `q_total = 2 ^ 20`), with derived reduction time
`T_H = 1,993,340,305,286,633,366,528 < 2 ^ 71` and `q_ddh = 288,872,071,168 < 2 ^ 39`:
if `GapSig ≤ 2 ^ -88`, `KemShCr ≤ 2 ^ -96`, `GapDh ≤ 2 ^ -88` (each sitting `16–22` bits above
best-known Curve25519 Pollard-rho `(T_H ^ 2 + q_ddh) / 2 ^ 252 ≈ 2 ^ -110.49` and generic 256-bit
collision `(2 * T_H) ^ 2 / 2 ^ 256 ≈ 2 ^ -112.49`) and `sc.δ_kem ≤ 1 / 2 ^ 110` (satisfied by
Kyber-1024's proved `1 / 2 ^ 112 + ε` bound), then every admissible Word-RAM adversary `A` achieves
`sc.keyIndRoAdvantage A.1 ≤ 1 / 2 ^ 50`. -/
theorem pqxdh_millionUser_concrete_secure_proved
    (sc : PqxdhScenario millionUserSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (hHolds :
      millionUserPqxdhAssumptions128.Holds sc millionUserQueryBudget millionUserPqxdhBudget128
        (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd millionUserSetup millionUserQueryBudget
          millionUserPqxdhBudget128)) :
    ∀ (A : BoundedAdv (KeyIndAdversary millionUserSetup) millionUserQueryBudget),
      millionUserPqxdhBudget128.Realizes (keyIndSpec millionUserSetup) millionUserPqxdhBudget128.n
        millionUserQueryBudget.q_total A.1.run →
      sc.keyIndRoAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 50 :=
  pqxdh_keyInd_concrete_secure_proved sc millionUserQueryBudget millionUserPqxdhBudget128
    (by dsimp [millionUserPqxdhBudget128, ramWireMax]; norm_num)
    millionUserPqxdhAssumptions128 hHolds (millionUserPqxdh_totalBound_le hδ)

/-- **Million-user (`N_id = 2 ^ 20`) moderate-query concrete PQXDH `KeyInd` contrapositive
refutation theorem:**
any admissible Word-RAM adversary `A` within `millionUserPqxdhBudget128` achieving advantage
`> 1 / 2 ^ 50` (for any scenario with `sc.δ_kem ≤ 1 / 2 ^ 110`) witnesses an explicit admissible
Word-RAM adversary breaking `GapSig` beyond `2 ^ -88`, `KemShCr` beyond `2 ^ -96`, or `GapDh`
beyond `2 ^ -88` at `T_H < 2 ^ 71` (`2 * T_H < 2 ^ 72` for `KemShCr`). -/
theorem pqxdh_millionUser_attack_refutes_hardness
    (sc : PqxdhScenario millionUserSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (A : BoundedAdv (KeyIndAdversary millionUserSetup) millionUserQueryBudget)
    (hRAM :
      millionUserPqxdhBudget128.Realizes (keyIndSpec millionUserSetup) millionUserPqxdhBudget128.n
        millionUserQueryBudget.q_total A.1.run)
    (hAttack : 1 / (2 : ℝ≥0∞) ^ 50 < sc.keyIndRoAdvantage A.1) :
    millionUserPqxdhAssumptions128.AnyBroken sc millionUserQueryBudget millionUserPqxdhBudget128
      (pqxdhKeyIndOverhead PqxdhAdvice.default.keyInd millionUserSetup millionUserQueryBudget
        millionUserPqxdhBudget128) :=
  pqxdh_keyInd_attack_breaks_assumption_proved sc millionUserQueryBudget millionUserPqxdhBudget128
    (by dsimp [millionUserPqxdhBudget128, ramWireMax]; norm_num)
    millionUserPqxdhAssumptions128 (millionUserPqxdh_totalBound_le hδ) A hRAM hAttack

/-! ## §3. Concrete `w = 64` `Auth1Key` & Single-Session (`SessionSecure`) Numerical Showcases -/

/-! ### 3.1. Concrete `w = 64` PQXDH `Auth1Key` Showcase (Explicit 8-Byte MAC Forgery Separation) -/

/-- Small concrete `QueryBudget` for Lemma 1b (`Auth1Key`): `q_ro = 1`, `q_roRoot = 1`,
`q_total = 2`, `q_on = 1`. -/
@[expose] def smallAuthQueryBudget : QueryBudget :=
  ⟨1, 1, 2, 1⟩

/-- Transdichotomous addressability witness for Lemma 1b (`Auth1Key`) at `smallSetup` (`w = 64`,
`n = authWireMin = 2 ^ 19`, `T_A = 2 ^ 20`). -/
theorem smallAuth_widthOK64 :
    RAMWidthOK 64
      (16 * pqxdhAddrBudget smallSetup smallAuthQueryBudget (2 ^ 20)
        (max (2 ^ 19 + 2 ^ 18) (2 ^ 20)))
      (max (2 ^ 19 + 2 ^ 18) (2 ^ 20)) := by
  refine ramWidthOK_mono_steps
    (Nat.mul_le_mul_left 16 (pqxdhAddrBudget_le_unsplit smallSetup smallAuthQueryBudget
      (2 ^ 20) (max (2 ^ 19 + 2 ^ 18) (2 ^ 20)))) ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog22 : Nat.log 2 22 = 4 := nat_log2_eq (by norm_num) (by norm_num)
  have hLog24 : Nat.log 2 24 = 4 := nat_log2_eq (by norm_num) (by norm_num)
  dsimp only [stepCostBudgetRAM, ramTime, ramTimeK, ramQueryIOK, ramTime0,
    linkOverhead, smallSetup, smallAuthQueryBudget, Setup.N_spk_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot,
    Setup.N_send_tot, Setup.N_sess_tot, Setup.N_dh, authMaxWireLen]
  norm_num [hLog22, hLog24]

/-- Concrete `w = 64` Word-RAM budget for Lemma 1b (`Auth1Key`) at `smallSetup`
(`n = 2 ^ 19 = authWireMin`, `T_A = 2 ^ 20`, `D_A = 2 ^ 20`). -/
@[expose] def smallAuthBudget64 :
    AdmissibleBudget (pqxdhAuthMachineReq smallSetup smallAuthQueryBudget) where
  w := 64
  n := 2 ^ 19
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := smallAuth_widthOK64
  hAdviceFits := by
    dsimp [Fits, pqxdhAuthMachineReq]
    norm_num

/-- Concrete `1 / 2 ^ 72` primitive hardness thresholds for all 7 Lemma 1b primitives at
`smallSetup` (`w = 64`). -/
@[expose] noncomputable def smallAuthAssumptions64 : PqxdhAuthConcreteAssumptions where
  epsSig := 1 / (2 : ℝ≥0∞) ^ 72
  epsKemShCr := 1 / (2 : ℝ≥0∞) ^ 72
  epsGapDh := 1 / (2 : ℝ≥0∞) ^ 72
  epsPrfCk := 1 / (2 : ℝ≥0∞) ^ 72
  epsPrfMsgKeys := 1 / (2 : ℝ≥0∞) ^ 72
  epsAeadCpa := 1 / (2 : ℝ≥0∞) ^ 72
  epsPrfHmac := 1 / (2 : ℝ≥0∞) ^ 72

private theorem smallAuth_nonMacBound_le {sc : PqxdhScenario smallSetup}
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110) :
    smallAuthAssumptions64.nonMacBound sc smallAuthQueryBudget ≤ 1 / (2 : ℝ≥0∞) ^ 62 := by
  have hPrim :
      pqxdhAuthSigCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthKemShCrCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthGapDhCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthPrfCkCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthPrfMsgKeysCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthAeadCpaCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) +
        pqxdhAuthPrfHmacCoeff smallSetup * (1 / (2 : ℝ≥0∞) ^ 72) =
      ((418 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 72) := by
    simp only [← add_mul]
    congr 1
    dsimp only [pqxdhAuthSigCoeff, pqxdhAuthKemShCrCoeff, pqxdhAuthGapDhCoeff,
      pqxdhAuthPrfCkCoeff, pqxdhAuthPrfMsgKeysCoeff, pqxdhAuthAeadCpaCoeff,
      pqxdhAuthPrfHmacCoeff, smallSetup, Setup.N_spk_tot, Setup.N_opk_tot, Setup.N_no_opk_tot,
      Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_send_tot,
      Setup.N_sess_tot]
    norm_num
  have hPrimLe : ((418 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 72) ≤ 1 / (2 : ℝ≥0∞) ^ 63 :=
    ennreal_nat_mul_one_div_pow_le (c := 418) (k := 72) (m := 63) (by omega) (by norm_num)
  have hStatLe : pqxdhAuthStatTail smallSetup smallAuthQueryBudget.q_roRoot sc.δ_kem ≤
      1 / (2 : ℝ≥0∞) ^ 63 := by
    dsimp only [pqxdhAuthStatTail, rootKdfRoTerm, kemDecapsFailureTerm, smallSetup,
      smallAuthQueryBudget, Setup.N_spk_tot, Setup.N_opk_tot, Setup.N_no_opk_tot,
      Setup.N_recv_tot, Setup.N_send_opk_tot, Setup.N_send_no_opk_tot, Setup.N_send_tot,
      Setup.N_sess_tot, Setup.N_dh]
    have h1 : ((22 * (22 - 1) + 8 * (8 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 ≤
        1 / (2 : ℝ≥0∞) ^ 66 :=
      ennreal_nat_div_pow_le (c := 22 * (22 - 1) + 8 * (8 - 1)) (k := 251) (m := 66)
        (by omega) (by norm_num)
    have h2 : ((4 * (4 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 ≤ 1 / (2 : ℝ≥0∞) ^ 66 :=
      ennreal_nat_div_pow_le (c := 4 * (4 - 1)) (k := 256) (m := 66) (by omega) (by norm_num)
    have h3 : 2 * ((8 : ℕ) : ℝ≥0∞) * ((16 : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 ≤
        1 / (2 : ℝ≥0∞) ^ 66 := by
      have hnum : 2 * ((8 : ℕ) : ℝ≥0∞) * ((16 : ℕ) : ℝ≥0∞) = ((256 : ℕ) : ℝ≥0∞) := by norm_num
      rw [hnum]
      exact ennreal_nat_div_pow_le (c := 256) (k := 250) (m := 66) (by omega) (by norm_num)
    have h4 : 2 * ((24 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) + ((24 : ℕ) : ℝ≥0∞)) /
        (2 : ℝ≥0∞) ^ 256 ≤ 1 / (2 : ℝ≥0∞) ^ 66 := by
      have hnum :
          2 * ((24 : ℕ) : ℝ≥0∞) * (((1 : ℕ) : ℝ≥0∞) + ((24 : ℕ) : ℝ≥0∞)) =
            ((1200 : ℕ) : ℝ≥0∞) := by norm_num
      rw [hnum]
      exact ennreal_nat_div_pow_le (c := 1200) (k := 256) (m := 66) (by omega) (by norm_num)
    have h5 : 2 * ((8 : ℕ) : ℝ≥0∞) * ((4 : ℕ) : ℝ≥0∞) * sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 66 := by
      have hnum : 2 * ((8 : ℕ) : ℝ≥0∞) * ((4 : ℕ) : ℝ≥0∞) = ((64 : ℕ) : ℝ≥0∞) := by norm_num
      rw [hnum]
      calc
        ((64 : ℕ) : ℝ≥0∞) * sc.δ_kem ≤ ((64 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 110) := by gcongr
        _ ≤ 1 / (2 : ℝ≥0∞) ^ 66 :=
          ennreal_nat_mul_one_div_pow_le (c := 64) (k := 110) (m := 66) (by omega) (by norm_num)
    have hsum6 := ennreal_sum6_le_pow_div (k := 63) h1 h2 h3 h4 h5
      (show (0 : ℝ≥0∞) ≤ 1 / (2 : ℝ≥0∞) ^ 66 by positivity)
    rw [add_zero] at hsum6
    simpa [Nat.mul_assoc] using hsum6
  have h2x : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 63 + 1 / (2 : ℝ≥0∞) ^ 63 ≤ 1 / (2 : ℝ≥0∞) ^ 62 := by
    have h2eq : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 63 + 1 / (2 : ℝ≥0∞) ^ 63 =
        ((2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 63) := by
      have : ((2 : ℕ) : ℝ≥0∞) = 1 + 1 := by norm_num
      rw [this, add_mul, one_mul]
    rw [h2eq]
    exact ennreal_nat_mul_one_div_pow_le (c := 2) (k := 63) (m := 62) (by omega) (by norm_num)
  dsimp only [PqxdhAuthConcreteAssumptions.nonMacBound, smallAuthAssumptions64]
  rw [hPrim]
  exact (add_le_add hPrimLe hStatLe).trans h2x

/-- Signal's protocol-inherent 8-byte MAC forgery term at `smallSetup` evaluates exactly to
`1 / 2 ^ 59` (`2 * 16 / 2 ^ 64`). -/
theorem pqxdhAuthMacForgeryTerm_smallSetup :
    pqxdhAuthMacForgeryTerm smallSetup = 1 / (2 : ℝ≥0∞) ^ 59 := by
  dsimp only [pqxdhAuthMacForgeryTerm, smallSetup, Setup.N_recv_tot, Setup.N_opk_tot,
    Setup.N_no_opk_tot, Setup.N_spk_tot]
  have hnum : (2 : ℝ≥0∞) * ((2 * 2 * 2 + 2 * 2 * 2 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 5 := by norm_num
  have hpow : (2 : ℝ≥0∞) ^ 64 = (2 : ℝ≥0∞) ^ 5 * (2 : ℝ≥0∞) ^ 59 := by norm_num
  have hne0 : (2 : ℝ≥0∞) ^ 5 ≠ 0 := by positivity
  have hneTop : (2 : ℝ≥0∞) ^ 5 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hnum, hpow]
  simpa using ENNReal.mul_div_mul_left (1 : ℝ≥0∞) ((2 : ℝ≥0∞) ^ 59) hne0 hneTop

/-- **Concrete `w = 64` PQXDH `Auth1Key` numerical security theorem (separating Signal's 8-byte
MAC forgery term):**
at `smallSetup` (`w = 64, n = 2 ^ 19, T_A = 2 ^ 20, D_A = 2 ^ 20, q_ro = q_roRoot = q_on = 1,
q_total = 2`), if all 7 standalone primitives have insecurity `≤ 1 / 2 ^ 72` and
`sc.δ_kem ≤ 1 / 2 ^ 110`, then every admissible Word-RAM `AuthAdversary` achieves
`sc.auth1KeyAdvantage A.1 ≤ 1 / 2 ^ 62 + pqxdhAuthMacForgeryTerm smallSetup` (where the separated
8-byte MAC forgery floor `pqxdhAuthMacForgeryTerm smallSetup = 1 / 2 ^ 59`). -/
theorem pqxdh_auth1Key_small64_concrete_secure_proved
    (sc : PqxdhScenario smallSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (hHolds :
      smallAuthAssumptions64.Holds sc smallAuthQueryBudget smallAuthBudget64
        (pqxdhAuthOverhead PqxdhAdvice.default.auth smallSetup smallAuthQueryBudget
          smallAuthBudget64)) :
    ∀ (A : BoundedAdv (AuthAdversary smallSetup) smallAuthQueryBudget),
      smallAuthBudget64.Realizes (authSpec smallSetup) smallAuthBudget64.n
        smallAuthQueryBudget.q_total A.1.run →
      sc.auth1KeyAdvantage A.1 ≤ 1 / (2 : ℝ≥0∞) ^ 62 + pqxdhAuthMacForgeryTerm smallSetup :=
  pqxdh_auth1Key_concrete_secure_proved sc smallAuthQueryBudget smallAuthBudget64
    (by dsimp [smallAuthBudget64, ramWireMax]; norm_num)
    smallAuthAssumptions64 hHolds (add_le_add_left (smallAuth_nonMacBound_le hδ) _)

/-- **Concrete `w = 64` PQXDH `Auth1Key` contrapositive disproof corollary:**
any admissible Word-RAM `AuthAdversary` within `smallAuthBudget64` strictly beating
`1 / 2 ^ 62 + pqxdhAuthMacForgeryTerm smallSetup` (for `sc.δ_kem ≤ 1 / 2 ^ 110`) yields an
explicit admissible Word-RAM adversary breaking one of the 7 primitives beyond `1 / 2 ^ 72`. -/
theorem pqxdh_auth1Key_small64_attack_refutes_hardness
    (sc : PqxdhScenario smallSetup)
    (hδ : sc.δ_kem ≤ 1 / (2 : ℝ≥0∞) ^ 110)
    (A : BoundedAdv (AuthAdversary smallSetup) smallAuthQueryBudget)
    (hRAM :
      smallAuthBudget64.Realizes (authSpec smallSetup) smallAuthBudget64.n
        smallAuthQueryBudget.q_total A.1.run)
    (hAttack :
      1 / (2 : ℝ≥0∞) ^ 62 + pqxdhAuthMacForgeryTerm smallSetup < sc.auth1KeyAdvantage A.1) :
    smallAuthAssumptions64.AnyBroken sc smallAuthQueryBudget smallAuthBudget64
      (pqxdhAuthOverhead PqxdhAdvice.default.auth smallSetup smallAuthQueryBudget
        smallAuthBudget64) :=
  pqxdh_auth1Key_attack_breaks_assumption_proved sc smallAuthQueryBudget smallAuthBudget64
    (by dsimp [smallAuthBudget64, ramWireMax]; norm_num)
    smallAuthAssumptions64 (add_le_add_left (smallAuth_nonMacBound_le hδ) _) A hRAM hAttack

/-! ### 3.2. Concrete `w = 64` Single-Session (`SessionSecure`) Showcase (`target = 1 / 2 ^ 40`) -/

/-- Small single-session query profile (`q = 1`). -/
@[expose] def smallSessionQP : SessionQueryProfile where
  q := 1
  hCounterFits32 := by omega

/-- Transdichotomous addressability witness for Lemma 2 (`SessionSecure`) at `w = 64`
(`ℓ = 64`, `qep = 1`, `q = 1`, `n = 2 ^ 16`, `T_A = 2 ^ 20`; `16 * sessionTimeH ≈ 2 ^ 56.24`). -/
theorem smallSession_widthOK64 :
    RAMWidthOK 64
      (16 * sessionTimeH 64 1 smallSessionQP.q (2 ^ 20) (2 ^ 16))
      (sessionIOBound 64 1 (2 ^ 16)) := by
  rw [ramWidthOK_iff_lt_pow]
  have hLog1 : Nat.log 2 1 = 0 := nat_log2_eq (by norm_num) (by norm_num)
  have hLog2 : Nat.log 2 2 = 1 := nat_log2_eq (by norm_num) (by norm_num)
  dsimp only [sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps, smallSessionQP]
  norm_num [hLog1, hLog2]

/-- Concrete `w = 64` single-session `AdmissibleBudget` (`n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`)
specialized to any `SessionScenario Pt 64` with `sc.qep = 1`. -/
@[expose] def smallSessionBudget64For {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (sc : SessionScenario Pt 64) (hqep : sc.qep = 1) :
    AdmissibleBudget (sc.machineReq smallSessionQP) where
  w := 64
  n := 2 ^ 16
  steps := 2 ^ 20
  advice := 2 ^ 20
  hWindow := ⟨by omega, by omega⟩
  hWireMin := le_rfl
  hWidthOK := by
    dsimp only [SessionScenario.machineReq]
    rw [hqep]
    exact smallSession_widthOK64
  hAdviceFits := by
    dsimp only [Fits, SessionScenario.machineReq]
    norm_num

private theorem session_small64_budget_le {s k : ℝ≥0∞}
    (hs : s ≤ 1 / (2 : ℝ≥0∞) ^ 41) (hk : k ≤ 1 / (2 : ℝ≥0∞) ^ 42) :
    s + 2 * k ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
  have h2k : 2 * (1 / (2 : ℝ≥0∞) ^ 42) ≤ 1 / (2 : ℝ≥0∞) ^ 41 := by
    simpa using ennreal_nat_mul_one_div_pow_le (c := 2) (k := 42) (m := 41) (by omega) (by norm_num)
  have h2s : 1 / (2 : ℝ≥0∞) ^ 41 + 1 / (2 : ℝ≥0∞) ^ 41 ≤ 1 / (2 : ℝ≥0∞) ^ 40 := by
    have h2eq : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 41 + 1 / (2 : ℝ≥0∞) ^ 41 =
        ((2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 41) := by
      have : ((2 : ℕ) : ℝ≥0∞) = 1 + 1 := by norm_num
      rw [this, add_mul, one_mul]
    rw [h2eq]
    exact ennreal_nat_mul_one_div_pow_le (c := 2) (k := 41) (m := 40) (by omega) (by norm_num)
  calc
    s + 2 * k ≤ 1 / (2 : ℝ≥0∞) ^ 41 + 2 * (1 / (2 : ℝ≥0∞) ^ 42) := by gcongr
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 41 + 1 / (2 : ℝ≥0∞) ^ 41 := add_le_add_right h2k _
    _ ≤ 1 / (2 : ℝ≥0∞) ^ 40 := h2s

/-- **Concrete `w = 64` single-session (`SessionSecure`) numerical security theorem:**
at `ℓ = 64, qep = 1, q = 1, w = 64, n = 2 ^ 16, T_A = 2 ^ 20, D_A = 2 ^ 20`, if all 8 standalone
Session primitive assumptions hold with `assump.totalBound sc smallSessionQP ≤ 1 / 2 ^ 41` and
`sc.δ_spqr ≤ 1 / 2 ^ 42`, then every admissible honest-send-coin Word-RAM session adversary `A`
achieves `sc.advantage A ≤ 1 / 2 ^ 40`. -/
theorem session_small64_concrete_secure_proved {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sc : SessionScenario Pt 64) (hqep : sc.qep = 1)
    (A : SessAdvA 64)
    (hQ : MakesAtMostQueries A smallSessionQP.q)
    (hHC : SMHonestSendCoins A)
    (hRAM :
      let res := smallSessionBudget64For sc hqep
      res.RealizesBudget (SessGA 64) sc.gameAnsBudget smallSessionQP.q A)
    (assump : SessionConcreteAssumptions)
    (hHolds :
      let res := smallSessionBudget64For sc hqep
      assump.Holds sc smallSessionQP res.w (sc.overhead SessionAdvice.default smallSessionQP res))
    (hBound : assump.totalBound sc smallSessionQP ≤ 1 / (2 : ℝ≥0∞) ^ 41)
    (hKem : sc.δ_spqr ≤ 1 / (2 : ℝ≥0∞) ^ 42) :
    sc.advantage A ≤ 1 / (2 : ℝ≥0∞) ^ 40 :=
  session_concrete_secure_proved sc smallSessionQP (smallSessionBudget64For sc hqep) A hQ hHC hRAM
    assump hHolds (by
      simpa [SessionScenario.spqrKemFailTerm, smallSessionQP] using
        session_small64_budget_le hBound hKem)

/-- **Concrete `w = 64` single-session (`SessionSecure`) contrapositive disproof corollary:**
any admissible honest-send-coin Word-RAM session adversary `A` within `smallSessionBudget64For sc hqep`
achieving advantage `> 1 / 2 ^ 40` (with `assump.totalBound sc smallSessionQP ≤ 1 / 2 ^ 41` and
`sc.δ_spqr ≤ 1 / 2 ^ 42`) witnesses an explicit admissible Word-RAM adversary breaking one
of the 8 standalone Session primitives beyond its claimed `ε_i`. -/
theorem session_small64_attack_refutes_hardness {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sc : SessionScenario Pt 64) (hqep : sc.qep = 1)
    (A : SessAdvA 64)
    (hQ : MakesAtMostQueries A smallSessionQP.q)
    (hHC : SMHonestSendCoins A)
    (hRAM :
      let res := smallSessionBudget64For sc hqep
      res.RealizesBudget (SessGA 64) sc.gameAnsBudget smallSessionQP.q A)
    (assump : SessionConcreteAssumptions)
    (hBound : assump.totalBound sc smallSessionQP ≤ 1 / (2 : ℝ≥0∞) ^ 41)
    (hKem : sc.δ_spqr ≤ 1 / (2 : ℝ≥0∞) ^ 42)
    (hAttack : 1 / (2 : ℝ≥0∞) ^ 40 < sc.advantage A) :
    let res := smallSessionBudget64For sc hqep
    assump.AnyBroken sc smallSessionQP res.w
      (sc.overhead SessionAdvice.default smallSessionQP res) :=
  session_attack_breaks_assumption_proved sc smallSessionQP (smallSessionBudget64For sc hqep) A hQ
    hHC hRAM assump (by
      simpa [SessionScenario.spqrKemFailTerm, smallSessionQP] using
        session_small64_budget_le hBound hKem) hAttack

end Computational.Proofs.WordRAM.Abstract.FullConcreteProofs
