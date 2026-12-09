/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Complexity.ConcreteSecurity
public import Computational.Specifications.Complexity.HeadlineConcrete
public import Computational.Specifications.Pqxdh.Security.HeadlineClean
public import Computational.Specifications.Pqxdh.Security.HeadlineHndlClean
public import Computational.Specifications.Session.HeadlineClean
public import Computational.Specifications.Composition.HeadlineClean

/-!
# Concrete `(t, ε) → (t', ε')` Combinators & Contrapositive Refutation Proofs (Auth, Session, Model, HNDL)

**Checked by Lean.** Proof-side concrete-security combinators and contrapositive refutation
theorems (`HardnessClaim.Broken` witness extraction) split out of
`Computational/Specifications/Complexity/HeadlineConcrete.lean` so only the 12 promoted
`model*MPrimClaim` constructors remain in the trusted specification base.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

open CryptoGames.CKA (DHFun dhScheme)
open CryptoGames.HKDF (DerivedMessageKeys)
open CryptoGames.LibsignalSession (Crypto GhostState)
open CryptoGames.Ratchet (extractPRF rootPRNG)
open CryptoGames.Ratchet.LibsignalInst (Salt32 lChainPRG lMultiWireRedOfIds lSaltPRF32 lWire)
open CryptoGames.Ratchet.LibsignalSim (rootKdfAsPrg)
open CryptoVerification.E2E (ModelHonestSendCoins SMHonestSendCoins composedSpec modelAdvRun)
open CryptoVerification.E2E.Abstract (BhGA CkaGA CompositionOverhead CompositionScenario InSecChainPrg InSecCka InSecGapDhMPrim InSecGapSigMPrim InSecKemShCrMPrim ModelPrimBundle ModelSecureAt MultiSessionQueryProfile MultiSlotWireGA PrngGA PtPrfGA SaltPrfGA SessAdvA SessGA SessInSecValues SessMPrimOracleAdvRAMWithin SessMPrimPrgAdvRAMWithin SessOracleAdvRAMWithin SessPrgAdvRAMWithin SessPrimBundle SessionOverhead SessionQueryProfile SessionScenario SessionSecureAt ckaAnsBudget evalSessInSecs evalSessMPrimInSecs fig8AuthScalarBound fig8PrivScalarBound fsAuthSlotScalarBound fsPrivScalarBound fsQA hiddenSaltScalarBound multiSlotWireAnsBudget pqxdhKeyIndMPrimInSecBoundδ prngAnsBudget ptPrfAnsBudget saltPrfAnsBudget sessionAbstractBound)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open MainSecurity (BitCodec)
open MainSecurity.Complexity (AdmissibleBudget CompositionAdvice HardnessClaim SessionAdvice WeightedTerm attack_breaks_some_claim concrete_bound_of_hardness inSecOf inSecOf_and inSecOf_sigma inSecOf_ulift weightedEpsSum weightedInSecSum weightedInSecSum_le_weightedEpsSum)
open MainSecurity.Complexity.HeadlineConcrete (modelChainPrgMPrimClaim modelCkaMPrimClaim modelExpandPrgMPrimClaim modelExtractPrfMPrimClaim modelGapDhMPrimClaim modelGapSigMPrimClaim modelKemShCrMPrimClaim modelKeyIndRealMPrimClaim modelMultiWireOtccaMPrimClaim modelPrngMPrimClaim modelRootPrgMPrimClaim modelSaltPrfMPrimClaim)
open MainSecurity.RAMBound (ramWireMax)
open SignalPqxdh (AeadIndCpa AeadIndCpaAdv AuthAdversary BoundedAdv GapDhWithSign GapDhWithSignAdv GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyIndAdversary PrfChainKey PrfCkAdv PrfHmac PrfHmacAdv PrfMsgKeys PrfMsgKeysAdv Primitives QueryBudget Setup activeDhCount activeIdCount activeOpkCount activeSendCount activeSendOpkCount activeSpkCount authSpec keyIndSpec pqxdhAuthBound pqxdhKeyIndBound pqxdhKeyIndBoundActive rootKdfRoTerm)
open SignalPqxdh.Hndl (HkdfPrf HkdfPrfAdv HkdfPrfNativeRAMWithin InSecHkdfPrf InSecKemIndCca KemIndCca KemIndCcaAdv KemIndCcaNativeRAMWithin hndlHkdfPrfQueryBudget hndlKemDecQueryBudget hndlKeyIndAnsBudget)
open SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget gdhQueryBudget kemDecapsFailureTerm kemDecapsFailureTermActive pqxdhAuthAdvantageBoundδ pqxdhKeyIndAdvantageBoundActiveδ primQueryBudget)
open SignalPqxdh.Security.Abstract (AeadCpaNativeRAMWithin GapDhNativeRAMWithin GapSigNativeRAMWithin InSecAeadCpa InSecGapDh InSecGapSig InSecKemShCr InSecPrfCk InSecPrfHmac InSecPrfMsgKeys KemShCrNativeRAMWithin PqxdhAuth1KeyOverhead PqxdhAuth1KeySecureAt PqxdhHndlKeyIndSecureAt PqxdhHndlOverhead PqxdhScenario PrfCkNativeRAMWithin PrfHmacNativeRAMWithin PrfMsgKeysNativeRAMWithin pqxdhAuthMachineReq pqxdhAuthOverhead pqxdhHndlKeyIndAdvantageBoundActiveδ pqxdhHndlKeyIndBoundActive pqxdhHndlKeyIndBoundδ pqxdhHndlMachineReq pqxdhHndlOverhead)

namespace Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs


/-! ## 1. Lemma 1b — PQXDH First-Message Authentication (`PqxdhAuth1KeySecure`) -/

/-- Concrete `HardnessClaim` wrapping `InSecGapSig P w T D q_sig q_ddh q_prim ≤ eps`. -/
@[expose] noncomputable def gapSigClaim (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := GapSigEufCmaAdv
  admissible A :=
    (A.Bounded ∧ A.q_sig ≤ q_sig ∧ A.q_ddh ≤ q_ddh ∧ A.q_prim ≤ q_prim) ∧
      GapSigNativeRAMWithin w T D A
  advantage A := GapSigEufCma P P.isValidDhTriple A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecKemShCr P w T D q_prim ≤ eps`. -/
@[expose] noncomputable def kemShCrClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{1} where
  Adv := KemShCrAdv
  admissible A := (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ KemShCrNativeRAMWithin w T D A
  advantage A := KemShCr P A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecGapDh P w T D q_ddh q_sig q_prim ≤ eps`. -/
@[expose] noncomputable def gapDhClaim (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := GapDhWithSignAdv
  admissible A :=
    (A.Bounded ∧ A.q_ddh ≤ q_ddh ∧ A.q_sig ≤ q_sig ∧ A.q_prim ≤ q_prim) ∧
      GapDhNativeRAMWithin w T D A
  advantage A := GapDhWithSign P P.isValidDhTriple P.pow8 A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecPrfCk P w T D q_prim ≤ eps`. -/
@[expose] noncomputable def prfCkClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := PrfCkAdv
  admissible A := (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ PrfCkNativeRAMWithin w T D A
  advantage A := PrfChainKey P A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecPrfMsgKeys P w T D q_prf q_prim ≤ eps`. -/
@[expose] noncomputable def prfMsgKeysClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := PrfMsgKeysAdv
  admissible A :=
    (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧ PrfMsgKeysNativeRAMWithin w T D A
  advantage A := PrfMsgKeys P A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecAeadCpa P w n T D q_prim ≤ eps`. -/
@[expose] noncomputable def aeadCpaClaim (P : Primitives) (w n T D q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{1} where
  Adv := AeadIndCpaAdv
  admissible A := (A.Bounded ∧ A.q_prim ≤ q_prim) ∧ AeadCpaNativeRAMWithin w n T D A
  advantage A := AeadIndCpa P A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecPrfHmac P w T D q_prf q_prim ≤ eps`. -/
@[expose] noncomputable def prfHmacClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := PrfHmacAdv
  admissible A :=
    (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧ PrfHmacNativeRAMWithin w T D A
  advantage A := PrfHmac P A
  eps := eps

theorem inSecOf_gapSigClaim (P : Primitives) (w T D q_sig q_ddh q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapSigClaim P w T D q_sig q_ddh q_prim eps).admissible
        (gapSigClaim P w T D q_sig q_ddh q_prim eps).advantage =
      InSecGapSig P w T D q_sig q_ddh q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_kemShCrClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (kemShCrClaim P w T D q_prim eps).admissible
        (kemShCrClaim P w T D q_prim eps).advantage =
      InSecKemShCr P w T D q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_gapDhClaim (P : Primitives) (w T D q_ddh q_sig q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (gapDhClaim P w T D q_ddh q_sig q_prim eps).admissible
        (gapDhClaim P w T D q_ddh q_sig q_prim eps).advantage =
      InSecGapDh P w T D q_ddh q_sig q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_prfCkClaim (P : Primitives) (w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (prfCkClaim P w T D q_prim eps).admissible
        (prfCkClaim P w T D q_prim eps).advantage =
      InSecPrfCk P w T D q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_prfMsgKeysClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (prfMsgKeysClaim P w T D q_prf q_prim eps).admissible
        (prfMsgKeysClaim P w T D q_prf q_prim eps).advantage =
      InSecPrfMsgKeys P w T D q_prf q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_aeadCpaClaim (P : Primitives) (w n T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (aeadCpaClaim P w n T D q_prim eps).admissible
        (aeadCpaClaim P w n T D q_prim eps).advantage =
      InSecAeadCpa P w n T D q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_prfHmacClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (prfHmacClaim P w T D q_prf q_prim eps).admissible
        (prfHmacClaim P w T D q_prf q_prim eps).advantage =
      InSecPrfHmac P w T D q_prf q_prim :=
  inSecOf_and _ _ _

/-- Union-bound multiplier on `GapSig` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthSigCoeff (S : Setup) : ℝ≥0∞ :=
  (S.N_id : ℝ≥0∞)

/-- Union-bound multiplier on `KemShCr` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthKemShCrCoeff (S : Setup) : ℝ≥0∞ :=
  (S.N_spk_tot : ℝ≥0∞) * (S.N_send_tot : ℝ≥0∞)

/-- Union-bound multiplier on `GapDh` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthGapDhCoeff (S : Setup) : ℝ≥0∞ :=
  2 * ((S.N_spk_tot : ℝ≥0∞) * ((S.N_id : ℝ≥0∞) + (S.N_send_tot : ℝ≥0∞)) +
    (S.N_id : ℝ≥0∞) * (S.N_send_tot : ℝ≥0∞) +
    (S.N_opk_tot : ℝ≥0∞) * (S.N_send_opk_tot : ℝ≥0∞))

/-- Union-bound multiplier on `PrfCk` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthPrfCkCoeff (S : Setup) : ℝ≥0∞ :=
  2 * (S.N_sess_tot : ℝ≥0∞)

/-- Union-bound multiplier on `PrfMsgKeys` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthPrfMsgKeysCoeff (S : Setup) : ℝ≥0∞ :=
  2 * (S.N_sess_tot : ℝ≥0∞)

/-- Union-bound multiplier on `AeadCpa` in `pqxdhAuthBound`. -/
@[expose] noncomputable def pqxdhAuthAeadCpaCoeff (S : Setup) : ℝ≥0∞ :=
  2 * (S.N_send_tot : ℝ≥0∞)

/-- Union-bound multiplier on `PrfHmac` in `pqxdhAuthBound` (`2 * (2 * N_sess_tot) = 4 * N_sess_tot`). -/
@[expose] noncomputable def pqxdhAuthPrfHmacCoeff (S : Setup) : ℝ≥0∞ :=
  4 * (S.N_sess_tot : ℝ≥0∞)

/-- **Protocol-inherent 8-byte truncated-HMAC forgery floor (`2 * S.N_recv_tot / 2 ^ 64`):**
Signal truncates the first-message HMAC-SHA256 tag to 8 bytes (64 bits), so every honest receive
carries a `2 ^ -64` blind tag-guessing probability (`boolBias` factor `2`). Kept explicitly
separate from the cryptographic primitive and `2 ^ -250`-scale statistical terms in
`pqxdhAuth1Key_concrete_secure` and `pqxdhAuth1Key_attack_breaks_assumption`. -/
@[expose] noncomputable def pqxdhAuthMacForgeryTerm (S : Setup) : ℝ≥0∞ :=
  2 * (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64

/-- Negligible collision, root-KDF RO, and KEM decapsulation-failure statistical tail of
`pqxdhAuthAdvantageBoundδ`, excluding Signal's protocol-inherent 8-byte MAC forgery term
`pqxdhAuthMacForgeryTerm S`. -/
@[expose] noncomputable def pqxdhAuthStatTail (S : Setup) (q_roRoot : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  ((S.N_dh * (S.N_dh - 1) + S.N_send_tot * (S.N_send_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
    ((S.N_spk_tot * (S.N_spk_tot - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
    2 * (S.N_send_tot : ℝ≥0∞) * (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 +
    rootKdfRoTerm S q_roRoot +
    kemDecapsFailureTerm S δ

private theorem pqxdhAuthBoundδ_eq_weighted
    (S : Setup) (q_roRoot : ℕ) (δ eSig eKem eDh ePrfCk ePrfMsg eAead eHmac : ℝ≥0∞) :
    pqxdhAuthSigCoeff S * eSig +
        (pqxdhAuthKemShCrCoeff S * eKem +
          (pqxdhAuthGapDhCoeff S * eDh +
            (pqxdhAuthPrfCkCoeff S * ePrfCk +
              (pqxdhAuthPrfMsgKeysCoeff S * ePrfMsg +
                (pqxdhAuthAeadCpaCoeff S * eAead +
                  (pqxdhAuthPrfHmacCoeff S * eHmac + 0)))))) +
        (pqxdhAuthStatTail S q_roRoot δ + pqxdhAuthMacForgeryTerm S) =
      pqxdhAuthAdvantageBoundδ S q_roRoot δ eSig eKem eDh ePrfCk ePrfMsg eAead eHmac := by
  have hMacDist :
      (2 : ℝ≥0∞) * (2 * (S.N_sess_tot : ℝ≥0∞) * eHmac + (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64) =
        4 * (S.N_sess_tot : ℝ≥0∞) * eHmac + 2 * (S.N_recv_tot : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 64 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_assoc]
    have h22 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
    rw [h22]
  simp only [pqxdhAuthAdvantageBoundδ, pqxdhAuthBound, pqxdhKeyIndBound,
    pqxdhAuthSigCoeff, pqxdhAuthKemShCrCoeff, pqxdhAuthGapDhCoeff, pqxdhAuthPrfCkCoeff,
    pqxdhAuthPrfMsgKeysCoeff, pqxdhAuthAeadCpaCoeff, pqxdhAuthPrfHmacCoeff,
    pqxdhAuthStatTail, pqxdhAuthMacForgeryTerm, add_zero]
  rw [hMacDist]
  ac_rfl

/-- Concrete `(t, ε)` primitive hardness thresholds for all 7 standalone primitives of Lemma 1b
(`PqxdhAuth1KeySecure`): `GapSig`, `KemShCr`, `GapDh`, `PrfCk`, `PrfMsgKeys`, `AeadCpa`, and
`PrfHmac`. Signal's protocol-inherent 8-byte MAC forgery term
`pqxdhAuthMacForgeryTerm S = 2 * S.N_recv_tot / 2 ^ 64` is tracked separately from `nonMacBound`. -/
structure PqxdhAuthConcreteAssumptions where
  /-- Claimed upper bound on `InSecGapSig` at the Lemma 1b reduction budget. -/
  epsSig : ℝ≥0∞
  /-- Claimed upper bound on `InSecKemShCr` at `(2 * T_H, D_H)`. -/
  epsKemShCr : ℝ≥0∞
  /-- Claimed upper bound on `InSecGapDh` at the Lemma 1b reduction budget. -/
  epsGapDh : ℝ≥0∞
  /-- Claimed upper bound on `InSecPrfCk` at the Lemma 1b reduction budget. -/
  epsPrfCk : ℝ≥0∞
  /-- Claimed upper bound on `InSecPrfMsgKeys` at the Lemma 1b reduction budget. -/
  epsPrfMsgKeys : ℝ≥0∞
  /-- Claimed upper bound on `InSecAeadCpa` at `(res.n, 2 * T_H, D_H)`. -/
  epsAeadCpa : ℝ≥0∞
  /-- Claimed upper bound on `InSecPrfHmac` at the Lemma 1b reduction budget. -/
  epsPrfHmac : ℝ≥0∞

namespace PqxdhAuthConcreteAssumptions

/-- Standalone `GapSig` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def sigClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{0} :=
  gapSigClaim sc.P res.w ov.primSteps ov.primAdvice
    (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b) a.epsSig

/-- Standalone `KemShCr` hardness claim at `(sc, b, res, ov)` (2-stage step budget `2 * T_H`). -/
@[expose] noncomputable def kemClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{1} :=
  kemShCrClaim sc.P res.w (2 * ov.primSteps) ov.primAdvice (primQueryBudget S b) a.epsKemShCr

/-- Standalone `GapDh` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def dhClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{0} :=
  gapDhClaim sc.P res.w ov.primSteps ov.primAdvice
    (authGdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b) a.epsGapDh

/-- Standalone `PrfCk` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def prfCkClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.prfCkClaim sc.P res.w ov.primSteps ov.primAdvice
    (primQueryBudget S b) a.epsPrfCk

/-- Standalone `PrfMsgKeys` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def prfMsgKeysClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.prfMsgKeysClaim sc.P res.w ov.primSteps ov.primAdvice
    (S.N_recv_tot + 1) (primQueryBudget S b) a.epsPrfMsgKeys

/-- Standalone `AeadCpa` hardness claim at `(sc, b, res, ov)` (2-stage step budget `2 * T_H`). -/
@[expose] noncomputable def aeadCpaClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{1} :=
  HeadlineConcreteProofs.aeadCpaClaim sc.P res.w res.n (2 * ov.primSteps) ov.primAdvice
    (primQueryBudget S b) a.epsAeadCpa

/-- Standalone `PrfHmac` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def prfHmacClaim {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.prfHmacClaim sc.P res.w ov.primSteps ov.primAdvice
    (S.N_recv_tot + 1) (primQueryBudget S b) a.epsPrfHmac

/-- All 7 weighted primitive terms of Lemma 1b packaged as `List WeightedTerm.{1}`. -/
@[expose] noncomputable def weightedTerms {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    List WeightedTerm.{1} :=
  [ ⟨pqxdhAuthSigCoeff S, (a.sigClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhAuthKemShCrCoeff S, a.kemClaim sc b res ov⟩,
    ⟨pqxdhAuthGapDhCoeff S, (a.dhClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhAuthPrfCkCoeff S, (a.prfCkClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhAuthPrfMsgKeysCoeff S, (a.prfMsgKeysClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhAuthAeadCpaCoeff S, a.aeadCpaClaim sc b res ov⟩,
    ⟨pqxdhAuthPrfHmacCoeff S, (a.prfHmacClaim sc b res ov).ulift.{1}⟩ ]

/-- All 7 standalone primitive `(t, ε)` assumptions of Lemma 1b hold. -/
@[expose] def Holds {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) : Prop :=
  (a.sigClaim sc b res ov).Holds ∧
    (a.kemClaim sc b res ov).Holds ∧
    (a.dhClaim sc b res ov).Holds ∧
    (a.prfCkClaim sc b res ov).Holds ∧
    (a.prfMsgKeysClaim sc b res ov).Holds ∧
    (a.aeadCpaClaim sc b res ov).Holds ∧
    (a.prfHmacClaim sc b res ov).Holds

/-- At least one of the 7 Lemma 1b primitives (`GapSig`, `KemShCr`, `GapDh`, `PrfCk`,
`PrfMsgKeys`, `AeadCpa`, `PrfHmac`) is broken by an explicit admissible Word-RAM adversary
strictly exceeding its claimed `ε_i`. -/
@[expose] def AnyBroken {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) : Prop :=
  (a.sigClaim sc b res ov).Broken ∨
    (a.kemClaim sc b res ov).Broken ∨
    (a.dhClaim sc b res ov).Broken ∨
    (a.prfCkClaim sc b res ov).Broken ∨
    (a.prfMsgKeysClaim sc b res ov).Broken ∨
    (a.aeadCpaClaim sc b res ov).Broken ∨
    (a.prfHmacClaim sc b res ov).Broken

/-- Cryptographic + statistical portion of the Lemma 1b bound, explicitly **excluding** Signal's
protocol-inherent 8-byte MAC forgery term `pqxdhAuthMacForgeryTerm S = 2 * S.N_recv_tot / 2 ^ 64`. -/
@[expose] noncomputable def nonMacBound {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget) : ℝ≥0∞ :=
  pqxdhAuthSigCoeff S * a.epsSig +
    pqxdhAuthKemShCrCoeff S * a.epsKemShCr +
    pqxdhAuthGapDhCoeff S * a.epsGapDh +
    pqxdhAuthPrfCkCoeff S * a.epsPrfCk +
    pqxdhAuthPrfMsgKeysCoeff S * a.epsPrfMsgKeys +
    pqxdhAuthAeadCpaCoeff S * a.epsAeadCpa +
    pqxdhAuthPrfHmacCoeff S * a.epsPrfHmac +
    pqxdhAuthStatTail S b.q_roRoot sc.δ_kem

/-- Full closed-form Lemma 1b bound: `a.nonMacBound sc b + pqxdhAuthMacForgeryTerm S`. -/
@[expose] noncomputable def totalBound {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget) : ℝ≥0∞ :=
  a.nonMacBound sc b + pqxdhAuthMacForgeryTerm S

theorem totalBound_eq_pqxdhAuthAdvantageBoundδ {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget) :
    a.totalBound sc b =
      pqxdhAuthAdvantageBoundδ S b.q_roRoot sc.δ_kem
        a.epsSig a.epsKemShCr a.epsGapDh a.epsPrfCk a.epsPrfMsgKeys a.epsAeadCpa a.epsPrfHmac := by
  rw [← pqxdhAuthBoundδ_eq_weighted]
  simp only [totalBound, nonMacBound, add_zero]
  ac_rfl

theorem weightedInSecSum_add_stat_add_mac {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    weightedInSecSum (a.weightedTerms sc b res ov) +
        (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) =
      sc.auth1KeyInSecBound b res ov := by
  simp only [weightedTerms, weightedInSecSum, MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    sigClaim, kemClaim, dhClaim, prfCkClaim, prfMsgKeysClaim, aeadCpaClaim, prfHmacClaim,
    inSecOf_gapSigClaim, inSecOf_kemShCrClaim, inSecOf_gapDhClaim, inSecOf_prfCkClaim,
    inSecOf_prfMsgKeysClaim, inSecOf_aeadCpaClaim, inSecOf_prfHmacClaim]
  exact pqxdhAuthBoundδ_eq_weighted S b.q_roRoot sc.δ_kem _ _ _ _ _ _ _

theorem weightedEpsSum_add_stat_add_mac {S : Setup} (a : PqxdhAuthConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b)) (ov : PqxdhAuth1KeyOverhead) :
    weightedEpsSum (a.weightedTerms sc b res ov) +
        (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) =
      a.nonMacBound sc b + pqxdhAuthMacForgeryTerm S := by
  simp only [weightedTerms, weightedEpsSum, MainSecurity.Complexity.HardnessClaim.ulift,
    sigClaim, kemClaim, dhClaim, prfCkClaim, prfMsgKeysClaim, aeadCpaClaim, prfHmacClaim,
    gapSigClaim, kemShCrClaim, gapDhClaim, HeadlineConcreteProofs.prfCkClaim,
    HeadlineConcreteProofs.prfMsgKeysClaim, HeadlineConcreteProofs.aeadCpaClaim,
    HeadlineConcreteProofs.prfHmacClaim, nonMacBound, add_zero]
  ac_rfl

end PqxdhAuthConcreteAssumptions

/-- **Lemma 1b forward concrete `(t, ε) → (t', ε')` security theorem (`PqxdhAuth1KeySecure`):**
if all 7 standalone primitive `(t, ε)` assumptions hold at `(T_H, D_H)` and
`assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget` (keeping Signal's
protocol-inherent 8-byte MAC forgery term `2 * S.N_recv_tot / 2 ^ 64` explicit), then every
admissible Word-RAM `AuthAdversary` achieves `sc.auth1KeyAdvantage A.1 ≤ epsTarget`. -/
theorem pqxdhAuth1Key_concrete_secure {D_red : ℕ} {S : Setup}
    (hSec : PqxdhAuth1KeySecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhAuthConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc b res (pqxdhAuthOverhead D_red S b res))
    (hBudget : assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget) :
    ∀ (A : BoundedAdv (AuthAdversary S) b),
      res.Realizes (authSpec S) res.n b.q_total A.1.run →
      sc.auth1KeyAdvantage A.1 ≤ epsTarget := by
  intro A hRAM
  let ov := pqxdhAuthOverhead D_red S b res
  have hRed :
      sc.auth1KeyAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) +
          (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) := by
    rw [assump.weightedInSecSum_add_stat_add_mac sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) +
          (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) ≤
        epsTarget := by
    rw [assump.weightedEpsSum_add_stat_add_mac sc b res ov]
    exact hBudget
  refine concrete_bound_of_hardness hRed ?_ hBudget'
  intro t ht
  simp only [PqxdhAuthConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.1
  · exact hHolds.2.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.2.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.2.2.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.2.2.2.1
  · exact hHolds.2.2.2.2.2.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.2.2.2.2.2

/-- **Lemma 1b contrapositive refutation theorem (`PqxdhAuth1KeySecure`):**
any admissible Word-RAM `AuthAdversary` strictly beating `epsTarget` (where `epsTarget` dominates
`assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S`, keeping Signal's 8-byte MAC forgery floor
`2 * S.N_recv_tot / 2 ^ 64` explicit) witnesses an explicit admissible Word-RAM adversary breaking
at least one of the 7 primitives (`GapSig`, `KemShCr`, `GapDh`, `PrfCk`, `PrfMsgKeys`, `AeadCpa`,
`PrfHmac`) strictly beyond its claimed `ε_i`. -/
theorem pqxdhAuth1Key_attack_breaks_assumption {D_red : ℕ} {S : Setup}
    (hSec : PqxdhAuth1KeySecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhAuthMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhAuthConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.nonMacBound sc b + pqxdhAuthMacForgeryTerm S ≤ epsTarget)
    (A : BoundedAdv (AuthAdversary S) b)
    (hRAM : res.Realizes (authSpec S) res.n b.q_total A.1.run)
    (hAttack : epsTarget < sc.auth1KeyAdvantage A.1) :
    assump.AnyBroken sc b res (pqxdhAuthOverhead D_red S b res) := by
  let ov := pqxdhAuthOverhead D_red S b res
  have hRed :
      sc.auth1KeyAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) +
          (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) := by
    rw [assump.weightedInSecSum_add_stat_add_mac sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) +
          (pqxdhAuthStatTail S b.q_roRoot sc.δ_kem + pqxdhAuthMacForgeryTerm S) ≤
        epsTarget := by
    rw [assump.weightedEpsSum_add_stat_add_mac sc b res ov]
    exact hBudget
  rcases attack_breaks_some_claim hRed hBudget' hAttack with ⟨t, ht, hBreak⟩
  simp only [PqxdhAuthConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak)
  · exact Or.inr (Or.inl hBreak)
  · exact Or.inr (Or.inr (Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hBreak)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak))))))

/-! ## 2. Lemma 2 — Single-Session Double Ratchet + SPQR V1 (`SessionSecure`) -/

section SessionStandaloneClaims

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

/-- Standalone CKA `HardnessClaim` over `sessPrimSpec ℓ Pt`, uniformly across `h_ep ≤ qep + 2`. -/
@[expose] noncomputable def ckaClaim (sP : SessPrimBundle ℓ Pt) (qep q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := Σ _h_ep : ℕ, CryptoGames.CKA.Adversary (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt
  admissible p :=
    p.1 ≤ qep + 2 ∧
      (CryptoGames.CKA.MakesAtMostQueries p.2 (2 + 2 * q) ∧
        SessOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget sP w T D (2 + 2 * q) q_prim p.2)
  advantage p := CryptoGames.CKA.advantage (dhScheme sP.Dh) 1 p.1 p.2
  eps := eps

/-- Standalone PRF-PRNG `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def prngClaim (sP : SessPrimBundle ℓ Pt) (q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := CryptoGames.PRFPRNG.Adversary (BitVec 256) Pt (BitVec 256)
  admissible B :=
    CryptoGames.PRFPRNG.MakesAtMostQueries B (min (2 + 2 * q) (q + 3)) ∧
      SessOracleAdvRAMWithin ℓ Pt (PrngGA Pt) prngAnsBudget sP w T D
        (min (2 + 2 * q) (q + 3)) q_prim B
  advantage B := CryptoGames.PRFPRNG.advantage (rootPRNG sP.C.F sP.encPt) B
  eps := eps

/-- Standalone Chain-KDF PRG `HardnessClaim` over `sessPrimSpec ℓ Pt`, uniformly across
`idx < fsSlotCount (fsQA q)`. -/
@[expose] noncomputable def chainPrgClaim (sP : SessPrimBundle ℓ Pt) (q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := Σ _idx : ℕ, PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible p :=
    p.1 < fsSlotCount (fsQA q) ∧ SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim p.2
  advantage p := (lChainPRG sP.C.F p.1).prgAdvantage p.2
  eps := eps

/-- Standalone Salt-PRF `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def saltPrfClaim (sP : SessPrimBundle ℓ Pt) (q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := CryptoGames.MACScheme.PRFAdversary Salt32 DerivedMessageKeys
  admissible B :=
    SessOracleAdvRAMWithin ℓ Pt SaltPrfGA saltPrfAnsBudget sP w T D (fsQA q) q_prim B
  advantage B := (lSaltPRF32 sP.C.F).prfAdvantage B
  eps := eps

/-- Standalone multi-slot wire OT-CCA AEAD `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def multiWireOtccaClaim (sP : SessPrimBundle ℓ Pt) (q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := OracleComp (unifSpec + MultiSlotWireGA Pt ℓ) Bool
  admissible B :=
    SessOracleAdvRAMWithin ℓ Pt (MultiSlotWireGA Pt ℓ) (multiSlotWireAnsBudget ℓ) sP w T D
      (fsQA q) q_prim B
  advantage B :=
    (lWire sP.C protoSignalCodec ℓ).multiWireOtccaAdvantage
      (lMultiWireRedOfIds sP.C protoSignalCodec ℓ sP.encT B)
  eps := eps

/-- Standalone Root-KDF PRG `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def rootPrgClaim (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible B := SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B
  advantage B := (rootKdfAsPrg sP.C.F (sP.encPt 0)).prgAdvantage B
  eps := eps

/-- Standalone HKDF-Extract PRF `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def extractPrfClaim (sP : SessPrimBundle ℓ Pt) (q w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := CryptoGames.MACScheme.PRFAdversary Pt (BitVec 256)
  admissible B :=
    SessOracleAdvRAMWithin ℓ Pt (PtPrfGA Pt) ptPrfAnsBudget sP w T D (q + 1) q_prim B
  advantage B := (extractPRF sP.C.F sP.encPt).prfAdvantage B
  eps := eps

/-- Standalone HKDF-Expand PRG `HardnessClaim` over `sessPrimSpec ℓ Pt`. -/
@[expose] noncomputable def expandPrgClaim (sP : SessPrimBundle ℓ Pt) (w T D q_prim : ℕ)
    (eps : ℝ≥0∞) : HardnessClaim.{0} where
  Adv := PRGScheme.PRGAdversary (BitVec 256 × BitVec 256)
  admissible B := SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B
  advantage B := (CryptoGames.Ratchet.expandPRG sP.C.F).prgAdvantage B
  eps := eps

theorem inSecOf_ckaClaim (sP : SessPrimBundle ℓ Pt) (qep q w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (ckaClaim ℓ Pt sP qep q w T D q_prim eps).admissible
        (ckaClaim ℓ Pt sP qep q w T D q_prim eps).advantage =
      (evalSessInSecs ℓ Pt sP qep q w T D q_prim).cka := by
  dsimp only [ckaClaim, evalSessInSecs, InSecCka]
  exact inSecOf_sigma
    (fun h_ep => h_ep ≤ qep + 2)
    (fun _ B => CryptoGames.CKA.MakesAtMostQueries B (2 + 2 * q) ∧
      SessOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget sP w T D (2 + 2 * q) q_prim B)
    (fun h_ep B => CryptoGames.CKA.advantage (dhScheme sP.Dh) 1 h_ep B)

theorem inSecOf_chainPrgClaim (sP : SessPrimBundle ℓ Pt) (qep q w T D q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (chainPrgClaim ℓ Pt sP q w T D q_prim eps).admissible
        (chainPrgClaim ℓ Pt sP q w T D q_prim eps).advantage =
      (evalSessInSecs ℓ Pt sP qep q w T D q_prim).chainPrg := by
  dsimp only [chainPrgClaim, evalSessInSecs, InSecChainPrg]
  exact inSecOf_sigma
    (fun idx => idx < fsSlotCount (fsQA q))
    (fun _ B => SessPrgAdvRAMWithin ℓ Pt sP w T D q_prim B)
    (fun idx B => (lChainPRG sP.C.F idx).prgAdvantage B)

end SessionStandaloneClaims

/-- Monotonicity of `sessionAbstractBound` in all 8 components of `SessInSecValues`. -/
theorem sessionAbstractBound_mono {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞) {E₁ E₂ : SessInSecValues}
    (hCka : E₁.cka ≤ E₂.cka) (hPrng : E₁.prng ≤ E₂.prng)
    (hChain : E₁.chainPrg ≤ E₂.chainPrg) (hSalt : E₁.saltPrf ≤ E₂.saltPrf)
    (hWire : E₁.multiWireOtcca ≤ E₂.multiWireOtcca) (hRoot : E₁.rootPrg ≤ E₂.rootPrg)
    (hExt : E₁.extractPrf ≤ E₂.extractPrf) (hExp : E₁.expandPrg ≤ E₂.expandPrg) :
    sessionAbstractBound C Dh encPt qep q δ E₁ ≤ sessionAbstractBound C Dh encPt qep q δ E₂ := by
  have hSlot : ∀ qR, fsAuthSlotScalarBound qR E₁ ≤ fsAuthSlotScalarBound qR E₂ := fun qR => by
    unfold fsAuthSlotScalarBound
    exact add_le_add
      (Finset.sum_le_sum fun _ _ => add_le_add hChain (mul_le_mul_right hSalt 2))
      (mul_le_mul_right hWire 2)
  have hPriv : ∀ qR qd, fsPrivScalarBound C qR qd E₁ ≤ fsPrivScalarBound C qR qd E₂ :=
    fun qR qd => add_le_add_left (mul_le_mul_right (hSlot qR) 2) _
  have hHidden : hiddenSaltScalarBound C Dh encPt qep q δ E₁ ≤
      hiddenSaltScalarBound C Dh encPt qep q δ E₂ := by
    unfold hiddenSaltScalarBound
    dsimp only
    refine add_le_add_left (add_le_add_left (add_le_add (add_le_add ?_ ?_) ?_) _) _
    · exact Finset.sum_le_sum fun _ _ =>
        add_le_add_left (add_le_add (add_le_add hCka hPrng) (Finset.sum_le_sum fun _ _ => hSlot _)) _
    · exact Finset.sum_le_sum fun _ _ =>
        add_le_add_left (add_le_add (add_le_add hCka hPrng) (Finset.sum_le_sum fun _ _ => hSlot _)) _
    · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        add_le_add_left
          (add_le_add hCka (Finset.sum_le_sum fun _ _ =>
            add_le_add hPrng (Finset.sum_le_sum fun _ _ => mul_le_mul_right (hSlot _) 2))) _
  have hAuth : fig8AuthScalarBound C qep q E₁ ≤ fig8AuthScalarBound C qep q E₂ := by
    unfold fig8AuthScalarBound
    dsimp only
    exact mul_le_mul_right
      (Finset.sum_le_sum fun _ _ =>
        add_le_add_left
          (add_le_add hCka
            (Finset.sum_le_sum fun _ _ =>
              add_le_add (mul_le_mul_right hPrng 2) (Finset.sum_le_sum fun _ _ => hSlot _))) _) 2
  have hFigPriv : fig8PrivScalarBound C qep q E₁ ≤ fig8PrivScalarBound C qep q E₂ := by
    unfold fig8PrivScalarBound
    dsimp only
    exact mul_le_mul_right
      (Finset.sum_le_sum fun _ _ =>
        add_le_add
          (add_le_add
            (Finset.sum_le_sum fun _ _ =>
              add_le_add (add_le_add (mul_le_mul_right hCka 2) (mul_le_mul_right hCka 2))
                (mul_le_mul_right hPrng 2))
            (hPriv _ _))
          (mul_le_mul_right (hPriv _ _) 2)) 2
  unfold sessionAbstractBound
  refine add_le_add (add_le_add (add_le_add ?_ (mul_le_mul_right hExt 2)) (mul_le_mul_right hExt 2))
    (mul_le_mul_right ?_ 2)
  · exact add_le_add
      (add_le_add
        (add_le_add
          (add_le_add_left (add_le_add (mul_le_mul_right hAuth 2) hFigPriv) _)
          (mul_le_mul_right (add_le_add_left hRoot _) 2))
        (mul_le_mul_right hHidden 2))
      (mul_le_mul_right hRoot 2)
  · exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_right (Finset.sum_le_sum fun _ _ => add_le_add hExp hExt) _) _) _) _) _

/-- Concrete `(t, ε)` primitive hardness thresholds for all 8 single-session primitives of Lemma 2
(`SessionSecure`): `Cka`, `Prng`, `ChainPrg`, `SaltPrf`, `WireOtcca`, `RootPrg`, `ExtractPrf`,
and `ExpandPrg`. -/
structure SessionConcreteAssumptions where
  /-- Claimed upper bound on `InSecCka` across heal epochs `h_ep ≤ qep + 2`. -/
  epsCka : ℝ≥0∞
  /-- Claimed upper bound on `InSecPrng` (`rootPRNG`). -/
  epsPrng : ℝ≥0∞
  /-- Claimed upper bound on `InSecChainPrg` across `idx < fsSlotCount (fsQA q)`. -/
  epsChainPrg : ℝ≥0∞
  /-- Claimed upper bound on `InSecSaltPrf` (`lSaltPRF32`). -/
  epsSaltPrf : ℝ≥0∞
  /-- Claimed upper bound on `InSecMultiWireOtcca` (`lWire`). -/
  epsMultiWireOtcca : ℝ≥0∞
  /-- Claimed upper bound on `InSecRootPrg` (`rootKdfAsPrg`). -/
  epsRootPrg : ℝ≥0∞
  /-- Claimed upper bound on `InSecExtractPrf` (`extractPRF`). -/
  epsExtractPrf : ℝ≥0∞
  /-- Claimed upper bound on `InSecExpandPrg` (`Ratchet.expandPRG`). -/
  epsExpandPrg : ℝ≥0∞

namespace SessionConcreteAssumptions

/-- Package the 8 scalar thresholds as `SessInSecValues`. -/
@[expose] def toValues (a : SessionConcreteAssumptions) : SessInSecValues where
  cka := a.epsCka
  prng := a.epsPrng
  chainPrg := a.epsChainPrg
  saltPrf := a.epsSaltPrf
  multiWireOtcca := a.epsMultiWireOtcca
  rootPrg := a.epsRootPrg
  extractPrf := a.epsExtractPrf
  expandPrg := a.epsExpandPrg

/-- Build `SessionConcreteAssumptions` from a `SessInSecValues` record. -/
@[expose] def ofValues (v : SessInSecValues) : SessionConcreteAssumptions where
  epsCka := v.cka
  epsPrng := v.prng
  epsChainPrg := v.chainPrg
  epsSaltPrf := v.saltPrf
  epsMultiWireOtcca := v.multiWireOtcca
  epsRootPrg := v.rootPrg
  epsExtractPrf := v.extractPrf
  epsExpandPrg := v.expandPrg

/-- All 8 standalone Session primitive hardness claims hold at `(sc, qp, w, ov)`. -/
@[expose] def Holds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (a : SessionConcreteAssumptions) (sc : SessionScenario Pt ℓ)
    (qp : SessionQueryProfile) (w : ℕ) (ov : SessionOverhead) : Prop :=
  let sP := sc.primBundle
  (ckaClaim ℓ Pt sP sc.qep qp.q w ov.T_H ov.D_H ov.primCap a.epsCka).Holds ∧
  (prngClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsPrng).Holds ∧
  (chainPrgClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsChainPrg).Holds ∧
  (saltPrfClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsSaltPrf).Holds ∧
  (multiWireOtccaClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsMultiWireOtcca).Holds ∧
  (rootPrgClaim ℓ Pt sP w ov.T_H ov.D_H ov.primCap a.epsRootPrg).Holds ∧
  (extractPrfClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsExtractPrf).Holds ∧
  (expandPrgClaim ℓ Pt sP w ov.T_H ov.D_H ov.primCap a.epsExpandPrg).Holds

/-- At least one of the 8 standalone Session primitives is broken by an explicit admissible
Word-RAM adversary strictly exceeding its claimed `ε_i`. -/
@[expose] def AnyBroken {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    [Inhabited Pt] {ℓ : ℕ} (a : SessionConcreteAssumptions) (sc : SessionScenario Pt ℓ)
    (qp : SessionQueryProfile) (w : ℕ) (ov : SessionOverhead) : Prop :=
  let sP := sc.primBundle
  (ckaClaim ℓ Pt sP sc.qep qp.q w ov.T_H ov.D_H ov.primCap a.epsCka).Broken ∨
  (prngClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsPrng).Broken ∨
  (chainPrgClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsChainPrg).Broken ∨
  (saltPrfClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsSaltPrf).Broken ∨
  (multiWireOtccaClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsMultiWireOtcca).Broken ∨
  (rootPrgClaim ℓ Pt sP w ov.T_H ov.D_H ov.primCap a.epsRootPrg).Broken ∨
  (extractPrfClaim ℓ Pt sP qp.q w ov.T_H ov.D_H ov.primCap a.epsExtractPrf).Broken ∨
  (expandPrgClaim ℓ Pt sP w ov.T_H ov.D_H ov.primCap a.epsExpandPrg).Broken

/-- Closed-form single-session bound `sessionAbstractBound` evaluated at `a.toValues`. -/
@[expose] noncomputable def totalBound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (a : SessionConcreteAssumptions)
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile) : ℝ≥0∞ :=
  sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep qp.q sc.δ_dh a.toValues

theorem not_anyBroken_iff_holds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (a : SessionConcreteAssumptions)
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile) (w : ℕ) (ov : SessionOverhead) :
    ¬ a.AnyBroken sc qp w ov ↔ a.Holds sc qp w ov := by
  constructor
  · intro hNo
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken] <;>
      intro hB
    · exact hNo (Or.inl hB)
    · exact hNo (Or.inr (Or.inl hB))
    · exact hNo (Or.inr (Or.inr (Or.inl hB)))
    · exact hNo (Or.inr (Or.inr (Or.inr (Or.inl hB))))
    · exact hNo (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))
    · exact hNo (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))))
    · exact hNo (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))))
    · exact hNo (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB)))))))
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hBrk
    rcases hBrk with hB | hB | hB | hB | hB | hB | hB | hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h1 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h2 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h3 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h4 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h5 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h6 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h7 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h8 hB

theorem sessionBound_le_of_holds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ} (a : SessionConcreteAssumptions)
    (advice : SessionAdvice) (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (hHolds : a.Holds sc qp res.w (sc.overhead advice qp res)) :
    sc.sessionBound qp (sc.overhead advice qp res) ≤ a.totalBound sc qp := by
  dsimp only [CryptoVerification.E2E.Abstract.SessionScenario.sessionBound, CryptoVerification.E2E.Abstract.SessionScenario.overhead, totalBound, toValues]
  rcases hHolds with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_ckaClaim] at h1
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_chainPrgClaim] at h3
  exact sessionAbstractBound_mono _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8

end SessionConcreteAssumptions

/-- **Lemma 2 forward concrete `(t, ε) → (t', ε')` security theorem (`SessionSecure`):**
if all 8 standalone Session primitive `(t, ε)` assumptions hold at `(T_H, D_H, primCap)` and
`assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget`, then `sc.advantage A ≤ epsTarget`. -/
theorem session_concrete_secure {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : SessionAdvice} {ℓ : ℕ}
    (hSec : SessionSecureAt (Pt := Pt) advice ℓ)
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ)
    (hQ : CryptoGames.SM.MakesAtMostQueries A qp.q)
    (hHC : SMHonestSendCoins A)
    (hRAM : res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A)
    (assump : SessionConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc qp res.w (sc.overhead advice qp res))
    (hBudget : assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget) :
    sc.advantage A ≤ epsTarget := by
  have hLe := hSec sc qp res A hQ hHC hRAM
  have hBound := assump.sessionBound_le_of_holds advice sc qp res hHolds
  exact hLe.trans ((add_le_add_left hBound (sc.spqrKemFailTerm qp)).trans hBudget)

/-- **Lemma 2 contrapositive refutation theorem (`SessionSecure`):**
any admissible Word-RAM single-session adversary `A` strictly beating `epsTarget` (where
`assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget`) witnesses an explicit admissible
Word-RAM adversary breaking at least one of the 8 standalone Session primitives beyond its claimed
`ε_i`. -/
theorem session_attack_breaks_assumption {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : SessionAdvice} {ℓ : ℕ}
    (hSec : SessionSecureAt (Pt := Pt) advice ℓ)
    (sc : SessionScenario Pt ℓ) (qp : SessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq qp))
    (A : SessAdvA ℓ)
    (hQ : CryptoGames.SM.MakesAtMostQueries A qp.q)
    (hHC : SMHonestSendCoins A)
    (hRAM : res.RealizesBudget (SessGA ℓ) sc.gameAnsBudget qp.q A)
    (assump : SessionConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc qp + sc.spqrKemFailTerm qp ≤ epsTarget)
    (hAttack : epsTarget < sc.advantage A) :
    assump.AnyBroken sc qp res.w (sc.overhead advice qp res) := by
  by_contra hNoBreak
  have hHolds : assump.Holds sc qp res.w (sc.overhead advice qp res) :=
    (assump.not_anyBroken_iff_holds sc qp res.w (sc.overhead advice qp res)).mp hNoBreak
  exact not_lt_of_ge
    (session_concrete_secure hSec sc qp res A hQ hHC hRAM assump hHolds hBudget) hAttack


/-! ## 3. Lemma 3 — Multi-Session Composed Model (`ModelSecure`, Clauses 1 & 2) -/

section ModelMPrimClaims

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

theorem inSecOf_modelGapSigMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_sig q_ddh q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (modelGapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps).admissible
        (modelGapSigMPrimClaim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess eps).advantage =
      InSecGapSigMPrim ℓ Pt MP w T D q_sig q_ddh q_prim q_sess :=
  inSecOf_and _ _ _

theorem inSecOf_modelKemShCrMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (modelKemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps).admissible
        (modelKemShCrMPrimClaim ℓ Pt MP w T D q_prim q_sess eps).advantage =
      InSecKemShCrMPrim ℓ Pt MP w T D q_prim q_sess :=
  inSecOf_and _ _ _

theorem inSecOf_modelGapDhMPrimClaim (MP : ModelPrimBundle ℓ Pt)
    (w T D q_ddh q_sig q_prim q_sess : ℕ) (eps : ℝ≥0∞) :
    inSecOf (modelGapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps).admissible
        (modelGapDhMPrimClaim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess eps).advantage =
      InSecGapDhMPrim ℓ Pt MP w T D q_ddh q_sig q_prim q_sess :=
  inSecOf_and _ _ _


theorem inSecOf_modelCkaMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) :
    inSecOf (modelCkaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps).admissible
        (modelCkaMPrimClaim ℓ Pt MP qep q w T D q_mprim eps).advantage =
      (evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim).cka := by
  dsimp only [modelCkaMPrimClaim, evalSessMPrimInSecs]
  exact inSecOf_sigma
    (fun h_ep => h_ep ≤ qep + 2)
    (fun _ B => CryptoGames.CKA.MakesAtMostQueries B (2 + 2 * q) ∧
      SessMPrimOracleAdvRAMWithin ℓ Pt (CkaGA Pt) ckaAnsBudget MP w T D (2 + 2 * q) q_mprim B)
    (fun h_ep B => CryptoGames.CKA.advantage (dhScheme MP.sP.Dh) 1 h_ep B)

theorem inSecOf_modelChainPrgMPrimClaim (MP : ModelPrimBundle ℓ Pt) (qep q w T D q_mprim : ℕ)
    (eps : ℝ≥0∞) :
    inSecOf (modelChainPrgMPrimClaim ℓ Pt MP q w T D q_mprim eps).admissible
        (modelChainPrgMPrimClaim ℓ Pt MP q w T D q_mprim eps).advantage =
      (evalSessMPrimInSecs ℓ Pt MP qep q w T D q_mprim).chainPrg := by
  dsimp only [modelChainPrgMPrimClaim, evalSessMPrimInSecs]
  exact inSecOf_sigma
    (fun idx => idx < fsSlotCount (fsQA q))
    (fun _ B => SessMPrimPrgAdvRAMWithin ℓ Pt MP w T D q_mprim B)
    (fun idx B => (lChainPRG MP.sP.C.F idx).prgAdvantage B)

end ModelMPrimClaims

/-- Active-count `GapSig` multiplier in `pqxdhKeyIndBoundActive` (used by Clause 2 of Lemma 3). -/
@[expose] noncomputable def keyIndActiveSigCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  (activeIdCount S q_on : ℝ≥0∞)

/-- Active-count `KemShCr` multiplier in `pqxdhKeyIndBoundActive` (used by Clause 2 of Lemma 3). -/
@[expose] noncomputable def keyIndActiveKemShCrCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  (activeSpkCount S q_on : ℝ≥0∞) * (activeSendCount S q_on : ℝ≥0∞)

/-- Active-count `GapDh` multiplier in `pqxdhKeyIndBoundActive` (used by Clause 2 of Lemma 3). -/
@[expose] noncomputable def keyIndActiveGapDhCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  let n_id := activeIdCount S q_on
  let n_spk := activeSpkCount S q_on
  let n_opk := activeOpkCount S q_on
  let n_send := activeSendCount S q_on
  let n_send_opk := activeSendOpkCount S q_on
  2 * ((n_spk : ℝ≥0∞) * ((n_id : ℝ≥0∞) + (n_send : ℝ≥0∞)) +
    (n_id : ℝ≥0∞) * (n_send : ℝ≥0∞) +
    (n_opk : ℝ≥0∞) * (n_send_opk : ℝ≥0∞))

/-- Active-count collision + KEM decapsulation-failure tail of `pqxdhKeyIndAdvantageBoundActiveδ`. -/
@[expose] noncomputable def keyIndActiveStatTerm (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  let n_spk := activeSpkCount S q_on
  let n_send := activeSendCount S q_on
  let n_dh := activeDhCount S q_on
  ((n_dh * (n_dh - 1) + n_send * (n_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
    ((n_spk * (n_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
    kemDecapsFailureTermActive S q_on δ

private theorem keyIndBoundActiveδ_eq_weighted
    (S : Setup) (q_on : ℕ) (δ eSig eKem eDh : ℝ≥0∞) :
    keyIndActiveSigCoeff S q_on * eSig +
        (keyIndActiveKemShCrCoeff S q_on * eKem +
          (keyIndActiveGapDhCoeff S q_on * eDh + 0)) +
        keyIndActiveStatTerm S q_on δ =
      pqxdhKeyIndAdvantageBoundActiveδ S q_on δ eSig eKem eDh := by
  simp only [pqxdhKeyIndAdvantageBoundActiveδ, pqxdhKeyIndBoundActive,
    keyIndActiveSigCoeff, keyIndActiveKemShCrCoeff, keyIndActiveGapDhCoeff,
    keyIndActiveStatTerm, add_zero]
  ac_rfl

/-- Concrete Clause-2 PQXDH `MPrim` primitive thresholds `(epsSig, epsKemShCr, epsGapDh)` for
Lemma 3 (`ModelSecure`). -/
structure ModelPqxdhMPrimAssumptions where
  epsSig : ℝ≥0∞
  epsKemShCr : ℝ≥0∞
  epsGapDh : ℝ≥0∞

namespace ModelPqxdhMPrimAssumptions

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ}

@[expose] noncomputable def sigClaim (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  modelGapSigMPrimClaim ℓ Pt sc.primBundle w ov.T_prim ov.D_prim
    (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b_ki)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsSig

@[expose] noncomputable def kemClaim (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : HardnessClaim.{1} :=
  let b_ki := qp.b_ki S
  modelKemShCrMPrimClaim ℓ Pt sc.primBundle w (2 * ov.T_prim) ov.D_prim
    (primQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsKemShCr

@[expose] noncomputable def dhClaim (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : HardnessClaim.{0} :=
  let b_ki := qp.b_ki S
  modelGapDhMPrimClaim ℓ Pt sc.primBundle w ov.T_prim ov.D_prim
    (gdhQueryBudget S b_ki) (2 * min S.N_spk_tot S.N_recv)
    (gdhPrimQueryBudget S b_ki + ov.cAdvK) ov.cAdvK a.epsGapDh

/-- The 3 weighted Clause-2 PQXDH `MPrim` terms packaged as `List WeightedTerm.{1}`. -/
@[expose] noncomputable def weightedTerms (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : List WeightedTerm.{1} :=
  let b_ki := qp.b_ki S
  [ ⟨keyIndActiveSigCoeff S b_ki.q_on, (a.sigClaim sc qp w ov).ulift.{1}⟩,
    ⟨keyIndActiveKemShCrCoeff S b_ki.q_on, a.kemClaim sc qp w ov⟩,
    ⟨keyIndActiveGapDhCoeff S b_ki.q_on, (a.dhClaim sc qp w ov).ulift.{1}⟩ ]

/-- All 3 Clause-2 PQXDH `MPrim` primitive `(t, ε)` assumptions hold. -/
@[expose] def Holds (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : Prop :=
  (a.sigClaim sc qp w ov).Holds ∧
    (a.kemClaim sc qp w ov).Holds ∧
    (a.dhClaim sc qp w ov).Holds

/-- At least one of `GapSigMPrim`, `KemShCrMPrim`, or `GapDhMPrim` is broken by an explicit
admissible Word-RAM adversary. -/
@[expose] def AnyBroken (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : Prop :=
  (a.sigClaim sc qp w ov).Broken ∨
    (a.kemClaim sc qp w ov).Broken ∨
    (a.dhClaim sc qp w ov).Broken

/-- Closed-form Clause-2 PQXDH bound evaluated at `(epsSig, epsKemShCr, epsGapDh)`. -/
@[expose] noncomputable def totalBound (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  pqxdhKeyIndAdvantageBoundActiveδ S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

theorem weightedInSecSum_add_stat (a : ModelPqxdhMPrimAssumptions)
    (advice : CompositionAdvice) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp)) :
    let ov := sc.overhead advice qp res
    weightedInSecSum (a.weightedTerms sc qp res.w ov) +
        keyIndActiveStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      ov.pqxdhPrimBound := by
  simp only [weightedTerms, weightedInSecSum, MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    sigClaim, kemClaim, dhClaim, CryptoVerification.E2E.Abstract.CompositionScenario.overhead, pqxdhKeyIndMPrimInSecBoundδ,
    inSecOf_modelGapSigMPrimClaim, inSecOf_modelKemShCrMPrimClaim, inSecOf_modelGapDhMPrimClaim]
  exact keyIndBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem _ _ _

theorem weightedEpsSum_add_stat (a : ModelPqxdhMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) :
    weightedEpsSum (a.weightedTerms sc qp w ov) +
        keyIndActiveStatTerm S (qp.b_ki S).q_on sc.δ_kem =
      a.totalBound sc qp := by
  simp only [weightedTerms, weightedEpsSum, MainSecurity.Complexity.HardnessClaim.ulift, sigClaim, kemClaim, dhClaim,
    modelGapSigMPrimClaim, modelKemShCrMPrimClaim, modelGapDhMPrimClaim, totalBound]
  exact keyIndBoundActiveδ_eq_weighted S (qp.b_ki S).q_on sc.δ_kem a.epsSig a.epsKemShCr a.epsGapDh

end ModelPqxdhMPrimAssumptions

/-- Per-session concrete `(t_sess, ε_{k,j})` hardness thresholds for all `qStart` promoted sessions
of a Lemma 3 (`ModelSecure`) multi-session run. -/
structure ModelSessionMPrimAssumptions where
  /-- Claimed 8-tuple of Session primitive thresholds for promoted session `k < qStart`. -/
  sessEps : ℕ → SessInSecValues

namespace ModelSessionMPrimAssumptions

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  {S : Setup} {ℓ : ℕ}

/-- All 8 Session `MPrim` primitive hardness claims hold for promoted session `k`. -/
@[expose] def HoldsAt (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) (k : ℕ) : Prop :=
  let MP := sc.primBundle
  let q := qp.qs k
  let e := a.sessEps k
  (modelCkaMPrimClaim ℓ Pt MP sc.qep q w ov.T_sess ov.D_sessH ov.cSess e.cka).Holds ∧
  (modelPrngMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.prng).Holds ∧
  (modelChainPrgMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.chainPrg).Holds ∧
  (modelSaltPrfMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.saltPrf).Holds ∧
  (modelMultiWireOtccaMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.multiWireOtcca).Holds ∧
  (modelRootPrgMPrimClaim ℓ Pt MP w ov.T_sess ov.D_sessH ov.cSess e.rootPrg).Holds ∧
  (modelExtractPrfMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.extractPrf).Holds ∧
  (modelExpandPrgMPrimClaim ℓ Pt MP w ov.T_sess ov.D_sessH ov.cSess e.expandPrg).Holds

/-- At least one of the 8 Session `MPrim` primitive hardness claims at session `k` is broken by an
explicit admissible Word-RAM adversary. -/
@[expose] def BrokenAt (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) (k : ℕ) : Prop :=
  let MP := sc.primBundle
  let q := qp.qs k
  let e := a.sessEps k
  (modelCkaMPrimClaim ℓ Pt MP sc.qep q w ov.T_sess ov.D_sessH ov.cSess e.cka).Broken ∨
  (modelPrngMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.prng).Broken ∨
  (modelChainPrgMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.chainPrg).Broken ∨
  (modelSaltPrfMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.saltPrf).Broken ∨
  (modelMultiWireOtccaMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.multiWireOtcca).Broken ∨
  (modelRootPrgMPrimClaim ℓ Pt MP w ov.T_sess ov.D_sessH ov.cSess e.rootPrg).Broken ∨
  (modelExtractPrfMPrimClaim ℓ Pt MP q w ov.T_sess ov.D_sessH ov.cSess e.extractPrf).Broken ∨
  (modelExpandPrgMPrimClaim ℓ Pt MP w ov.T_sess ov.D_sessH ov.cSess e.expandPrg).Broken

/-- Every Session `MPrim` primitive assumption holds across all `k < qp.qStart`. -/
@[expose] def Holds (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : Prop :=
  ∀ k < qp.qStart, a.HoldsAt sc qp w ov k

/-- Some promoted session `k < qp.qStart` has an explicit admissible Word-RAM attack breaking one
of the 8 Session `MPrim` primitive assumptions. -/
@[expose] def AnyBroken (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) : Prop :=
  ∃ k < qp.qStart, a.BrokenAt sc qp w ov k

/-- Sum of `sessionAbstractBound` evaluated at the claimed concrete thresholds `a.sessEps k`. -/
@[expose] noncomputable def boundSum (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range qp.qStart,
    sessionAbstractBound sc.C sc.Dh sc.encPt sc.qep (qp.qs k) sc.δ_dh (a.sessEps k)

theorem not_anyBroken_iff_holds (a : ModelSessionMPrimAssumptions) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (w : ℕ) (ov : CompositionOverhead) :
    ¬ a.AnyBroken sc qp w ov ↔ a.Holds sc qp w ov := by
  constructor
  · intro hNo k hk
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken] <;>
      intro hB
    · exact hNo ⟨k, hk, Or.inl hB⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inl hB)⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inl hB))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inl hB)))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB)))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hB))))))⟩
    · exact hNo ⟨k, hk, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hB))))))⟩
  · rintro hHolds ⟨k, hk, hBrk⟩
    rcases hHolds k hk with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hBrk with hB | hB | hB | hB | hB | hB | hB | hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h1 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h2 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h3 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h4 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h5 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h6 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h7 hB
    · exact (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mp h8 hB

theorem sessionBoundSum_le_of_holds (a : ModelSessionMPrimAssumptions)
    (advice : CompositionAdvice) (sc : CompositionScenario Pt S ℓ)
    (qp : MultiSessionQueryProfile) (res : AdmissibleBudget (sc.machineReq advice qp))
    (hHolds : a.Holds sc qp res.w (sc.overhead advice qp res)) :
    (sc.overhead advice qp res).sessionBoundSum ≤ a.boundSum sc qp := by
  dsimp only [CryptoVerification.E2E.Abstract.CompositionScenario.overhead, boundSum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkLt : k < qp.qStart := Finset.mem_range.mp hk
  rcases hHolds k hkLt with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_modelCkaMPrimClaim] at h1
  rw [MainSecurity.Complexity.HardnessClaim.Holds, inSecOf_modelChainPrgMPrimClaim] at h3
  exact sessionAbstractBound_mono _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8

end ModelSessionMPrimAssumptions

/-- **Lemma 3 Clause 1 (standard model) forward concrete `(t, ε) → (t', ε')` theorem:**
with zero random-oracle heuristic, if the protocol-level real-HKDF `KeyInd` `MPrim` claim
(`epsKeyIndReal`) and all `qStart` session primitive claims (`sessAssump`) hold, and
`2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget`, then
`sc.composedAdvantage A ≤ epsTarget`. -/
theorem model_concrete_secure_clause1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : OracleComp (composedSpec S ℓ (GhostState CryptoVerification.E2E.Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : ModelSessionMPrimAssumptions)
    (hKeyInd :
      let ov := sc.overhead advice qp res
      (modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n
        ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Holds)
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    sc.composedAdvantage A ≤ epsTarget := by
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have h1 : 2 * (sc.overhead advice qp res).inSecKeyIndReal ≤ 2 * epsKeyIndReal :=
    mul_le_mul_right hKeyInd 2
  have h2 : (sc.overhead advice qp res).sessionBoundSum ≤ sessAssump.boundSum sc qp :=
    sessAssump.sessionBoundSum_le_of_holds advice sc qp res hSess
  have hCommon :
      (sc.overhead advice qp res).sessionBoundSum + sc.spqrKemFailTerm qp ≤
        sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp :=
    add_le_add_left h2 _
  exact hTC.standardModel.trans ((add_le_add h1 hCommon).trans hBudget)

/-- **Lemma 3 Clause 1 (standard model) contrapositive refutation theorem:**
any admissible Word-RAM multi-session model adversary `A` strictly beating `epsTarget` refutes
either the protocol-level real-HKDF `KeyInd` `MPrim` assumption at `(T_ki, D_B)` or one of the 8
session primitive assumptions at `(T_sess, D_sessH)` for some promoted session `k < qStart`
(zero ROM caveat). -/
theorem model_attack_breaks_clause1 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (A : OracleComp (composedSpec S ℓ (GhostState CryptoVerification.E2E.Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {epsKeyIndReal epsTarget : ℝ≥0∞}
    (sessAssump : ModelSessionMPrimAssumptions)
    (hBudget :
      2 * epsKeyIndReal + (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget)
    (hAttack : epsTarget < sc.composedAdvantage A) :
    let ov := sc.overhead advice qp res
    (modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n
      ov.T_ki ov.D_B (qp.b_ki S) ov.cAdvK epsKeyIndReal).Broken ∨
    sessAssump.AnyBroken sc qp res.w ov := by
  by_contra hNoBreak
  have hKeyInd :
      (modelKeyIndRealMPrimClaim ℓ Pt S sc.primBundle res.w res.n
        (sc.overhead advice qp res).T_ki (sc.overhead advice qp res).D_B
        (qp.b_ki S) (sc.overhead advice qp res).cAdvK epsKeyIndReal).Holds :=
    (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoBreak (Or.inl hB)
  have hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res) :=
    (sessAssump.not_anyBroken_iff_holds sc qp res.w (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr hB)
  exact not_lt_of_ge
    (model_concrete_secure_clause1 hSec sc qp res A hBnd hHC hRAM sessAssump hKeyInd hSess hBudget)
    hAttack

/-- **Lemma 3 Clause 2 (shared lazy RO, `DEV-CLI16`) forward concrete `(t, ε) → (t', ε')`
theorem:** under `res.n ≤ ramWireMax`, a shared-RO soundness witness `ov.sharedRoSound ε_ro`,
all 3 PQXDH `MPrim` primitive assumptions (`pqAssump`), and all `qStart` session primitive
assumptions (`sessAssump`), concludes `sc.composedAdvantage A ≤ epsTarget`. -/
theorem model_concrete_secure_clause2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState CryptoVerification.E2E.Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions)
    (sessAssump : ModelSessionMPrimAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hPq : pqAssump.Holds sc qp res.w (sc.overhead advice qp res))
    (hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res))
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget) :
    sc.composedAdvantage A ≤ epsTarget := by
  let ov := sc.overhead advice qp res
  have hTC := hSec sc qp res A hBnd hHC hRAM
  have hPqLe : ov.pqxdhPrimBound ≤ pqAssump.totalBound sc qp := by
    rw [← pqAssump.weightedInSecSum_add_stat advice sc qp res,
      ← pqAssump.weightedEpsSum_add_stat sc qp res.w ov]
    refine add_le_add_left (weightedInSecSum_le_weightedEpsSum ?_) _
    intro t ht
    simp only [ModelPqxdhMPrimAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.1
    · exact hPq.2.1
    · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hPq.2.2
  have h1 : 2 * (ov.pqxdhPrimBound + ε_ro) ≤ 2 * (pqAssump.totalBound sc qp + ε_ro) :=
    mul_le_mul_right (add_le_add_left hPqLe ε_ro) 2
  have h2 : ov.sessionBoundSum ≤ sessAssump.boundSum sc qp :=
    sessAssump.sessionBoundSum_le_of_holds advice sc qp res hSess
  have hCommon :
      ov.sessionBoundSum + sc.spqrKemFailTerm qp ≤
        sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp :=
    add_le_add_left h2 _
  exact (hTC.underSharedRo hWire ε_ro hRoSound).trans ((add_le_add h1 hCommon).trans hBudget)

/-- **Lemma 3 Clause 2 (shared lazy RO, `DEV-CLI16`) contrapositive refutation theorem (with
explicit `¬ ov.sharedRoSound ε_ro` disjunct):** any admissible Word-RAM multi-session model attack
strictly beating `epsTarget` at `res.n ≤ ramWireMax` refutes either the shared-RO soundness witness
`ov.sharedRoSound ε_ro`, one of the 3 PQXDH `MPrim` primitive assumptions, or one of the `qStart`
session primitive assumptions. -/
theorem model_attack_breaks_clause2_or_roSound {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup}
    {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState CryptoVerification.E2E.Bytes)) Bool)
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
    let ov := sc.overhead advice qp res
    ¬ ov.sharedRoSound ε_ro ∨
      pqAssump.AnyBroken sc qp res.w ov ∨
      sessAssump.AnyBroken sc qp res.w ov := by
  by_contra hNoBreak
  have hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro := by
    by_contra hNotRo
    exact hNoBreak (Or.inl hNotRo)
  have hPq : pqAssump.Holds sc qp res.w (sc.overhead advice qp res) :=
    ⟨(MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB => hNoBreak (Or.inr (Or.inl (Or.inl hB))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
       hNoBreak (Or.inr (Or.inl (Or.inr (Or.inl hB)))),
     (MainSecurity.Complexity.HardnessClaim.holds_iff_not_broken _).mpr fun hB =>
       hNoBreak (Or.inr (Or.inl (Or.inr (Or.inr hB))))⟩
  have hSess : sessAssump.Holds sc qp res.w (sc.overhead advice qp res) :=
    (sessAssump.not_anyBroken_iff_holds sc qp res.w (sc.overhead advice qp res)).mp
      fun hB => hNoBreak (Or.inr (Or.inr hB))
  exact not_lt_of_ge
    (model_concrete_secure_clause2 hSec sc qp res hWire A hBnd hHC hRAM pqAssump sessAssump
      hRoSound hPq hSess hBudget)
    hAttack

/-- **Lemma 3 Clause 2 contrapositive refutation theorem (given `ov.sharedRoSound ε_ro`):**
under `KeyIndRoSoundMPrimAt ... ε_ro`, any admissible Word-RAM multi-session model attack strictly
beating `epsTarget` witnesses an explicit admissible Word-RAM adversary breaking one of the 3 PQXDH
`MPrim` primitives (`GapSigMPrim`, `KemShCrMPrim`, `GapDhMPrim`) or one of the 8 session primitives
for some promoted session `k < qStart`. -/
theorem model_attack_breaks_clause2 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {advice : CompositionAdvice} {S : Setup} {ℓ : ℕ}
    (hSec : ModelSecureAt (Pt := Pt) advice S ℓ)
    (sc : CompositionScenario Pt S ℓ) (qp : MultiSessionQueryProfile)
    (res : AdmissibleBudget (sc.machineReq advice qp))
    (hWire : res.n ≤ ramWireMax)
    (A : OracleComp (composedSpec S ℓ (GhostState CryptoVerification.E2E.Bytes)) Bool)
    (hBnd : qp.BoundsModel A)
    (hHC : ModelHonestSendCoins A)
    (hRAM : res.RealizesBudget (BhGA S ℓ) sc.gameAnsBudget qp.qTot (modelAdvRun A))
    {ε_ro epsTarget : ℝ≥0∞}
    (pqAssump : ModelPqxdhMPrimAssumptions)
    (sessAssump : ModelSessionMPrimAssumptions)
    (hRoSound : (sc.overhead advice qp res).sharedRoSound ε_ro)
    (hBudget :
      2 * (pqAssump.totalBound sc qp + ε_ro) +
        (sessAssump.boundSum sc qp + sc.spqrKemFailTerm qp) ≤ epsTarget)
    (hAttack : epsTarget < sc.composedAdvantage A) :
    let ov := sc.overhead advice qp res
    pqAssump.AnyBroken sc qp res.w ov ∨ sessAssump.AnyBroken sc qp res.w ov := by
  rcases model_attack_breaks_clause2_or_roSound hSec sc qp res hWire A hBnd hHC hRAM
      pqAssump sessAssump hBudget hAttack with hNotRo | hRest
  · exact (hNotRo hRoSound).elim
  · exact hRest

/-! ## 4. Post-Quantum HNDL Companion (`PqxdhHndlKeyIndSecure` — Zero Curve25519 / Zero ROM) -/

/-- Concrete `HardnessClaim` wrapping `InSecKemIndCca P w T D q_dec q_prim ≤ eps`. -/
@[expose] noncomputable def kemIndCcaClaim (P : Primitives) (w T D q_dec q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := KemIndCcaAdv
  admissible A :=
    (A.Bounded ∧ A.q_dec ≤ q_dec ∧ A.q_prim ≤ q_prim) ∧ KemIndCcaNativeRAMWithin w T D A
  advantage A := KemIndCca P A
  eps := eps

/-- Concrete `HardnessClaim` wrapping `InSecHkdfPrf P w T D q_prf q_prim ≤ eps` (standard-model
HKDF-SHA256 PRF keyed on the KEM shared secret `ss`, zero random oracle). -/
@[expose] noncomputable def hkdfPrfClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    HardnessClaim.{0} where
  Adv := HkdfPrfAdv
  admissible A :=
    (A.Bounded ∧ A.q_prf ≤ q_prf ∧ A.q_prim ≤ q_prim) ∧ HkdfPrfNativeRAMWithin w T D A
  advantage A := HkdfPrf P A
  eps := eps

theorem inSecOf_kemIndCcaClaim (P : Primitives) (w T D q_dec q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (kemIndCcaClaim P w T D q_dec q_prim eps).admissible
        (kemIndCcaClaim P w T D q_dec q_prim eps).advantage =
      InSecKemIndCca P w T D q_dec q_prim :=
  inSecOf_and _ _ _

theorem inSecOf_hkdfPrfClaim (P : Primitives) (w T D q_prf q_prim : ℕ) (eps : ℝ≥0∞) :
    inSecOf (hkdfPrfClaim P w T D q_prf q_prim eps).admissible
        (hkdfPrfClaim P w T D q_prf q_prim eps).advantage =
      InSecHkdfPrf P w T D q_prf q_prim :=
  inSecOf_and _ _ _

/-- Union-bound multiplier on Kyber-1024 `KemIndCca` in `pqxdhHndlKeyIndBoundActive`. -/
@[expose] noncomputable def pqxdhHndlKemIndCcaCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  2 * (activeSpkCount S q_on : ℝ≥0∞) * (activeSendCount S q_on : ℝ≥0∞)

/-- Union-bound multiplier on standard-model `HkdfPrf` in `pqxdhHndlKeyIndBoundActive`. -/
@[expose] noncomputable def pqxdhHndlHkdfPrfCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  2 * (activeSpkCount S q_on : ℝ≥0∞) * (activeSendCount S q_on : ℝ≥0∞)

/-- Union-bound multiplier on Kyber-1024 `KemShCr` in `pqxdhHndlKeyIndBoundActive`. -/
@[expose] noncomputable def pqxdhHndlKemShCrCoeff (S : Setup) (q_on : ℕ) : ℝ≥0∞ :=
  (activeSpkCount S q_on : ℝ≥0∞) * (activeSendCount S q_on : ℝ≥0∞)

/-- Information-theoretic public-key collision + KEM decapsulation-failure tail of
`pqxdhHndlKeyIndAdvantageBoundActiveδ` (zero Curve25519 hardness, zero random oracle). -/
@[expose] noncomputable def pqxdhHndlStatTerm (S : Setup) (q_on : ℕ) (δ : ℝ≥0∞) : ℝ≥0∞ :=
  let n_spk := activeSpkCount S q_on
  let n_send := activeSendCount S q_on
  ((n_spk * (n_spk - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 +
    ((n_send * (n_send - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 +
    kemDecapsFailureTerm S δ

private theorem pqxdhHndlBoundActiveδ_eq_weighted
    (S : Setup) (q_on : ℕ) (δ eCca ePrf eShCr : ℝ≥0∞) :
    pqxdhHndlKemIndCcaCoeff S q_on * eCca +
        (pqxdhHndlHkdfPrfCoeff S q_on * ePrf +
          (pqxdhHndlKemShCrCoeff S q_on * eShCr + 0)) +
        pqxdhHndlStatTerm S q_on δ =
      pqxdhHndlKeyIndAdvantageBoundActiveδ S q_on δ eCca ePrf eShCr := by
  simp only [pqxdhHndlKeyIndAdvantageBoundActiveδ, pqxdhHndlKeyIndBoundActive,
    pqxdhHndlKemIndCcaCoeff, pqxdhHndlHkdfPrfCoeff, pqxdhHndlKemShCrCoeff,
    pqxdhHndlStatTerm, add_zero]
  ac_rfl

/-- Concrete `(t, ε)` post-quantum HNDL primitive hardness thresholds for `PqxdhHndlKeyIndSecure`
(zero Curve25519 `GapDh`/`GapSig`, zero random oracle): relies solely on Kyber-1024 `KemIndCca`,
standard-model `HkdfPrf` keyed on the KEM shared secret, and Kyber-1024 `KemShCr`. -/
structure PqxdhHndlConcreteAssumptions where
  /-- Claimed upper bound on Kyber-1024 `InSecKemIndCca` at `(T_H, D_H)`. -/
  epsKemIndCca : ℝ≥0∞
  /-- Claimed upper bound on standard-model `InSecHkdfPrf` at `(T_H, D_H)`. -/
  epsHkdfPrf : ℝ≥0∞
  /-- Claimed upper bound on Kyber-1024 `InSecKemShCr` at `(2 * T_H, D_H)`. -/
  epsKemShCr : ℝ≥0∞

namespace PqxdhHndlConcreteAssumptions

/-- Standalone Kyber-1024 `KemIndCca` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def kemIndCcaClaim {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.kemIndCcaClaim sc.P res.w ov.primSteps ov.primAdvice
    (hndlKemDecQueryBudget S b) (primQueryBudget S b) a.epsKemIndCca

/-- Standalone standard-model `HkdfPrf` hardness claim at `(sc, b, res, ov)`. -/
@[expose] noncomputable def hkdfPrfClaim {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    HardnessClaim.{0} :=
  HeadlineConcreteProofs.hkdfPrfClaim sc.P res.w ov.primSteps ov.primAdvice
    (hndlHkdfPrfQueryBudget S b) (primQueryBudget S b) a.epsHkdfPrf

/-- Standalone Kyber-1024 `KemShCr` hardness claim at `(sc, b, res, ov)` (`2 * T_H`). -/
@[expose] noncomputable def kemShCrClaim {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    HardnessClaim.{1} :=
  HeadlineConcreteProofs.kemShCrClaim sc.P res.w (2 * ov.primSteps) ov.primAdvice
    (primQueryBudget S b) a.epsKemShCr

/-- All 3 post-quantum / standard-model weighted primitive terms packaged as `List WeightedTerm.{1}`. -/
@[expose] noncomputable def weightedTerms {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    List WeightedTerm.{1} :=
  [ ⟨pqxdhHndlKemIndCcaCoeff S b.q_on, (a.kemIndCcaClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhHndlHkdfPrfCoeff S b.q_on, (a.hkdfPrfClaim sc b res ov).ulift.{1}⟩,
    ⟨pqxdhHndlKemShCrCoeff S b.q_on, a.kemShCrClaim sc b res ov⟩ ]

/-- All 3 standard-model post-quantum HNDL primitive `(t, ε)` assumptions hold. -/
@[expose] def Holds {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) : Prop :=
  (a.kemIndCcaClaim sc b res ov).Holds ∧
    (a.hkdfPrfClaim sc b res ov).Holds ∧
    (a.kemShCrClaim sc b res ov).Holds

/-- At least one of `KemIndCca`, `HkdfPrf`, or `KemShCr` is broken by an explicit admissible
Word-RAM adversary strictly exceeding its claimed `ε_i`. -/
@[expose] def AnyBroken {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) : Prop :=
  (a.kemIndCcaClaim sc b res ov).Broken ∨
    (a.hkdfPrfClaim sc b res ov).Broken ∨
    (a.kemShCrClaim sc b res ov).Broken

/-- Closed-form standard-model post-quantum HNDL bound `pqxdhHndlKeyIndAdvantageBoundActiveδ`. -/
@[expose] noncomputable def totalBound {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget) : ℝ≥0∞ :=
  pqxdhHndlKeyIndAdvantageBoundActiveδ S b.q_on sc.δ_kem
    a.epsKemIndCca a.epsHkdfPrf a.epsKemShCr

theorem weightedInSecSum_add_stat {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    weightedInSecSum (a.weightedTerms sc b res ov) + pqxdhHndlStatTerm S b.q_on sc.δ_kem =
      sc.hndlKeyIndBound b res ov := by
  simp only [weightedTerms, weightedInSecSum, MainSecurity.Complexity.HardnessClaim.ulift, inSecOf_ulift,
    kemIndCcaClaim, hkdfPrfClaim, kemShCrClaim,
    SignalPqxdh.Security.Abstract.PqxdhScenario.hndlKeyIndBound, pqxdhHndlKeyIndBoundδ,
    inSecOf_kemIndCcaClaim, inSecOf_hkdfPrfClaim, inSecOf_kemShCrClaim]
  exact pqxdhHndlBoundActiveδ_eq_weighted S b.q_on sc.δ_kem _ _ _

theorem weightedEpsSum_add_stat {S : Setup} (a : PqxdhHndlConcreteAssumptions)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b)) (ov : PqxdhHndlOverhead) :
    weightedEpsSum (a.weightedTerms sc b res ov) + pqxdhHndlStatTerm S b.q_on sc.δ_kem =
      a.totalBound sc b := by
  simp only [weightedTerms, weightedEpsSum, MainSecurity.Complexity.HardnessClaim.ulift,
    kemIndCcaClaim, hkdfPrfClaim, kemShCrClaim,
    kemIndCcaClaim, hkdfPrfClaim,
    kemShCrClaim, totalBound]
  exact pqxdhHndlBoundActiveδ_eq_weighted S b.q_on sc.δ_kem
    a.epsKemIndCca a.epsHkdfPrf a.epsKemShCr

end PqxdhHndlConcreteAssumptions

/-- **Post-quantum HNDL forward concrete `(t, ε) → (t', ε')` security theorem
(`PqxdhHndlKeyIndSecure`, zero Curve25519 / zero ROM):**
if Kyber-1024 `KemIndCca`, standard-model `HkdfPrf`, and Kyber-1024 `KemShCr` hold at `(T_H, D_H)`
and `assump.totalBound sc b ≤ epsTarget`, then every admissible Word-RAM HNDL adversary `A`
(even with `.revealDhSecrets` enabled) achieves `sc.hndlKeyIndAdvantage A.1 ≤ epsTarget`. -/
theorem pqxdhHndlKeyInd_concrete_secure {D_red : ℕ} {S : Setup}
    (hSec : PqxdhHndlKeyIndSecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhHndlConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hHolds : assump.Holds sc b res (pqxdhHndlOverhead D_red S b res))
    (hBudget : assump.totalBound sc b ≤ epsTarget) :
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
      res.RealizesBudget (keyIndSpec S) (hndlKeyIndAnsBudget S b res.n) b.q_total A.1.run →
      sc.hndlKeyIndAdvantage A.1 ≤ epsTarget := by
  intro A hRAM
  let ov := pqxdhHndlOverhead D_red S b res
  have hRed :
      sc.hndlKeyIndAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) +
          pqxdhHndlStatTerm S b.q_on sc.δ_kem := by
    rw [assump.weightedInSecSum_add_stat sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) +
          pqxdhHndlStatTerm S b.q_on sc.δ_kem ≤ epsTarget := by
    rw [assump.weightedEpsSum_add_stat sc b res ov]
    exact hBudget
  refine concrete_bound_of_hardness hRed ?_ hBudget'
  intro t ht
  simp only [PqxdhHndlConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.1
  · exact (MainSecurity.Complexity.HardnessClaim.ulift_holds_iff _).mpr hHolds.2.1
  · exact hHolds.2.2

/-- **Post-quantum HNDL contrapositive refutation theorem (`PqxdhHndlKeyIndSecure`, zero Curve25519
/ zero ROM):**
any admissible Word-RAM HNDL adversary `A` strictly beating `epsTarget` (where
`assump.totalBound sc b ≤ epsTarget`) witnesses an explicit admissible Word-RAM adversary breaking
Kyber-1024 `KemIndCca`, standard-model `HkdfPrf`, or Kyber-1024 `KemShCr` strictly beyond its
claimed `ε_i`. -/
theorem pqxdhHndlKeyInd_attack_breaks_assumption {D_red : ℕ} {S : Setup}
    (hSec : PqxdhHndlKeyIndSecureAt D_red S)
    (sc : PqxdhScenario S) (b : QueryBudget)
    (res : AdmissibleBudget (pqxdhHndlMachineReq S b))
    (hWire : res.n ≤ ramWireMax)
    (assump : PqxdhHndlConcreteAssumptions)
    {epsTarget : ℝ≥0∞}
    (hBudget : assump.totalBound sc b ≤ epsTarget)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (hRAM :
      res.RealizesBudget (keyIndSpec S) (hndlKeyIndAnsBudget S b res.n) b.q_total A.1.run)
    (hAttack : epsTarget < sc.hndlKeyIndAdvantage A.1) :
    assump.AnyBroken sc b res (pqxdhHndlOverhead D_red S b res) := by
  let ov := pqxdhHndlOverhead D_red S b res
  have hRed :
      sc.hndlKeyIndAdvantage A.1 ≤
        weightedInSecSum (assump.weightedTerms sc b res ov) +
          pqxdhHndlStatTerm S b.q_on sc.δ_kem := by
    rw [assump.weightedInSecSum_add_stat sc b res ov]
    exact hSec sc b res hWire A hRAM
  have hBudget' :
      weightedEpsSum (assump.weightedTerms sc b res ov) +
          pqxdhHndlStatTerm S b.q_on sc.δ_kem ≤ epsTarget := by
    rw [assump.weightedEpsSum_add_stat sc b res ov]
    exact hBudget
  rcases attack_breaks_some_claim hRed hBudget' hAttack with ⟨t, ht, hBreak⟩
  simp only [PqxdhHndlConcreteAssumptions.weightedTerms, List.mem_cons, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak)
  · exact Or.inr (Or.inl ((MainSecurity.Complexity.HardnessClaim.ulift_broken_iff _).mp hBreak))
  · exact Or.inr (Or.inr hBreak)


end Computational.Proofs.WordRAM.Abstract.HeadlineConcreteProofs
