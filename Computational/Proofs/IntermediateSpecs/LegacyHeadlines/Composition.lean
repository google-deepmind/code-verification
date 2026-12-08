/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.CoinLoggedSemantics

/-!
# Quarantined Legacy Monolithic Lemma 3 Statements (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` when adopting the modular
`Composition/HeadlineClean.lean` interface. Retained solely as proof-internal compatibility
scaffolding for existing Word-RAM reduction endpoints and kernel-checked `old ↔ new` equivalences.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.Abstract SignalPqxdh.NativeCodecs
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

def ModelSecureAbstractAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_comp D_ki D_sess : ℕ) (S : Setup) (ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  SetupFits32 S →
  ∀ (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_kem δ_dh δ_spqr : ℝ≥0∞),
    CryptoWellFormedPrimitivesδ P →
    SpqrOutBounded P →
    KemDeltaCorrect P δ_kem →
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
    K.CorrectWith δ_spqr →
  ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
    (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    let D_B := ramLinkFactor * D_A + D_comp
    RAMWordWindow w → modelWireMin ≤ n →
    RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_A n) nIO →
    Fits w D_B →
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let T_ki := modelTimeKi S ℓ qep b qStart qs T_A n
    let T_prim := 3 * pqxdhTimeH S b_ki b_ki.q_ro T_ki (n + 2 ^ 18)
    let D_prim := ramLinkFactor * D_A + D_ki
    let T_sess := modelTimeSess S ℓ qep b qStart qs T_A n
    let D_sessH := ramLinkFactor * D_A + D_sess
    let cAdvK := modelAdvKMPrimCap S ℓ qep b qStart qs
    let cSess := modelSessMPrimCap S ℓ qep b qStart qs
    let sessSum := ∑ k ∈ Finset.range qStart,
      sessionAbstractBound C Dh encPt qep (qs k) δ_dh
        (evalSessMPrimInSecs ℓ Pt MP qep (qs k) w T_sess D_sessH cSess)
    ∀ (A : OracleComp (composedSpec S ℓ (GhostState Bytes)) Bool),
      ModelAdversaryPerInstanceBounded A b qStart qs →
      ModelHonestSendCoins A →
      GameAdvRAMWithinAt (BhGA S ℓ) (2 * 2 ^ (w - 4)) w n (modelGameAnsBudget S ℓ qep)
        T_A qTot D_A (modelAdvRun A) →
      (ComposedAdvantage (modelIface (ℓ := ℓ) P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A ≤
        2 * InSecKeyInd1KeyRealMPrim ℓ Pt S MP w n T_ki D_B b_ki cAdvK +
          sessSum + 2 * (qDR : ℝ≥0∞) * δ_spqr) ∧
      (n ≤ ramWireMax →
        ∀ (ε_ro : ℝ≥0∞),
          KeyIndRoSoundMPrimAt ℓ Pt S MP w n T_ki D_B b_ki cAdvK ε_ro →
          ComposedAdvantage (modelIface (ℓ := ℓ) P (pqxdhKeyIndImpl1KeyReal S P) C K qep decT encT) A ≤
            2 * (pqxdhKeyIndMPrimInSecBoundδ ℓ Pt S MP b_ki δ_kem w T_prim D_prim cAdvK + ε_ro) +
              sessSum + 2 * (qDR : ℝ≥0∞) * δ_spqr)

/-- **Abstract Word-RAM Multi-Session Model Security (Lemma 3)** instantiated at
`(modelAdviceBudget, modelKeyIndPrimAdviceBudget, sessionAdviceBudget) = (2 ^ 28, 2 ^ 31, 2 ^ 33)`. -/
abbrev ModelSecureAbstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop :=
  ModelSecureAbstractAt (Pt := Pt) modelAdviceBudget modelKeyIndPrimAdviceBudget
    sessionAdviceBudget S ℓ

end CryptoVerification.E2E.Abstract
