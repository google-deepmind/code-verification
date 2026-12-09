/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec

/-!
# Quarantined Legacy Monolithic Lemma 2 Statements (Untrusted Bridge)

**Checked by Lean.** Relocated out of `Computational/Specifications/` when adopting the modular
`Session/HeadlineClean.lean` interface. Retained solely as proof-internal compatibility
scaffolding for existing Word-RAM reduction endpoints and kernel-checked `old ↔ new` equivalences.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.Abstract

open MainSecurity
open CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst LibsignalSession
  HMAC HKDF CBC LibsignalAead SM SM.Construction CKA AEADScheme MACScheme WireAEAD FSAEAD
  CryptoGames.Ratchet.LibsignalSim CryptoGames.FSAEAD.Thm5
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.LibsignalSpqrV1
  CryptoVerification.E2E
  SessionPrim

def SessionSecureAbstractAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt →
  (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idA idB : IdentityKey) (s : BitVec 256) (δ_dh δ_spqr : ℝ≥0∞),
    SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
    K.CorrectWith δ_spqr →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    RAMWordWindow w → sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO →
    Fits w D_A →
    ∀ (A : SessAdvA ℓ),
      SM.MakesAtMostQueries A q →
      SMHonestSendCoins A →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let E := evalSessInSecs ℓ Pt sP qep q w T_H D_H (sessionPrimCap ℓ qep q)
      𝒟[SM.gameR
          (sessionSchemeFixedSpk
            (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ s)
          3 qep (configRefuseEarlyBobCorr decT encT) A].boolBias ≤
        sessionAbstractBound C Dh encPt qep q δ_dh E +
          2 * (q : ℝ≥0∞) * δ_spqr

/-- **Abstract Word-RAM Session Security (Lemma 2)** instantiated at `sessionAdviceBudget`. -/
abbrev SessionSecureAbstract {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (ℓ : ℕ) : Prop :=
  SessionSecureAbstractAt (Pt := Pt) sessionAdviceBudget ℓ

end CryptoVerification.E2E.Abstract
