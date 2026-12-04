/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: codec laws for the Composition challenger specs

Untrusted. Discharges the codec conjuncts (`LawfulBitCodec W_chal.Domain`,
`CanonBitCodec (Σ q, W_chal.Range q)`) of `RAMTransducerBounded (kindWire S ℓ Pt) …` and
`RAMTwoStageBounded (prefixWire S ℓ Pt) …` in `Composition/HeadlineRAM.lean`, where the
challengers are `MPrimG ℓ Pt + keyIndSpec S` and `MPrimG ℓ Pt + SessG ℓ`
(`MPrimG ℓ Pt = primSpec + sessPrimSpec ℓ Pt`). All laws hold given `hPt : LawfulBitCodec Pt`.
-/

public section

set_option autoImplicit false

open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_addOracleSigma lawfulBitCodec_singleOracleSigma lawfulBitCodec_sum)
open CryptoVerification.E2E.RAM (MPrimG SessG lawful_sessG_domain lawful_sessG_sigma)
open MainSecurity (BitCodec CanonBitCodec LawfulBitCodec)

namespace Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful

open OracleComp OracleSpec

section Composition

variable (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (hPt : LawfulBitCodec Pt)
include hPt

theorem lawful_mPrimG_domain : LawfulBitCodec (MPrimG ℓ Pt).Domain :=
  lawfulBitCodec_sum Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_prim_domain
    (Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_sessPrimDomain ℓ Pt hPt)

theorem lawful_mPrimG_sigma : LawfulBitCodec (Σ q : (MPrimG ℓ Pt).Domain, (MPrimG ℓ Pt).Range q) :=
  lawfulBitCodec_addOracleSigma
    Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_prim_sigma
    (Computational.Proofs.WordRAM.Form1.SessionCodecsLawful.lawful_sessPrimSigma ℓ Pt hPt)

/-- Domain law of the `kindWire` challenger. -/
theorem lawful_kindWire_domain :
    LawfulBitCodec (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain :=
  lawfulBitCodec_sum (lawful_mPrimG_domain ℓ Pt hPt)
    (Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndQuery S)

/-- Sigma law of the `kindWire` challenger. -/
theorem lawful_kindWire_sigma :
    LawfulBitCodec (Σ q : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain,
      (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Range q) :=
  lawfulBitCodec_addOracleSigma (lawful_mPrimG_sigma ℓ Pt hPt)
    (lawfulBitCodec_singleOracleSigma
      (Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndQuery S)
      Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse)

/-- Range law (`CanonBitCodec`) of the `kindWire` challenger. -/
theorem canon_kindWire_sigma :
    CanonBitCodec (Σ q : (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Domain,
      (MPrimG ℓ Pt + SignalPqxdh.keyIndSpec S).Range q) :=
  (lawful_kindWire_sigma S ℓ Pt hPt).canon

/-- Domain law of the `prefixWire` challenger (both stages). -/
theorem lawful_prefixWire_domain : LawfulBitCodec (MPrimG ℓ Pt + SessG ℓ).Domain :=
  lawfulBitCodec_sum (lawful_mPrimG_domain ℓ Pt hPt) (lawful_sessG_domain ℓ)

/-- Sigma law of the `prefixWire` challenger (both stages). -/
theorem lawful_prefixWire_sigma :
    LawfulBitCodec (Σ q : (MPrimG ℓ Pt + SessG ℓ).Domain, (MPrimG ℓ Pt + SessG ℓ).Range q) :=
  lawfulBitCodec_addOracleSigma (lawful_mPrimG_sigma ℓ Pt hPt) (lawful_sessG_sigma ℓ)

/-- Range law (`CanonBitCodec`) of the `prefixWire` challenger (both stages). -/
theorem canon_prefixWire_sigma :
    CanonBitCodec (Σ q : (MPrimG ℓ Pt + SessG ℓ).Domain, (MPrimG ℓ Pt + SessG ℓ).Range q) :=
  (lawful_prefixWire_sigma ℓ Pt hPt).canon

end Composition

end Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful

-- AUTO-BRIDGE BEGIN
namespace CryptoVerification.E2E.RAM
export Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
  (lawful_mPrimG_domain lawful_mPrimG_sigma lawful_kindWire_domain lawful_kindWire_sigma
   canon_kindWire_sigma lawful_prefixWire_domain lawful_prefixWire_sigma canon_prefixWire_sigma)
end CryptoVerification.E2E.RAM
-- AUTO-BRIDGE END
