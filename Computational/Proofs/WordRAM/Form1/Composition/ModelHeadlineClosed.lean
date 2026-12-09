/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.Composition
public import Computational.Proofs.IntermediateSpecs.LegacyHeadlines.LibsignalCli
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage

/-! # Unconditional Zero-Hypothesis Multi-Session Model Composition Headline Closer (`ModelHeadlineClosed`) -/

public section

set_option autoImplicit false

open MainSecurity (BitCodec)
open SignalPqxdh (Setup)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (ModelSecureAbstract ModelSecureAbstractAt
  modelAdviceBudget modelKeyIndPrimAdviceBudget sessionAdviceBudget)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (modelSecureAbstractAt_flat)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInst (flatLink_model_clause2_keyInd)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
  (model_sessLeafMPrimBoundFlat_tight33_closed)
open Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage
  (flatLink_model_clause1_keyInd_closed)

namespace Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed

theorem modelSecureAbstract_closed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstractAt_flat modelAdviceBudget modelKeyIndPrimAdviceBudget sessionAdviceBudget S ℓ
    (flatLink_model_clause1_keyInd_closed S ℓ)
    (flatLink_model_clause2_keyInd S ℓ)
    (model_sessLeafMPrimBoundFlat_tight33_closed S ℓ)

theorem model_secure_abstract_proof {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := Pt) S ℓ :=
  modelSecureAbstract_closed S ℓ

theorem modelSecureAbstractAt_28_31_33_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstractAt (Pt := Pt) (2 ^ 28) (2 ^ 31) (2 ^ 33) S ℓ :=
  modelSecureAbstract_closed S ℓ

theorem modelSecureAbstract_x25519_closed (S : Setup) (ℓ : ℕ) :
    ModelSecureAbstract (Pt := X25519Pt) S ℓ :=
  modelSecureAbstract_closed S ℓ

end Computational.Proofs.WordRAM.Form1.Composition.ModelHeadlineClosed
