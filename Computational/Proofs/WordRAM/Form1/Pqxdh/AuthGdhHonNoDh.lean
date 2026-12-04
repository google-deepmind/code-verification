/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets  -- proof-setup: allow-public-import

/-!
# `canonAuTGdhR` handle: unconditional `NoDhSecretsAuth` (`AuthGdhHonNoDh`)

Untrusted, proof-side only.

Every guarded-support response of the raw `(clampIn1 (a1g2KindProgH S b)).handle` satisfies
`NoDhSecretsAuth`, under **any** answer predicate and for any state and query. This holds because
`a1g2ShadowStTy`, `authQueryAtomicTy`, and every `pqAuthSigAndDdhIface` codomain/sample type
contain no DH secrets, and the handle passes `compNoDhB`. Via `auTGdh_handle_gsupp_raw`, the same
holds on `canonAuTGdhR` under `auTGdhAns`, which is the `hno` premise of `auTGdh_respStep_of`.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh

open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns auTGdh_handle_gsupp_raw)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth noDhSecretsAuth_of_avoidsDh)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (EnvAvoidsDh avoidsDhSecrets_of_not_contains
  compNoDhB_sound containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed (a1g2H_noDh_handle)

private theorem containsDh_a1g2ShadowStTy : containsDhSecretsB a1g2ShadowStTy = false := by
  decide

private theorem containsDh_authQueryAtomicTy : containsDhSecretsB authQueryAtomicTy = false := by
  decide

private theorem containsDh_pqAuthSigDdh_smp :
    ∀ s, containsDhSecretsB (pqAuthSigAndDdhIface.smp.sTy s) = false := by
  intro s; cases s <;> rfl

private theorem containsDh_pqAuthSigDdh_cod :
    ∀ g, containsDhSecretsB (pqAuthSigAndDdhIface.cod g) = false := by
  rintro (t | (_ | ⟨⟩))
  · rcases t with pt | ft
    · cases pt <;> rfl
    · cases ft <;> rfl
  · rfl
  · rfl

/-- **Raw `NoDhSecretsAuth`**, under any answer predicate `A`. -/
theorem auGdh_handle_noDh_raw (S : Setup) (b : QueryBudget) (A : AnsPred pqAuthSigAndDdhIface)
    (s : a1g2ShadowStTy.denote) (x : authQueryAtomicTy.denote) :
    ∀ v ∈ gsupp pqAuthSigAndDdhIface A
      (wireEval (clampIn1 (a1g2KindProgH S b)).handle (.cons s (.cons x .nil))),
      NoDhSecretsAuth v.1 := by
  have hEnv : EnvAvoidsDh (.cons s (.cons x .nil)) :=
    ⟨avoidsDhSecrets_of_not_contains _ containsDh_a1g2ShadowStTy s,
     avoidsDhSecrets_of_not_contains _ containsDh_authQueryAtomicTy x, trivial⟩
  intro v hv
  have hav := compNoDhB_sound containsDh_pqAuthSigDdh_smp containsDh_pqAuthSigDdh_cod
    A (a1g2KindProgH S b).handle (.cons s (.cons x .nil)) hEnv (a1g2H_noDh_handle S b) v hv
  exact noDhSecretsAuth_of_avoidsDh v.1 hav.2.1

/-- **Canonical `NoDhSecretsAuth`** on `canonAuTGdhR` under `auTGdhAns`, which is the `hno`
premise of `auTGdh_respStep_of`. -/
theorem auTGdh_handle_noDh (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (a1g2KindProgH S b).σ.denote) (x : authQueryAtomicTy.denote) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons x .nil))),
      NoDhSecretsAuth v.1 := fun v hv =>
  auGdh_handle_noDh_raw S b _ s x v (auTGdh_handle_gsupp_raw S b hw0 s x hv)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonNoDh
