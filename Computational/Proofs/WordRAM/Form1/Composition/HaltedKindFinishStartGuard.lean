/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`bhE2EGuardE` in exported statements)
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux

/-!
# Promotion-guard hit membership (`HaltedKindFinishStartGuard`, #66 P3b-1, hFinShp)

Untrusted, proofs only. `bhE2EGuardE_hit_mem`: whenever the pure promotion guard
`bhE2EGuardE` returns `some hit`, the returned header `hit.1` is the header of some entry of
the driver's `sends` list (`(σE.eval ρ).1.2.2.2`). This holds with no length premises: the hit
is an `eFind` (`List.find?` over a `take`) of `sends`. It feeds the shape of the new instance's
`hdr` field in `finishStart_shp_le` (the `hdr` is inherited from the matched sends entry).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartGuard

open _root_.ReductionDsl (Ty Expr Env)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E.Costed (e2eOps)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext v eLet eCaseOpt eFind eAny)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhE2EGuardE drvInsts drvBase mbSends)

variable {ℓ : ℕ} {S : SignalPqxdh.Setup} {Pt : Type}
  {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

/-- **Guard hit membership.** A `some hit` result of `bhE2EGuardE` carries the header of an
entry of the driver's `sends` list. -/
theorem bhE2EGuardE_hit_mem (qStart nPrins nBundles nOpks nSends : ℕ) {Γ}
    (σE : Expr (e2eOps ℓ P C K decT encT) Γ
      (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy S ℓ))
    (sidE : Expr (e2eOps ℓ P C K decT encT) Γ (CryptoVerification.E2E.Costed.sidT S))
    (ρ : Env Γ) {hit}
    (h : (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE).eval ρ = some hit) :
    ∃ e ∈ (σE.eval ρ).1.2.2.2, hit.1 = e.2.2 := by
  simp only [bhE2EGuardE, eLet, eCaseOpt, eAny, eFind, drvInsts, drvBase, mbSends, v, Ext.wk,
    Expr.eval, Env.get] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i sbh hfind
      have hmem := List.mem_of_mem_take (List.mem_of_find?_eq_some hfind)
      refine ⟨sbh, hmem, ?_⟩
      split at h
      · exact absurd h (by simp)
      · split at h
        · exact absurd h (by simp)
        · split at h
          · cases h; rfl
          · exact absurd h (by simp)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartGuard
