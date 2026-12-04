/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.LegFixOkBase -- proof-setup: allow-public-import

/-!
# The pre-lift body of the `prfMkKindHandleC` online arms

**Checked by Lean.** `mkOnlineInnerC S K_on preStep` is, verbatim, the `pqxdhOps` computation that
the `onlineArm` of `prfMkKindHandleC` passes to `liftPrfMk1`. It is a proof-side abbreviation only:
it lets the `allOpsE pqFixOkE` check of each heavy online arm live in its own module
(`Auth1KeyKindPrfFixMk{S1,S0,R1,R0}`), so that no module checks more than one of them.
-/
open ReductionDsl (Comp Ty Var)
open SignalPqxdh (Setup)
open SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext authRespTy bindV letV liftPrimComp prfMkCoreTy prfMkStTy prfMkStepPreTy v)

public section

namespace Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkArm

set_option autoImplicit false

open _root_.ReductionDsl (Ty Comp Var)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf
  (v letV bindV liftPrimComp prfMkCoreTy prfMkStTy prfMkStepPreTy authRespTy Ext)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms (mkPostRunC)

/-- The body of the `onlineArm` of `prfMkKindHandleC` (before `liftPrfMk1`), verbatim. -/
abbrev mkOnlineInnerC (S : Setup) (K_on : ℕ) {arg : Ty pqSig}
    (preStep : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ prfMkCoreTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ prfMkStepPreTy) :
    Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [.prod prfMkStTy arg]
      (.prod authRespTy prfMkStTy) :=
  letV (.fst (.var .zero)) fun s =>
  letV (.snd (.var (.succ .zero))) fun x =>
  letV (.fst (v s)) fun _bud =>
  letV (.snd (v s)) fun core =>
  bindV (liftPrimComp (preStep core x)) fun _pre =>
  mkPostRunC S K_on (.succ (.succ .zero)) (.succ .zero) .zero

end Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfFixMkArm
