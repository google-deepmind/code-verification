/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeAuthTl  -- proof-setup: allow-public-import

/-!
# `tlAuthPrim` / `tlPrfMk` / `tlPrfHmac` lemmas for the Auth `SOK` arms

Untrusted. `mapQuery`/`mapSampCast` unfolding lemmas (all `rfl`) for the tag lifts used by the
single-stage Auth reductions `ck` (`tlAuthPrim`), `mk` (`tlPrfMk`) and `hm` (`tlPrfHmac`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl

open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqAtomicOps)
open Computational.Proofs.SignalPqxdh.AtomicLift
  (tlAuthPrim aiAuthPrim tlPrfMk aiPrfMk tlPrfHmac aiPrfHmac mapSamp mapSampCast mapAuthPrimQuery)

theorem tlAuthPrim_mapQuery {Γ : List (Ty pqAtomicSig)} (t : SignalPqxdh.LegacyCosted.PTag) (e) :
    tlAuthPrim.mapQuery (Γ := Γ) t e =
      mapAuthPrimQuery (fun t' e' => _root_.ReductionDsl.Comp.query (I := aiAuthPrim.toIface) t' e') t e := rfl

theorem mapSampCast_authPrim {Γ : List (Ty pqAtomicSig)} (s : SignalPqxdh.LegacyCosted.PSamp) :
    mapSampCast (Γ := Γ) tlAuthPrim s = mapSamp aiAuthPrim s := rfl

/-- `compRename` through `bind`, for use with `erw` when `simp` rejects the goal (tag types that
only agree at default transparency). -/
theorem compRename_bind_eq {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type}
    {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ {b}, _root_.ReductionDsl.Var Γ b → _root_.ReductionDsl.Var Δ b)
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) t) :
    Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ (Comp.bind c k) =
      Comp.bind (Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ c)
        (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
          (Computational.Proofs.SignalPqxdh.AtomicLift.liftRen ξ) k) := rfl

theorem compRename_ret_eq {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type}
    {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {b}, _root_.ReductionDsl.Var Γ b → _root_.ReductionDsl.Var Δ b) (e : Expr O Γ t) :
    Computational.Proofs.SignalPqxdh.AtomicLift.compRename (I := I) ξ (Comp.ret e) =
      Comp.ret (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := rfl

theorem compRename_sample_eq {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type}
    {T : OracleSpec ι} {I : _root_.ReductionDsl.Iface S T} {Γ Δ : List (Ty S)}
    (ξ : ∀ {b}, _root_.ReductionDsl.Var Γ b → _root_.ReductionDsl.Var Δ b) (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ (Comp.sample (I := I) s e) =
      Comp.sample s (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := rfl

end Computational.Proofs.WordRAM.Compile.NatRangeAuthPrimTl
