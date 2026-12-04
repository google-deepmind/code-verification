/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import

/-!
# Glue for the hoisted two-stage Auth arms (`AuthGlueH`)

Untrusted. Shape-parametric `SOK` combinators for the wrappers the hoisted Auth handlers put
around their per-leg programs: `liftAuthPrim1` (a `ret` of the leg input, then the leg under
`compRename dropShadow0`), `shcrBaseArmC` (a lifted state-only leg and the state rebuild),
the `genSpk` arm, and `handlePre`'s `wrapInl`. Every shape stays a parameter; only the per-leg
`SOK` and the `Caps` of the intermediate shapes are hypotheses.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AuthGlueH

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps OpHooks Shp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_bind sok_ret sok_rename)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlAuthPrim compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 dropShadow0 shcrBaseArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (roBothAvlTy)
open _root_.ReductionDsl (Ty Expr Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy RS SCS)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)

/-- The zero shape is below every shape. -/
theorem zero_le' {S : _root_.ReductionDsl.Sig} :
    ∀ (t : Ty S) (s : Shp t), Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le t (Shp.zero t) s
  | .base _, s => ⟨Nat.zero_le (show Nat from s.1), Nat.zero_le (show Nat from s.2)⟩
  | .unit, _ => trivial
  | .bool, _ => trivial
  | .nat, s => Nat.zero_le (show Nat from s)
  | .opt t, s => zero_le' t s
  | .prod t u, s => ⟨zero_le' t s.1, zero_le' u s.2⟩
  | .sum t u, s => ⟨zero_le' t s.1, zero_le' u s.2⟩
  | .list t, s => ⟨Nat.zero_le (show Nat from s.1), zero_le' t s.2⟩
  | .tbl t, s => zero_le' t s

variable {w : Nat} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
  {A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface}

/-- **`bind (liftAuthPrim1 c e) k`** from the leg's `SOK` on the closed one-variable
environment `[sA]` and the continuation's `SOK` on the leg output shape `sR`. -/
theorem sok_liftAuthPrim1_bind (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {a r : Ty pqSig} {c : Comp pqxdhOps pqPrimIface [a] r}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} {e : Expr pqAtomicOps Γ (embedTy a)}
    {t : Ty pqAtomicSig} {k : Comp pqAtomicOps pqAuthPrimIface (embedTy r :: Γ) t} {U : Shp t}
    (sA : Shp (embedTy a)) (sR : Shp (embedTy r))
    (he : (aExpr w H ε e).2)
    (hle : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le _ (aExpr w H ε e).1 sA)
    (hcA : Caps w _ sA)
    (hm : SOK w enc A (.cons sA .nil) (mapComp tlAuthPrim c) sR) (hcR : Caps w _ sR)
    (hk : SOK w enc A (.cons sR ε) k U) :
    SOK w enc A ε (.bind (liftAuthPrim1 c e) k) U := by
  refine sok_bind sR ?_ hcR hk
  refine sok_bind sA (sok_ret H hH he hle) hcA ?_
  refine sok_rename dropShadow0 ?_ hm
  intro ρ' hρ'
  cases ρ' with
  | cons x ρ =>
    refine ⟨.cons x .nil, ⟨hρ'.1, trivial⟩, fun v => ?_⟩
    cases v with
    | zero => rfl
    | succ v => cases v

/-- **`shcrBaseArmC step`** on the environment `sX :: (sSt, sRo) :: ε`, from the leg's `SOK`
`[(sSt.1, sX)] ⊢ step ⇒ sR`; the output is `(sR.1, ((sR.2, sSt.2), sRo))`. -/
theorem sok_shcrBaseArm (H : OpHooks pqAtomicOps) (hH : H.Sound enc) (S : Setup)
    {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.Ext Γ₂ Δ],
      _root_.ReductionDsl.Var Γ₁ authStateTy → _root_.ReductionDsl.Var Γ₂ arg →
      Comp pqxdhOps pqPrimIface Δ RS)
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ}
    (sX : Shp (embedTy arg)) (sSt : Shp (embedTy shcrStTy)) (sRo : Shp roBothAvlTy)
    (sR : Shp (embedTy RS))
    (hcA : Caps w (embedTy (.prod authStateTy arg)) (sSt.1, sX))
    (hcR : Caps w (embedTy RS) sR)
    (hm : SOK w enc A (.cons (show Shp (embedTy (.prod authStateTy arg)) from (sSt.1, sX)) .nil)
      (mapComp tlAuthPrim
        ((_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun st =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         step st x) : Comp pqxdhOps pqPrimIface [.prod authStateTy arg] RS) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod authStateTy arg)] _)
      sR) :
    SOK w enc A (.cons sX (.cons (show Shp (.prod (embedTy shcrStTy) roBothAvlTy) from (sSt, sRo)) ε))
      (shcrBaseArmC S step)
      (show Shp (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy)) from
        (sR.1, ((sR.2, sSt.2), sRo))) :=
  sok_liftAuthPrim1_bind H hH _ _ ⟨trivial, trivial⟩
    (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _) hcA hm hcR
    (sok_ret H hH ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
      (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _))

/-- **The `genSpk` arm** (`liftAuthPrim1 (shcrGenSpkB ..)` and the `(r, (st', ro))` rebuild) on
`sX :: (sSt, sRo) :: ε`, from the leg's `SOK` `[(sSt, sX)] ⊢ genSpk ⇒ (r, sSt')`. -/
theorem sok_shcrGenSpkArm (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {c : Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)] SCS}
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ}
    (sX : Shp (embedTy (.prod .nat .nat))) (sSt : Shp (embedTy shcrStTy)) (sRo : Shp roBothAvlTy)
    (sR : Shp (embedTy SCS))
    (hcA : Caps w (embedTy (.prod shcrStTy (.prod .nat .nat))) (sSt, sX))
    (hcR : Caps w (embedTy SCS) sR)
    (hm : SOK w enc A
      (.cons (show Shp (embedTy (.prod shcrStTy (.prod .nat .nat))) from (sSt, sX)) .nil)
      (mapComp tlAuthPrim c) sR) :
    SOK w enc A (.cons sX (.cons (show Shp (.prod (embedTy shcrStTy) roBothAvlTy) from (sSt, sRo)) ε))
      (.bind (liftAuthPrim1 c (.pair (.fst (.var (.succ .zero))) (.var .zero)))
        (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
          (.snd (.var (.succ (.succ .zero))))))))
      (sR.1, (sR.2, sRo)) :=
  sok_liftAuthPrim1_bind H hH _ _ ⟨trivial, trivial⟩
    (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _) hcA hm hcR
    (sok_ret H hH ⟨trivial, trivial, trivial⟩
      (Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _))

/-- **`handlePre`'s `wrapInl`**: `bind m (ret (inl v0))` into any right-hand shape. -/
theorem sok_wrapInl (H : OpHooks pqAtomicOps) (hH : H.Sound enc)
    {Γ : List (Ty pqAtomicSig)} {ε : AEnv Γ} {a b : Ty pqAtomicSig}
    {m : Comp pqAtomicOps pqAuthPrimIface Γ a} (Ul : Shp a) (Ur : Shp b)
    (hcL : Caps w a Ul) (hm : SOK w enc A ε m Ul) :
    SOK w enc A ε (.bind m (.ret (.inl (.var .zero))) : Comp pqAtomicOps pqAuthPrimIface Γ (.sum a b))
      (show Shp (.sum a b) from (Ul, Ur)) :=
  sok_bind Ul hm hcL (sok_ret H hH trivial
    ⟨Computational.Proofs.WordRAM.Compile.NatRange.le_refl _ _, zero_le' _ _⟩)

end Computational.Proofs.WordRAM.Compile.AuthGlueH
