/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import

/-!
# Value-range reachability for the compiler holes (`NatRangeReach`)

Untrusted. Lifts the reflective value-range analysis `NatRange.aComp` to the five reach-indexed
fields `fitsInit` / `fitsStep` / `fitsFin` / `reachInit` / `reachStep` of
`CompileSim.CodecHolesRB`. Fuel counts down (`init` lands at `qFuel`, each `handle` goes
`n + 1 → n`); the *epoch* `qFuel - n` counts the handles done so far. With a user-supplied
epoch-indexed state shape `σA : Nat → Shp R.σ` (typically affine in the epoch),

  `NatReach n s := Sat enc R.σ (σA (qFuel - n)) s`.

The per-program obligations are packaged in `RangeOK`: the `aComp` obligations of `init` at the
input shape, of `handle` at `(σA k, qA)` for every epoch `k < qFuel`, of `finish` at `(σA k, bA)`
for `k ≤ qFuel`, plus the post-shape inclusions `init ↦ σA 0` and `handle@k ↦ σA (k + 1)`.

`reach_and` conjoins two reach predicates (e.g. gap 6 `MacroReach.FitsReach` with `NatReach`), so
`CodecHolesRB`'s single `Reach` can carry both.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat IfHooks OpHooks Sat Shp aComp aComp_sound aExpr envSat_cons loopOk loopShp sat_mono)

namespace Computational.Proofs.WordRAM.Compile.NatRangeReach

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Second component of a product shape. -/
@[expose] def Shp.snd {t u : Ty S} (s : Shp (.prod t u)) : Shp u := (show Shp t × Shp u from s).2

/-- **Per-program value-range obligations** for `R` at word width `w`, epoch shape `σA`, input
shape `xA`, query shape `qA`, adversary-output shape `bA`. -/
structure RangeOK (w : Nat) (H : OpHooks O) (Gh : IfHooks I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat) (σA : Nat → Shp R.σ)
    (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut) : Prop where
  init_ok : (aComp w H Gh (.cons xA .nil) R.init).2
  init_out : Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le R.σ (Shp.snd (aComp w H Gh (.cons xA .nil) R.init).1) (σA 0)
  step_ok : ∀ k, k < qFuel → (aComp w H Gh (.cons (σA k) (.cons qA .nil)) R.handle).2
  step_out : ∀ k, k < qFuel →
    Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le R.σ (Shp.snd (aComp w H Gh (.cons (σA k) (.cons qA .nil)) R.handle).1) (σA (k + 1))
  fin_ok : ∀ k, k ≤ qFuel → (aComp w H Gh (.cons (σA k) (.cons bA .nil)) R.finish).2

/-- **The value-range reach predicate** at remaining fuel `n`. -/
@[expose] def NatReach (enc : (b : S.Base) → S.den b → List Bool)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat) (σA : Nat → Shp R.σ)
    (n : Nat) (s : R.σ.denote) : Prop :=
  Sat enc R.σ (σA (qFuel - n)) s

/-- **Value-range compiler holes.** Under sound hooks, `RangeOK`, an input of shape `xA`, guarded
queries of shape `qA` and adversary outputs of shape `bA`, the five reach-indexed fields of
`CodecHolesRB` hold with `Reach := NatReach enc R qFuel σA` (any extra invariant `Inv`). -/
theorem natRange_holes (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (H : OpHooks O) (Gh : IfHooks I) (hH : H.Sound enc) (hS : Gh.SmpSound enc)
    (hA : Gh.AnsSound enc A)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat) (σA : Nat → Shp R.σ)
    (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut)
    (hok : RangeOK w H Gh R qFuel σA xA qA bA)
    (x : rIn.denote) (hx : Sat enc rIn xA x)
    (Q_in : G.Domain → Prop) (hQ : ∀ t, Q_in t → Sat enc Cd.Q qA (Cd.qenc t))
    (hb : ∀ b : aOut.denote, Sat enc aOut bA b)
    {X : Type} (Inv : Nat → X → R.σ.denote → Prop) :
    let Reach := NatReach enc R qFuel σA
    compFitsW w enc A R.init (.cons x .nil) ∧
    (∀ n t snap s, n < qFuel → Q_in t → Inv (n + 1) snap s → Reach (n + 1) s →
      compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n snap s b, n ≤ qFuel → Inv n snap s → Reach n s →
      compFitsW w enc A R.finish (.cons s (.cons b .nil))) ∧
    (∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2) ∧
    (∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2) := by
  intro Reach
  have hρI : EnvSat enc (.cons xA .nil) (.cons x .nil : Env [rIn]) :=
    envSat_cons enc hx trivial
  have sI := aComp_sound w enc A H Gh hH hS hA R.init _ _ hρI hok.init_ok
  refine ⟨sI.1, ?_, ?_, ?_, ?_⟩
  · intro n t _ s hn ht _ hs
    have hρ : EnvSat enc (.cons (σA (qFuel - (n + 1))) (.cons qA .nil))
        (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) :=
      envSat_cons enc hs (envSat_cons enc (hQ t ht) trivial)
    exact (aComp_sound w enc A H Gh hH hS hA R.handle _ _ hρ (hok.step_ok _ (by omega))).1
  · intro n _ s b hn _ hs
    have hρ : EnvSat enc (.cons (σA (qFuel - n)) (.cons bA .nil))
        (.cons s (.cons b .nil) : Env [R.σ, aOut]) :=
      envSat_cons enc hs (envSat_cons enc (hb b) trivial)
    exact (aComp_sound w enc A H Gh hH hS hA R.finish _ _ hρ (hok.fin_ok _ (by omega))).1
  · intro v hv
    have h := (sI.2 v hv).2
    show Sat enc R.σ (σA (qFuel - qFuel)) v.2
    rw [Nat.sub_self]
    exact sat_mono enc R.σ _ _ v.2 hok.init_out h
  · intro n s hn hs t ht v hv
    have hρ : EnvSat enc (.cons (σA (qFuel - (n + 1))) (.cons qA .nil))
        (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) :=
      envSat_cons enc hs (envSat_cons enc (hQ t ht) trivial)
    have sS := aComp_sound w enc A H Gh hH hS hA R.handle _ _ hρ
      (hok.step_ok _ (by omega))
    have h := (sS.2 v hv).2
    have e : qFuel - n = qFuel - (n + 1) + 1 := by omega
    show Sat enc R.σ (σA (qFuel - n)) v.2
    rw [e]
    exact sat_mono enc R.σ _ _ v.2 (hok.step_out _ (by omega)) h

/-! ## Regression: the walker's obligation reduces to arithmetic

`simp only [aComp, aExpr, loopShp, loopOk, AEnv.get, Caps, Shp.max, Shp.sub, Shp.addMul, Shp.Le,
Fits, …]` (`Shp` is `@[reducible]`, so `AEnv.get` on a `Nat`-literal shape reduces) followed by
`omega` discharges the obligation. First a post-fixpoint loop (`iter` of the identity after a
growing `add`), then a **K·δ** loop: `iter n` consing onto a list, whose length grows by `δ = 1`
per iteration, so `z ⊔ f(z)` is not a post-fixpoint but `∀ j < n, f(inv + j) ≤ inv + (j+1)` is. -/

example (w X : Nat) (H : OpHooks O) (Gh : IfHooks I) (hw : X + 6 < 2 ^ w) :
    (aComp w H Gh (.cons (show Shp (S := S) .nat from X) .nil)
      (ReductionDsl.Comp.bind (.ret (.add (.var .zero) (.nat 1)))
        (.iter 5 (.var .zero) (.ret (.var .zero))) : Comp O I [.nat] .nat)).2 := by
  simp only [aComp, aExpr, loopShp, loopOk, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get, Caps, Computational.Proofs.WordRAM.Compile.NatRange.Shp.max, Computational.Proofs.WordRAM.Compile.NatRange.Shp.sub, Computational.Proofs.WordRAM.Compile.NatRange.Shp.addMul, Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le,
    MainSecurity.Fits, max_self, Nat.sub_self, Nat.mul_zero, Nat.add_zero, true_and]
  omega

example (w n : Nat) (H : OpHooks O) (Gh : IfHooks I) (hw : 2 * n + 2 < 2 ^ w) :
    (aComp w H Gh (.nil : AEnv (S := S) [])
      (.iter n (.nil (t := .unit)) (.ret (.cons .unit (.var .zero))) :
        Comp O I [] (.list .unit))).2 := by
  simp only [aComp, aExpr, loopShp, loopOk, Computational.Proofs.WordRAM.Compile.NatRange.AEnv.get, Caps, Computational.Proofs.WordRAM.Compile.NatRange.Shp.max, Computational.Proofs.WordRAM.Compile.NatRange.Shp.sub, Computational.Proofs.WordRAM.Compile.NatRange.Shp.addMul, Computational.Proofs.WordRAM.Compile.NatRange.Shp.Le,
    MainSecurity.Fits, Computational.Proofs.WordRAM.Compile.NatRange.Shp.zero, true_and, and_true, Nat.zero_add, Nat.zero_max, Nat.add_sub_cancel,
    Nat.mul_one]
  exact ⟨by omega, Or.inr ⟨by omega, fun j hj => ⟨by omega, by omega⟩⟩⟩

end Computational.Proofs.WordRAM.Compile.NatRangeReach
