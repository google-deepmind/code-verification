/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.RunCalls  -- proof-setup: allow-public-import

/-!
# Generic value-range hooks from the size-honesty tables (`NatRangeHooks`)

Untrusted. Derives the `NatRange` hooks `opShp` / `opIo` / `smpShp` / `ansShp` and their soundness
from the existing size machinery, with no per-operator proof work:

* `fitB t s`: a uniform `Ty.Fits` bound of a shape (block sizes, `bits` of nat bounds, list
  lengths), with `fits_of_sat : Sat → Ty.Fits (fitB s)`;
* `ofB cap B t`: the shape of every `Ty.Fits B` value (`2 ^ B` on nats, `B` on list lengths,
  `(B, cap b B)` on sorts), with `sat_of_fits` under a leaf cap `hcap` (blob length is at most
  `cap b W` when `S.sz b v ≤ W`); `lenCap k` / `lenCap_sound` give `hcap` for `cap b W = k * ioCap b W`
  from `len ≤ k * S.io` (`MacroWordSpec.LeafIO.len_le` at `k = 768`) and `SigIoCapSound`;
* `genOpHooks`: `opShp o s := ofB cap (fitB s + O.cost o) (cod o)` (from `OpsSizeHonest`) and
  `opIo o s := ioCap_dom (fitB s) + ioCap_cod (fitB s + O.cost o)` (from `SigIoCapSound` via
  `CostAlg.io_le_ioCap`);
* `genIfHooks`: `smpShp s sx := ofB cap (fitB sx + sCost s) (sTy s)` (from `SampSizeHonest`) and
  `ansShp g _ := ofB cap B_A (cod g)` (from any answer guard whose answers fit `B_A`, e.g.
  `GsuppFiniteA.fsWordA_fits`);
* `overrideHooks` / `override_sound`: replace the hook on selected operators (individual transfer rules, e.g. for
  nat-producing operators on list inputs, where `2 ^ (fitB s + cost)` is too coarse).
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (IfHooks OpHooks Sat Shp)
open ReductionDsl (Iface Ops OpsSizeHonest SampSizeHonest Sig SigIoCapSound Ty bits)

namespace Computational.Proofs.WordRAM.Compile.NatRangeHooks

open Computational.Proofs.ReductionDsl.CostAlg.RunCalls (io_le_ioCap)

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Iface OpsSizeHonest SampSizeHonest SigIoCapSound bits
  Ty.fits_mono)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)

variable {S : Sig}

private theorem bits_mono' {a b : Nat} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits; exact Nat.succ_le_succ (Nat.log_mono_right h)

private theorem lt_two_pow_bits' (n : Nat) : n < 2 ^ bits n := by
  unfold bits; exact Nat.lt_pow_succ_log_self (by decide) n

/-! ## 1. Shapes ↔ uniform `Ty.Fits` bounds -/

/-- Uniform `Ty.Fits` bound of a shape. -/
@[expose] def fitB : (t : Ty S) → Shp t → Nat
  | .base _, a => a.1
  | .unit, _ => 0
  | .bool, _ => 0
  | .nat, a => bits a
  | .opt t, a => fitB t a
  | .prod t u, a => Max.max (fitB t a.1) (fitB u a.2)
  | .sum t u, a => Max.max (fitB t a.1) (fitB u a.2)
  | .list t, a => Max.max a.1 (fitB t a.2)
  | .tbl t, a => fitB t a

/-- **Shapes give uniform fits.** -/
theorem fits_of_sat (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ (t : Ty S) (s : Shp t) (v : t.denote), Sat enc t s v → t.Fits (fitB t s) v
  | .base _, _, _, hv => hv.1
  | .unit, _, _, _ => trivial
  | .bool, _, _, _ => trivial
  | .nat, _, _, hv => bits_mono' hv
  | .opt _, _, none, _ => trivial
  | .opt t, s, some a, hv => fits_of_sat enc t s a hv
  | .prod t u, _, _, hv =>
    ⟨ReductionDsl.Ty.fits_mono (Nat.le_max_left _ _) _ _ (fits_of_sat enc t _ _ hv.1),
     ReductionDsl.Ty.fits_mono (Nat.le_max_right _ _) _ _ (fits_of_sat enc u _ _ hv.2)⟩
  | .sum t _, _, .inl a, hv => ReductionDsl.Ty.fits_mono (Nat.le_max_left _ _) _ _ (fits_of_sat enc t _ a hv)
  | .sum _ u, _, .inr b, hv => ReductionDsl.Ty.fits_mono (Nat.le_max_right _ _) _ _ (fits_of_sat enc u _ b hv)
  | .list t, _, _, hv =>
    ⟨Nat.le_trans hv.1 (Nat.le_max_left _ _), fun x hx =>
      ReductionDsl.Ty.fits_mono (Nat.le_max_right _ _) _ _ (fits_of_sat enc t _ x (hv.2 x hx))⟩
  | .tbl t, s, m, hv => fun i => fits_of_sat enc t s (m i) (hv i)

/-- The shape of every `Ty.Fits B` value, with leaf blob cap `cap`. -/
@[expose] def ofB (cap : S.Base → Nat → Nat) (B : Nat) : (t : Ty S) → Shp t
  | .base b => (B, cap b B)
  | .unit => ()
  | .bool => ()
  | .nat => (2 ^ B : Nat)
  | .opt t => ofB cap B t
  | .prod t u => (ofB cap B t, ofB cap B u)
  | .sum t u => (ofB cap B t, ofB cap B u)
  | .list t => (B, ofB cap B t)
  | .tbl t => ofB cap B t

/-- Leaf blob cap soundness. -/
@[expose] def CapSound (enc : (b : S.Base) → S.den b → List Bool) (cap : S.Base → Nat → Nat) : Prop :=
  ∀ b v W, S.sz b v ≤ W → (enc b v).length ≤ cap b W

/-- **Uniform fits give shapes.** -/
theorem sat_of_fits (enc : (b : S.Base) → S.den b → List Bool) (cap : S.Base → Nat → Nat)
    (hcap : CapSound enc cap) (B : Nat) :
    ∀ (t : Ty S) (v : t.denote), t.Fits B v → Sat enc t (ofB cap B t) v
  | .base b, v, hv => ⟨hv, hcap b v B hv⟩
  | .unit, _, _ => trivial
  | .bool, _, _ => trivial
  | .nat, n, hv => by
    have h1 := lt_two_pow_bits' n
    have h2 : 2 ^ bits n ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hv
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h2)
  | .opt _, none, _ => trivial
  | .opt t, some a, hv => sat_of_fits enc cap hcap B t a hv
  | .prod t u, v, hv => ⟨sat_of_fits enc cap hcap B t _ hv.1, sat_of_fits enc cap hcap B u _ hv.2⟩
  | .sum t _, .inl a, hv => sat_of_fits enc cap hcap B t a hv
  | .sum _ u, .inr b, hv => sat_of_fits enc cap hcap B u b hv
  | .list t, l, hv => ⟨hv.1, fun x hx => sat_of_fits enc cap hcap B t x (hv.2 x hx)⟩
  | .tbl t, m, hv => fun i => sat_of_fits enc cap hcap B t (m i) (hv i)

/-- Leaf blob cap `k * ioCap b W`. -/
@[expose] def lenCap (k : Nat) : S.Base → Nat → Nat := fun b W => k * S.ioCap b W

/-- `lenCap k` is sound when every leaf encoding has at most `k * S.io` bits (`LeafIO.len_le` at
`k = 768`) and the static I/O cap is sound. -/
theorem lenCap_sound (enc : (b : S.Base) → S.den b → List Bool) (k : Nat)
    (hlen : ∀ b v, (enc b v).length ≤ k * S.io b v) (hSig : SigIoCapSound S) :
    CapSound enc (lenCap (S := S) k) := fun b v W h =>
  Nat.le_trans (hlen b v) (Nat.mul_le_mul_left k (hSig b v W h))

/-! ## 2. Generic operator hooks -/

/-- **Generic operator hooks** from `OpsSizeHonest` / `SigIoCapSound`. -/
@[expose] def genOpHooks (O : Ops S) (cap : S.Base → Nat → Nat) : OpHooks O where
  opShp o s := ofB cap (fitB _ s + O.cost o) (O.cod o)
  opIo o s := (O.dom o).ioCap (fitB _ s) + (O.cod o).ioCap (fitB _ s + O.cost o)

theorem genOpHooks_sound (enc : (b : S.Base) → S.den b → List Bool) (O : Ops S)
    (cap : S.Base → Nat → Nat) (hcap : CapSound enc cap) (hO : OpsSizeHonest O)
    (hSig : SigIoCapSound S) : (genOpHooks O cap).Sound enc := by
  intro o s x hx
  have hf := fits_of_sat enc _ s x hx
  have hy := hO o x _ hf
  refine ⟨sat_of_fits enc cap hcap _ _ _ hy, ?_⟩
  show (O.dom o).io x + (O.cod o).io (O.eval o x) ≤ _
  exact Nat.add_le_add (io_le_ioCap hSig _ _ _ hf) (io_le_ioCap hSig _ _ _ hy)

/-- Replace the hook on the operators selected by `use`. -/
@[expose] def overrideHooks {O : Ops S} (H H' : OpHooks O) (use : O.Op → Bool) : OpHooks O where
  opShp o s := if use o then H'.opShp o s else H.opShp o s
  opIo o s := if use o then H'.opIo o s else H.opIo o s

/-- `H'` is sound on the operators selected by `use`. -/
@[expose] def HooksSoundOn {O : Ops S} (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O)
    (use : O.Op → Bool) : Prop :=
  ∀ (o : O.Op), use o = true → ∀ (s : Shp (O.dom o)) (x : (O.dom o).denote), Sat enc _ s x →
    Sat enc _ (H.opShp o s) (O.eval o x) ∧ O.ioW o x ≤ H.opIo o s

theorem override_sound {O : Ops S} (enc : (b : S.Base) → S.den b → List Bool) (H H' : OpHooks O)
    (use : O.Op → Bool) (hH : H.Sound enc) (hH' : HooksSoundOn enc H' use) :
    (overrideHooks H H' use).Sound enc := by
  intro o s x hx
  by_cases hu : use o = true
  · have := hH' o hu s x hx
    simp only [overrideHooks, hu, ite_true]
    exact this
  · have := hH o s x hx
    simp only [overrideHooks, hu]
    exact this

/-! ## 3. Generic sampler / answer hooks -/

variable {ι : Type} {T : OracleSpec ι}

/-- **Generic interface hooks**: samplers from `SampSizeHonest`, answers at the uniform bound
`B_A`. -/
@[expose] def genIfHooks (I : Iface S T) (cap : S.Base → Nat → Nat) (B_A : Nat) : IfHooks I where
  smpShp s sx := ofB cap (fitB _ sx + I.smp.sCost s) (I.smp.sTy s)
  ansShp g _ := ofB cap B_A (I.cod g)

theorem genIfHooks_smpSound (enc : (b : S.Base) → S.den b → List Bool) (I : Iface S T)
    (cap : S.Base → Nat → Nat) (hcap : CapSound enc cap) (B_A : Nat)
    (hS : SampSizeHonest I.smp) : (genIfHooks I cap B_A).SmpSound enc := by
  intro s sx x hx y hy
  exact sat_of_fits enc cap hcap _ _ _ (hS s x _ (fits_of_sat enc _ sx x hx) y hy)

theorem genIfHooks_ansSound (enc : (b : S.Base) → S.den b → List Bool) (I : Iface S T)
    (cap : S.Base → Nat → Nat) (hcap : CapSound enc cap) (B_A : Nat) (A : AnsPred I)
    (hA : ∀ g x y, A g x y → (I.cod g).Fits B_A y) : (genIfHooks I cap B_A).AnsSound enc A := by
  intro g _ x y _ hy
  exact sat_of_fits enc cap hcap _ _ _ (hA g x y hy)

/-- Projection form of `genIfHooks` (keeps the record folded during unfolding). -/
theorem genIfHooks_smpShp (I : Iface S T) (cap : S.Base → Nat → Nat) (B_A : Nat) (s : I.smp.Samp)
    (sx : Shp (I.smp.sDom s)) :
    (genIfHooks I cap B_A).smpShp s sx = ofB cap (fitB _ sx + I.smp.sCost s) (I.smp.sTy s) := rfl

/-- Projection form of `genIfHooks` (keeps the record folded during unfolding). -/
theorem genIfHooks_ansShp (I : Iface S T) (cap : S.Base → Nat → Nat) (B_A : Nat) (g : I.Tag)
    (sx : Shp (I.dom g)) : (genIfHooks I cap B_A).ansShp g sx = ofB cap B_A (I.cod g) := rfl

end Computational.Proofs.WordRAM.Compile.NatRangeHooks
