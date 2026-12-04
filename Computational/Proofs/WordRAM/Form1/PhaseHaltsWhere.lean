/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainHalts  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.PhaseOKHalts  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: answer-restricted phase halting with space, from `PhaseOK`

Untrusted. `RAMPhaseHaltsWhere P` is the trusted per-phase predicate `RAMPhaseHalts` with the
support restricted to answers satisfying `P`:

* `P := shortAns nAns` is, verbatim, the body of the trusted answer-bounded `RAMPhaseHalts … nAns`
  (`supportAnsLe nAns = supportWhere (shortAns nAns)` by `rfl`; `ramPhaseHalts_iff_where_short`);
* `P := fun _ _ => True` is halting on the raw support, which implies every answer-bounded one.

The per-phase bridge below is generic in `P`:

* `phaseHaltsWhere_of_totalWhere`: restricted totality plus `SpaceInv` gives the restricted
  halting predicate with time, query and space bounds, and propagates `SpaceInv`;
* `phaseOK_phaseHaltsWhere`: T1's `PhaseOK` gives it directly, for any `P` implying `Ans`, with
  postcondition "`Rel`-related to a value of the wire semantics on the same restricted support".
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot ramRunPhase packBits
  RAMPhaseHalts)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.Accounting (ramRunPhase_acc)
open Computational.Proofs.WordRAM.Form1.ChainHalts (SpaceInv SpaceInv.card_le)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (phaseOK_where_halts)
open OracleComp OracleSpec

variable {r : Nat} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- Short answer: the query/answer pair encoding exceeds the query encoding by at most `nAns`
bits (the restriction of the trusted answer-bounded `supportAnsLe nAns`). -/
@[expose] def shortAns (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] (nAns : Nat) :
    ∀ q : spec.Domain, spec.Range q → Prop :=
  fun q a => (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + nAns

/-- `RAMPhaseHalts` over the answer-restricted support `supportWhere P`. -/
@[expose] def RAMPhaseHaltsWhere (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (T Q S : Nat) (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r)
    (bs : List Bool) : Prop :=
  ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧
      post out ⟨c.data, c.touched⟩

/-- At the short-answer restriction this is, by definition, the trusted `RAMPhaseHalts … nAns`. -/
theorem ramPhaseHalts_iff_where_short (w : Nat) (M : RAMMacros) (p : RAMProgram r)
    (T Q S nAns : Nat) (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r)
    (bs : List Bool) :
    RAMPhaseHalts spec w M p T Q S nAns post snap bs ↔
      RAMPhaseHaltsWhere spec (shortAns spec nAns) w M p T Q S post snap bs := Iff.rfl

/-- **One phase, restricted.** As `ChainHalts.phaseHaltsCont_of_total`, over `supportWhere P`:
restricted totality (halting with `post`, and time within `T`) from a snapshot with
`SpaceInv K t` gives the restricted halting predicate within fuel `T` (time and queries) and space
`S ≥ K + 1 + t + T`, and the final snapshot has `SpaceInv K (t + T)`. -/
theorem phaseHaltsWhere_of_totalWhere (P : ∀ q : spec.Domain, spec.Range q → Prop)
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {K t T S : Nat}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hK : (packBits w bs).length ≤ K) (hS : K + 1 + t + T ≤ S) (hinv : SpaceInv K t snap)
    (h : ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
      ∃ out c, o = some (out, c) ∧ post out ⟨c.data, c.touched⟩) :
    RAMPhaseHaltsWhere spec P w M p T T S (fun out s => post out s ∧ SpaceInv K (t + T) s)
      snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, hpost⟩ := h _ ho
  obtain ⟨hT, hq, X, hX, hXc⟩ :=
    ramRunPhase_acc (spec := spec) w M p T snap bs out c (supportWhere_subset_support P _ ho)
  obtain ⟨Y, hY, hYc⟩ := hinv
  have hinv' : SpaceInv K (t + T) ⟨c.data, c.touched⟩ := by
    refine ⟨Y ∪ X, ?_, ?_⟩
    · intro x hx
      have hx' := hX hx
      simp only [Finset.mem_union, Finset.mem_range] at hx' ⊢
      rcases hx' with (hs | hr) | hx'
      · have := hY hs
        simp only [Finset.mem_union, Finset.mem_range] at this
        tauto
      · left; omega
      · tauto
    · have := Finset.card_union_le Y X
      omega
  refine ⟨out, c, rfl, hT, by omega, ?_, hpost, hinv'⟩
  have := hinv'.card_le
  simp only at this
  omega

section CompOKPhase

variable {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Restricted phase halting from `PhaseOK`.** For any `P` implying `Ans`, a `PhaseOK` phase
from a `SpaceInv K t` snapshot meets the restricted halting predicate within its fuel and space
`Sp ≥ K + 1 + t + fuel`, with postcondition: the output/snapshot is `Rel`-related to `m v` for a
value `v` of the wire semantics on the same restricted support, and `SpaceInv K (t + fuel)`. -/
theorem phaseOK_phaseHaltsWhere (w : Nat) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I) (p : RAMProgram numRegs)
    (fuel : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOK w M enc Ans p fuel snap bs cm ρ m Rel)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → Ans g x y) {K t0 Sp : Nat}
    (hK : (packBits w bs).length ≤ K) (hS : K + 1 + t0 + fuel ≤ Sp) (hinv : SpaceInv K t0 snap) :
    RAMPhaseHaltsWhere (wireSpec I) P w M p fuel fuel Sp
      (fun out s => (∃ v ∈ supportWhere P (wireEval cm ρ), Rel (out, s) (m v)) ∧
        SpaceInv K (t0 + fuel) s) snap bs :=
  phaseHaltsWhere_of_totalWhere P hK hS hinv fun o ho => by
    obtain ⟨out, c, rfl, -, hv⟩ := phaseOK_where_halts w M enc Ans p fuel snap bs cm ρ m Rel h P
      hPA o ho
    exact ⟨out, c, rfl, hv⟩

end CompOKPhase

end Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere
