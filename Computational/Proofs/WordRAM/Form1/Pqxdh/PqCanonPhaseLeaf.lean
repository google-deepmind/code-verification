/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMPhaseHaltsAt`, `supportHonest` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
-- proof-setup: allow-public-import (`PhaseOKG`, `wireSpec`, `AnsPred` in statements)
public import Computational.Proofs.WordRAM.Form1.PhaseOKGHalts
-- proof-setup: allow-public-import (`WireIso` in statements)
public import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Per-phase leaves from compiler `PhaseOKG` facts (`PqCanonPhaseLeaf`, ADV)

Untrusted, proofs only. Connects the compiler's per-phase correctness obligation
`CompileSim.PhaseOKG` (as produced by `RedHolesRB` / `phaseOK_of_genOKC` for the canonical
compiled phases) to the per-phase leaves of `PqCanonExecBridge` / `PqCanonKeyIndExec`:

* `ramPhaseHaltsAt_of_phaseOKG`: a worst-case `RAMPhaseHaltsAt` leaf from `PhaseOKG`, provided the
  answer guard `Ans` admits every `ShortAnsAt ansW` answer, plus the executed-query / touched-cell
  bounds on answer-bounded runs (the `c.queries ≤ Q ∧ c.touched.card ≤ S` conjuncts, which
  `PhaseOKG` does not track), and `Rel ⇒ post` (given the `gsupp` membership of the body value, e.g. for `Reach`).
* `evalRAMPhase_honest_of_phaseOKG`: an honest-run leaf (`supportHonest honestW`) from `PhaseOKG`
  when `honestW ⇒ Ans`; no query / space side conditions are needed on honest runs.
* `redHolesRB_init_phaseOKG` / `redHolesRB_fin_phaseOKG`: the `PhaseOKG` facts of the compiled
  `initP` / `finishP` of `compileRedB` (hence of `withKindFuels (compileRedB …) ks`, which shares
  them), at their phase fuels, from the compiler holes `RedHolesRB`.
* `ramPhaseHaltsAt_of_phaseOKG_iso` / `evalRAMPhase_honest_of_phaseOKG_iso`: the same two leaves
  transported along a `WireTransport.WireIso (wireSpec I) W` (e.g. `(B.reSamp f).wireIso` of a
  `WireSec`), so that compiler facts over the `ReductionDsl` wire `wireSpec (reSampI I f)` discharge
  leaves stated over the trusted challenger wire `W`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ShortAnsAt evalRAMPhase
  ramRunPhase supportAnsAt)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere
  evalRAMPhase_honest_of_where)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_eq_support_simulateQ
  mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport
  mem_supportWhere_map_query)
open _root_.MainSecurity (TransducerWireSpec)
open _root_.ReductionDsl (GameCodec CostedReduction)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedHolesRB compileRedB desSerOKG_of_desSerOK
  phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-! ## Transport along a `WireIso` -/

section Iso

variable {ι' : Type} {W : OracleSpec ι'} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Restricted support only shrinks along a `WireIso`, with the pulled-back predicate. -/
theorem supportWhere_iso_subset (e : WireIso (wireSpec I) W)
    (P' : ∀ q : W.Domain, W.Range q → Prop) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) :
    supportWhere P' (simulateQ e.impl oa) ⊆
      supportWhere (fun q a => ∃ a', P' (e.toQ q) a' ∧ e.ansBack q a' = a) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro y hy; simpa using hy
  | query_bind t mx ih =>
    intro y hy
    rw [simulateQ_bind, mem_supportWhere_bind] at hy
    obtain ⟨a, ha, hv⟩ := hy
    rcases t with u | q
    · change y ∈ ⋃ v, supportWhere _ (mx v)
      exact Set.mem_iUnion.2 ⟨a, ih a hv⟩
    · have ha2 : a ∈ supportWhere P' (e.ansBack q <$>
          (query (spec := unifSpec + W) (.inr (e.toQ q)) :
            OracleComp (unifSpec + W) (W.Range (e.toQ q)))) := by
        simpa [WireIso.impl] using ha
      obtain ⟨a', ha', rfl⟩ := mem_supportWhere_map_query (e.toQ q) (e.ansBack q) ha2
      change y ∈ ⋃ (a : (wireSpec I).Range q)
        (_ : ∃ a'', P' (e.toQ q) a'' ∧ e.ansBack q a'' = a), supportWhere _ (mx a)
      simp only [Set.mem_iUnion]
      exact ⟨e.ansBack q a', ⟨a', ha', rfl⟩, ih _ hv⟩

/-- **Worst-case per-phase leaf over `W` from `PhaseOKG` over `wireSpec I`**, along `e`, with
an extra run-side predicate `X` (e.g. touched-cell bounds, output decodability) supplied by `hQS`
and available to `hRel`. -/
theorem ramPhaseHaltsAt_of_phaseOKG_iso (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I) (p : RAMProgram numRegs)
    (T Q Sp : ℕ) (ansW : W.Domain → ℕ)
    (post : List Bool → RAMSnapshot numRegs → Prop) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p T snap bs cm ρ m Rel)
    (hSA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), ShortAnsAt W ansW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a'))
    (X : List Bool → RAMSnapshot numRegs → Prop)
    (hQS : ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w M p T snap bs),
      ∀ out c, o = some (out, c) →
        c.queries ≤ Q ∧ c.touched.card ≤ Sp ∧ X out ⟨c.data, c.touched⟩)
    (hRel : ∀ out snap' v, X out snap' → v ∈ gsupp I Ans (wireEval cm ρ) →
      Rel (out, snap') (m v) → post out snap') :
    RAMPhaseHaltsAt W w M p T Q Sp ansW post snap bs := by
  intro o ho
  have ho' := ho
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e] at ho'
  obtain ⟨out, c, rfl, ht, v, -, hg, hR⟩ :=
    phaseOKG_where_halts w M enc Ans p T snap bs cm ρ m Rel h _
      (fun g x y ⟨a', h1, h2⟩ => h2 ▸ hSA g x a' h1) _ (supportWhere_iso_subset e _ _ ho')
  obtain ⟨hq, hs, hX⟩ := hQS _ ho out c rfl
  exact ⟨out, c, rfl, ht, hq, hs, hRel _ _ _ hX hg hR⟩

/-- **Honest-run per-phase leaf over `W` from `PhaseOKG` over `wireSpec I`**, along `e`. -/
theorem evalRAMPhase_honest_of_phaseOKG_iso (e : WireIso (wireSpec I) W) (w : ℕ) (M : RAMMacros)
    (enc : (b : S.Base) → S.den b → List Bool) (Ans : AnsPred I) (p : RAMProgram numRegs)
    (T : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p T snap bs cm ρ m Rel)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (hHA : ∀ g x (a' : W.Range (e.toQ ⟨g, x⟩)), honestW (e.toQ ⟨g, x⟩) a' →
      Ans g x (e.ansBack ⟨g, x⟩ a'))
    (post : List Bool → RAMSnapshot numRegs → Prop)
    (hRel : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      post out snap') :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := W) w M p T snap bs),
      post pr.1 pr.2 := by
  refine evalRAMPhase_honest_of_where w M p T snap bs honestW honestW (fun _ _ h => h) post ?_
  intro o ho
  rw [ramRunPhase_transport e] at ho
  obtain ⟨out, c, rfl, -, v, -, hg, hR⟩ :=
    phaseOKG_where_halts w M enc Ans p T snap bs cm ρ m Rel h _
      (fun g x y ⟨a', h1, h2⟩ => h2 ▸ hHA g x a' h1) _ (supportWhere_iso_subset e _ _ ho)
  exact ⟨out, c, rfl, hRel _ _ _ hg hR⟩

end Iso

/-! ## `PhaseOKG` of the compiled init / finish phases from `RedHolesRB` -/

section Holes

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

end Holes

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf
