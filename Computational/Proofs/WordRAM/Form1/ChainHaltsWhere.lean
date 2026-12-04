/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: answer-restricted handle-chain halting (G4, 1-stage)

Untrusted. `LoopHaltsWhere P` / `ChainHaltsWithinWhere P` are the trusted `RAMHandleLoopHalts` /
`RAMHandleChainHaltsWithin` with every phase predicate replaced by `RAMPhaseHaltsWhere P`:

* `P := shortAns n_in` gives, clause for clause, the trusted answer-bounded predicates (which
  instantiate `nAns := n_in`; `chainHaltsWithin_iff_where_short`);
* `P := fun _ _ => True` is halting on the raw support.

`chainHaltsWhere_of_totalWhere` is `ChainHalts.chainHalts_of_total` over the restricted support:
per-phase restricted totality threading `Good` gives the restricted chain certificate.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ChainHaltsWhere

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot ramRunPhase packBits
  RAMPhaseHalts RAMPhaseHaltsCont OracleRAMTransducer TransducerWireSpec stepFuel
  RAMHandleLoopHalts RAMHandleChainHaltsWithin)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Accounting (length_packBits_le)
open Computational.Proofs.WordRAM.Form1.ChainHalts (SpaceInv SpaceInv.empty stepFuel_le)
open Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere (RAMPhaseHaltsWhere
  shortAns ramPhaseHalts_iff_where_short phaseHaltsWhere_of_totalWhere)
open OracleComp OracleSpec

variable {r : Nat}

theorem RAMPhaseHaltsWhere.mono {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {P : ∀ q : spec.Domain, spec.Range q → Prop}
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {T Q S : Nat}
    {post post' : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsWhere spec P w M p T Q S post snap bs)
    (hpp : ∀ out s, post out s → post' out s) :
    RAMPhaseHaltsWhere spec P w M p T Q S post' snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, h1, h2, h3, h4⟩ := h o ho
  exact ⟨out, c, rfl, h1, h2, h3, hpp _ _ h4⟩

section Chain

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]

/-- `RAMHandleLoopHalts` with phase predicates restricted to answers in `P`. -/
@[expose] def LoopHaltsWhere (P : ∀ q : W_chal.Domain, W_chal.Range q → Prop)
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal P wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal P wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal P wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t)
          (stepFuel wd R.tStep R.tStepK w.game t) S
          (fun _ snap' => LoopHaltsWhere P w R wd M n_in S fuel snap')
          snap (w.game.encQ t))

/-- `RAMHandleChainHaltsWithin` with phase predicates restricted to answers in `P`. -/
@[expose] def ChainHaltsWithinWhere (P : ∀ q : W_chal.Domain, W_chal.Range q → Prop)
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n_in S : Nat) : Prop :=
  ∀ x : In, (w.cIn.encode x).length ≤ n_in →
    RAMPhaseHaltsWhere W_chal P wd M R.initP R.tInit R.tInit S
      (fun outBits snap₀ =>
        (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧
        LoopHaltsWhere P w R wd M n_in S qFuel snap₀)
      (RAMSnapshot.empty R.r) (w.cIn.encode x)

theorem loopHalts_iff_where_short (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) :
    ∀ (k : Nat) (snap : RAMSnapshot R.r),
      RAMHandleLoopHalts w R wd M n_in S k snap ↔
        LoopHaltsWhere (shortAns W_chal n_in) w R wd M n_in S k snap := by
  intro k
  induction k with
  | zero =>
    intro snap
    unfold RAMHandleLoopHalts LoopHaltsWhere
    simp only [RAMPhaseHaltsCont, ramPhaseHalts_iff_where_short]
  | succ k ih =>
    intro snap
    unfold RAMHandleLoopHalts LoopHaltsWhere
    simp only [RAMPhaseHaltsCont, ramPhaseHalts_iff_where_short]
    refine and_congr Iff.rfl (forall_congr' fun t => imp_congr Iff.rfl ?_)
    unfold RAMPhaseHaltsWhere
    refine forall₂_congr fun o _ => exists_congr fun out => exists_congr fun c => ?_
    simp only [ih]

/-- At `shortAns n_in` this is the trusted `RAMHandleChainHaltsWithin`. -/
theorem chainHaltsWithin_iff_where_short (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n_in S : Nat) :
    RAMHandleChainHaltsWithin w R wd M qFuel n_in S ↔
      ChainHaltsWithinWhere (shortAns W_chal n_in) w R wd M qFuel n_in S := by
  unfold RAMHandleChainHaltsWithin ChainHaltsWithinWhere
  simp only [RAMPhaseHaltsCont, ramPhaseHalts_iff_where_short]
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  unfold RAMPhaseHaltsWhere
  refine forall₂_congr fun o _ => exists_congr fun out => exists_congr fun c => ?_
  simp only [loopHalts_iff_where_short]

variable (P : ∀ q : W_chal.Domain, W_chal.Range q → Prop)

/-- **Restricted handle loop.** As `ChainHalts.loopHalts_of_total` over `supportWhere P`. -/
theorem loopHaltsWhere_of_totalWhere (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.handleP
          (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
        ∃ out c, o = some (out, c) ∧ Good k ⟨c.data, c.touched⟩)
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.finishP R.tFin snap
          (w.cAOut.encode b)),
        ∃ out c, o = some (out, c) ∧ ∃ y rem, w.cOut.decode out = some (y, rem)) :
    ∀ (k : Nat) (snap : RAMSnapshot R.r) (tu : Nat), Good k snap → SpaceInv n_in tu snap →
      n_in + 1 + tu + k * R.tStep + R.tFin ≤ S → LoopHaltsWhere P w R wd M n_in S k snap := by
  have hfin : ∀ k snap tu, Good k snap → SpaceInv n_in tu snap → n_in + 1 + tu + R.tFin ≤ S →
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal P wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
          (w.cAOut.encode b) := by
    intro k snap tu hg hinv hS b hb
    exact RAMPhaseHaltsWhere.mono
      (phaseHaltsWhere_of_totalWhere P (post := fun outBits _ =>
          ∃ out rem, w.cOut.decode outBits = some (out, rem))
        ((length_packBits_le _ _).trans hb) hS hinv (hFin k snap hg b hb))
      (fun _ _ h => h.1)
  intro k
  induction k with
  | zero =>
    intro snap tu hg hinv hS
    unfold LoopHaltsWhere
    exact hfin 0 snap tu hg hinv (by omega)
  | succ k ih =>
    intro snap tu hg hinv hS
    unfold LoopHaltsWhere
    refine ⟨hfin (k + 1) snap tu hg hinv (by nlinarith), ?_⟩
    intro t ht
    have hle := stepFuel_le wd R.tStep R.tStepK w.game t
    have hS' : n_in + 1 + tu + stepFuel wd R.tStep R.tStepK w.game t ≤ S := by
      have : k * R.tStep + R.tStep = (k + 1) * R.tStep := by ring
      omega
    refine RAMPhaseHaltsWhere.mono (phaseHaltsWhere_of_totalWhere P (post := fun _ s => Good k s)
      ((length_packBits_le _ _).trans ht) hS' hinv (hHandle k snap hg t ht)) ?_
    intro _ s ⟨hgs, hinvs⟩
    refine ih s _ hgs hinvs ?_
    have : k * R.tStep + R.tStep = (k + 1) * R.tStep := by ring
    omega

/-- **Restricted end-to-end halting within space (G4).** As `ChainHalts.chainHalts_of_total`
over `supportWhere P`. -/
theorem chainHaltsWhere_of_totalWhere (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n_in S : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hS : n_in + 1 + R.tInit + qFuel * R.tStep + R.tFin ≤ S)
    (hInit : ∀ x : In, (w.cIn.encode x).length ≤ n_in →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.initP R.tInit
          (RAMSnapshot.empty R.r) (w.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ (∃ a rem, w.cAIn.decode out = some (a, rem)) ∧
          Good qFuel ⟨c.data, c.touched⟩)
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.handleP
          (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
        ∃ out c, o = some (out, c) ∧ Good k ⟨c.data, c.touched⟩)
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.finishP R.tFin snap
          (w.cAOut.encode b)),
        ∃ out c, o = some (out, c) ∧ ∃ y rem, w.cOut.decode out = some (y, rem)) :
    ChainHaltsWithinWhere P w R wd M qFuel n_in S := by
  intro x hx
  have h0 := phaseHaltsWhere_of_totalWhere P (w := wd) (M := M) (p := R.initP)
    (K := n_in) (t := 0) (T := R.tInit) (S := S)
    (post := fun outBits snap₀ => (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧
      Good qFuel snap₀)
    ((length_packBits_le _ _).trans hx) (by nlinarith) (SpaceInv.empty n_in) (hInit x hx)
  refine RAMPhaseHaltsWhere.mono h0 ?_
  intro out s ⟨⟨hdec, hg⟩, hinv⟩
  refine ⟨hdec, loopHaltsWhere_of_totalWhere P w R wd M n_in S Good hHandle hFin qFuel s
    (0 + R.tInit) hg hinv ?_⟩
  omega

/-- **At the statements' budget** (`ramBudget`-style space `steps + n + 2`). -/
theorem chainHaltsWhere_of_totalWhere_budget (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n steps : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hT : R.tInit + qFuel * R.tStep + R.tFin ≤ steps)
    (hInit : ∀ x : In, (w.cIn.encode x).length ≤ n →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.initP R.tInit
          (RAMSnapshot.empty R.r) (w.cIn.encode x)),
        ∃ out c, o = some (out, c) ∧ (∃ a rem, w.cAIn.decode out = some (a, rem)) ∧
          Good qFuel ⟨c.data, c.touched⟩)
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.handleP
          (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
        ∃ out c, o = some (out, c) ∧ Good k ⟨c.data, c.touched⟩)
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      ∀ o ∈ supportWhere P (ramRunPhase (spec := W_chal) wd M R.finishP R.tFin snap
          (w.cAOut.encode b)),
        ∃ out c, o = some (out, c) ∧ ∃ y rem, w.cOut.decode out = some (y, rem)) :
    ChainHaltsWithinWhere P w R wd M qFuel n (steps + n + 2) :=
  chainHaltsWhere_of_totalWhere P w R wd M qFuel n (steps + n + 2) Good (by omega) hInit hHandle
    hFin

end Chain

end Computational.Proofs.WordRAM.Form1.ChainHaltsWhere
