/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Accounting  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.RestrictSupport  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge (G4): halting within space from per-phase totality

Untrusted. Reduces the trusted end-to-end halting certificate `RAMHandleChainHaltsWithin` (and so
the halting/space conjunct of `RAMTransducerBounded`) to **per-phase totality** (`PhaseTotal`:
every outcome halts and meets a postcondition), for every macro table `M` and word size `w`, with
an arbitrary program-specific invariant `Good k snap` (`k` = remaining handler fuel).

The time, query and space conjuncts are discharged generically (`Accounting.lean`): a phase within
fuel `T` ends within `T` time units and at most that many queries, and every phase writes its input
to the same region `[0, n_in]`, so after phases of total fuel `t` at most `n_in + 1 + t` cells are
touched. With the statements' space `T + n + 2` (`ramBudget`) and `tInit + q·tStep + tFin ≤ T` this
is always enough (`chainHalts_of_total_ramBudget`).
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.Accounting (length_packBits_le ramRunPhase_acc)
open MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMHandleChainHaltsWithin RAMHandleLoopHalts RAMMacros RAMPhaseHalts RAMPhaseHaltsCont RAMProgram RAMSnapshot TransducerWireSpec packBits ramRunPhase stepFuel)

namespace Computational.Proofs.WordRAM.Form1.ChainHalts

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot ramRunPhase packBits
  RAMPhaseHalts RAMPhaseHaltsCont OracleRAMTransducer TransducerWireSpec GameWireCodec stepFuel
  RAMHandleLoopHalts RAMHandleChainHaltsWithin)
open OracleComp OracleSpec

variable {r : Nat}

/-! ## Per-phase totality and the space invariant -/

/-- **Phase totality.** Every outcome of the phase (on every coin and oracle answer of the raw
support) halts, and its output and final snapshot satisfy `post`. -/
@[expose] def PhaseTotal {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T : Nat)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ o ∈ support (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ post out ⟨c.data, c.touched⟩

/-- **Space invariant.** The touched cells are the shared input region `[0, K]` plus at most `t`
others. -/
@[expose] def SpaceInv (K t : Nat) (snap : RAMSnapshot r) : Prop :=
  ∃ X : Finset Nat, snap.touched ⊆ Finset.range (K + 1) ∪ X ∧ X.card ≤ t

theorem SpaceInv.empty (K : Nat) : SpaceInv K 0 (MainSecurity.RAMSnapshot.empty r) :=
  ⟨∅, by simp [MainSecurity.RAMSnapshot.empty], by simp⟩

theorem SpaceInv.card_le {K t : Nat} {snap : RAMSnapshot r} (h : SpaceInv K t snap) :
    snap.touched.card ≤ K + 1 + t := by
  obtain ⟨X, hX, hc⟩ := h
  have := (Finset.card_le_card hX).trans (Finset.card_union_le _ _)
  simp only [Finset.card_range] at this
  omega

theorem SpaceInv.mono {K t t' : Nat} {snap : RAMSnapshot r} (h : SpaceInv K t snap) (ht : t ≤ t') :
    SpaceInv K t' snap := by
  obtain ⟨X, hX, hc⟩ := h
  exact ⟨X, hX, hc.trans ht⟩

section Phase

variable {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem RAMPhaseHalts.mono {w : Nat} {M : RAMMacros} {p : RAMProgram r} {T Q S nAns : Nat}
    {post post' : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHalts spec w M p T Q S nAns post snap bs)
    (hpp : ∀ out s, post out s → post' out s) :
    RAMPhaseHalts spec w M p T Q S nAns post' snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, h1, h2, h3, h4⟩ := h o ho
  exact ⟨out, c, rfl, h1, h2, h3, hpp _ _ h4⟩

/-- **One phase.** Totality from a snapshot with `SpaceInv K t` gives the trusted phase halting
predicate within fuel `T` and space `S ≥ K + 1 + t + T` (`K` bounds the input's word count), and the final snapshot has
`SpaceInv K (t + T)`. -/
theorem phaseHaltsCont_of_total {w : Nat} {M : RAMMacros} {p : RAMProgram r} {K t T S nAns : Nat}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hK : (packBits w bs).length ≤ K) (hS : K + 1 + t + T ≤ S) (hinv : SpaceInv K t snap)
    (h : PhaseTotal spec w M p T post snap bs) :
    RAMPhaseHaltsCont spec w M p T S nAns (fun out s => post out s ∧ SpaceInv K (t + T) s)
      snap bs := by
  intro o ho'
  have ho := RestrictSupport.supportAnsLe_subset_support nAns _ ho'
  obtain ⟨out, c, rfl, hpost⟩ := h _ ho
  obtain ⟨hT, hq, X, hX, hXc⟩ := ramRunPhase_acc (spec := spec) w M p T snap bs out c ho
  obtain ⟨Y, hY, hYc⟩ := hinv
  have hL := hK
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

end Phase

/-! ## The handle loop and the chain -/

theorem stepFuel_le {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (tStepK : List Nat)
    (game : GameWireCodec G) (t : G.Domain) : stepFuel w tStep tStepK game t ≤ tStep := by
  unfold stepFuel
  split
  · exact le_rfl
  · exact min_le_left _ _

section Chain

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]

/-- **Handle loop.** From per-phase totality of `handleP` and `finishP` preserving a
program-specific invariant `Good`, the trusted loop certificate holds from every snapshot with
`Good k` and `SpaceInv n_in tu` whose remaining fuel fits `S`. -/
theorem loopHalts_of_total (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
      PhaseTotal W_chal wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t)
        (fun _ s => Good k s) snap (w.game.encQ t))
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
      PhaseTotal W_chal wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b)) :
    ∀ (k : Nat) (snap : RAMSnapshot R.r) (tu : Nat), Good k snap → SpaceInv n_in tu snap →
      n_in + 1 + tu + k * R.tStep + R.tFin ≤ S → RAMHandleLoopHalts w R wd M n_in S k snap := by
  have hfin : ∀ k snap tu, Good k snap → SpaceInv n_in tu snap → n_in + 1 + tu + R.tFin ≤ S →
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal wd M R.finishP R.tFin S n_in
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
          (w.cAOut.encode b) := by
    intro k snap tu hg hinv hS b hb
    exact RAMPhaseHalts.mono
      (phaseHaltsCont_of_total ((length_packBits_le _ _).trans hb) hS hinv (hFin k snap hg b hb))
      (fun _ _ h => h.1)
  intro k
  induction k with
  | zero =>
    intro snap tu hg hinv hS
    unfold RAMHandleLoopHalts
    exact hfin 0 snap tu hg hinv (by omega)
  | succ k ih =>
    intro snap tu hg hinv hS
    unfold RAMHandleLoopHalts
    refine ⟨hfin (k + 1) snap tu hg hinv (by nlinarith), ?_⟩
    intro t ht
    have hle := stepFuel_le wd R.tStep R.tStepK w.game t
    have hS' : n_in + 1 + tu + stepFuel wd R.tStep R.tStepK w.game t ≤ S := by
      have : k * R.tStep + R.tStep = (k + 1) * R.tStep := by ring
      omega
    refine RAMPhaseHalts.mono (phaseHaltsCont_of_total ((length_packBits_le _ _).trans ht) hS' hinv
      (hHandle k snap hg t ht)) ?_
    intro _ s ⟨hgs, hinvs⟩
    refine ih s _ hgs hinvs ?_
    have : k * R.tStep + R.tStep = (k + 1) * R.tStep := by ring
    omega

/-- **End-to-end halting within space (G4).** Per-phase totality of the three programs, threading
a program-specific invariant `Good` (indexed by remaining handler fuel), gives the trusted
certificate `RAMHandleChainHaltsWithin` whenever `n_in + 1 + tInit + qFuel·tStep + tFin ≤ S`. -/
theorem chainHalts_of_total (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n_in S : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hS : n_in + 1 + R.tInit + qFuel * R.tStep + R.tFin ≤ S)
    (hInit : ∀ x : In, (w.cIn.encode x).length ≤ n_in →
      PhaseTotal W_chal wd M R.initP R.tInit
        (fun outBits snap₀ => (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧ Good qFuel snap₀)
        (MainSecurity.RAMSnapshot.empty R.r) (w.cIn.encode x))
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
      PhaseTotal W_chal wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t)
        (fun _ s => Good k s) snap (w.game.encQ t))
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
      PhaseTotal W_chal wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b)) :
    RAMHandleChainHaltsWithin w R wd M qFuel n_in S := by
  intro x hx
  have h0 := phaseHaltsCont_of_total (spec := W_chal) (w := wd) (M := M) (p := R.initP)
    (K := n_in) (t := 0) (T := R.tInit) (S := S) (nAns := n_in)
    ((length_packBits_le _ _).trans hx) (by nlinarith)
    (SpaceInv.empty n_in)
    (hInit x hx)
  refine RAMPhaseHalts.mono h0 ?_
  intro out s ⟨⟨hdec, hg⟩, hinv⟩
  refine ⟨hdec, loopHalts_of_total w R wd M n_in S Good hHandle hFin qFuel s (0 + R.tInit) hg hinv ?_⟩
  omega

/-- **G4 at the statements' budget.** At `ramBudget`-style space `steps + n + 2` with
`tInit + qFuel·tStep + tFin ≤ steps`, per-phase totality gives the halting conjunct. -/
theorem chainHalts_of_total_budget (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n steps : Nat)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hT : R.tInit + qFuel * R.tStep + R.tFin ≤ steps)
    (hInit : ∀ x : In, (w.cIn.encode x).length ≤ n →
      PhaseTotal W_chal wd M R.initP R.tInit
        (fun outBits snap₀ => (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧ Good qFuel snap₀)
        (MainSecurity.RAMSnapshot.empty R.r) (w.cIn.encode x))
    (hHandle : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotal W_chal wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t)
        (fun _ s => Good k s) snap (w.game.encQ t))
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotal W_chal wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b)) :
    RAMHandleChainHaltsWithin w R wd M qFuel n (steps + n + 2) :=
  chainHalts_of_total w R wd M qFuel n (steps + n + 2) Good (by omega) hInit hHandle hFin

end Chain

end Computational.Proofs.WordRAM.Form1.ChainHalts
