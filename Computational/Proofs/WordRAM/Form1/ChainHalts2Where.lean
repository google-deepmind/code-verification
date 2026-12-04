/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainHalts2  -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.ChainHaltsWhere  -- proof-setup: allow-public-import transitive signature types

/-!
# Form-1 bridge: answer-restricted two-stage halting (G4, two-stage, `Where`)

Untrusted. The two-stage analogue of `ChainHaltsWhere`: `DoneHaltsW` / `PostLoopHaltsW` /
`PausedHaltsW` / `Stage1LoopHaltsW` / `Chain2HaltsWithinWhere` are the trusted
`RAMStage2DoneHalts` / `RAMStage2PostLoopHalts` / `RAMStage2PausedHalts` / `RAMStage1LoopHalts` /
`RAMStage1ChainHaltsWithin` with each phase predicate replaced by `RAMPhaseHaltsWhere P₁`
(Stage-1 challenger `W_chal₁`) or `RAMPhaseHaltsWhere P₂` (Stage-2 challenger `W_chal₂`).
`P := shortAns n_in` has, clause for clause, the shape of the pending answer-bounded trusted patch.

`chain2W_of_total` / `chain2W_of_total_budget` are `ChainHalts2.chainHalts2_of_total(_budget)` over
the restricted supports (`PhaseTotalWhere`).
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Form1.Accounting (length_packBits_le)
open MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot TwoStageRAMTransducer TwoStageWireSpec packBits ramRunPhase stepFuel)

namespace Computational.Proofs.WordRAM.Form1.ChainHalts2Where

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot ramRunPhase packBits
  TwoStageRAMTransducer TwoStageWireSpec stepFuel)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.ChainHalts (SpaceInv SpaceInv.empty stepFuel_le)
open Computational.Proofs.WordRAM.Form1.ChainHalts2 (length_packBits_append_le)
open Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere (RAMPhaseHaltsWhere
  phaseHaltsWhere_of_totalWhere)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (RAMPhaseHaltsWhere.mono)
open OracleComp OracleSpec

/-- Restricted per-phase totality: every outcome over `supportWhere P` returns and satisfies
`post`. -/
@[expose] def PhaseTotalWhere {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : Nat}
    (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T : Nat)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ post out ⟨c.data, c.touched⟩

/-- `phaseHaltsWhere_of_totalWhere` stated against the folded `PhaseTotalWhere`. -/
theorem phaseHaltsWhere_of_PT {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (P : ∀ q : spec.Domain, spec.Range q → Prop) {r : Nat}
    {w : Nat} {M : RAMMacros} {p : RAMProgram r} {K t T S : Nat}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hK : (packBits w bs).length ≤ K) (hS : K + 1 + t + T ≤ S) (hinv : SpaceInv K t snap)
    (h : PhaseTotalWhere spec P w M p T post snap bs) :
    RAMPhaseHaltsWhere spec P w M p T T S (fun out s => post out s ∧ SpaceInv K (t + T) s)
      snap bs :=
  phaseHaltsWhere_of_totalWhere P hK hS hinv h

section Chain2

variable {ιG ιW₁ ιW₂ ιT : Type} {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁}
    {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (P₁ : ∀ q : W_chal₁.Domain, W_chal₁.Range q → Prop)
    (P₂ : ∀ q : W_chal₂.Domain, W_chal₂.Range q → Prop)

/-- Stage-2 `finishP` halting obligation when `A` finished during Stage 1. -/
@[expose] def DoneHaltsW
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) (b : aOut)
    (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n_in →
    RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.finishP R.tFin R.tFin S
      (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
      snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)

/-- Stage-2 post-challenge loop (`handlePostP` and `finishP`) halting obligation from `snap`. -/
@[expose] def PostLoopHaltsW
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) (x₂ : In₂) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
          (stepFuel wd R.tPost R.tPostK w.game t) S
          (fun _ snap' => PostLoopHaltsW w R wd M n_in S x₂ fuel snap')
          snap (w.game.encQ t))

/-- Stage-2 `resumeP` + `RAMStage2PostLoopHalts` halting obligation from a paused snapshot. -/
@[expose] def PausedHaltsW
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n_in S : Nat)
    (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n_in →
    RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.resumeP R.tRes R.tRes S
      (fun _ snap₁ => PostLoopHaltsW P₂ w R wd M n_in S x₂ qFuel₂ snap₁)
      snap (w.cIn₂.encode x₂)

/-- Coupled Stage-1 + Stage-2 halting obligation from Stage-1 snapshot `snap`. -/
@[expose] def Stage1LoopHaltsW
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n_in S : Nat) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₁ P₁ wd M R.chDoneP R.tCD R.tCD S
          (fun chBits snap' =>
            (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
            DoneHaltsW P₂ w R wd M n_in S b snap')
          snap (w.cAOut.encode b)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₁ P₁ wd M R.chDoneP R.tCD R.tCD S
          (fun chBits snap' =>
            (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
            DoneHaltsW P₂ w R wd M n_in S b snap')
          snap (w.cAOut.encode b)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsWhere W_chal₁ P₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
          (stepFuel wd R.tPre R.tPreK w.game t) S
          (fun outBits snap' =>
            match outBits with
            | true :: chBits =>
                (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
                PausedHaltsW P₂ w R wd M qFuel₂ n_in S snap'
            | false :: _ => Stage1LoopHaltsW w R wd M qFuel₂ n_in S fuel snap'
            | [] => False)
          snap (w.game.encQ t))

/-- Coupled two-stage halting, clean-decoding, and space (`≤ S`) certificate for `R`. -/
@[expose] def Chain2HaltsWithinWhere
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₁ qFuel₂ n_in S : Nat) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ n_in →
    RAMPhaseHaltsWhere W_chal₁ P₁ wd M R.initP R.tInit R.tInit S
      (fun outBits snap₀ =>
        (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧
        Stage1LoopHaltsW P₁ P₂ w R wd M qFuel₂ n_in S qFuel₁ snap₀)
      (MainSecurity.RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)

omit [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)] in
/-- Stage-2 `finishP` after `A` finished in Stage 1. -/
theorem doneHaltsW_of_total (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n S : Nat) (hw : 2 ≤ wd)
    (b : aOut) (hb : (w.cAOut.encode b).length ≤ n) (snap : RAMSnapshot R.r) (tu : Nat)
    (hinv : SpaceInv n tu snap) (hS : n + 1 + tu + R.tFin ≤ S)
    (hFin : ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    DoneHaltsW P₂ w R wd M n S b snap := by
  intro x₂ hx
  exact Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
    (phaseHaltsWhere_of_PT P₂ (length_packBits_append_le hw hb hx) hS hinv (hFin x₂ hx))
    (fun _ _ h => h.1)

omit [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)] in
/-- Stage-2 post-challenge loop. -/
theorem postLoopHaltsW_of_total
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n S : Nat) (hw : 2 ≤ wd) (x₂ : In₂)
    (hx : (w.cIn₂.encode x₂).length ≤ n)
    (Good : Nat → RAMSnapshot R.r → Prop)
    (hPost : ∀ k snap, Good (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
        (fun _ s => Good k s) snap (w.game.encQ t))
    (hFin : ∀ k snap, Good k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    ∀ (k : Nat) (snap : RAMSnapshot R.r) (tu : Nat), Good k snap → SpaceInv n tu snap →
      n + 1 + tu + k * R.tPost + R.tFin ≤ S → PostLoopHaltsW P₂ w R wd M n S x₂ k snap := by
  have hfin : ∀ k snap tu, Good k snap → SpaceInv n tu snap → n + 1 + tu + R.tFin ≤ S →
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsWhere W_chal₂ P₂ wd M R.finishP R.tFin R.tFin S
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
          (w.cAOut.encode b ++ w.cIn₂.encode x₂) := by
    intro k snap tu hg hinv hS b hb
    exact Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
      (phaseHaltsWhere_of_PT P₂ (length_packBits_append_le hw hb hx) hS hinv
        (hFin k snap hg b hb))
      (fun _ _ h => h.1)
  intro k
  induction k with
  | zero =>
    intro snap tu hg hinv hS
    unfold PostLoopHaltsW
    exact hfin 0 snap tu hg hinv (by omega)
  | succ k ih =>
    intro snap tu hg hinv hS
    unfold PostLoopHaltsW
    refine ⟨hfin (k + 1) snap tu hg hinv (by nlinarith), ?_⟩
    intro t ht
    have hle := stepFuel_le wd R.tPost R.tPostK w.game t
    have hk : k * R.tPost + R.tPost = (k + 1) * R.tPost := by ring
    have hS' : n + 1 + tu + stepFuel wd R.tPost R.tPostK w.game t ≤ S := by omega
    refine Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
      (phaseHaltsWhere_of_PT P₂ ((length_packBits_le _ _).trans ht) hS' hinv
        (hPost k snap hg t ht)) ?_
    intro _ s ⟨hgs, hinvs⟩
    exact ih s _ hgs hinvs (by omega)

omit [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)] in
/-- Stage-2 `resumeP` plus the post-challenge loop, from a paused snapshot. -/
theorem pausedHaltsW_of_total
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n S : Nat) (hw : 2 ≤ wd)
    (Good₂ : In₂ → Nat → RAMSnapshot R.r → Prop) (snap : RAMSnapshot R.r) (tu : Nat)
    (hinv : SpaceInv n tu snap) (hS : n + 1 + tu + R.tRes + qFuel₂ * R.tPost + R.tFin ≤ S)
    (hRes : ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.resumeP R.tRes (fun _ s => Good₂ x₂ qFuel₂ s) snap
        (w.cIn₂.encode x₂))
    (hPost : ∀ x₂ k snap, Good₂ x₂ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
        (fun _ s => Good₂ x₂ k s) snap (w.game.encQ t))
    (hFin : ∀ x₂ k snap, Good₂ x₂ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    PausedHaltsW P₂ w R wd M qFuel₂ n S snap := by
  intro x₂ hx
  refine Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
    (phaseHaltsWhere_of_PT P₂ ((length_packBits_le _ _).trans hx)
      (by omega : n + 1 + tu + R.tRes ≤ S) hinv (hRes x₂ hx)) ?_
  intro _ s ⟨hg, hinvs⟩
  exact postLoopHaltsW_of_total P₂ w R wd M n S hw x₂ hx (Good₂ x₂) (hPost x₂) (hFin x₂) qFuel₂ s
    _ hg hinvs (by omega)

/-- Coupled Stage-1 + Stage-2 loop. -/
theorem stage1LoopHaltsW_of_total
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n S : Nat) (hw : 2 ≤ wd)
    (Good₁ : Nat → RAMSnapshot R.r → Prop) (GoodP : RAMSnapshot R.r → Prop)
    (GoodD : aOut → RAMSnapshot R.r → Prop) (Good₂ : In₂ → Nat → RAMSnapshot R.r → Prop)
    (hPre : ∀ k snap, Good₁ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
        (fun outBits s =>
          match outBits with
          | true :: chBits => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodP s
          | false :: _ => Good₁ k s
          | [] => False)
        snap (w.game.encQ t))
    (hCD : ∀ k snap, Good₁ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.chDoneP R.tCD
        (fun chBits s => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodD b s) snap
        (w.cAOut.encode b))
    (hDoneFin : ∀ b snap, GoodD b snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hRes : ∀ snap, GoodP snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.resumeP R.tRes (fun _ s => Good₂ x₂ qFuel₂ s) snap
        (w.cIn₂.encode x₂))
    (hPost : ∀ x₂ k snap, Good₂ x₂ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
        (fun _ s => Good₂ x₂ k s) snap (w.game.encQ t))
    (hFin : ∀ x₂ k snap, Good₂ x₂ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    ∀ (k : Nat) (snap : RAMSnapshot R.r) (tu : Nat), Good₁ k snap → SpaceInv n tu snap →
      n + 1 + tu + k * R.tPre + R.tCD + R.tRes + qFuel₂ * R.tPost + R.tFin ≤ S →
      Stage1LoopHaltsW P₁ P₂ w R wd M qFuel₂ n S k snap := by
  have hcd : ∀ k snap tu, Good₁ k snap → SpaceInv n tu snap → n + 1 + tu + R.tCD + R.tFin ≤ S →
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
        RAMPhaseHaltsWhere W_chal₁ P₁ wd M R.chDoneP R.tCD R.tCD S
          (fun chBits snap' =>
            (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
            DoneHaltsW P₂ w R wd M n S b snap')
          snap (w.cAOut.encode b) := by
    intro k snap tu hg hinv hS b hb
    refine Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
      (phaseHaltsWhere_of_PT P₁ ((length_packBits_le _ _).trans hb)
      (by omega : n + 1 + tu + R.tCD ≤ S) hinv (hCD k snap hg b hb)) ?_
    intro _ s ⟨⟨hdec, hgd⟩, hinvs⟩
    exact ⟨hdec, doneHaltsW_of_total P₂ w R wd M n S hw b hb s _ hinvs (by omega)
      (hDoneFin b s hgd)⟩
  intro k
  induction k with
  | zero =>
    intro snap tu hg hinv hS
    unfold Stage1LoopHaltsW
    exact hcd 0 snap tu hg hinv (by omega)
  | succ k ih =>
    intro snap tu hg hinv hS
    unfold Stage1LoopHaltsW
    refine ⟨hcd (k + 1) snap tu hg hinv (by nlinarith), ?_⟩
    intro t ht
    have hle := stepFuel_le wd R.tPre R.tPreK w.game t
    have hk : k * R.tPre + R.tPre = (k + 1) * R.tPre := by ring
    have hS' : n + 1 + tu + stepFuel wd R.tPre R.tPreK w.game t ≤ S := by omega
    refine Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono
      (phaseHaltsWhere_of_PT P₁ ((length_packBits_le _ _).trans ht) hS' hinv
        (hPre k snap hg t ht)) ?_
    intro out s ⟨hp, hinvs⟩
    have hinvs' : SpaceInv n (tu + R.tPre) s := hinvs.mono (by omega)
    rcases out with _ | ⟨bit, chBits⟩
    · exact hp.elim
    · cases bit with
      | false => exact ih s _ hp hinvs' (by omega)
      | true =>
        exact ⟨hp.1, pausedHaltsW_of_total P₂ w R wd M qFuel₂ n S hw Good₂ s _ hinvs' (by omega)
          (hRes s hp.2) hPost hFin⟩

/-- **Two-stage end-to-end halting within space (G4, two-stage).** -/
theorem chain2W_of_total
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₁ qFuel₂ n S : Nat)
    (hw : 2 ≤ wd)
    (Good₁ : Nat → RAMSnapshot R.r → Prop) (GoodP : RAMSnapshot R.r → Prop)
    (GoodD : aOut → RAMSnapshot R.r → Prop) (Good₂ : In₂ → Nat → RAMSnapshot R.r → Prop)
    (hS : n + 1 + R.tInit + qFuel₁ * R.tPre + R.tCD + R.tRes + qFuel₂ * R.tPost + R.tFin ≤ S)
    (hInit : ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.initP R.tInit
        (fun outBits s => (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧ Good₁ qFuel₁ s)
        (MainSecurity.RAMSnapshot.empty R.r) (w.cIn₁.encode x₁))
    (hPre : ∀ k snap, Good₁ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
        (fun outBits s =>
          match outBits with
          | true :: chBits => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodP s
          | false :: _ => Good₁ k s
          | [] => False)
        snap (w.game.encQ t))
    (hCD : ∀ k snap, Good₁ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.chDoneP R.tCD
        (fun chBits s => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodD b s) snap
        (w.cAOut.encode b))
    (hDoneFin : ∀ b snap, GoodD b snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hRes : ∀ snap, GoodP snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.resumeP R.tRes (fun _ s => Good₂ x₂ qFuel₂ s) snap
        (w.cIn₂.encode x₂))
    (hPost : ∀ x₂ k snap, Good₂ x₂ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
        (fun _ s => Good₂ x₂ k s) snap (w.game.encQ t))
    (hFin : ∀ x₂ k snap, Good₂ x₂ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    Chain2HaltsWithinWhere P₁ P₂ w R wd M qFuel₁ qFuel₂ n S := by
  intro x₁ hx
  have h0 := phaseHaltsWhere_of_PT P₁ (spec := W_chal₁) (w := wd) (M := M) (p := R.initP)
    (K := n) (t := 0) (T := R.tInit) (S := S) ((length_packBits_le _ _).trans hx) (by nlinarith)
    (Computational.Proofs.WordRAM.Form1.ChainHalts.SpaceInv.empty n) (hInit x₁ hx)
  refine Computational.Proofs.WordRAM.Form1.ChainHaltsWhere.RAMPhaseHaltsWhere.mono h0 ?_
  intro _ s ⟨⟨hdec, hg⟩, hinv⟩
  exact ⟨hdec, stage1LoopHaltsW_of_total P₁ P₂ w R wd M qFuel₂ n S hw Good₁ GoodP GoodD
    Good₂ hPre hCD hDoneFin hRes hPost hFin qFuel₁ s (0 + R.tInit) hg hinv (by omega)⟩

/-- **Two-stage G4 at the `ramBudget2` space** `steps₁ + steps₂ + n + 2`, given the per-stage time
bounds that `RAMTwoStageBounded` itself requires. -/
theorem chain2W_of_total_budget
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₁ qFuel₂ n steps₁ steps₂ : Nat)
    (hw : 2 ≤ wd)
    (Good₁ : Nat → RAMSnapshot R.r → Prop) (GoodP : RAMSnapshot R.r → Prop)
    (GoodD : aOut → RAMSnapshot R.r → Prop) (Good₂ : In₂ → Nat → RAMSnapshot R.r → Prop)
    (hT₁ : R.tInit + qFuel₁ * R.tPre + R.tCD ≤ steps₁)
    (hT₂ : R.tRes + qFuel₂ * R.tPost + R.tFin ≤ steps₂)
    (hInit : ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.initP R.tInit
        (fun outBits s => (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧ Good₁ qFuel₁ s)
        (MainSecurity.RAMSnapshot.empty R.r) (w.cIn₁.encode x₁))
    (hPre : ∀ k snap, Good₁ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t)
        (fun outBits s =>
          match outBits with
          | true :: chBits => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodP s
          | false :: _ => Good₁ k s
          | [] => False)
        snap (w.game.encQ t))
    (hCD : ∀ k snap, Good₁ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₁ P₁ wd M R.chDoneP R.tCD
        (fun chBits s => (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧ GoodD b s) snap
        (w.cAOut.encode b))
    (hDoneFin : ∀ b snap, GoodD b snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hRes : ∀ snap, GoodP snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.resumeP R.tRes (fun _ s => Good₂ x₂ qFuel₂ s) snap
        (w.cIn₂.encode x₂))
    (hPost : ∀ x₂ k snap, Good₂ x₂ (k + 1) snap → ∀ t : G.Domain, (w.game.encQ t).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t)
        (fun _ s => Good₂ x₂ k s) snap (w.game.encQ t))
    (hFin : ∀ x₂ k snap, Good₂ x₂ k snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      PhaseTotalWhere W_chal₂ P₂ wd M R.finishP R.tFin
        (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem)) snap
        (w.cAOut.encode b ++ w.cIn₂.encode x₂)) :
    Chain2HaltsWithinWhere P₁ P₂ w R wd M qFuel₁ qFuel₂ n (steps₁ + steps₂ + n + 2) :=
  chain2W_of_total P₁ P₂ w R wd M qFuel₁ qFuel₂ n _ hw Good₁ GoodP GoodD Good₂ (by omega) hInit hPre
    hCD hDoneFin hRes hPost hFin

end Chain2

end Computational.Proofs.WordRAM.Form1.ChainHalts2Where
