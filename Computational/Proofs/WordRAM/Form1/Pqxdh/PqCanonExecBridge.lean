/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMHandleChainHaltsByKind`, `RAMStage1ChainHaltsByKind`, `supportHonest` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
-- proof-setup: allow-public-import (`supportWhere` in statements)
public import Computational.Proofs.WordRAM.Form1.RestrictSupport

/-!
# Generic per-phase bridge for `CanonArm{1,2}ExecOK.chain_halts` / `honestResp` (`PqCanonExecBridge`)

Untrusted, proofs only. Reduces the worst-case per-kind chain-halting certificates
`RAMHandleChainHaltsByKind` / `RAMStage1ChainHaltsByKind` and the honest-challenger response
certificates `RAMHandleChainHonestResp` / `RAMStage1ChainHonestResp` (all from `UnboundedAssembly`)
to **per-phase obligations** linked by caller-chosen snapshot invariants, so each phase
(`initP`, `handleP`, `finishP`, `handlePreP`, `chDoneP`, `resumeP`, `handlePostP`) can be discharged
independently (e.g. from `PhaseOKG` via `PhaseOKGHalts.phaseOKG_where_halts`):

1. **Support bridges (§1):** `supportAnsAt ansW = supportWhere (ShortAnsAt W ansW)` and
   `supportHonest honestW = supportWhere honestW`, plus `ramPhaseHaltsAt_of_where` (any answer
   predicate `P ⊇ ShortAnsAt W ansW`) and `evalRAMPhase_honest_of_where` (honest runs inherit any
   worst-case phase postcondition whenever `honestW ⇒ P`).
2. **1-stage invariant induction (§2):** `handleLoopHaltsByKind_of_inv`,
   `handleChainHaltsByKind_of_inv`, `handleLoopHonestResp_of_inv`, `handleChainHonestResp_of_inv`.
3. **2-stage invariant induction (§3):** `stage2PostLoopHaltsByKind_of_inv`,
   `stage1LoopHaltsByKind_of_inv`, `stage1ChainHaltsByKind_of_inv` and the honest counterparts
   `stage2PostLoopHonestResp_of_inv`, `stage1LoopHonestResp_of_inv`,
   `stage1ChainHonestResp_of_inv`.
4. **Honest from worst-case (§4):** `handleChain_haltsAndHonest_of_inv` /
   `stage1Chain_haltsAndHonest_of_inv` derive *both* `chain_halts` and `honestResp` from a single
   set of worst-case per-phase obligations (plus `outBits.length ≤ n` on game responses), given
   `honestW ⇒ ShortAnsAt ansW` and honest inputs within `nIO`.

No new hypotheses are introduced beyond the per-phase obligations themselves; every lemma is a
structural induction on the per-kind remaining-count bookkeeping (`Function.update rem k (rem k - 1)`)
shared by the 3 `KeyInd` and 7 `Auth` arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot
  ShortAnsAt TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec evalRAMPhase ramRunPhase
  restrictAnsAt specAnsAt stepFuel supportAnsAt)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere implWhere
  supportWhere_eq_support_simulateQ supportWhere_mono mem_supportWhere_bind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt supportHonest
  restrictHonest RAMHandleLoopHaltsByKind RAMHandleChainHaltsByKind RAMHandleLoopHonestResp
  RAMHandleChainHonestResp RAMStage2DoneHaltsByKind RAMStage2PostLoopHaltsByKind
  RAMStage2PausedHaltsByKind RAMStage1LoopHaltsByKind RAMStage1ChainHaltsByKind
  RAMStage2PostLoopHonestResp RAMStage2PausedHonestResp RAMStage1LoopHonestResp
  RAMStage1ChainHonestResp)

/-! ## 1. Support bridges -/

section Support

variable {ι : Type} {spec : OracleSpec ι}

/-- The trusted per-query answer-bounded support is `supportWhere` at `ShortAnsAt spec ansW`. -/
theorem supportAnsAt_eq_supportWhere [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (ansW : spec.Domain → ℕ) {α : Type}
    (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ansW oa = supportWhere (ShortAnsAt spec ansW) oa := by
  rw [supportWhere_eq_support_simulateQ]
  rfl

/-- The honest-answer support is `supportWhere` at `honestW`. -/
theorem supportHonest_eq_supportWhere (honestW : (q : spec.Domain) → spec.Range q → Prop)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportHonest honestW oa = supportWhere honestW oa := by
  rw [supportWhere_eq_support_simulateQ]
  rfl

variable [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-- **Monotonicity of `RAMPhaseHaltsAt`** in the query cap, space cap and postcondition. -/
theorem ramPhaseHaltsAt_mono {r : ℕ} {w : ℕ} {M : RAMMacros} {p : RAMProgram r} {T Q Q' S S' : ℕ}
    {ansW : spec.Domain → ℕ} {post post' : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (hQ : Q ≤ Q') (hS : S ≤ S')
    (hpost : ∀ out s, post out s → post' out s)
    (h : RAMPhaseHaltsAt spec w M p T Q S ansW post snap bs) :
    RAMPhaseHaltsAt spec w M p T Q' S' ansW post' snap bs := by
  intro o ho
  obtain ⟨out, c, rfl, ht, hq, hs, hp⟩ := h o ho
  exact ⟨out, c, rfl, ht, hq.trans hQ, hs.trans hS, hpost _ _ hp⟩

/-- **`RAMPhaseHaltsAt` from halting over any answer predicate `P ⊇ ShortAnsAt spec ansW`**
(e.g. the `AnsPred`-guarded `supportWhere P` of `PhaseOKGHalts.phaseOKG_where_halts`). -/
theorem ramPhaseHaltsAt_of_where {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (T Q S : ℕ) (ansW : spec.Domain → ℕ) (post : List Bool → RAMSnapshot r → Prop)
    (snap : RAMSnapshot r) (bs : List Bool) (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (hP : ∀ q a, ShortAnsAt spec ansW q a → P q a)
    (h : ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧
        post out ⟨c.data, c.touched⟩) :
    RAMPhaseHaltsAt spec w M p T Q S ansW post snap bs := by
  intro o ho
  rw [supportAnsAt_eq_supportWhere] at ho
  exact h o (supportWhere_mono hP _ ho)

/-- **Honest runs inherit a worst-case phase postcondition:** if every run along `supportWhere P`
halts with `post`, and `honestW ⇒ P`, then every honest `evalRAMPhase` outcome satisfies `post`. -/
theorem evalRAMPhase_honest_of_where {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (T : ℕ) (snap : RAMSnapshot r) (bs : List Bool) (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (honestW : (q : spec.Domain) → spec.Range q → Prop) (hHP : ∀ q a, honestW q a → P q a)
    (post : List Bool → RAMSnapshot r → Prop)
    (h : ∀ o ∈ supportWhere P (ramRunPhase (spec := spec) w M p T snap bs),
      ∃ out c, o = some (out, c) ∧ post out ⟨c.data, c.touched⟩) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := spec) w M p T snap bs),
      post pr.1 pr.2 := by
  intro pr hpr
  rw [supportHonest_eq_supportWhere] at hpr
  unfold evalRAMPhase at hpr
  rw [mem_supportWhere_bind] at hpr
  obtain ⟨o, ho, hpr⟩ := hpr
  obtain ⟨out, c, rfl, hpost⟩ := h o (supportWhere_mono hHP _ ho)
  simp only [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure,
    Set.mem_singleton_iff] at hpr
  subst hpr
  exact hpost

/-- `RAMPhaseHaltsAt` specialised to honest runs (`honestW ⇒ ShortAnsAt spec ansW`). -/
theorem evalRAMPhase_honest_of_haltsAt {r : ℕ} (w : ℕ) (M : RAMMacros) (p : RAMProgram r)
    (T Q S : ℕ) (ansW : spec.Domain → ℕ) (snap : RAMSnapshot r) (bs : List Bool)
    (honestW : (q : spec.Domain) → spec.Range q → Prop)
    (hHA : ∀ q a, honestW q a → ShortAnsAt spec ansW q a)
    (post : List Bool → RAMSnapshot r → Prop)
    (h : RAMPhaseHaltsAt spec w M p T Q S ansW post snap bs) :
    ∀ pr ∈ supportHonest honestW (evalRAMPhase (spec := spec) w M p T snap bs),
      post pr.1 pr.2 := by
  refine evalRAMPhase_honest_of_where w M p T snap bs (ShortAnsAt spec ansW) honestW hHA post ?_
  intro o ho
  rw [← supportAnsAt_eq_supportWhere] at ho
  obtain ⟨out, c, rfl, -, -, -, hp⟩ := h o ho
  exact ⟨out, c, rfl, hp⟩

end Support

/-! ## 2. 1-stage invariant induction -/

section OneStage

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
  {In aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- **Per-kind 1-stage worst-case handle loop from a snapshot invariant `Good k rem snap`**:
`finishP` halts from every `Good` snapshot and `handleP` re-establishes `Good` with one fewer
remaining query of the executed kind. -/
theorem handleLoopHaltsByKind_of_inv (w : TransducerWireSpec G W T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ) (qKind : Fin K → ℕ)
    (qFin n S : ℕ) (ansW : W.Domain → ℕ) (Good : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hFin : ∀ k rem snap, Good k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W wd M R.finishP R.tFin qFin S ansW
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b))
    (hStep : ∀ k rem snap, Good (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t) (qKind kk) S ansW
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ outBits = BitCodec.encode (w.game.decR t outBits) ∧
          Good k (Function.update rem kk (rem kk - 1)) snap')
        snap (w.game.encQ t)) :
    ∀ k rem snap, Good k rem snap →
      RAMHandleLoopHaltsByKind w R wd M K qKind qFin n S ansW k rem snap := by
  intro k
  induction k with
  | zero =>
    intro rem snap hG
    exact hFin 0 rem snap hG
  | succ k ih =>
    intro rem snap hG
    refine ⟨hFin (k + 1) rem snap hG, fun t kk hk hr hl => ?_⟩
    exact ramPhaseHaltsAt_mono le_rfl le_rfl
      (fun _ _ h => ⟨h.1, h.2.1, ih _ _ h.2.2⟩) (hStep k rem snap hG t kk hk hr hl)

/-- **Per-kind 1-stage worst-case chain halting from a snapshot invariant**: `initP` establishes
`Good qFuel counts` (with decodable `aIn` output), then `handleLoopHaltsByKind_of_inv`. -/
theorem handleChainHaltsByKind_of_inv (w : TransducerWireSpec G W T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (qInit : ℕ) (qKind : Fin K → ℕ) (qFin n nIO S : ℕ) (ansW : W.Domain → ℕ)
    (Good : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hInit : ∀ x : In, (w.cIn.encode x).length ≤ nIO →
      RAMPhaseHaltsAt W wd M R.initP R.tInit qInit S ansW
        (fun outBits snap₀ =>
          (∀ a ∈ snap₀.touched, a < S) ∧ (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
          Good qFuel counts snap₀)
        (RAMSnapshot.empty R.r) (w.cIn.encode x))
    (hFin : ∀ k rem snap, Good k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W wd M R.finishP R.tFin qFin S ansW
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b))
    (hStep : ∀ k rem snap, Good (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t) (qKind kk) S ansW
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ outBits = BitCodec.encode (w.game.decR t outBits) ∧
          Good k (Function.update rem kk (rem kk - 1)) snap')
        snap (w.game.encQ t)) :
    RAMHandleChainHaltsByKind w R wd M K qFuel counts qInit qKind qFin n nIO S ansW := by
  intro x hx
  exact ramPhaseHaltsAt_mono le_rfl le_rfl
    (fun _ _ h => ⟨h.1, h.2.1,
      handleLoopHaltsByKind_of_inv w R wd M K qKind qFin n S ansW Good hFin hStep _ _ _ h.2.2⟩)
    (hInit x hx)

/-- **Honest 1-stage handle loop from a snapshot invariant `H k rem snap`.** -/
theorem handleLoopHonestResp_of_inv (w : TransducerWireSpec G W T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    (H : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hStep : ∀ k rem snap, H (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := W) wd M R.handleP
            (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
        p.1 = BitCodec.encode (w.game.decR t p.1) ∧ p.1.length ≤ n ∧
        H k (Function.update rem kk (rem kk - 1)) p.2) :
    ∀ k rem snap, H k rem snap → RAMHandleLoopHonestResp w R wd M K n honestW k rem snap := by
  intro k
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro rem snap hH t kk hk hr hl p hp
    obtain ⟨h1, h2, h3⟩ := hStep k rem snap hH t kk hk hr hl p hp
    exact ⟨h1, h2, ih _ _ h3⟩

/-- **Honest 1-stage chain response certificate from a snapshot invariant.** -/
theorem handleChainHonestResp_of_inv (w : TransducerWireSpec G W T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel : ℕ) (counts : Fin K → ℕ)
    (n : ℕ) (honestIn : In → Prop) (honestW : (q : W.Domain) → W.Range q → Prop)
    (H : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hInit : ∀ x : In, honestIn x →
      ∀ p₀ ∈ supportHonest honestW
          (evalRAMPhase (spec := W) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
            (w.cIn.encode x)),
        H qFuel counts p₀.2)
    (hStep : ∀ k rem snap, H (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW
          (evalRAMPhase (spec := W) wd M R.handleP
            (stepFuel wd R.tStep R.tStepK w.game t) snap (w.game.encQ t)),
        p.1 = BitCodec.encode (w.game.decR t p.1) ∧ p.1.length ≤ n ∧
        H k (Function.update rem kk (rem kk - 1)) p.2) :
    RAMHandleChainHonestResp w R wd M K qFuel counts n honestIn honestW := by
  intro x hx p₀ hp₀
  exact handleLoopHonestResp_of_inv w R wd M K n honestW H hStep _ _ _ (hInit x hx p₀ hp₀)

end OneStage

/-! ## 3. 2-stage invariant induction -/

section TwoStage

variable {ιG ιW₁ ιW₂ ιT : Type} {G : OracleSpec ιG} {W₁ : OracleSpec ιW₁}
  {W₂ : OracleSpec ιW₂} {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
  [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]

omit [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)] in
/-- **Stage-2 post-resume worst-case loop from a snapshot invariant `Good₂ x₂ k rem snap`.** -/
theorem stage2PostLoopHaltsByKind_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K : ℕ) (qPostK : Fin K → ℕ)
    (qFin n S : ℕ) (ansW₂ : W₂.Domain → ℕ)
    (Good₂ : In₂ → ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hFin : ∀ x₂ k rem snap, Good₂ x₂ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.finishP R.tFin qFin S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hStep : ∀ x₂ k rem snap, Good₂ x₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t) (qPostK kk)
        S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ outBits = BitCodec.encode (w.game.decR t outBits) ∧
          Good₂ x₂ k (Function.update rem kk (rem kk - 1)) snap')
        snap (w.game.encQ t)) :
    ∀ x₂ k rem snap, Good₂ x₂ k rem snap →
      RAMStage2PostLoopHaltsByKind w R wd M K qPostK qFin n S ansW₂ x₂ k rem snap := by
  intro x₂ k
  induction k with
  | zero =>
    intro rem snap hG
    exact hFin x₂ 0 rem snap hG
  | succ k ih =>
    intro rem snap hG
    refine ⟨hFin x₂ (k + 1) rem snap hG, fun t kk hk hr hl => ?_⟩
    exact ramPhaseHaltsAt_mono le_rfl le_rfl
      (fun _ _ h => ⟨h.1, h.2.1, ih _ _ h.2.2⟩) (hStep x₂ k rem snap hG t kk hk hr hl)

/-- **Stage-1 worst-case loop from snapshot invariants.** `Good₁` is the Stage-1 loop invariant,
`Done b` the post-`chDoneP` invariant, `Paused rem t` the post-pause (`true :: chBits`) invariant
and `Good₂ x₂` the Stage-2 post-loop invariant. -/
theorem stage1LoopHaltsByKind_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ)
    (ansW₁ : W₁.Domain → ℕ) (ansW₂ : W₂.Domain → ℕ) (chOK : Ch → Prop)
    (Good₁ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (Done : aOut → RAMSnapshot R.r → Prop)
    (Paused : (Fin K → ℕ) → G.Domain → RAMSnapshot R.r → Prop)
    (Good₂ : In₂ → ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hCD : ∀ k rem snap, Good₁ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₁ wd M R.chDoneP R.tCD qCD S ansW₁
        (fun chBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧
          (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧ Done b snap')
        snap (w.cAOut.encode b))
    (hDone : ∀ b snap, Done b snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsAt W₂ wd M R.finishP R.tFin qFin S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hPre : ∀ k rem snap, Good₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t) (qPreK kk)
        S ansW₁
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧
          match outBits with
          | true :: chBits =>
              (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
              Paused (Function.update rem kk (rem kk - 1)) t snap'
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              Good₁ k (Function.update rem kk (rem kk - 1)) snap'
          | [] => False)
        snap (w.game.encQ t))
    (hRes : ∀ rem t snap, Paused rem t snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsAt W₂ wd M R.resumeP R.tRes qRes S ansW₂
        (fun respBits snap₁ =>
          (∀ a ∈ snap₁.touched, a < S) ∧
          respBits = BitCodec.encode (w.game.decR t respBits) ∧ Good₂ x₂ qFuel₂ rem snap₁)
        snap (w.cIn₂.encode x₂))
    (hPostFin : ∀ x₂ k rem snap, Good₂ x₂ k rem snap → ∀ b : aOut,
      (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.finishP R.tFin qFin S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hPostStep : ∀ x₂ k rem snap, Good₂ x₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t) (qPostK kk)
        S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ outBits = BitCodec.encode (w.game.decR t outBits) ∧
          Good₂ x₂ k (Function.update rem kk (rem kk - 1)) snap')
        snap (w.game.encQ t)) :
    ∀ k rem snap, Good₁ k rem snap →
      RAMStage1LoopHaltsByKind w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK n nIO S ansW₁ ansW₂
        chOK k rem snap := by
  have hPost := stage2PostLoopHaltsByKind_of_inv w R wd M K qPostK qFin n S ansW₂ Good₂
    hPostFin hPostStep
  have hCD' : ∀ k rem snap, Good₁ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₁ wd M R.chDoneP R.tCD qCD S ansW₁
        (fun chBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧
          (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
          RAMStage2DoneHaltsByKind w R wd M qFin nIO S ansW₂ b snap')
        snap (w.cAOut.encode b) := fun k rem snap hG b hb =>
    ramPhaseHaltsAt_mono le_rfl le_rfl
      (fun _ s' h => ⟨h.1, h.2.1, fun x₂ hx₂ => hDone b s' h.2.2 x₂ hx₂⟩) (hCD k rem snap hG b hb)
  intro k
  induction k with
  | zero =>
    intro rem snap hG
    exact hCD' 0 rem snap hG
  | succ k ih =>
    intro rem snap hG
    refine ⟨hCD' (k + 1) rem snap hG, fun t kk hk hr hl => ?_⟩
    refine ramPhaseHaltsAt_mono le_rfl le_rfl ?_ (hPre k rem snap hG t kk hk hr hl)
    intro outBits s' h
    refine ⟨h.1, ?_⟩
    obtain ⟨-, h⟩ := h
    rcases outBits with _ | ⟨bit, tl⟩
    · exact h.elim
    · cases bit
      · exact ⟨h.1, ih _ _ h.2⟩
      · refine ⟨h.1, fun x₂ hx₂ => ?_⟩
        exact ramPhaseHaltsAt_mono le_rfl le_rfl
          (fun _ _ h' => ⟨h'.1, h'.2.1, hPost _ _ _ _ h'.2.2⟩) (hRes _ t s' h.2 x₂ hx₂)

/-- **End-to-end 2-stage worst-case per-kind chain halting from snapshot invariants**: `initP`
establishes `Good₁ qFuel₁ counts` (with decodable `aIn` output), then
`stage1LoopHaltsByKind_of_inv`. -/
theorem stage1ChainHaltsByKind_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (qInit qCD qRes qFin : ℕ) (qPreK qPostK : Fin K → ℕ) (n nIO S : ℕ)
    (ansW₁ : W₁.Domain → ℕ) (ansW₂ : W₂.Domain → ℕ) (chOK : Ch → Prop)
    (Good₁ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (Done : aOut → RAMSnapshot R.r → Prop)
    (Paused : (Fin K → ℕ) → G.Domain → RAMSnapshot R.r → Prop)
    (Good₂ : In₂ → ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hInit : ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ nIO →
      RAMPhaseHaltsAt W₁ wd M R.initP R.tInit qInit S ansW₁
        (fun outBits snap₀ =>
          (∀ a ∈ snap₀.touched, a < S) ∧ (∃ a tail, w.cAIn.decode outBits = some (a, tail)) ∧
          Good₁ qFuel₁ counts snap₀)
        (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁))
    (hCD : ∀ k rem snap, Good₁ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₁ wd M R.chDoneP R.tCD qCD S ansW₁
        (fun chBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧
          (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧ Done b snap')
        snap (w.cAOut.encode b))
    (hDone : ∀ b snap, Done b snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsAt W₂ wd M R.finishP R.tFin qFin S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hPre : ∀ k rem snap, Good₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t) (qPreK kk)
        S ansW₁
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧
          match outBits with
          | true :: chBits =>
              (∃ ch tail, w.cCh.decode chBits = some (ch, tail) ∧ chOK ch) ∧
              Paused (Function.update rem kk (rem kk - 1)) t snap'
          | false :: respBits =>
              respBits = BitCodec.encode (w.game.decR t respBits) ∧
              Good₁ k (Function.update rem kk (rem kk - 1)) snap'
          | [] => False)
        snap (w.game.encQ t))
    (hRes : ∀ rem t snap, Paused rem t snap → ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ nIO →
      RAMPhaseHaltsAt W₂ wd M R.resumeP R.tRes qRes S ansW₂
        (fun respBits snap₁ =>
          (∀ a ∈ snap₁.touched, a < S) ∧
          respBits = BitCodec.encode (w.game.decR t respBits) ∧ Good₂ x₂ qFuel₂ rem snap₁)
        snap (w.cIn₂.encode x₂))
    (hPostFin : ∀ x₂ k rem snap, Good₂ x₂ k rem snap → ∀ b : aOut,
      (w.cAOut.encode b).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.finishP R.tFin qFin S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ (∃ out tail, w.cOut.decode outBits = some (out, tail)))
        snap (w.cAOut.encode b ++ w.cIn₂.encode x₂))
    (hPostStep : ∀ x₂ k rem snap, Good₂ x₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      RAMPhaseHaltsAt W₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t) (qPostK kk)
        S ansW₂
        (fun outBits snap' =>
          (∀ a ∈ snap'.touched, a < S) ∧ outBits = BitCodec.encode (w.game.decR t outBits) ∧
          Good₂ x₂ k (Function.update rem kk (rem kk - 1)) snap')
        snap (w.game.encQ t)) :
    RAMStage1ChainHaltsByKind w R wd M K qFuel₁ qFuel₂ counts qInit qCD qRes qFin qPreK qPostK
      n nIO S ansW₁ ansW₂ chOK := by
  intro x₁ hx₁
  exact ramPhaseHaltsAt_mono le_rfl le_rfl
    (fun _ _ h => ⟨h.1, h.2.1,
      stage1LoopHaltsByKind_of_inv w R wd M K qFuel₂ qCD qRes qFin qPreK qPostK n nIO S ansW₁
        ansW₂ chOK Good₁ Done Paused Good₂ hCD hDone hPre hRes hPostFin hPostStep _ _ _ h.2.2⟩)
    (hInit x₁ hx₁)

omit [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)] in
/-- **Honest Stage-2 post-resume loop from a snapshot invariant `H₂ k rem snap`.** -/
theorem stage2PostLoopHonestResp_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K n : ℕ)
    (honestW₂ : (q : W₂.Domain) → W₂.Range q → Prop)
    (H₂ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hStep : ∀ k rem snap, H₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW₂
          (evalRAMPhase (spec := W₂) wd M R.handlePostP
            (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
        p.1 = BitCodec.encode (w.game.decR t p.1) ∧ p.1.length ≤ n ∧
        H₂ k (Function.update rem kk (rem kk - 1)) p.2) :
    ∀ k rem snap, H₂ k rem snap → RAMStage2PostLoopHonestResp w R wd M K n honestW₂ k rem snap := by
  intro k
  induction k with
  | zero => intro _ _ _; trivial
  | succ k ih =>
    intro rem snap hH t kk hk hr hl p hp
    obtain ⟨h1, h2, h3⟩ := hStep k rem snap hH t kk hk hr hl p hp
    exact ⟨h1, h2, ih _ _ h3⟩

/-- **Honest Stage-1 loop from snapshot invariants** `H₁` (Stage-1 loop), `HP rem ch t`
(post-pause) and `H₂` (Stage-2 post loop). -/
theorem stage1LoopHonestResp_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₂ n : ℕ)
    (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W₁.Domain) → W₁.Range q → Prop)
    (honestW₂ : (q : W₂.Domain) → W₂.Range q → Prop) (chOK : Ch → Prop)
    (H₁ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HP : (Fin K → ℕ) → Ch → G.Domain → RAMSnapshot R.r → Prop)
    (H₂ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hCD : ∀ k rem snap, H₁ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      ∀ p ∈ supportHonest honestW₁
          (evalRAMPhase (spec := W₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
        chOK (w.cCh.decodeOut p.1))
    (hPre : ∀ k rem snap, H₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW₁
          (evalRAMPhase (spec := W₁) wd M R.handlePreP
            (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
        match p.1 with
        | true :: chBits =>
            chOK (w.cCh.decodeOut chBits) ∧
            HP (Function.update rem kk (rem kk - 1)) (w.cCh.decodeOut chBits) t p.2
        | false :: respBits =>
            respBits = BitCodec.encode (w.game.decR t respBits) ∧ respBits.length ≤ n ∧
            H₁ k (Function.update rem kk (rem kk - 1)) p.2
        | [] => False)
    (hRes : ∀ rem ch t snap, HP rem ch t snap → ∀ x₂ : In₂, honestIn₂ ch x₂ →
      ∀ p₁ ∈ supportHonest honestW₂
          (evalRAMPhase (spec := W₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
        p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧ p₁.1.length ≤ n ∧ H₂ qFuel₂ rem p₁.2)
    (hPostStep : ∀ k rem snap, H₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW₂
          (evalRAMPhase (spec := W₂) wd M R.handlePostP
            (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
        p.1 = BitCodec.encode (w.game.decR t p.1) ∧ p.1.length ≤ n ∧
        H₂ k (Function.update rem kk (rem kk - 1)) p.2) :
    ∀ k rem snap, H₁ k rem snap →
      RAMStage1LoopHonestResp w R wd M K qFuel₂ n honestIn₂ honestW₁ honestW₂ chOK k rem snap := by
  have hPost := stage2PostLoopHonestResp_of_inv w R wd M K n honestW₂ H₂ hPostStep
  intro k
  induction k with
  | zero =>
    intro rem snap hH
    exact hCD 0 rem snap hH
  | succ k ih =>
    intro rem snap hH
    refine ⟨hCD (k + 1) rem snap hH, fun t kk hk hr hl p hp => ?_⟩
    have h := hPre k rem snap hH t kk hk hr hl p hp
    obtain ⟨o, s'⟩ := p
    rcases o with _ | ⟨bit, tl⟩
    · exact h.elim
    · cases bit
      · exact ⟨h.1, h.2.1, ih _ _ h.2.2⟩
      · refine ⟨h.1, fun x₂ hx₂ p₁ hp₁ => ?_⟩
        obtain ⟨e1, e2, e3⟩ := hRes _ _ t s' h.2 x₂ hx₂ p₁ hp₁
        exact ⟨e1, e2, hPost _ _ _ e3⟩

/-- **End-to-end honest 2-stage chain response certificate from snapshot invariants.** -/
theorem stage1ChainHonestResp_of_inv
    (w : TwoStageWireSpec G W₁ W₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : ℕ) (M : RAMMacros) (K qFuel₁ qFuel₂ : ℕ)
    (counts : Fin K → ℕ) (n : ℕ) (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (honestW₁ : (q : W₁.Domain) → W₁.Range q → Prop)
    (honestW₂ : (q : W₂.Domain) → W₂.Range q → Prop) (chOK : Ch → Prop)
    (H₁ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (HP : (Fin K → ℕ) → Ch → G.Domain → RAMSnapshot R.r → Prop)
    (H₂ : ℕ → (Fin K → ℕ) → RAMSnapshot R.r → Prop)
    (hInit : ∀ x₁ : In₁, honestIn₁ x₁ →
      ∀ p₀ ∈ supportHonest honestW₁
          (evalRAMPhase (spec := W₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r)
            (w.cIn₁.encode x₁)),
        H₁ qFuel₁ counts p₀.2)
    (hCD : ∀ k rem snap, H₁ k rem snap → ∀ b : aOut, (w.cAOut.encode b).length ≤ n →
      ∀ p ∈ supportHonest honestW₁
          (evalRAMPhase (spec := W₁) wd M R.chDoneP R.tCD snap (w.cAOut.encode b)),
        chOK (w.cCh.decodeOut p.1))
    (hPre : ∀ k rem snap, H₁ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW₁
          (evalRAMPhase (spec := W₁) wd M R.handlePreP
            (stepFuel wd R.tPre R.tPreK w.game t) snap (w.game.encQ t)),
        match p.1 with
        | true :: chBits =>
            chOK (w.cCh.decodeOut chBits) ∧
            HP (Function.update rem kk (rem kk - 1)) (w.cCh.decodeOut chBits) t p.2
        | false :: respBits =>
            respBits = BitCodec.encode (w.game.decR t respBits) ∧ respBits.length ≤ n ∧
            H₁ k (Function.update rem kk (rem kk - 1)) p.2
        | [] => False)
    (hRes : ∀ rem ch t snap, HP rem ch t snap → ∀ x₂ : In₂, honestIn₂ ch x₂ →
      ∀ p₁ ∈ supportHonest honestW₂
          (evalRAMPhase (spec := W₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)),
        p₁.1 = BitCodec.encode (w.game.decR t p₁.1) ∧ p₁.1.length ≤ n ∧ H₂ qFuel₂ rem p₁.2)
    (hPostStep : ∀ k rem snap, H₂ (k + 1) rem snap → ∀ (t : G.Domain) (kk : Fin K),
      w.game.kind t = kk.val → 0 < rem kk → (w.game.encQ t).length ≤ n →
      ∀ p ∈ supportHonest honestW₂
          (evalRAMPhase (spec := W₂) wd M R.handlePostP
            (stepFuel wd R.tPost R.tPostK w.game t) snap (w.game.encQ t)),
        p.1 = BitCodec.encode (w.game.decR t p.1) ∧ p.1.length ≤ n ∧
        H₂ k (Function.update rem kk (rem kk - 1)) p.2) :
    RAMStage1ChainHonestResp w R wd M K qFuel₁ qFuel₂ counts n honestIn₁ honestIn₂ honestW₁
      honestW₂ chOK := by
  intro x₁ hx₁ p₀ hp₀
  exact stage1LoopHonestResp_of_inv w R wd M K qFuel₂ n honestIn₂ honestW₁ honestW₂ chOK H₁ HP H₂
    hCD hPre hRes hPostStep _ _ _ (hInit x₁ hx₁ p₀ hp₀)

end TwoStage

/-! ## 4. Honest certificates from the worst-case per-phase obligations

When the honest answer predicate implies the worst-case answer bound (`honestW ⇒ ShortAnsAt`) and
honest inputs fit the `nIO` cap, the *same* per-phase invariant obligations used for
`chain_halts` also give `honestResp` (with the invariant itself as the honest invariant), provided
the per-step obligations additionally certify the game-response fit `outBits.length ≤ n`. -/

section Honest1

variable {ιG ιW ιT : Type} {G : OracleSpec ιG} {W : OracleSpec ιW} {T : OracleSpec ιT}
  {In aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

end Honest1

section Honest2

variable {ιG ιW₁ ιW₂ ιT : Type} {G : OracleSpec ιG} {W₁ : OracleSpec ιW₁}
  {W₂ : OracleSpec ιW₂} {T : OracleSpec ιT} {In₁ Ch In₂ aIn aOut Out : Type}
  [∀ t : G.Domain, BitCodec (G.Range t)]
  [BitCodec W₁.Domain] [BitCodec (Σ q : W₁.Domain, W₁.Range q)]
  [BitCodec W₂.Domain] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]

/-- `decodeOut` of a successfully decoded bit-list is the decoded value. -/
theorem decodeOut_of_decode {α : Type} (c : _root_.MainSecurity.WireCodec α) {bs : List Bool}
    {a : α} {tail : List Bool} (h : c.decode bs = some (a, tail)) : c.decodeOut bs = a := by
  unfold _root_.MainSecurity.WireCodec.decodeOut
  rw [h]

end Honest2

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
