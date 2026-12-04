/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Spec
public import Computational.Proofs.WordRAM.Compile.Prims  -- proof-setup: allow-public-import

/-!
# Templates.Common: plumbing shared by the list / table templates

Untrusted.

* `det_eq`, `det_seq`: deterministic blocks (model `pure (some (g c))`) compose by function
  composition.
* `framePre_child`, `framePre_after`, `repr_after`, `unchanged_trans`: how the contract-v2 frame
  precondition and frame discipline propagate from a parent block to its children (child windows
  `[dst', dst' + room')` nested in the parent window) and across sibling children.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Common

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg Fits)
open _root_.ReductionDsl (Sig Ty Env)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_transfer FrameRepr_transfer)

/-! ## 1. Deterministic blocks -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat} {w : Nat} {M : RAMMacros}
  {p : RAMProgram r}

/-- A deterministic block also records `c' = g c` in its postcondition. -/
theorem det_eq {o len t : Nat} {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop}
    {g : RAMCfg r → RAMCfg r}
    (h : BlockSpec (spec := spec) w M p o len Pre Post t (fun c => pure (some (g c)))) :
    BlockSpec (spec := spec) w M p o len Pre (fun c c' => c' = g c ∧ Post c c') t
      (fun c => pure (some (g c))) where
  run := h.run
  post c hc c' hc' := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := h.post c hc c' hc'
    have : c' = g c := by simpa using hc'
    exact ⟨⟨h1, this, h2⟩, h3⟩

/-- **Deterministic sequencing.** -/
theorem det_seq {o la lb tA tB : Nat} {PreA PreB : RAMCfg r → Prop}
    {PostA PostB : RAMCfg r → RAMCfg r → Prop} {gA gB : RAMCfg r → RAMCfg r}
    (hA : BlockSpec (spec := spec) w M p o la PreA PostA tA (fun c => pure (some (gA c))))
    (hB : BlockSpec (spec := spec) w M p (o + la) lb PreB PostB tB (fun c => pure (some (gB c))))
    (hmid : ∀ c, c.pc = o → PreA c → (gA c).pc = o + la → PostA c (gA c) → PreB (gA c)) :
    BlockSpec (spec := spec) w M p o (la + lb) PreA
      (fun c c'' => PostA c (gA c) ∧ c'' = gB (gA c) ∧ PostB (gA c) c'') (tA + tB)
      (fun c => pure (some (gB (gA c)))) := by
  have hA' := det_eq hA
  have := BlockSpec.seq hA' (det_eq hB) (by
    rintro c c' hc hpre hc' ⟨rfl, hpost⟩
    exact hmid c hc hpre hc' hpost)
  refine (this.congr_f (fun c _ => by simp)).mono (fun _ h => h) ?_ le_rfl
  rintro c c'' _ ⟨hpc, c', ⟨rfl, h1⟩, rfl, h2⟩
  exact ⟨hpc, h1, rfl, h2⟩

/-- `mono` for `BlockSpec`, with the entry configuration's `pc` available. -/
theorem block_mono {o len t t' : Nat} {Pre Pre' : RAMCfg r → Prop}
    {Post Post' : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec (spec := spec) w M p o len Pre Post t f) (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + len → Post c c' → Post' c c')
    (ht : t ≤ t') : BlockSpec (spec := spec) w M p o len Pre' Post' t' f :=
  h.mono (fun c hc => ⟨hc.1, hPre c hc.1 hc.2⟩)
    (fun c c' hc hc' => ⟨hc'.1, hPost c c' hc.1 hc.2 hc'.1 hc'.2⟩) ht

end Det

/-! ## 2. Frame propagation -/

section Frame

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

/-- The frame precondition for a child whose window `[dst', dst' + room')` is nested in the
parent's window `[dst, dst + room)` and needs no more headroom. -/
theorem framePre_child {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {dst' room' head' : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) (h1 : dst ≤ dst')
    (h2 : dst' + room' ≤ dst + room) (h3 : head' ≤ head) :
    FramePre w enc ρ offs hb dst' room' head' c := by
  simp only [FramePre, Fits] at h ⊢
  obtain ⟨hf, ho, hb0, hw, hbp, hfit, he⟩ := h
  refine ⟨hf, fun o ho' => by have := ho o ho'; omega, hb0, by omega, hbp, ?_, he⟩
  exact lt_of_le_of_lt (by omega) hfit

/-- Arithmetic content of the frame precondition. -/
theorem framePre_bounds {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {c : RAMCfg numRegs} (h : FramePre w enc ρ offs hb dst room head c) :
    0 < hb ∧ c.data.regs regFp + dst + room ≤ hb ∧ hb ≤ c.data.regs regHp ∧
      c.data.regs regHp + head < 2 ^ w := by
  simp only [FramePre, Fits] at h
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- After a sibling child (frame discipline `hD`, window `[dst₁, dst₁ + room₁)`, time budget
`T₁`), the frame precondition holds for the next child (window `[dst₂, dst₂ + room₂)` nested in
the parent window, which contains `[dst₁, dst₁ + room₁)`) with the remaining headroom. Live slots
stay below `dst ≤ dst₁`, so they are untouched. -/
theorem framePre_after {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat}
    {t₁ : Ty S} {v₁ : t₁.denote} {dst₁ room₁ T₁ dst₂ room₂ head₂ : Nat} {c c₁ : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c)
    (hD : FrameDiscipline w enc t₁ hb dst₁ room₁ T₁ c v₁ c₁)
    (h1 : dst ≤ dst₁) (h1' : dst₁ + room₁ ≤ dst + room) (h2 : dst ≤ dst₂)
    (h3 : dst₂ + room₂ ≤ dst + room) (h4 : T₁ + head₂ ≤ head) :
    FramePre w enc ρ offs hb dst₂ room₂ head₂ c₁ := by
  simp only [FramePre, FrameDiscipline, Fits] at h hD ⊢
  obtain ⟨hf, ho, hb0, hw, hbp, hfit, he⟩ := h
  obtain ⟨hfp, hhp1, hhp2, -, hun⟩ := hD
  rw [hfp]
  refine ⟨?_, fun o ho' => by have := ho o ho'; omega, hb0, by omega, by omega,
    lt_of_le_of_lt (by omega) hfit, he⟩
  refine FrameRepr_transfer w enc (hp := c.data.regs regHp) (fun a ha1 ha2 => hun a ha2
    (Or.inr (by omega))) hhp1 _ ρ offs (fun o ho' => ?_) hf
  have := ho o ho'
  exact hun _ (by omega) (Or.inl (by omega))

/-- A value represented in a slot `fp + a` below a later child's window (and below `hb`) survives
that child. -/
theorem repr_after {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {hb : Nat}
    {t₂ : Ty S} {v₂ : t₂.denote} {dst₂ room₂ T₂ : Nat} {c₁ c₂ : RAMCfg numRegs}
    (hD : FrameDiscipline w enc t₂ hb dst₂ room₂ T₂ c₁ v₂ c₂)
    {t : Ty S} {v : t.denote} {a : Nat} (ha : a < dst₂)
    (hab : c₁.data.regs regFp + dst₂ + room₂ ≤ hb)
    (hbp : hb ≤ c₁.data.regs regHp)
    (hr : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem t v (c₁.data.mem (c₁.data.regs regFp + a))) :
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t v
      (c₂.data.mem (c₂.data.regs regFp + a)) := by
  simp only [FrameDiscipline] at hD
  obtain ⟨hfp, hhp1, -, -, hun⟩ := hD
  rw [hfp, hun _ (by omega) (Or.inl (by omega))]
  exact Repr_transfer w enc (fun b hb1 hb2 => hun b hb2 (Or.inr (by omega))) hhp1 t v _ hr

/-- The "unchanged below `hp` outside the window" clause composes along a run of children whose
windows lie in the parent window. -/
theorem unchanged_trans {c c₁ c₂ : RAMCfg numRegs} {lo hi : Nat}
    (h1 : ∀ a, a < c.data.regs regHp → (a < lo ∨ hi ≤ a) → c₁.data.mem a = c.data.mem a)
    (hhp : c.data.regs regHp ≤ c₁.data.regs regHp)
    (h2 : ∀ a, a < c₁.data.regs regHp → (a < lo ∨ hi ≤ a) → c₂.data.mem a = c₁.data.mem a) :
    ∀ a, a < c.data.regs regHp → (a < lo ∨ hi ≤ a) → c₂.data.mem a = c.data.mem a :=
  fun a ha hw => (h2 a (by omega) hw).trans (h1 a ha hw)

/-- Weakening of a window clause to a larger window. -/
theorem unchanged_widen {c c' : RAMCfg numRegs} {lo hi lo' hi' : Nat}
    (h : ∀ a, a < c.data.regs regHp → (a < lo ∨ hi ≤ a) → c'.data.mem a = c.data.mem a)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ∀ a, a < c.data.regs regHp → (a < lo' ∨ hi' ≤ a) → c'.data.mem a = c.data.mem a :=
  fun a ha hw => h a ha (by omega)

end Frame

end Computational.Proofs.WordRAM.Compile.Templates.Common
