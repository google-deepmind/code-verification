/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Prims  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec

/-!
# DSL → word-RAM compiler: composing expression blocks (Phase R, Phase 2)

Untrusted. Generic glue for the template lemmas "children `ExprOK` ⇒ parent `ExprOK`":

* `Mid w … c₀ c`: what a run from `c₀` to `c` inside the frame window `[fp + dst, fp + dst + room)`
  keeps (frame pointer, heap below the old `hp`, `hp` growing by at most `s`).
* `pre_of_mid`: from the parent's `FramePre` at `c₀` and `Mid` with `s ≤ T`, the `FramePre` of a
  child placed in a sub-window `[dst + k, dst + room)` holds at `c` with headroom `T - s`.
* `repr_keep`: a child running in a window above slot `j` keeps the representation in slot `j`.
* `ExprOK.leaf` / `ExprOK.unary` / `ExprOK.binary`: children evaluated into the slots `dst + 1`
  (and `dst + 2`), followed by a straight-line finisher `fin` (`SafeAll`, `FinPost`) that writes the
  parent's result into slot `dst`; the time is the sum of the children's times plus `fin.length`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Compose

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll straight_spec AgreeOn
  Repr_transfer FrameRepr_transfer execs_queries)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Window runs -/

/-- A run from `c₀` to `c` that stays in the frame window `[fp + dst, fp + dst + room)` and
allocates at most `s` words. -/
@[expose] def Mid (dst room s : Nat) (c₀ c : RAMCfg numRegs) : Prop :=
  c.data.regs regFp = c₀.data.regs regFp ∧ c₀.data.regs regHp ≤ c.data.regs regHp ∧
  c.data.regs regHp ≤ c₀.data.regs regHp + s ∧
  ∀ a, a < c₀.data.regs regHp → (a < c₀.data.regs regFp + dst ∨
    c₀.data.regs regFp + dst + room ≤ a) → c.data.mem a = c₀.data.mem a

theorem Mid.refl (dst room : Nat) (c : RAMCfg numRegs) : Mid dst room 0 c c :=
  ⟨rfl, le_rfl, by omega, fun _ _ _ => rfl⟩

theorem Mid.mono {dst room s s' : Nat} {c₀ c : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hs : s ≤ s') : Mid dst room s' c₀ c :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩

/-- A run in a sub-window is a run in the window. -/
theorem Mid.widen {dst room dst' room' s : Nat} {c₀ c : RAMCfg numRegs}
    (h : Mid dst' room' s c₀ c) (h1 : dst ≤ dst') (h2 : dst' + room' ≤ dst + room) :
    Mid dst room s c₀ c :=
  ⟨h.1, h.2.1, h.2.2.1, fun a ha hw => h.2.2.2 a ha (by omega)⟩

theorem Mid.trans {dst room s s' : Nat} {c₀ c₁ c₂ : RAMCfg numRegs} (h : Mid dst room s c₀ c₁)
    (h' : Mid dst room s' c₁ c₂) : Mid dst room (s + s') c₀ c₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := h'
  refine ⟨g1.trans h1, by omega, by omega, fun a ha hw => ?_⟩
  rw [g4 a (by omega) (by rw [h1]; omega), h4 a ha hw]

/-- The window run of a frame discipline. -/
theorem Mid.ofDisc {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room T : Nat} {c c' : RAMCfg numRegs} {v : t.denote}
    (hd : FrameDiscipline w enc t hb dst room T c v c') : Mid dst room T c c' :=
  ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.2⟩

/-- The result representation of a frame discipline, at the exit frame pointer. -/
theorem disc_repr {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room T : Nat} {c c' : RAMCfg numRegs} {v : t.denote}
    (hd : FrameDiscipline w enc t hb dst room T c v c') :
    Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c'.data.regs regFp + dst)) := by
  rw [hd.1]; exact hd.2.2.2.1

/-- A complete frame discipline from a window run that ends with the result in slot `dst`. -/
theorem Mid.discipline {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room s T : Nat} {c₀ c : RAMCfg numRegs} {v : t.denote}
    (h : Mid dst room s c₀ c) (hs : s ≤ T)
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.mem (c₀.data.regs regFp + dst))) :
    FrameDiscipline w enc t hb dst room T c₀ v c :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, hr, h.2.2.2⟩

theorem FramePre.mono_head {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {ρ : Env Γ} {offs : Slots} {hb dst room head head' : Nat} {c : RAMCfg numRegs}
    (h : FramePre w enc ρ offs hb dst room head c) (hh : head' ≤ head) :
    FramePre w enc ρ offs hb dst room head' c := by
  obtain ⟨hf, ho, hb0, hw, hbh, hfit, henv⟩ := h
  refine ⟨hf, ho, hb0, hw, hbh, ?_, henv⟩
  unfold Fits at hfit ⊢
  exact Nat.lt_of_le_of_lt (by omega) hfit

/-- **Child precondition.** After a window run from the parent's entry, a child placed at a
sub-window `[dst', dst' + room') ⊆ [dst, dst + room)` meets its `FramePre` with the remaining
headroom. -/
theorem pre_of_mid {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {ρ : Env Γ} {offs : Slots} {hb dst room T s dst' room' : Nat} {c₀ c : RAMCfg numRegs}
    (hpre : FramePre w enc ρ offs hb dst room T c₀) (h : Mid dst room s c₀ c) (hs : s ≤ T)
    (hd : dst ≤ dst') (hr : dst' + room' ≤ dst + room) :
    FramePre w enc ρ offs hb dst' room' (T - s) c := by
  obtain ⟨hf, ho, hb0, hw, hbh, hfit, henv⟩ := hpre
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun o' ho' => by have := ho o' ho'; omega, hb0, by rw [h1]; omega, by omega,
    ?_, henv⟩
  · rw [h1]
    refine FrameRepr_transfer w enc (hp := c₀.data.regs regHp) ?_ h2 _ ρ offs ?_ hf
    · intro a ha1 ha2; exact h4 a ha2 (Or.inr (by omega))
    · intro o' ho'
      have := ho o' ho'
      exact h4 _ (by omega) (Or.inl (by omega))
  · unfold Fits at hfit ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit

/-- **Kept slot.** A run in a window `[fp + dst', …)` above slot `j < dst'` (below `hb ≤ hp`) keeps
the representation stored in slot `j`. -/
theorem repr_keep {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb j dst' room s : Nat} {c₁ c₂ : RAMCfg numRegs} {v : t.denote} (hj : j < dst')
    (hbj : c₁.data.regs regFp + dst' + room ≤ hb) (hbh : hb ≤ c₁.data.regs regHp)
    (h : Mid dst' room s c₁ c₂)
    (hr : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem t v (c₁.data.mem (c₁.data.regs regFp + j))) :
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t v (c₂.data.mem (c₂.data.regs regFp + j)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hj' : c₂.data.mem (c₂.data.regs regFp + j) = c₁.data.mem (c₁.data.regs regFp + j) := by
    rw [h1]; exact h4 _ (by omega) (Or.inl (by omega))
  rw [hj']
  exact Repr_transfer w enc (fun a ha1 ha2 => h4 a ha2 (Or.inr (by omega))) h2 t v _ hr

/-! ## 2. Deterministic sequencing -/

section Seq

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- Sequencing of two deterministic blocks. -/
theorem seq_det {o la lb tA tB : Nat} {PreA PreB : RAMCfg numRegs → Prop}
    {PA PB : RAMCfg numRegs → RAMCfg numRegs → Prop} {gA gB : RAMCfg numRegs → RAMCfg numRegs}
    (hA : BlockSpec (spec := spec) w M p o la PreA (fun c c' => c' = gA c ∧ PA c c') tA
      (fun c => pure (some (gA c))))
    (hB : BlockSpec (spec := spec) w M p (o + la) lb PreB (fun c c' => c' = gB c ∧ PB c c') tB
      (fun c => pure (some (gB c))))
    (hmid : ∀ c, c.pc = o → PreA c → PA c (gA c) → PreB (gA c)) :
    BlockSpec (spec := spec) w M p o (la + lb) PreA
      (fun c c' => c' = gB (gA c) ∧ PA c (gA c) ∧ PB (gA c) (gB (gA c))) (tA + tB)
      (fun c => pure (some (gB (gA c)))) := by
  refine ((Computational.Proofs.WordRAM.RamLib.Spec.BlockSpec.seq hA hB
    (fun c c' hc hP _ hc' => by obtain ⟨rfl, hq⟩ := hc'; exact hmid c hc hP hq)).congr_f
    (fun c _ => by simp only [obind_pure_some])).mono (fun _ h => h) ?_ le_rfl
  rintro c c'' _ ⟨hpc, c', ⟨rfl, hq⟩, rfl, hq'⟩
  exact ⟨hpc, rfl, hq, hq'⟩

/-- A straight-line block in deterministic-sequencing form. -/
theorem straight_det {o : Nat} (fin : List (RAMInstr numRegs)) (hfin : BlockAt p o fin) :
    BlockSpec (spec := spec) w M p o fin.length (fun c => SafeAll w fin c)
      (fun c c' => c' = execs fin c ∧ True) fin.length (fun c => pure (some (execs fin c))) :=
  (straight_spec (spec := spec) w M p fin o hfin).mono (fun _ h => h)
    (fun _ _ _ h => ⟨h.1, h.2, trivial⟩) le_rfl

end Seq

/-! ## 3. Children then a straight-line finisher -/

/-- Effect of a finisher run from `c` to `c'`: frame pointer kept, `hp` grows by at most `k`, only
slot `dst` and fresh cells `≥ hp` are written, and the result `v` is represented in slot `dst`. -/
@[expose] def FinPost (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (t : Ty S) (hb dst k : Nat)
    (v : t.denote) (c c' : RAMCfg numRegs) : Prop :=
  c'.data.regs regFp = c.data.regs regFp ∧ c.data.regs regHp ≤ c'.data.regs regHp ∧
  c'.data.regs regHp ≤ c.data.regs regHp + k ∧
  (∀ a, a < c.data.regs regHp → a ≠ c.data.regs regFp + dst → c'.data.mem a = c.data.mem a) ∧
  Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c.data.regs regFp + dst))

theorem FinPost.mid {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room s k : Nat} {c₀ c c' : RAMCfg numRegs} {v : t.denote}
    (h : Mid dst room s c₀ c) (hroom : 1 ≤ room) (hf : FinPost w enc t hb dst k v c c') :
    Mid dst room (s + k) c₀ c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨f1, f2, f3, f4, -⟩ := hf
  refine ⟨f1.trans h1, by omega, by omega, fun a ha hw => ?_⟩
  rw [f4 a (by omega) (by rw [h1]; omega), h4 a ha hw]

/-- Close a parent contract from the window run to the finisher's entry. -/
theorem FinPost.discipline {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t : Ty S}
    {hb dst room s k T : Nat} {c₀ c c' : RAMCfg numRegs} {v : t.denote}
    (h : Mid dst room s c₀ c) (hroom : 1 ≤ room) (hf : FinPost w enc t hb dst k v c c')
    (hT : s + k ≤ T) : FrameDiscipline w enc t hb dst room T c₀ v c' := by
  refine (hf.mid h hroom).discipline hT ?_
  rw [← h.1]; exact hf.2.2.2.2

/-- Time monotonicity of the expression contract. -/
theorem ExprOK.mono_time {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {p : RAMProgram numRegs} {Γ : List (Ty S)}
    {t : Ty S} {o len : Nat} {e : Expr O Γ t} {offs : Slots} {dst room : Nat}
    {time time' : Env Γ → Nat} (h : ExprOK w M enc p o len e offs dst room time)
    (ht : ∀ ρ, time ρ ≤ time' ρ) : ExprOK w M enc p o len e offs dst room time' := by
  intro ρ hb ι spec _ _
  obtain ⟨g, hg⟩ := h ρ hb (spec := spec)
  refine ⟨g, hg.mono (fun c hc => ⟨hc.1, FramePre.mono_head hc.2.1 (ht ρ), hc.2.2⟩) ?_ (ht ρ)⟩
  rintro c c' _ ⟨hpc, h1, h2, hd⟩
  exact ⟨hpc, h1, h2, (Mid.ofDisc hd).discipline (ht ρ) hd.2.2.2.1⟩

section Templates

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs}

/-- **Leaf template.** A straight-line block `fin` (writing slot `dst`), time `fin.length`. -/
theorem ExprOK.leaf {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (offs : Slots) (dst room : Nat)
    (o : Nat) (fin : List (RAMInstr numRegs)) (hroom : 1 ≤ room) (hfin : BlockAt p o fin)
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ → SafeAll w fin c)
    (hpost : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ →
      FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c)) :
    ExprOK w M enc p o fin.length e offs dst room (fun _ => fin.length) := by
  intro ρ hb ι spec _ _
  refine ⟨execs fin, ?_⟩
  refine ((straight_spec (spec := spec) w M p fin o hfin).mono
    (fun c h => ⟨h.1, hsafe ρ hb c h.2.1 h.2.2⟩) ?_ le_rfl)
  rintro c c' ⟨hc, hP, hE⟩ ⟨hpc, rfl⟩
  exact ⟨hpc, rfl, execs_queries _ _,
    (hpost ρ hb c hP hE).discipline (Mid.refl dst room c) hroom (by simp)⟩

/-- **Unary template.** Child `a` into slot `dst + 1` (window `[dst + 1, dst + room)`), then the
finisher `fin`. Time: the child's time plus `fin.length`. -/
theorem ExprOK.unary {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (offs : Slots) (dst room : Nat) (o la : Nat) (tA : Env Γ → Nat)
    (fin : List (RAMInstr numRegs)) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfin : BlockAt p (o + la) fin)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) → SafeAll w fin c)
    (hpost : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c)) :
    ExprOK w M enc p o (la + fin.length) e offs dst room (fun ρ => tA ρ + fin.length) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  have hA' := hA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + fin.length) c ∧
      exprFitsW w enc e ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  -- facts at the finisher's entry
  have key : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + fin.length) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      Mid dst room (tA ρ) c (gA c) ∧
      FramePre w enc ρ offs hb dst room fin.length (gA c) ∧
      Repr w enc hb ((gA c).data.regs regHp) (gA c).data.mem ta (a.eval ρ)
        ((gA c).data.mem ((gA c).data.regs regFp + (dst + 1))) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      disc_repr hd⟩
  have hAll := seq_det hA' (straight_det (spec := spec) (w := w) (M := M) fin hfin)
    (fun c _ hP hq => by
      obtain ⟨_, hd⟩ := hq
      obtain ⟨-, k2, k3⟩ := key c hP.1 hd
      exact hsafe ρ hb _ k2 hP.2 k3)
  refine ⟨fun c => execs fin (gA c), hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨-, hP, hE⟩ ⟨hpc, rfl, ⟨hq, hd⟩, -⟩
  obtain ⟨k1, k2, k3⟩ := key c hP hd
  exact ⟨hpc, rfl, by rw [execs_queries, hq],
    (hpost ρ hb _ k2 hE k3).discipline k1 (by omega) (by simp)⟩

/-- **Binary template.** Child `a` into slot `dst + 1` (window `[dst + 1, dst + room)`), child `b`
into slot `dst + 2` (window `[dst + 2, dst + room)`), then the finisher `fin`. Time: the children's
times plus `fin.length`. -/
theorem ExprOK.binary {Γ : List (Ty S)} {t ta tb : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (b : Expr O Γ tb) (offs : Slots) (dst room : Nat) (o la lb : Nat) (tA tB : Env Γ → Nat)
    (fin : List (RAMInstr numRegs)) (hroom : 3 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hB : ExprOK w M enc p (o + la) lb b offs (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + la + lb) fin)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ ∧ exprFitsW w enc b ρ)
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 2))) → SafeAll w fin c)
    (hpost : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room fin.length c → exprFitsW w enc e ρ →
      Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      Repr w enc hb (c.data.regs regHp) c.data.mem tb (b.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 2))) →
      FinPost w enc t hb dst fin.length (e.eval ρ) c (execs fin c)) :
    ExprOK w M enc p o (la + lb + fin.length) e offs dst room
      (fun ρ => tA ρ + tB ρ + fin.length) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec)
  have hA' := hA.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + fin.length) c ∧
      exprFitsW w enc e ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (hfits ρ h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  -- facts after the first child
  have keyA : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + fin.length) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      Mid dst room (tA ρ) c (gA c) ∧
      FramePre w enc ρ offs hb (dst + 2) (room - 2) (tB ρ + fin.length) (gA c) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid (dst' := dst + 2) (room' := room - 2) hP hm
      (by omega) (by omega) (by omega)) (by omega)⟩
  -- facts at the finisher's entry
  have key : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tB ρ + fin.length) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      FrameDiscipline w enc tb hb (dst + 2) (room - 2) (tB ρ) (gA c) (b.eval ρ) (gB (gA c)) →
      Mid dst room (tA ρ + tB ρ) c (gB (gA c)) ∧
      FramePre w enc ρ offs hb dst room fin.length (gB (gA c)) ∧
      Repr w enc hb ((gB (gA c)).data.regs regHp) (gB (gA c)).data.mem ta (a.eval ρ)
        ((gB (gA c)).data.mem ((gB (gA c)).data.regs regFp + (dst + 1))) ∧
      Repr w enc hb ((gB (gA c)).data.regs regHp) (gB (gA c)).data.mem tb (b.eval ρ)
        ((gB (gA c)).data.mem ((gB (gA c)).data.regs regFp + (dst + 2))) := by
    intro c hP hdA hdB
    obtain ⟨hmA, hP1⟩ := keyA c hP hdA
    have hmB := Mid.ofDisc hdB
    have hm := hmA.trans (hmB.widen (dst := dst) (room := room) (by omega) (by omega))
    obtain ⟨-, -, -, hw1, hbh1, -, -⟩ := hP1
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      repr_keep (by omega) hw1 hbh1 hmB (disc_repr hdA), disc_repr hdB⟩
  have hAB := seq_det hA' hB (fun c _ hP hq => ⟨FramePre.mono_head (keyA c hP.1 hq.2).2 (by omega),
    (hfits ρ hP.2).2⟩)
  have hfin' : BlockAt p (o + (la + lb)) fin := by rwa [← Nat.add_assoc]
  have hAll := seq_det hAB (straight_det (spec := spec) (w := w) (M := M) fin hfin')
    (fun c _ hP hq => by
      obtain ⟨⟨_, hdA⟩, ⟨_, hdB⟩⟩ := hq
      obtain ⟨-, k2, k3, k4⟩ := key c hP.1 hdA hdB
      exact hsafe ρ hb _ k2 hP.2 k3 k4)
  refine ⟨fun c => execs fin (gB (gA c)), hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨-, hP, hE⟩ ⟨hpc, rfl, ⟨⟨hqA, hdA⟩, ⟨hqB, hdB⟩⟩, -⟩
  obtain ⟨k1, k2, k3, k4⟩ := key c hP hdA hdB
  exact ⟨hpc, rfl, by rw [execs_queries, hqB, hqA],
    (hpost ρ hb _ k2 hE k3 k4).discipline k1 (by omega) (by simp)⟩

end Templates

end Computational.Proofs.WordRAM.Compile.Compose
