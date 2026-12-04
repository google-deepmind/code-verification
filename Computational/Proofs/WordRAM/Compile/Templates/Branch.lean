/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Control  -- proof-setup: allow-public-import

/-!
# DSL → word-RAM compiler: branching and binding templates (Phase R, Phase 2)

Untrusted. `ExprOK` template lemmas for `ite` (and the binders `letE`, `caseOpt`, `caseSum`).

Layout of `ite x a b` at offset `o` (`lc`, `la`, `lb` the children's code lengths):

```
o                    : x into slot dst + 1            (lc)
o + lc               : iteHead: r2 := slot (dst+1); r3 := 0   (4)
o + (lc + 4)         : branch (r3 < r2) → then-arm
o + (lc + 4) + 1     : b into slot dst                (lb)   -- else-arm
o + (lc + 4) + 1 + lb: jump → end
o + (lc + 4) + lb + 2: a into slot dst                (la)   -- then-arm
```

Time: `tC + max tA tB + 6`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Branch

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.RamLib.Control (ite_spec)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW EnvFitsW FrameRepr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll safeAll_append execs_append
  loadSlot constR loadSlot_safe loadSlot_regs loadSlot_mem constR_safe constR_regs constR_mem
  execs_queries loadOff loadOff_safe loadOff_regs loadOff_mem storeSlot storeSlot_safe
  storeSlot_regs storeSlot_mem Repr_update)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid seq_det
  straight_det disc_repr)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 pre_fits fits_one copyFin
  copyFin_spec copyFin_length)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FinPost.mid)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open OracleComp OracleSpec

variable {S : Sig}

/-! ## 1. Congruences in the machine data -/

/-- `FramePre` only reads `fp`, `hp` and memory. -/
theorem framePre_congr {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Γ : List (Ty S)}
    {ρ : Env Γ} {offs : Slots} {hb dst room head : Nat} {c c' : RAMCfg numRegs}
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hm : c'.data.mem = c.data.mem) (h : FramePre w enc ρ offs hb dst room head c) :
    FramePre w enc ρ offs hb dst room head c' := by
  simp only [FramePre] at h ⊢
  rw [hfp, hhp, hm]; exact h

/-- `Mid` only reads `fp`, `hp` and memory of its end point. -/
theorem mid_congr {dst room s : Nat} {c₀ c c' : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hm : c'.data.mem = c.data.mem) : Mid dst room s c₀ c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hfp.trans h1, by rw [hhp]; exact h2, by rw [hhp]; exact h3,
    fun a ha hw => by rw [hm]; exact h4 a ha hw⟩

theorem mid_goto_left {dst room s q : Nat} {c c' : RAMCfg numRegs}
    (h : Mid dst room s (goto c q) c') : Mid dst room s c c' := h

theorem mid_goto_right {dst room s q : Nat} {c c' : RAMCfg numRegs}
    (h : Mid dst room s c c') : Mid dst room s c (goto c' q) := h

/-! ## 2. Deterministic two-way branch -/

section Det

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}

/-- `ite_spec` for deterministic arms, in `seq_det` form. -/
theorem det_ite {o le lt tT tE : Nat} (cnd : RAMCond numRegs) {Pre PreT PreE : RAMCfg numRegs → Prop}
    {PT PE : RAMCfg numRegs → RAMCfg numRegs → Prop} {gT gE : RAMCfg numRegs → RAMCfg numRegs}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hT : BlockSpec (spec := spec) w M p (o + le + 2) lt PreT (fun c c' => c' = gT c ∧ PT c c') tT
      (fun c => pure (some (gT c))))
    (hE : BlockSpec (spec := spec) w M p (o + 1) le PreE (fun c c' => c' = gE c ∧ PE c c') tE
      (fun c => pure (some (gE c))))
    (hPT : ∀ c, Pre c → condHolds c cnd = true → PreT (goto c (o + le + 2)))
    (hPE : ∀ c, Pre c → condHolds c cnd = false → PreE (goto c (o + 1))) :
    BlockSpec (spec := spec) w M p o (le + 2 + lt) Pre
      (fun c c' => c' = (if condHolds c cnd = true then gT (goto c (o + le + 2))
          else goto (gE (goto c (o + 1))) (o + (le + 2 + lt))) ∧
        (if condHolds c cnd = true then PT (goto c (o + le + 2)) (gT (goto c (o + le + 2)))
          else PE (goto c (o + 1)) (gE (goto c (o + 1)))))
      (1 + max tT (tE + 1))
      (fun c => pure (some (if condHolds c cnd = true then gT (goto c (o + le + 2))
          else goto (gE (goto c (o + 1))) (o + (le + 2 + lt))))) := by
  refine ((ite_spec cnd hbr hj hT hE (fun c _ hc h => hPT c hc h)
    (fun c _ hc h => hPE c hc h)).congr_f ?_).mono (fun _ h => h) ?_ le_rfl
  · intro c _
    by_cases h : condHolds c cnd = true
    · simp [h]
    · simp [h, obind_pure_some]
  · rintro c c'' _ ⟨hpc, hP⟩
    refine ⟨hpc, ?_⟩
    by_cases h : condHolds c cnd = true
    · simp only [h, ↓reduceIte] at hP ⊢
      obtain ⟨rfl, hq⟩ := hP
      exact ⟨rfl, hq⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hP ⊢
      obtain ⟨c', ⟨rfl, hq⟩, rfl⟩ := hP
      exact ⟨rfl, hq⟩

end Det

/-! ## 3. `ite` -/

/-- Branch head: `r2 := slot (dst+1)` (the condition word), `r3 := 0`. -/
@[expose] def iteHead (dst : Nat) : List (RAMInstr numRegs) := loadSlot r2 r4 (dst + 1) ++ constR r3 0

@[simp] theorem iteHead_length (dst : Nat) : (iteHead dst).length = 4 := rfl

theorem iteHead_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hk : Fits w (dst + 1))
    (ha : Fits w (c.data.regs regFp + (dst + 1))) (h0 : Fits w 0) : SafeAll w (iteHead dst) c := by
  rw [iteHead, safeAll_append]
  exact ⟨loadSlot_safe w c r2 r4 (dst + 1) hk ha (by decide), constR_safe w _ r3 0 h0⟩

theorem iteHead_facts (dst : Nat) (c : RAMCfg numRegs) :
    (execs (iteHead dst) c).data.mem = c.data.mem ∧
    (execs (iteHead dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (iteHead dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (iteHead dst) c).data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) ∧
    (execs (iteHead dst) c).data.regs r3 = 0 := by
  have h4 : r4 ≠ regFp := by decide
  rw [iteHead, execs_append]
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r2 r4 (dst + 1)
  rw [constR_regs, constR_mem, m1, r1]
  simp

/-- `caseSum` head: `r2 := slot (dst+1); r2 := mem[r2]` (the tag); `r3 := 0`. -/
@[expose] def sumHead (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 1) ++ loadOff r2 r2 r4 0 ++ constR r3 0

@[simp] theorem sumHead_length (dst : Nat) : (sumHead dst).length = 7 := rfl

theorem sumHead_facts (dst : Nat) (c : RAMCfg numRegs) :
    (execs (sumHead dst) c).data.mem = c.data.mem ∧
    (execs (sumHead dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (sumHead dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (sumHead dst) c).data.regs r2 =
      c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    (execs (sumHead dst) c).data.regs r3 = 0 := by
  have h4 : r4 ≠ regFp := by decide
  have h42 : r4 ≠ r2 := by decide
  rw [sumHead, execs_append, execs_append]
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r2 r4 (dst + 1)
  have r2' := loadOff_regs (c := execs (loadSlot r2 r4 (dst + 1)) c) r2 r2 r4 0 h42
  have m2 := loadOff_mem (c := execs (loadSlot r2 r4 (dst + 1)) c) r2 r2 r4 0
  rw [constR_regs, constR_mem, m2, r2', m1, r1]
  simp

theorem sumHead_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hk : Fits w (dst + 1))
    (ha : Fits w (c.data.regs regFp + (dst + 1))) (h0 : Fits w 0)
    (hx : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)))) : SafeAll w (sumHead dst) c := by
  have h4 : r4 ≠ regFp := by decide
  have h42 : r4 ≠ r2 := by decide
  rw [sumHead, safeAll_append, safeAll_append, execs_append]
  refine ⟨⟨loadSlot_safe w c r2 r4 (dst + 1) hk ha h4, ?_⟩, constR_safe w _ r3 0 h0⟩
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  refine loadOff_safe w _ r2 r2 r4 0 h0 ?_ h42
  rw [r1]; simpa using hx

section Templates

variable {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {p : RAMProgram numRegs}

theorem fits_ite {Γ : List (Ty S)} {t : Ty S} {x : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    (h : exprFitsW w enc (Expr.ite x a b) ρ) :
    exprFitsW w enc x ρ ∧ (if x.eval ρ then exprFitsW w enc a ρ else exprFitsW w enc b ρ) := by
  simpa only [exprFitsW] using h

/-- **`ite` template.** Condition into slot `dst + 1`, both arms into slot `dst` with the full
window. Time `tC + max tA tB + 6`. -/
theorem ExprOK_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (a b : Expr O Γ t)
    (offs : Slots) (dst room o lc la lb : Nat) (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room)
    (hC : ExprOK w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : ExprOK w M enc p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : ExprOK w M enc p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    ExprOK w M enc p o (lc + 4 + (lb + 2 + la)) (Expr.ite x a b) offs dst room
      (fun ρ => tC ρ + max (tA ρ) (tB ρ) + 6) := by
  intro ρ hb ι spec _ _
  obtain ⟨gC, hC⟩ := hC ρ hb (spec := spec)
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec)
  obtain ⟨gB, hB⟩ := hB ρ hb (spec := spec)
  have hmx : max (tA ρ) (tB ρ + 1) ≤ max (tA ρ) (tB ρ) + 1 :=
    max_le (by have := le_max_left (tA ρ) (tB ρ); omega)
      (by have := le_max_right (tA ρ) (tB ρ); omega)
  have hlA := le_max_left (tA ρ) (tB ρ)
  have hlB := le_max_right (tA ρ) (tB ρ)
  -- the condition
  have hC' := hC.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room
      (tC ρ + max (tA ρ) (tB ρ) + 6) c ∧ exprFitsW w enc (Expr.ite x a b) ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_ite h.2.2).1⟩) (fun _ _ _ h => h) le_rfl
  have keyC : ∀ c, FramePre w enc ρ offs hb dst room (tC ρ + max (tA ρ) (tB ρ) + 6) c →
      FrameDiscipline w enc .bool hb (dst + 1) (room - 1) (tC ρ) c (x.eval ρ) (gC c) →
      Mid dst room (tC ρ) c (gC c) ∧
      FramePre w enc ρ offs hb dst room (max (tA ρ) (tB ρ) + 6) (gC c) ∧
      (gC c).data.mem ((gC c).data.regs regFp + (dst + 1)) = if x.eval ρ then 1 else 0 := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      disc_repr hd⟩
  -- the head
  have hH := straight_det (spec := spec) (w := w) (M := M) (iteHead dst) hhead
  rw [iteHead_length] at hH
  have hCH := seq_det hC' hH (fun c _ hP hq => by
    obtain ⟨-, k2, -⟩ := keyC c hP.1 hq.2
    have hpf := pre_fits k2
    exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
      (by have := fits_one k2; unfold Fits at this ⊢; omega))
  -- the branch
  have hBr := det_ite (spec := spec) (w := w) (M := M) (p := p) (o := o + (lc + 4))
    (RAMCond.lt r3 r2)
    (Pre := fun c => FramePre w enc ρ offs hb dst room (max (tA ρ) (tB ρ) + 2) c ∧
      exprFitsW w enc (Expr.ite x a b) ρ ∧ c.data.regs r3 = 0 ∧
      c.data.regs r2 = if x.eval ρ then 1 else 0)
    hbr hj hA hB
    (fun c ⟨hF, hfit, h3, h2⟩ hc => by
      have hv : x.eval ρ = true := by
        by_contra hv
        simp [condHolds, h3, h2, hv] at hc
      exact ⟨FramePre.mono_head hF (by omega), by
        have := (fits_ite hfit).2; simpa [hv] using this⟩)
    (fun c ⟨hF, hfit, h3, h2⟩ hc => by
      have hv : x.eval ρ = false := by
        by_contra hv
        simp [condHolds, h3, h2, hv] at hc
      exact ⟨FramePre.mono_head hF (by omega), by
        have := (fits_ite hfit).2; simpa [hv] using this⟩)
  have hAll := seq_det hCH hBr (fun c _ hP hq => by
    obtain ⟨⟨-, hd⟩, -⟩ := hq
    obtain ⟨-, k2, k3⟩ := keyC c hP.1 hd
    obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst (gC c)
    exact ⟨FramePre.mono_head (framePre_congr f2 f3 f1 k2) (by omega), hP.2, f5,
      by rw [f4, k3]⟩)
  refine ⟨_, hAll.mono (fun _ h => h) ?_ (by dsimp only; omega)⟩
  rintro c c' ⟨-, hP, -⟩ ⟨hpc, rfl, ⟨⟨hqC, hdC⟩, -⟩, hBrP⟩
  obtain ⟨hmC, -, k3⟩ := keyC c hP hdC
  obtain ⟨f1, f2, f3, f4, f5⟩ := iteHead_facts dst (gC c)
  have hm2 := mid_congr hmC f2 f3 f1
  by_cases hv : x.eval ρ = true
  · have hcond : condHolds (execs (iteHead dst) (gC c)) (RAMCond.lt r3 r2) = true := by
      simp [condHolds, f4, f5, k3, hv]
    simp only [hcond, ↓reduceIte] at hBrP hpc ⊢
    obtain ⟨hq, hd⟩ := hBrP
    have hm := hm2.trans (mid_goto_left (Mid.ofDisc hd))
    refine ⟨hpc, trivial, hq.trans ((execs_queries _ _).trans hqC), hm.discipline (by omega) ?_⟩
    have he : (Expr.ite x a b).eval ρ = a.eval ρ := by simp [Expr.eval, hv]
    rw [he, ← hm.1]; exact disc_repr hd
  · have hv' : x.eval ρ = false := by simpa using hv
    have hcond : condHolds (execs (iteHead dst) (gC c)) (RAMCond.lt r3 r2) = false := by
      simp [condHolds, f4, f5, k3, hv']
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBrP hpc ⊢
    obtain ⟨hq, hd⟩ := hBrP
    have hm := hm2.trans (mid_goto_right (q := o + (lc + 4) + (lb + 2 + la))
      (mid_goto_left (Mid.ofDisc hd)))
    refine ⟨hpc, trivial, hq.trans ((execs_queries _ _).trans hqC), hm.discipline (by omega) ?_⟩
    have he : (Expr.ite x a b).eval ρ = b.eval ρ := by simp [Expr.eval, hv']
    rw [he, ← hm.1]; exact disc_repr hd

/-! ## 4. Binders -/

/-- **Generic binder.** A deterministic prefix (from the parent's entry, inside the window, at most
`sP` words allocated) leaves a value `v` (fitting a word) in slot `dst + k`; the body `e` then runs
in the extended frame `(dst + k) :: offs` into slot `dst + k + 1`, and `copyFin` moves its result
to slot `dst`. -/
theorem win_bind {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (v : t.denote) (e : Expr O (t :: Γ) u)
    (offs : Slots) (dst room k o lp le sP tP : Nat) (tB : Env (t :: Γ) → Nat) (hb : Nat)
    (X : RAMCfg numRegs → Prop) (hk : 1 ≤ k) (hroom : k + 2 ≤ room)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (gP : RAMCfg numRegs → RAMCfg numRegs)
    (hP : BlockSpec (spec := spec) w M p o lp
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c c' => c' = gP c ∧ (c'.queries = c.queries ∧ Mid dst room sP c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c'.data.regs regFp + (dst + k)))))
      tP (fun c => pure (some (gP c))))
    (hv : ∀ c, X c → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hX : ∀ c, X c → exprFitsW w enc e (.cons v ρ))
    (hB : ExprOK w M enc p (o + lp) le e ((dst + k) :: offs) (dst + k + 1) (room - (k + 1)) tB)
    (hfin : BlockAt p (o + lp + le) (copyFin (dst + k + 1) dst)) :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o (lp + le + 6)
      (fun c => FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c ∧ X c)
      (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (sP + tB (.cons v ρ) + 6) c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem u (e.eval (.cons v ρ))
          (c'.data.mem (c.data.regs regFp + dst)))
      (tP + tB (.cons v ρ) + 6) (fun c => pure (some (g c))) := by
  obtain ⟨gB, hB⟩ := hB (.cons v ρ) hb (spec := spec)
  -- body precondition after the prefix
  have keyP : ∀ c c', FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c → X c →
      Mid dst room sP c c' →
      Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c'.data.regs regFp + (dst + k))) →
      FramePre w enc (.cons v ρ) ((dst + k) :: offs) hb (dst + k + 1) (room - (k + 1))
        (tB (.cons v ρ) + 6) c' := by
    intro c c' hF hx hm hr
    have hF' := pre_of_mid (dst' := dst + k + 1) (room' := room - (k + 1)) hF hm (by omega)
      (by omega) (by omega)
    obtain ⟨hF0, ho, hb0, hw, hbh, hfit, henv⟩ := hF
    obtain ⟨hF1, ho1, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
    refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv c hx henv, henv1⟩⟩
    · intro o' ho'
      rcases List.mem_cons.mp ho' with h | h
      · omega
      · have := ho o' h; omega
    · unfold Fits at hfit1 ⊢
      exact Nat.lt_of_le_of_lt (by omega) hfit1
  have hB' := hB.mono
    (Pre' := fun c => c.pc = o + lp ∧ (FramePre w enc (.cons v ρ) ((dst + k) :: offs) hb
      (dst + k + 1) (room - (k + 1)) (tB (.cons v ρ) + 6) c ∧ ∃ c₀, X c₀))
    (fun c h => ⟨h.1, FramePre.mono_head h.2.1 (by omega), let ⟨c₀, h₀⟩ := h.2.2; hX c₀ h₀⟩) (fun _ _ _ h => h) le_rfl
  have hPB := seq_det hP hB' (fun c _ hc hq => ⟨keyP c (gP c) hc.1 hc.2 hq.2.1 hq.2.2, c, hc.2⟩)
  -- facts at the copy's entry
  have keyB : ∀ c, FramePre w enc ρ offs hb dst room (sP + tB (.cons v ρ) + 6) c → X c →
      Mid dst room sP c (gP c) →
      Repr w enc hb ((gP c).data.regs regHp) (gP c).data.mem t v
        ((gP c).data.mem ((gP c).data.regs regFp + (dst + k))) →
      FrameDiscipline w enc u hb (dst + k + 1) (room - (k + 1)) (tB (.cons v ρ)) (gP c)
        (e.eval (.cons v ρ)) (gB (gP c)) →
      Mid dst room (sP + tB (.cons v ρ)) c (gB (gP c)) ∧
      SafeAll w (copyFin (dst + k + 1) dst) (gB (gP c)) ∧
      FinPost w enc u hb dst (copyFin (dst + k + 1) dst).length (e.eval (.cons v ρ)) (gB (gP c))
        (execs (copyFin (dst + k + 1) dst) (gB (gP c))) := by
    intro c hF hx hm hr hd
    have hm2 := hm.trans ((Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega))
    have hF2 := pre_of_mid hF hm2 (by omega) le_rfl le_rfl
    have hpf := pre_fits hF2
    have h0 := hpf.1 0 (by omega)
    have hk1 := hpf.1 (k + 1) (by omega)
    have hdr := disc_repr hd
    refine ⟨hm2, copyFin_spec (enc := enc) (dst + k + 1) hb dst _ _ (by simpa [Nat.add_assoc] using hk1.1)
      (by simpa [Nat.add_assoc] using hk1.2) (by simpa using h0.1) (by simpa using h0.2)
      (by have := hpf.2.2.2.1; omega) hdr⟩
  have hfin' : BlockAt p (o + (lp + le)) (copyFin (dst + k + 1) dst) := by
    rwa [← Nat.add_assoc]
  have hAll := seq_det hPB (straight_det (spec := spec) (w := w) (M := M) _ hfin')
    (fun c _ hc hq => by
      obtain ⟨⟨_, hm, hr⟩, ⟨_, hd⟩⟩ := hq
      exact (keyB c hc.1 hc.2 hm hr hd).2.1)
  rw [copyFin_length] at hAll
  refine ⟨_, hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨-, hF, hx⟩ ⟨hpc, rfl, ⟨⟨hq1, hm, hr⟩, ⟨hq2, hd⟩⟩, -⟩
  obtain ⟨k1, -, k3⟩ := keyB c hF hx hm hr hd
  have hm3 := k3.mid k1 (by omega)
  refine ⟨hpc, rfl, by rw [execs_queries, hq2, hq1], by simpa using hm3, ?_⟩
  rw [← hm.1, ← (Mid.ofDisc hd).1]; exact k3.2.2.2.2

theorem fits_letE {Γ : List (Ty S)} {t u : Ty S} {x : Expr O Γ t} {e : Expr O (t :: Γ) u}
    {ρ : Env Γ} (h : exprFitsW w enc (Expr.letE x e) ρ) :
    exprFitsW w enc x ρ ∧ exprFitsW w enc e (.cons (x.eval ρ) ρ) := by
  simpa only [exprFitsW] using h

/-- **`letE` template.** `x` into slot `dst + 1`, body in frame `(dst + 1) :: offs` into slot
`dst + 2`, then `copyFin (dst + 2) dst`. Time `tX ρ + tB (x.eval ρ :: ρ) + 6`. -/
theorem ExprOK_letE {Γ : List (Ty S)} {t u : Ty S} (x : Expr O Γ t) (e : Expr O (t :: Γ) u)
    (offs : Slots) (dst room o lx le : Nat) (tX : Env Γ → Nat) (tB : Env (t :: Γ) → Nat)
    (hroom : 3 ≤ room)
    (hX : ExprOK w M enc p o lx x offs (dst + 1) (room - 1) tX)
    (hB : ExprOK w M enc p (o + lx) le e ((dst + 1) :: offs) (dst + 2) (room - 2) tB)
    (hfin : BlockAt p (o + lx + le) (copyFin (dst + 2) dst)) :
    ExprOK w M enc p o (lx + le + 6) (Expr.letE x e) offs dst room
      (fun ρ => tX ρ + tB (.cons (x.eval ρ) ρ) + 6) := by
  intro ρ hb ι spec _ _
  obtain ⟨gX, hX⟩ := hX ρ hb (spec := spec)
  have hX' : BlockSpec (spec := spec) w M p o lx
      (fun c => FramePre w enc ρ offs hb dst room (tX ρ + tB (.cons (x.eval ρ) ρ) + 6) c ∧
        exprFitsW w enc (Expr.letE x e) ρ)
      (fun c c' => c' = gX c ∧ (c'.queries = c.queries ∧ Mid dst room (tX ρ) c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem t (x.eval ρ)
          (c'.data.mem (c'.data.regs regFp + (dst + 1)))))
      (tX ρ) (fun c => pure (some (gX c))) :=
    hX.mono (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      (fits_letE h.2.2).1⟩)
    (fun c c' _ ⟨hpc, h1, h2, hd⟩ => ⟨hpc, h1, h2,
      (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega), disc_repr hd⟩)
    le_rfl
  obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ (x.eval ρ) e offs dst room 1
    o lx le (tX ρ) (tX ρ) tB hb (fun _ => exprFitsW w enc (Expr.letE x e) ρ) le_rfl (by omega) gX hX'
    (fun _ h henv => exprFitsW_val w enc x ρ henv (fits_letE h).1) (fun _ h => (fits_letE h).2) hB
    hfin
  refine ⟨g, hg.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' ⟨-, -, -⟩ ⟨hpc, rfl, hq, hm, hr⟩
  exact ⟨hpc, rfl, hq, hm.discipline le_rfl hr⟩

/-! ## 5. Case analysis -/

/-- A block spec with an unsatisfiable precondition. -/
theorem vacuous {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {o len t : Nat} {Pre : RAMCfg numRegs → Prop}
    {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {f : RAMCfg numRegs → OracleComp (unifSpec + spec) (Option (RAMCfg numRegs))}
    (h : ∀ c, ¬ Pre c) : BlockSpec (spec := spec) w M p o len Pre Post t f :=
  ⟨fun c hc => absurd hc.2 (h c), fun c hc => absurd hc.2 (h c)⟩

/-- **Generic two-way case.** Scrutinee `e` into slot `dst + 1`; a straight-line `head` leaves a
decision word `dec mem fp` in `r2` and `0` in `r3`; `branch (r3 < r2)` selects the then-arm
(`r2 > 0`) or the else-arm (`r2 = 0`). Both arms run from the window `[dst, dst + room)` in the
"arm form" (deterministic, `Mid` within `tArm ρ`, result `x.eval ρ` in slot `dst`). -/
theorem caseGen {Γ : List (Ty S)} {ts t : Ty S} (x : Expr O Γ t) (e : Expr O Γ ts)
    (head : List (RAMInstr numRegs)) (dec : (Nat → Nat) → Nat → Nat)
    (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, exprFitsW w enc x ρ → exprFitsW w enc e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) → SafeAll w head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ c.data.regs r2 = 0)
        (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (tArm ρ) c c' ∧
          Repr w enc hb (c'.data.regs regHp) c'.data.mem t (x.eval ρ)
            (c'.data.mem (c.data.regs regFp + dst)))
        (tArm ρ) (fun c => pure (some (g c))))
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι}
      [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
      ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ exprFitsW w enc x ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
          c.data.regs r2 = dec c.data.mem (c.data.regs regFp) ∧ 0 < c.data.regs r2)
        (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (tArm ρ) c c' ∧
          Repr w enc hb (c'.data.regs regHp) c'.data.mem t (x.eval ρ)
            (c'.data.mem (c.data.regs regFp + dst)))
        (tArm ρ) (fun c => pure (some (g c)))) :
    ExprOK w M enc p o (ls + hl + (le + 2 + lt)) x offs dst room
      (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb ι spec _ _
  obtain ⟨gS, hS⟩ := hS ρ hb (spec := spec)
  obtain ⟨gE, hE⟩ := hE ρ hb (spec := spec)
  obtain ⟨gT, hT⟩ := hT ρ hb (spec := spec)
  have hmx : max (tArm ρ) (tArm ρ + 1) = tArm ρ + 1 := max_eq_right (Nat.le_succ _)
  have hS' := hS.mono
    (Pre' := fun c => c.pc = o ∧ (FramePre w enc ρ offs hb dst room
      (tS ρ + (hl + (tArm ρ + 2))) c ∧ exprFitsW w enc x ρ))
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega),
      hfits ρ h.2.2⟩) (fun _ _ _ h => h) le_rfl
  have keyS : ∀ c, FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c →
      FrameDiscipline w enc ts hb (dst + 1) (room - 1) (tS ρ) c (e.eval ρ) (gS c) →
      Mid dst room (tS ρ) c (gS c) ∧
      FramePre w enc ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) ∧
      Repr w enc hb ((gS c).data.regs regHp) (gS c).data.mem ts (e.eval ρ)
        ((gS c).data.mem ((gS c).data.regs regFp + (dst + 1))) := by
    intro c hP hd
    have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    exact ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
      disc_repr hd⟩
  have hH := straight_det (spec := spec) (w := w) (M := M) head hhead
  rw [hhl] at hH
  have hSH := seq_det hS' hH (fun c _ hP hq => by
    obtain ⟨-, k2, k3⟩ := keyS c hP.1 hq.2
    exact hsafe ρ hb _ (FramePre.mono_head k2 (by omega)) k3)
  have hBr := det_ite (spec := spec) (w := w) (M := M) (p := p) (o := o + (ls + hl))
    (RAMCond.lt r3 r2)
    (Pre := fun c => FramePre w enc ρ offs hb dst room (tArm ρ + 2) c ∧ exprFitsW w enc x ρ ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
      c.data.regs r3 = 0 ∧ c.data.regs r2 = dec c.data.mem (c.data.regs regFp))
    hbr hj hT hE
    (fun c ⟨hF, hfit, hr, h3c, h2c⟩ hc => by
      have : 0 < c.data.regs r2 := by simpa [condHolds, h3c] using hc
      exact ⟨FramePre.mono_head hF (by omega), hfit, hr, h2c, this⟩)
    (fun c ⟨hF, hfit, hr, h3c, h2c⟩ hc => by
      have : ¬ 0 < c.data.regs r2 := by simpa [condHolds, h3c] using hc
      exact ⟨FramePre.mono_head hF (by omega), hfit, hr, h2c, Nat.eq_zero_of_not_pos this⟩)
  have hAll := seq_det hSH hBr (fun c _ hP hq => by
    obtain ⟨⟨-, hd⟩, -⟩ := hq
    obtain ⟨-, k2, k3⟩ := keyS c hP.1 hd
    refine ⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) k2) (by omega), hP.2,
      ?_, h3 _, ?_⟩
    · rw [hhp, hmem, hfp]; exact k3
    · rw [h2, hmem, hfp])
  refine ⟨_, hAll.mono (fun _ h => h) ?_ (by dsimp only; omega)⟩
  rintro c c' ⟨-, hP, -⟩ ⟨hpc, rfl, ⟨⟨hqS, hdS⟩, -⟩, hBrP⟩
  obtain ⟨hmS, -, -⟩ := keyS c hP hdS
  have hm2 := mid_congr hmS (hfp _) (hhp _) (hmem _)
  by_cases hcond : condHolds (execs head (gS c)) (RAMCond.lt r3 r2) = true
  · simp only [hcond, ↓reduceIte] at hBrP hpc ⊢
    obtain ⟨hq, hm, hr⟩ := hBrP
    have hm' := hm2.trans (mid_goto_left hm)
    refine ⟨hpc, trivial, hq.trans ((execs_queries _ _).trans hqS), hm'.discipline (by omega) ?_⟩
    rw [← hm2.1]; exact hr
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hBrP hpc ⊢
    obtain ⟨hq, hm, hr⟩ := hBrP
    have hm' := hm2.trans (mid_goto_right (q := o + (ls + hl) + (le + 2 + lt)) (mid_goto_left hm))
    refine ⟨hpc, trivial, hq.trans ((execs_queries _ _).trans hqS), hm'.discipline (by omega) ?_⟩
    rw [← hm2.1]; exact hr

/-- Arm form of an expression block at the parent's window. -/
theorem ExprOK.arm {Γ : List (Ty S)} {t : Ty S} {o len : Nat} {e : Expr O Γ t} {offs : Slots}
    {dst room : Nat} {time : Env Γ → Nat} (h : ExprOK w M enc p o len e offs dst room time)
    (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] :
    ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o len
        (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ exprFitsW w enc e ρ)
        (fun c c' => c' = g c ∧ c'.queries = c.queries ∧ Mid dst room (time ρ) c c' ∧
          Repr w enc hb (c'.data.regs regHp) c'.data.mem t (e.eval ρ)
            (c'.data.mem (c.data.regs regFp + dst)))
        (time ρ) (fun c => pure (some (g c))) := by
  obtain ⟨g, hg⟩ := h ρ hb (spec := spec)
  refine ⟨g, hg.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c c' _ ⟨hpc, h1, h2, hd⟩
  exact ⟨hpc, h1, h2, Mid.ofDisc hd, hd.2.2.2.1⟩

/-- Payload copy: `r2 := slot (dst+1); r2 := mem[r2 + i]; slot (dst+k) := r2`. -/
@[expose] def payloadCopy (dst i k : Nat) : List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 1) ++ loadOff r2 r2 r4 i ++ storeSlot r2 r4 (dst + k)

@[simp] theorem payloadCopy_length (dst i k : Nat) : (payloadCopy dst i k).length = 9 := rfl

theorem payloadCopy_spec {t : Ty S} (dst room i k hb : Nat) (v : t.denote) (c : RAMCfg numRegs)
    (hk1 : 1 ≤ k) (hkr : k < room)
    (hf : ∀ j, j < room → Fits w (dst + j) ∧ Fits w (c.data.regs regFp + (dst + j)))
    (hwin : c.data.regs regFp + dst + room ≤ hb) (_hbh : hb ≤ c.data.regs regHp)
    (hi : Fits w i) (hxi : Fits w (c.data.mem (c.data.regs regFp + (dst + 1)) + i))
    (hr : Repr w enc hb (c.data.regs regHp) c.data.mem t v
      (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i))) :
    SafeAll w (payloadCopy dst i k) c ∧ Mid dst room 0 c (execs (payloadCopy dst i k) c) ∧
    Repr w enc hb ((execs (payloadCopy dst i k) c).data.regs regHp)
      (execs (payloadCopy dst i k) c).data.mem t v
      ((execs (payloadCopy dst i k) c).data.mem
        ((execs (payloadCopy dst i k) c).data.regs regFp + (dst + k))) := by
  have h4 : r4 ≠ regFp := by decide
  have h42 : r4 ≠ r2 := by decide
  set c1 := execs (loadSlot r2 r4 (dst + 1)) c with hc1
  set c2 := execs (loadOff r2 r2 r4 i) c1 with hc2
  set c3 := execs (storeSlot r2 r4 (dst + k)) c2 with hc3
  have ex : execs (payloadCopy dst i k) c = c3 := by
    rw [payloadCopy, execs_append, execs_append]
  have r1 := loadSlot_regs (c := c) r2 r4 (dst + 1) h4
  have m1 := loadSlot_mem (c := c) r2 r4 (dst + 1)
  have r2' := loadOff_regs (c := c1) r2 r2 r4 i h42
  have m2 := loadOff_mem (c := c1) r2 r2 r4 i
  have r3' := storeSlot_regs (c := c2) r2 r4 (dst + k) h4
  have m3 := storeSlot_mem (c := c2) r2 r4 (dst + k) h4 h42
  rw [← hc1] at r1 m1; rw [← hc2] at r2' m2; rw [← hc3] at r3' m3
  have fp1 : c1.data.regs regFp = c.data.regs regFp := by rw [r1]; simp
  have hp1 : c1.data.regs regHp = c.data.regs regHp := by rw [r1]; simp
  have x1 : c1.data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 1)) := by rw [r1]; simp
  have fp2 : c2.data.regs regFp = c.data.regs regFp := by rw [r2']; simp [fp1]
  have hp2 : c2.data.regs regHp = c.data.regs regHp := by rw [r2']; simp [hp1]
  have v2 : c2.data.regs r2 = c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i) := by
    rw [r2']; simp [x1, m1]
  have fp3 : c3.data.regs regFp = c.data.regs regFp := by rw [r3']; simp [fp2]
  have hp3 : c3.data.regs regHp = c.data.regs regHp := by rw [r3']; simp [hp2]
  have mm3 : c3.data.mem = Function.update c.data.mem (c.data.regs regFp + (dst + k))
      (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)) := by
    rw [m3, m2, m1, fp2, v2]
  have hk := hf k hkr
  have h1 := hf 1 (by omega)
  rw [ex]
  refine ⟨?_, ⟨fp3, by rw [hp3], by rw [hp3]; omega, fun a _ hw => ?_⟩, ?_⟩
  · rw [payloadCopy, safeAll_append, safeAll_append, execs_append]
    refine ⟨⟨loadSlot_safe w c r2 r4 (dst + 1) h1.1 h1.2 h4, ?_⟩, ?_⟩
    · rw [← hc1]; exact loadOff_safe w c1 r2 r2 r4 i hi (by rw [x1]; exact hxi) h42
    · rw [← hc1, ← hc2]; exact storeSlot_safe w c2 r2 r4 (dst + k) hk.1 (by rw [fp2]; exact hk.2) h4
  · rw [mm3, Function.update_of_ne (by omega)]
  · rw [hp3, mm3, fp3, Function.update_self]
    exact Repr_update w enc (Or.inl (by omega)) _ _ _ hr

/-- Arm time of `caseOpt`. -/
@[expose] def caseOptArm {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ (.opt t)) (tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (ρ : Env Γ) : Nat :=
  Option.elim (e.eval ρ) (tN ρ) (fun v => 15 + tSo (.cons v ρ))

theorem repr_opt_some {t : Ty S} {hb hp : Nat} {mem : Nat → Nat} {v : t.denote} {x : Nat}
    (h : Repr w enc hb hp mem (.opt t) (some v) x) :
    0 < x ∧ hb ≤ x ∧ x + 1 ≤ hp ∧ Repr w enc hb hp mem t v (mem x) := h

theorem repr_sum_inl {t u : Ty S} {hb hp : Nat} {mem : Nat → Nat} {a : t.denote} {x : Nat}
    (h : Repr w enc hb hp mem (.sum t u) (.inl a) x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 0 ∧ Repr w enc hb hp mem t a (mem (x + 1)) := h

theorem repr_sum_inr {t u : Ty S} {hb hp : Nat} {mem : Nat → Nat} {b : u.denote} {x : Nat}
    (h : Repr w enc hb hp mem (.sum t u) (.inr b) x) :
    0 < x ∧ hb ≤ x ∧ x + 2 ≤ hp ∧ mem x = 1 ∧ Repr w enc hb hp mem u b (mem (x + 1)) := h

/-- **`caseOpt` template.** Scrutinee into slot `dst + 1`; `iteHead`; none-arm: `n` into slot `dst`;
some-arm: payload into slot `dst + 2`, `s` in frame `(dst + 2) :: offs` into slot `dst + 3`, then
`copyFin (dst + 3) dst`. Time `tE + 6 + (tN | 15 + tS)`. -/
theorem ExprOK_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat) (tE tN : Env Γ → Nat)
    (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : ExprOK w M enc p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : ExprOK w M enc p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs) (dst + 3)
      (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    ExprOK w M enc p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Expr.caseOpt e n s) offs dst room
      (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) := by
  refine caseGen (Expr.caseOpt e n s) e (iteHead dst) (fun mem fp => mem (fp + (dst + 1))) offs dst
    room o ls 4 ln (9 + lsb + 6) tE (caseOptArm e tN tSo) (by omega)
    (fun ρ h => by simp only [exprFitsW] at h; exact h.1) hS hhead (iteHead_length dst)
    (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
    (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
    (fun c => (iteHead_facts dst c).2.2.2.1)
    (fun ρ hb c hF _ => by
      have hpf := pre_fits hF
      exact iteHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
    hbr ?_ hj ?_
  · -- none-arm
    intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with _ | v
    · obtain ⟨g, hg⟩ := ExprOK.arm hN ρ hb (spec := spec)
      have ht : caseOptArm e tN tSo ρ = tN ρ := by simp [caseOptArm, hev]
      refine ⟨g, hg.mono (fun c h => ⟨h.1, by rw [← ht]; exact h.2.1, ?_⟩) ?_ (by rw [ht])⟩
      · have := h.2.2.1; simp only [exprFitsW, hev] at this; exact this.2
      · rintro c c' _ ⟨hpc, h1, h2, hm, hr⟩
        have he : (Expr.caseOpt e n s).eval ρ = n.eval ρ := by simp [Expr.eval, hev]
        exact ⟨hpc, h1, h2, by rw [ht]; exact hm, by rw [he]; exact hr⟩
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      have := (repr_opt_some hr).1
      omega
  · -- some-arm
    intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with _ | v
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr
      omega
    · have ht : caseOptArm e tN tSo ρ = 9 + tSo (.cons v ρ) + 6 := by
        simp [caseOptArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseOpt e n s) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 4) + ln + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tSo (.cons v ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 0 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 0 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpc
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, hrx⟩ := repr_opt_some hX.2
          exact (payloadCopy_spec dst room 0 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega)
            (by simpa using hrx)).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, hrx⟩ := repr_opt_some hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 0 2 hb v c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega)
            (by simpa using hrx)
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ v s offs dst room 2
        (o + (ls + 4) + ln + 2) 9 lsb 9 9 tSo hb X (by omega) (by omega) _ hP
        (fun c hX henv => by
          have hfx : exprFitsW w enc e ρ := by
            have := hX.1
            simp only [exprFitsW] at this
            exact this.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c hX => by have := hX.1; simp only [exprFitsW, hev] at this; exact this.2) hB hfin
      refine ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) ?_ (by rw [ht])⟩
      rintro c c' _ ⟨hpc', h1, h2, hm, hr⟩
      have he : (Expr.caseOpt e n s).eval ρ = s.eval (.cons v ρ) := by simp [Expr.eval, hev]
      exact ⟨hpc', h1, h2, by rw [ht]; exact hm, by rw [he]; exact hr⟩

/-- Arm time of `caseSum`. -/
@[expose] def caseSumArm {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.sum t u))
    (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (ρ : Env Γ) : Nat :=
  match e.eval ρ with
  | .inl a => 15 + tL (.cons a ρ)
  | .inr b => 15 + tR (.cons b ρ)

/-- **`caseSum` template.** Scrutinee into slot `dst + 1`; `sumHead` (tag into `r2`); inl-arm
(tag 0): payload into slot `dst + 2`, `l` in frame `(dst + 2) :: offs` into `dst + 3`,
`copyFin (dst + 3) dst`; inr-arm (tag 1) likewise with `r`. Time `tE + 9 + (15 + tL | 15 + tR)`. -/
theorem ExprOK_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) (offs : Slots) (dst room o ls ll lr : Nat)
    (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat) (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : ExprOK w M enc p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : ExprOK w M enc p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    ExprOK w M enc p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Expr.caseSum e l r) offs
      dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) := by
  refine caseGen (Expr.caseSum e l r) e (sumHead dst)
    (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst
    room o ls 7 (9 + ll + 6) (9 + lr + 6) tE (caseSumArm e tL tR) (by omega)
    (fun ρ h => by simp only [exprFitsW] at h; exact h.1) hS hhead (sumHead_length dst)
    (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
    (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
    (fun c => (sumHead_facts dst c).2.2.2.1)
    (fun ρ hb c hF hr => by
      have hpf := pre_fits hF
      have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
        rcases hev : e.eval ρ with a | b
        · rw [hev] at hr; exact (repr_sum_inl hr).2.2.1
        · rw [hev] at hr; exact (repr_sum_inr hr).2.2.1
      exact sumHead_safe dst _ (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega)
        (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega))
    hbr ?_ hj ?_
  · -- else-arm (tag 0): inl
    intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with a | b
    · have ht : caseSumArm e tL tR ρ = 9 + tL (.cons a ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseSum e l r) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl a)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 7) + 1) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tL (.cons a ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 1 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t a
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 1 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpcL
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, -, hrx⟩ := repr_sum_inl hX.2
          exact (payloadCopy_spec dst room 1 2 hb a c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, -, hrx⟩ := repr_sum_inl hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 1 2 hb a c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ a l offs dst room 2
        (o + (ls + 7) + 1) 9 ll 9 9 tL hb X (by omega) (by omega) _ hP
        (fun c hX henv => by
          have hfx : exprFitsW w enc e ρ := by
            have := hX.1
            simp only [exprFitsW] at this
            exact this.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c hX => by have := hX.1; simp only [exprFitsW, hev] at this; exact this.2) hL hfinL
      refine ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) ?_ (by rw [ht])⟩
      rintro c c' _ ⟨hpc', h1, h2, hm, hr⟩
      have he : (Expr.caseSum e l r).eval ρ = l.eval (.cons a ρ) := by simp [Expr.eval, hev]
      exact ⟨hpc', h1, h2, by rw [ht]; exact hm, by rw [he]; exact hr⟩
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      have := (repr_sum_inr hr).2.2.2.1
      omega
  · -- then-arm (tag > 0): inr
    intro ρ hb ι spec _ _
    rcases hev : e.eval ρ with a | b
    · refine ⟨id, vacuous (fun c ⟨_, _, hr, h2c, h0⟩ => ?_)⟩
      have := (repr_sum_inl hr).2.2.2.1
      omega
    · have ht : caseSumArm e tL tR ρ = 9 + tR (.cons b ρ) + 6 := by
        simp only [caseSumArm, hev]; omega
      let X : RAMCfg numRegs → Prop := fun c => exprFitsW w enc (Expr.caseSum e l r) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr b)
          (c.data.mem (c.data.regs regFp + (dst + 1)))
      have hP : BlockSpec (spec := spec) w M p (o + (ls + 7) + (9 + ll + 6) + 2) 9
          (fun c => FramePre w enc ρ offs hb dst room (9 + tR (.cons b ρ) + 6) c ∧ X c)
          (fun c c' => c' = execs (payloadCopy dst 1 2) c ∧ (c'.queries = c.queries ∧
            Mid dst room 9 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem u b
              (c'.data.mem (c'.data.regs regFp + (dst + 2)))))
          9 (fun c => pure (some (execs (payloadCopy dst 1 2) c))) := by
        have h0 := straight_det (spec := spec) (w := w) (M := M) _ hpcR
        rw [payloadCopy_length] at h0
        refine h0.mono (fun c ⟨hpc0, hF, hX⟩ => ⟨hpc0, ?_⟩) ?_ le_rfl
        · have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, -, hrx⟩ := repr_sum_inr hX.2
          exact (payloadCopy_spec dst room 1 2 hb b c (by omega) (by omega) hpf.1 hpf.2.2.2.1
            hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx).1
        · rintro c c' ⟨-, hF, hX⟩ ⟨hpc', rfl, -⟩
          have hpf := pre_fits hF
          obtain ⟨hx0, hbx, hxh, -, hrx⟩ := repr_sum_inr hX.2
          obtain ⟨-, hm, hr⟩ := payloadCopy_spec dst room 1 2 hb b c (by omega) (by omega) hpf.1
            hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
            (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
          exact ⟨hpc', rfl, execs_queries _ _, hm.mono (Nat.zero_le _), hr⟩
      obtain ⟨g, hg⟩ := win_bind (w := w) (M := M) (enc := enc) (p := p) ρ b r offs dst room 2
        (o + (ls + 7) + (9 + ll + 6) + 2) 9 lr 9 9 tR hb X (by omega) (by omega) _ hP
        (fun c hX henv => by
          have hfx : exprFitsW w enc e ρ := by
            have := hX.1
            simp only [exprFitsW] at this
            exact this.1
          have h1 := exprFitsW_val w enc e ρ henv hfx
          rw [hev] at h1; exact h1)
        (fun c hX => by have := hX.1; simp only [exprFitsW, hev] at this; exact this.2) hR hfinR
      refine ⟨g, hg.mono (fun c ⟨hpc0, hF, hfit, hr, _, _⟩ => ⟨hpc0, by rw [← ht]; exact hF,
        hfit, hr⟩) ?_ (by rw [ht])⟩
      rintro c c' _ ⟨hpc', h1, h2, hm, hr⟩
      have he : (Expr.caseSum e l r).eval ρ = r.eval (.cons b ρ) := by simp [Expr.eval, hev]
      exact ⟨hpc', h1, h2, by rw [ht]; exact hm, by rw [he]; exact hr⟩

end Templates

end Computational.Proofs.WordRAM.Compile.Templates.Branch
