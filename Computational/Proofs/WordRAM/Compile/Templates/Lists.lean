/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.WordRAM.Compile.Templates.Common
public import Computational.Proofs.WordRAM.Compile.Templates.Scalar  -- proof-setup: allow-public-import

/-!
# Templates.Lists: list templates of the DSL → word-RAM compiler

Untrusted. Code and `ExprOK` lemmas for the list constructors. A list is a pointer to a header
`[len, cellPtr]`, cons cells are `[head, next]` (`Interface.Repr`).

* `nil_ok`: allocate a header `[0, 0]`; 11 steps.
* `len_ok`: child, then `mem[fp+dst] := mem[mem[fp+dst]]`; child + 5 steps.
* `take_ok`: two children, then a fresh header; child + 19 steps.
* `cons_ok`: two children (`Compose.ExprOK.binary`), then a fresh cell and header; + 28 steps.

Children evaluate into slots of the parent window `[dst, dst + room)`: the first into `dst`,
the second into `dst + 1` (window `[dst + 1, dst + room)`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.Lists

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots FrameRepr Repr
  FrameDiscipline EnvFitsW exprFitsW cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe straight_spec AgreeOn
  Repr_transfer Repr_mono Repr_stable cellPtr_congr cellPtr_succ)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono framePre_child
  framePre_after framePre_bounds repr_after)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost)

/-! ## Scratch registers -/

/-- Scratch register 2. -/
@[expose] def r2 : Fin numRegs := ⟨2, by decide⟩
/-- Scratch register 3. -/
@[expose] def r3 : Fin numRegs := ⟨3, by decide⟩
/-- Scratch register 4. -/
@[expose] def r4 : Fin numRegs := ⟨4, by decide⟩
/-- Scratch register 5. -/
@[expose] def r5 : Fin numRegs := ⟨5, by decide⟩
/-- Scratch register 6. -/
@[expose] def r6 : Fin numRegs := ⟨6, by decide⟩
/-- Scratch register 7. -/
@[expose] def r7 : Fin numRegs := ⟨7, by decide⟩

/-! ## Representation lemmas -/

section ReprLemmas

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

/-- A fresh header `[0, q]` represents `[]`. -/
theorem repr_nil {t : Ty S} {hb hp : Nat} {mem : Nat → Nat} {x : Nat} (hx0 : 0 < x)
    (hbx : hb ≤ x) (hxp : x + 2 ≤ hp) (hm : mem x = 0) :
    Repr w enc hb hp mem (.list t) [] x := by
  simp only [Interface.Repr]
  exact ⟨hx0, hbx, hxp, by simpa using hm, by simp [Fits], fun k hk => by simp at hk⟩

/-- **Fresh header over an existing list (take).** If `y` represents `l` (window `[hb, hp)`),
memory agrees on `[hb, hp)`, and the fresh header `x ≥ hp` holds `[m, mem (y + 1)]` with
`m = min n |l|`, then `x` represents `l.take n` (window `[hb, hp')`). -/
theorem repr_take {t : Ty S} {hb hp hp' : Nat} {mem mem' : Nat → Nat} {l : List t.denote}
    {n x y : Nat} (hr : Repr w enc hb hp mem (.list t) l y) (hm : AgreeOn hb hp mem mem')
    (hhp : hp ≤ x) (hx : x + 2 ≤ hp')
    (h0 : mem' x = min n l.length) (h1 : mem' (x + 1) = mem (y + 1)) :
    Repr w enc hb hp' mem' (.list t) (l.take n) x := by
  simp only [Interface.Repr] at hr ⊢
  obtain ⟨hy0, hby, hyp, hlen, hfit, hcells⟩ := hr
  have hcp : ∀ k, k < l.length →
      cellPtr mem' (mem' (x + 1)) k = cellPtr mem (mem (y + 1)) k := by
    intro k hk
    rw [h1]
    exact cellPtr_congr hm _ k (fun j hj => ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩)
  refine ⟨by omega, by omega, hx, by rw [h0, List.length_take], ?_, fun k hk => ?_⟩
  · simp only [Fits] at hfit ⊢; rw [List.length_take]; exact lt_of_le_of_lt (by omega) hfit
  · have hk' : k < l.length := by rw [List.length_take] at hk; omega
    obtain ⟨h6, h7, h8⟩ := hcells k hk'
    rw [hcp k hk']
    refine ⟨h6, by omega, ?_⟩
    rw [hm _ h6 (by omega)]
    have := Repr_transfer w enc hm (by omega : hp ≤ hp') t _ _ h8
    simpa [List.getElem_take] using this

/-- **Fresh cons.** `y` represents `l`, `hx` represents the head `a`; a fresh cell `z = [hx-word,
mem (y + 1)]` and a fresh header `x = [|l| + 1, z]`, both `≥ hp`, represent `a :: l`. -/
theorem repr_cons {t : Ty S} {hb hp hp' : Nat} {mem mem' : Nat → Nat} {l : List t.denote}
    {a : t.denote} {u x y z : Nat} (hr : Repr w enc hb hp mem (.list t) l y)
    (ha : Repr w enc hb hp mem t a u) (hm : AgreeOn hb hp mem mem')
    (hz : hp ≤ z) (hz' : z + 2 ≤ hp') (hhx : hp ≤ x) (hx : x + 2 ≤ hp')
    (hfit : Fits w (l.length + 1))
    (h0 : mem' x = l.length + 1) (h1 : mem' (x + 1) = z) (hz0 : mem' z = u)
    (hz1 : mem' (z + 1) = mem (y + 1)) :
    Repr w enc hb hp' mem' (.list t) (a :: l) x := by
  simp only [Interface.Repr] at hr ⊢
  obtain ⟨hy0, hby, hyp, hlen, -, hcells⟩ := hr
  have hcp : ∀ k, k < l.length →
      cellPtr mem' (mem' (z + 1)) k = cellPtr mem (mem (y + 1)) k := by
    intro k hk
    rw [hz1]
    exact cellPtr_congr hm _ k (fun j hj => ⟨(hcells j (by omega)).1, (hcells j (by omega)).2.1⟩)
  refine ⟨by omega, by omega, hx, by rw [h0, List.length_cons], by simpa using hfit,
    fun k hk => ?_⟩
  cases k with
  | zero =>
    simp only [cellPtr, h1]
    refine ⟨by omega, hz', ?_⟩
    rw [hz0]; exact Repr_transfer w enc hm (by omega : hp ≤ hp') t a u ha
  | succ k =>
    have hk' : k < l.length := by simp at hk; omega
    have hc : cellPtr mem' (mem' (x + 1)) (k + 1) = cellPtr mem' (mem' (z + 1)) k := by
      simp only [cellPtr, h1]
    obtain ⟨h6, h7, h8⟩ := hcells k hk'
    rw [hc, hcp k hk']
    refine ⟨h6, by omega, ?_⟩
    rw [hm _ h6 (by omega)]
    have := Repr_transfer w enc hm (by omega : hp ≤ hp') t _ _ h8
    simpa using this

end ReprLemmas

/-! ## `len` -/

/-- Tail of `len`: `mem[fp+dst] := mem[mem[fp+dst]]`. -/
@[expose] def lenTail (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .load r3 r2, .load r3 r3, .store r2 r3]

theorem lenTail_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst)) : SafeAll w (lenTail dst) c := by
  simpa [lenTail, SafeAll, Safe, exec, RAMData.set, Function.update, h1, RAMBinOp.eval, r2,
    regFp] using h2

theorem lenTail_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (lenTail dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (lenTail dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (lenTail dst) c).data.mem = Function.update c.data.mem (c.data.regs regFp + dst)
      (c.data.mem (c.data.mem (c.data.regs regFp + dst))) ∧
    (execs (lenTail dst) c).queries = c.queries := by
  simp [lenTail, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, regFp, regHp]

section Templates

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {Γ : List (Ty S)} {p : RAMProgram numRegs}

/-- **`len`.** -/
theorem len_ok {t : Ty S} {o len : Nat} {l : Expr O Γ (.list t)} {offs : Slots} {dst room : Nat}
    {time : Env Γ → Nat} (hroom : 1 ≤ room) (hl : ExprOK w M enc p o len l offs dst room time)
    (hp : BlockAt p (o + len) (lenTail dst)) :
    ExprOK w M enc p o (len + 5) (.len l) offs dst room (fun ρ => time ρ + 5) := by
  intro ρ hb ι spec _ _
  obtain ⟨g, hg⟩ := hl ρ hb (spec := spec)
  have hA := block_mono (Pre' := fun c => FramePre w enc ρ offs hb dst room (time ρ + 5) c ∧
      exprFitsW w enc (.len l) ρ)
    (Post' := fun c c' => FramePre w enc ρ offs hb dst room (time ρ + 5) c ∧
      (c' = g c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb dst room (time ρ) c (l.eval ρ) c'))
    hg (fun c _ h => ⟨framePre_child w enc h.1 le_rfl le_rfl (by omega), h.2⟩)
    (fun c c' _ h _ h' => ⟨h.1, h'⟩) le_rfl
  have hB := straight_spec (spec := spec) w M p (lenTail dst) (o + len) hp
  have hlen : (lenTail dst).length = 5 := rfl
  rw [hlen] at hB
  have := det_seq hA hB (by
    rintro c - ⟨hpre, -⟩ - ⟨-, -, -, hD⟩
    obtain ⟨hb0, hw, hbp, hfit⟩ := framePre_bounds w enc hpre
    have hfp : (g c).data.regs regFp = c.data.regs regFp := hD.1
    exact lenTail_safe w dst (g c) (by simp only [Fits]; omega)
      (by simp only [Fits]; rw [hfp]; omega))
  refine ⟨_, block_mono this (fun _ _ h => h) ?_ le_rfl⟩
  rintro c c'' - - - ⟨⟨hpre, -, hq, hD⟩, rfl, -⟩
  obtain ⟨hb0, hw, hbp, hfit⟩ := framePre_bounds w enc hpre
  obtain ⟨e1, e2, e3, e4⟩ := lenTail_exec dst (g c)
  refine ⟨rfl, by rw [e4, hq], ?_⟩
  simp only [FrameDiscipline] at hD ⊢
  obtain ⟨hfp, hhp1, hhp2, hr, hun⟩ := hD
  rw [e1, e2, e3, hfp]
  refine ⟨rfl, hhp1, by omega, ?_, fun a ha hw' => ?_⟩
  · simp only [Function.update_self]
    simp only [Interface.Repr] at hr ⊢
    exact ⟨hr.2.2.2.1, by simpa [Expr.eval] using hr.2.2.2.2.1⟩
  · rw [Function.update_of_ne (by omega)]
    exact hun a ha hw'

/-! ## `nil` -/

/-- `nil`: `r2 := hp; hp := hp + 2; mem[r2] := 0; mem[r2 + 1] := 0; mem[fp+dst] := r2`. -/
@[expose] def nilCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.copy r2 regHp, .const r3 2, .bin .add regHp regHp r3, .const r4 0, .store r2 r4,
   .const r3 1, .bin .add r3 r2 r3, .store r3 r4, .const r3 dst, .bin .add r3 regFp r3,
   .store r3 r2]

theorem nilCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w (dst + 2))
    (h2 : Fits w (c.data.regs regFp + dst)) (h3 : Fits w (c.data.regs regHp + 2)) :
    SafeAll w (nilCode dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 h3
  have hw0 : w ≠ 0 := by rintro rfl; simp at h3
  simp [nilCode, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    regFp, regHp, Fits]
  omega

theorem nilCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (nilCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (nilCode dst) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (nilCode dst) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp) 0)
        (c.data.regs regHp + 1) 0) (c.data.regs regFp + dst) (c.data.regs regHp) ∧
    (execs (nilCode dst) c).queries = c.queries := by
  simp [nilCode, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, regFp, regHp]

/-- **`nil`.** -/
theorem nil_ok {t : Ty S} {o : Nat} {offs : Slots} {dst room : Nat} (hroom : 1 ≤ room)
    (hp : BlockAt p o (nilCode dst)) :
    ExprOK w M enc p o 11 (.nil (t := t) (Γ := Γ) (O := O)) offs dst room (fun _ => 11) := by
  intro ρ hb ι spec _ _
  refine ⟨execs (nilCode dst), ?_⟩
  have hB := straight_spec (spec := spec) w M p (nilCode dst) o hp
  have hlen : (nilCode dst).length = 11 := rfl
  rw [hlen] at hB
  refine block_mono hB (fun c _ h => ?_) ?_ le_rfl
  · obtain ⟨hb0, hw, hbp, hfit⟩ := framePre_bounds w enc h.1
    have hfit := hfit
    beta_reduce at hfit
    exact nilCode_safe w dst c (by simp only [Fits]; omega) (by simp only [Fits]; omega)
      (by simp only [Fits]; omega)
  rintro c c' - ⟨hpre, -⟩ - rfl
  obtain ⟨hb0, hw, hbp, hfit⟩ := framePre_bounds w enc hpre
  beta_reduce at hfit
  obtain ⟨e1, e2, e3, e4⟩ := nilCode_exec dst c
  refine ⟨rfl, e4, ?_⟩
  simp only [FrameDiscipline]
  rw [e1, e2, e3]
  refine ⟨rfl, by omega, by omega, ?_, fun a ha hw' => ?_⟩
  · rw [Function.update_self]
    refine repr_nil w enc (by omega) hbp (by omega) ?_
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

end Templates

/-! ## `take` -/

/-- Tail of `take` (`n` in slot `dst`, the list header `y` in slot `dst + 1`): allocate a header
`[min n |l|, mem[y + 1]]` (`min` as `a - (a - b)`) and store it to slot `dst`. -/
@[expose] def takeTail (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .load r3 r2,
   .const r4 1, .bin .add r5 r2 r4, .load r5 r5,
   .load r6 r5, .bin .sub r3 r6 r3, .bin .sub r3 r6 r3,
   .bin .add r5 r5 r4, .load r5 r5,
   .copy r6 regHp, .const r4 2, .bin .add regHp regHp r4,
   .store r6 r3, .const r4 1, .bin .add r4 r6 r4, .store r4 r5,
   .store r2 r6]

theorem takeTail_length (dst : Nat) : (takeTail dst).length = 19 := rfl

theorem takeTail_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w (dst + 2))
    (h2 : Fits w (c.data.regs regFp + dst + 1))
    (h3 : Fits w (c.data.mem (c.data.regs regFp + dst + 1) + 1))
    (h4 : Fits w (c.data.regs regHp + 2))
    (h5 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst + 1)))) :
    SafeAll w (takeTail dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 h3 h4 h5
  have hw0 : w ≠ 0 := by rintro rfl; simp at h4
  simp [takeTail, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, regFp, regHp, Fits]
  omega

theorem takeTail_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (takeTail dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (takeTail dst) c).data.regs regHp = c.data.regs regHp + 2 ∧
    (execs (takeTail dst) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem (c.data.regs regHp)
          (c.data.mem (c.data.mem (c.data.regs regFp + dst + 1)) -
            (c.data.mem (c.data.mem (c.data.regs regFp + dst + 1)) -
              c.data.mem (c.data.regs regFp + dst))))
        (c.data.regs regHp + 1) (c.data.mem (c.data.mem (c.data.regs regFp + dst + 1) + 1)))
        (c.data.regs regFp + dst) (c.data.regs regHp) ∧
    (execs (takeTail dst) c).queries = c.queries := by
  simp [takeTail, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, regFp,
    regHp]

section Templates2

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {Γ : List (Ty S)} {p : RAMProgram numRegs}

/-- **`take`.** `n` evaluates into slot `dst` (window `[dst, dst + room)`), then `l` into slot
`dst + 1` (window `[dst + 1, dst + room)`), then `takeTail`: 19 steps. -/
theorem take_ok {t : Ty S} {o lenN lenL : Nat} {n : Expr O Γ .nat} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tn tl : Env Γ → Nat} (hroom : 2 ≤ room)
    (hn : ExprOK w M enc p o lenN n offs dst room tn)
    (hl : ExprOK w M enc p (o + lenN) lenL l offs (dst + 1) (room - 1) tl)
    (hp : BlockAt p (o + lenN + lenL) (takeTail dst)) :
    ExprOK w M enc p o (lenN + lenL + 19) (.take n l) offs dst room
      (fun ρ => tn ρ + tl ρ + 19) := by
  intro ρ hb ι spec _ _
  obtain ⟨gn, hgn⟩ := hn ρ hb (spec := spec)
  obtain ⟨gl, hgl⟩ := hl ρ hb (spec := spec)
  have hA := block_mono
    (Pre' := fun c => FramePre w enc ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧
      exprFitsW w enc (.take n l) ρ)
    (Post' := fun c c' => (FramePre w enc ρ offs hb dst room (tn ρ + tl ρ + 19) c ∧
      exprFitsW w enc (.take n l) ρ) ∧ (c' = gn c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc .nat hb dst room (tn ρ) c (n.eval ρ) c'))
    hgn (fun c _ h => ⟨framePre_child w enc h.1 le_rfl le_rfl (by omega), h.2.1⟩)
    (fun c c' _ h _ h' => ⟨h, h'⟩) le_rfl
  have hAB := det_seq hA hgl (by
    rintro c - ⟨hpre, hfit⟩ - ⟨-, -, -, hD⟩
    exact ⟨framePre_after hpre hD le_rfl le_rfl (by omega) (by omega) (by omega), hfit.2⟩)
  have hp' : BlockAt p (o + (lenN + lenL)) (takeTail dst) := by rw [← Nat.add_assoc]; exact hp
  have hB := straight_spec (spec := spec) w M p (takeTail dst) (o + (lenN + lenL)) hp'
  rw [takeTail_length] at hB
  have hABC := det_seq hAB hB (by
    rintro c - ⟨hpre, -⟩ - ⟨⟨-, -, -, hDn⟩, -, -, -, hDl⟩
    obtain ⟨hb0, hw, hbp, hfit'⟩ := framePre_bounds w enc hpre
    simp only [FrameDiscipline] at hDn hDl
    obtain ⟨fn1, fn2, fn3, -, -⟩ := hDn
    obtain ⟨fl1, fl2, fl3, fl4, -⟩ := hDl
    rw [fn1] at fl1 fl4
    simp only [Interface.Repr] at fl4
    obtain ⟨-, -, yp, ylen, yfit, -⟩ := fl4
    simp only [Fits] at yfit
    rw [← ylen] at yfit
    refine takeTail_safe w dst _ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Fits, fl1, Nat.add_assoc] at yp yfit ⊢ <;> omega)
  refine ⟨_, block_mono hABC (fun _ _ h => h) ?_ (by beta_reduce; omega)⟩
  rintro c c'' - - - ⟨⟨⟨⟨hpre, -⟩, -, hqn, hDn⟩, -, -, hql, hDl⟩, rfl, -⟩
  obtain ⟨hb0, hw, hbp, hfit'⟩ := framePre_bounds w enc hpre
  obtain ⟨e1, e2, e3, e4⟩ := takeTail_exec dst (gl (gn c))
  refine ⟨rfl, by rw [e4, hql, hqn], ?_⟩
  simp only [FrameDiscipline] at hDn hDl ⊢
  obtain ⟨fn1, fn2, fn3, fn4, fn5⟩ := hDn
  obtain ⟨fl1, fl2, fl3, fl4, fl5⟩ := hDl
  rw [fn1] at fl1 fl4 fl5
  rw [fl1] at e1 e3
  simp only [Nat.add_assoc] at e3 fl4 fl5
  simp only [Interface.Repr] at fn4
  have hnv : (gl (gn c)).data.mem (c.data.regs regFp + dst) = n.eval ρ := by
    rw [fl5 _ (by omega) (Or.inl (by omega))]; exact fn4.1
  have hlen : (gl (gn c)).data.mem ((gl (gn c)).data.mem (c.data.regs regFp + (dst + 1))) =
      (l.eval ρ).length := by
    have := fl4; simp only [Interface.Repr] at this; exact this.2.2.2.1
  rw [e1, e2, e3]
  refine ⟨rfl, by omega, by omega, ?_, fun a ha hw' => ?_⟩
  · rw [Function.update_self]
    have := repr_take w enc fl4 (mem' := Function.update (Function.update (Function.update
        (gl (gn c)).data.mem ((gl (gn c)).data.regs regHp)
          ((gl (gn c)).data.mem ((gl (gn c)).data.mem (c.data.regs regFp + (dst + 1))) -
            ((gl (gn c)).data.mem ((gl (gn c)).data.mem (c.data.regs regFp + (dst + 1))) -
              (gl (gn c)).data.mem (c.data.regs regFp + dst))))
        ((gl (gn c)).data.regs regHp + 1)
          ((gl (gn c)).data.mem ((gl (gn c)).data.mem (c.data.regs regFp + (dst + 1)) + 1)))
        (c.data.regs regFp + dst) ((gl (gn c)).data.regs regHp))
      (n := n.eval ρ) (x := (gl (gn c)).data.regs regHp)
      (fun a h1 h2 => by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)])
      le_rfl le_rfl ?_ ?_
    · simpa [Expr.eval] using this
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, hnv, hlen]
      omega
    · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), fl5 a (by omega) (by omega), fn5 a ha hw']

end Templates2

/-! ## `cons` -/

/-- Finisher of `cons` (head word in slot `dst + 1`, list header `y` in slot `dst + 2`): a fresh
cell `z = [u, mem[y + 1]]` and a fresh header `z + 2 = [mem[y] + 1, z]`, stored to slot `dst`. -/
@[expose] def consTail (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r2 dst, .bin .add r2 regFp r2, .const r3 1, .const r7 2, .bin .add r4 r2 r7,
   .load r4 r4, .bin .add r5 r4 r3, .load r5 r5, .load r6 r4, .bin .add r6 r6 r3,
   .bin .add r4 r2 r3, .load r4 r4,
   .copy r7 regHp, .const r3 4, .bin .add regHp regHp r3, .store r7 r4,
   .const r3 1, .bin .add r3 r7 r3, .store r3 r5,
   .const r3 2, .bin .add r3 r7 r3, .store r3 r6,
   .const r3 3, .bin .add r3 r7 r3, .store r3 r7,
   .const r3 2, .bin .add r3 r7 r3, .store r2 r3]

theorem consTail_length (dst : Nat) : (consTail dst).length = 28 := rfl

theorem consTail_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w (dst + 2))
    (h2 : Fits w (c.data.regs regFp + dst + 2))
    (h3 : Fits w (c.data.mem (c.data.regs regFp + dst + 2) + 1))
    (h4 : Fits w (c.data.regs regHp + 4))
    (h5 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst + 2)) + 1)) :
    SafeAll w (consTail dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 h3 h4 h5
  have hw0 : w ≠ 0 := by rintro rfl; simp at h4
  simp [consTail, SafeAll, Safe, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4,
    r5, r6, r7, regFp, regHp, Fits]
  omega

theorem consTail_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (consTail dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (consTail dst) c).data.regs regHp = c.data.regs regHp + 4 ∧
    (execs (consTail dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update (Function.update
        c.data.mem (c.data.regs regHp) (c.data.mem (c.data.regs regFp + dst + 1)))
        (c.data.regs regHp + 1) (c.data.mem (c.data.mem (c.data.regs regFp + dst + 2) + 1)))
        (c.data.regs regHp + 2) (c.data.mem (c.data.mem (c.data.regs regFp + dst + 2)) + 1))
        (c.data.regs regHp + 3) (c.data.regs regHp))
        (c.data.regs regFp + dst) (c.data.regs regHp + 2) ∧
    (execs (consTail dst) c).queries = c.queries := by
  simp [consTail, exec, RAMData.set, Function.update, RAMBinOp.eval, r2, r3, r4, r5, r6, r7,
    regFp, regHp]

section Templates3

variable {S : Sig} {O : Ops S} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
  {Γ : List (Ty S)} {p : RAMProgram numRegs}

/-- **`cons`.** `x` evaluates into slot `dst + 1`, `l` into slot `dst + 2`
(`Compose.ExprOK.binary`), then `consTail`: 28 steps, 4 fresh words. -/
theorem cons_ok {t : Ty S} {o lx ll : Nat} {x : Expr O Γ t} {l : Expr O Γ (.list t)}
    {offs : Slots} {dst room : Nat} {tx tl : Env Γ → Nat} (hroom : 3 ≤ room)
    (hx : ExprOK w M enc p o lx x offs (dst + 1) (room - 1) tx)
    (hl : ExprOK w M enc p (o + lx) ll l offs (dst + 2) (room - 2) tl)
    (hp : BlockAt p (o + lx + ll) (consTail dst)) :
    ExprOK w M enc p o (lx + ll + 28) (.cons x l) offs dst room
      (fun ρ => tx ρ + tl ρ + 28) := by
  have h := Computational.Proofs.WordRAM.Compile.Compose.ExprOK.binary (.cons x l) x l offs dst room o lx ll tx tl (consTail dst)
    hroom hx hl hp (fun ρ h => ⟨h.1, h.2.1⟩) ?_ ?_
  · simpa only [consTail_length] using h
  · intro ρ hb c hpre hfit _ hrl
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    simp only [consTail_length] at hh
    simp only [Interface.Repr] at hrl
    obtain ⟨-, -, yp, ylen, yfit, -⟩ := hrl
    have hfl := hfit.2.2
    simp only [Fits] at yfit hfl
    have hk2 := hk 2 (by omega)
    have hh4 := hh 4 (by omega)
    rw [← ylen] at hfl
    refine consTail_safe w dst c hk2.1 ?_ ?_ hh4 ?_ <;>
      simp only [Fits, Nat.add_assoc] at hk2 hh4 yp hfl ⊢ <;> omega
  · intro ρ hb c hpre hfit hrx hrl
    obtain ⟨hk, hh, hb0, hw, hbh⟩ := pre_fits hpre
    simp only [consTail_length] at hh
    have hfl := hfit.2.2
    obtain ⟨e1, e2, e3, e4⟩ := consTail_exec dst c
    simp only [Nat.add_assoc] at e3
    have hrl' := hrl
    simp only [Interface.Repr] at hrl'
    obtain ⟨-, -, yp, ylen, -, -⟩ := hrl'
    simp only [FinPost]
    rw [e1, e2, e3]
    refine ⟨rfl, by omega, by rw [consTail_length]; omega, fun a ha hne => ?_, ?_⟩
    · rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · rw [Function.update_self]
      have hag : AgreeOn hb (c.data.regs regHp) c.data.mem
          (Function.update (Function.update (Function.update (Function.update (Function.update
            c.data.mem (c.data.regs regHp) (c.data.mem (c.data.regs regFp + (dst + 1))))
            (c.data.regs regHp + 1) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 2)) + 1)))
            (c.data.regs regHp + 2) (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 2))) + 1))
            (c.data.regs regHp + 3) (c.data.regs regHp))
            (c.data.regs regFp + dst) (c.data.regs regHp + 2)) := by
        intro a h1 h2
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      refine repr_cons w enc hrl hrx hag (z := c.data.regs regHp) (x := c.data.regs regHp + 2)
        le_rfl (by omega) (by omega) (by omega) (by simpa [Expr.eval] using hfl) ?_ ?_ ?_ ?_
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self, ylen]
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]

end Templates3

end Computational.Proofs.WordRAM.Compile.Templates.Lists
