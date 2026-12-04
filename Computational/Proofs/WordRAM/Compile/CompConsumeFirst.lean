/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompListLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.ListAppend  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: the `Comp.consumeFirstM` loop template

Untrusted. Code layout, `CompOKG`, `GenOKC` (`genC_consumeFirstM`, `35 ≤ B`), and code-size
`GenW` (`genW_consumeFirstM`) for `Comp.consumeFirstM K l p mk`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompConsumeFirst

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface consumeFirstML bits)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some obind_congr mem_support_obind
  runIn runIn_sub runIn_out InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data condHolds
  spec_branch spec_jump)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline EnvFitsW ValFitsW exprFitsW cellPtr wireSpec wireEval AnsPred ansGuard guardRun
  wireEvalA gsupp)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe AgreeOn Repr_transfer
  cellPtr_congr cellPtr_succ execs_queries)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  repr_keep straight_det seq_det)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt map_obind obind_map
  obind_pure_comp guardRun_pure guardRun_obind map_fst_obind)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 pre_fits fits_one)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead iteHead_length iteHead_safe
  iteHead_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopCode_length loopFn
  loopFn_queries loop_det)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (r6 r7 r8 r9 r10 r11 r12 r14 r15
  cellPtr_add appBody appBody_exec appBody_safe)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK loopX)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)
open Computational.Proofs.WordRAM.Compile.CompIter (JSpec_ofPointwise mid_upd)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt chain_keep repr_of_chain
  valFitsW_of_mem_take listLoopInit listLoopInit_length listLoopInit_chain wideSum_listLoopInit
  stepCursor stepCursor_length stepCursor_chain sp_stepCursor cntDec cntDec_length cntDec_facts
  cntDec_safe sp_cntDec)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP wideSum_of_smallP
  sp_iteHead sp_branch sp_jump offs_cons GenW)

attribute [local simp] listLoopInit_length stepCursor_length cntDec_length iteHead_length

/-! ## 1. Expression cost positivity, guarded `consumeFirstML` algebra, and time recurrence -/

section Alg

theorem expr_cost_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ e.cost
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .nat _ => by simp only [Expr.cost, bits]; omega
  | _, _, .add a _ | _, _, .sub a _ | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .lt a _ | _, _, .eqN a _ | _, _, .not a | _, _, .and a _ | _, _, .ite a _ _
  | _, _, .pair a _ | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a
  | _, _, .some a | _, _, .caseOpt a _ _ | _, _, .caseSum a _ _ | _, _, .letE a _
  | _, _, .op _ a | _, _, .cons a _ | _, _, .len a | _, _, .take _ a | _, _, .appendL _ a _
  | _, _, .findB _ a _ | _, _, .anyB _ a _ | _, _, .mapB _ a _ | _, _, .foldrB _ a _ _
  | _, _, .tconst a | _, _, .tget a _ | _, _, .tset a _ _ => by
      have := expr_cost_pos a; simp only [Expr.cost]; omega

section Guard

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} (A : AnsPred I)

theorem wireEval_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (ρ : Env Γ) :
    wireEval (Comp.consumeFirstM K l p mk) ρ =
      consumeFirstML (fun x => wireEval p (.cons x ρ)) (fun x => mk.eval (.cons x ρ))
        ((l.eval ρ).take K) := rfl

theorem guard_cfm_nil {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mark : α → α) :
    (simulateQ (ansGuard I A) (consumeFirstML f mark [])).run = pure (some (false, [])) := by
  simp [consumeFirstML]

theorem guard_cfm_cons {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mark : α → α) (y : α) (xs : List α) :
    (simulateQ (ansGuard I A) (consumeFirstML f mark (y :: xs))).run =
      obind (simulateQ (ansGuard I A) (f y)).run (fun b =>
        if b then pure (some (true, mark y :: xs))
        else Option.map (fun r => (r.1, y :: r.2)) <$>
          (simulateQ (ansGuard I A) (consumeFirstML f mark xs)).run) := by
  simp only [consumeFirstML, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  refine bind_congr (fun o => ?_)
  rcases o with _ | b
  · simp
  · cases b
    · simp only [Option.elim, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, OptionT.run_bind,
        Option.elimM, simulateQ_pure, OptionT.run_pure, map_eq_bind_pure_comp]
      congr 1; funext o'; rcases o' with _ | r <;> rfl
    · simp

theorem gsupp_cfm_nil {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mark : α → α) :
    (false, []) ∈ gsupp I A (consumeFirstML f mark []) := by
  change some (false, []) ∈ support (simulateQ (ansGuard I A) (consumeFirstML f mark [])).run
  rw [guard_cfm_nil]; simp

theorem gsupp_cfm_true {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mark : α → α) {y : α} {xs : List α}
    (hy : true ∈ gsupp I A (f y)) :
    (true, mark y :: xs) ∈ gsupp I A (consumeFirstML f mark (y :: xs)) := by
  change some (true, mark y :: xs) ∈
    support (simulateQ (ansGuard I A) (consumeFirstML f mark (y :: xs))).run
  rw [guard_cfm_cons]; unfold obind
  exact (mem_support_bind_iff _ _ _).2 ⟨some true, hy, by simp⟩

theorem gsupp_cfm_false {α : Type}
    (f : α → OracleComp (unifSpec + wireSpec I) Bool) (mark : α → α) {y : α} {xs : List α}
    {r : Bool × List α} (hy : false ∈ gsupp I A (f y))
    (hr : r ∈ gsupp I A (consumeFirstML f mark xs)) :
    (r.1, y :: r.2) ∈ gsupp I A (consumeFirstML f mark (y :: xs)) := by
  change some (r.1, y :: r.2) ∈
    support (simulateQ (ansGuard I A) (consumeFirstML f mark (y :: xs))).run
  rw [guard_cfm_cons]; unfold obind
  refine (mem_support_bind_iff _ _ _).2 ⟨some false, hy, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, support_map, Set.mem_image]
  exact ⟨some r, hr, rfl⟩

end Guard

/-- Worst-case step budget of `[o_loop, o_end)` starting at index `j` with remaining non-empty
suffix `y :: xs`. -/
@[expose] def cfmSearchTime {α : Type} (tP tM : α → Nat) : Nat → α → List α → Nat
  | j, y, [] => 16 + tP y + max (tM y + 30 + 10 * j) 26
  | j, y, z :: zs =>
      16 + tP y + max (tM y + 30 + 10 * j) (8 + cfmSearchTime tP tM (j + 1) z zs)

/-- Worst-case step budget after `gl` on `L = (l.eval ρ).take K`. -/
@[expose] def cfmListTime {α : Type} (tP tM : α → Nat) : List α → Nat
  | [] => 34
  | y :: xs => 23 + cfmSearchTime tP tM 0 y xs

theorem cfmSearchTime_le {α : Type} (tP tM Xp Xm : α → Nat) (B cp cm : Nat)
    (hB35 : 35 ≤ B) (hcm : 1 ≤ cm) :
    ∀ (xs : List α) (y : α) (j : Nat),
      (∀ u ∈ y :: xs, tP u ≤ B * cp + Xp u ∧ tM u ≤ B * cm + Xm u) →
      cfmSearchTime tP tM j y xs ≤
        (y :: xs).length * (B * (cp + cm + 1)) +
          ((y :: xs).map (fun u => Xp u + Xm u)).sum + (12 + 46 * j)
  | [], y, j, h => by
      obtain ⟨hp, hm⟩ := h y (List.mem_cons_self ..)
      have hBm : B ≤ B * cm := Nat.le_mul_of_pos_right B hcm
      have key : 1 * (B * (cp + cm + 1)) = B * cp + B * cm + B := by ring
      simp only [cfmSearchTime, List.length_cons, List.length_nil, Nat.zero_add,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, key]
      omega
  | z :: zs, y, j, h => by
      obtain ⟨hp, hm⟩ := h y (List.mem_cons_self ..)
      have ih := cfmSearchTime_le tP tM Xp Xm B cp cm hB35 hcm zs z (j + 1)
        (fun u hu => h u (List.mem_cons_of_mem y hu))
      have hBm : B ≤ B * cm := Nat.le_mul_of_pos_right B hcm
      have key : (zs.length + 1 + 1) * (B * (cp + cm + 1)) =
          (B * cp + B * cm + B) + (zs.length + 1) * (B * (cp + cm + 1)) := by ring
      simp only [cfmSearchTime, List.length_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [key]
      omega

theorem cfmListTime_le {α : Type} (K : Nat) (l : List α) (tP tM Xp Xm : α → Nat)
    (B cp cm : Nat) (hB35 : 35 ≤ B) (hcm : 1 ≤ cm)
    (h : ∀ u ∈ l.take K, tP u ≤ B * cp + Xp u ∧ tM u ≤ B * cm + Xm u) :
    cfmListTime tP tM (l.take K) ≤
      K * (B * (cp + cm + 1)) + B + loopX K l (fun u => Xp u + Xm u) := by
  have hlen : (l.take K).length ≤ K := by rw [List.length_take]; exact Nat.min_le_left _ _
  unfold loopX
  cases hL : l.take K with
  | nil =>
      simp only [cfmListTime, List.map_nil, List.sum_nil]
      omega
  | cons y xs =>
      have hs := cfmSearchTime_le tP tM Xp Xm B cp cm hB35 hcm xs y 0 (by simpa [hL] using h)
      rw [hL] at hlen
      have hmul : (y :: xs).length * (B * (cp + cm + 1)) ≤ K * (B * (cp + cm + 1)) :=
        Nat.mul_le_mul_right _ hlen
      simp only [cfmListTime, Nat.mul_zero, Nat.add_zero] at hs ⊢
      omega

end Alg

/-! ## 2. Result representations (`NotFound` and `Found`) -/

section ReprLemmas

variable {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)

/-- **Not-found representation.** Fresh header `H = hp` holds `[L.length, q₀]` and fresh pair
`P = hp + 2` holds `[0, H]`; then `P` represents `(false, L)` at `hp + 4`. -/
theorem repr_cfm_notFound {t : Ty S} {hb hp q₀ : Nat} {m mF : Nat → Nat} {L : List t.denote}
    (hb0 : 0 < hb) (hbh : hb ≤ hp) (hfit : Fits w L.length)
    (hc : ChainAt w enc hb hp m t L q₀) (hag : AgreeOn hb hp m mF)
    (hH0 : mF hp = L.length) (hH1 : mF (hp + 1) = q₀)
    (hP0 : mF (hp + 2) = 0) (hP1 : mF (hp + 3) = hp) :
    Repr w enc hb (hp + 4) mF (.prod .bool (.list t)) (false, L) (hp + 2) := by
  have hc' : ChainAt w enc hb (hp + 4) mF t L (mF (hp + 1)) := by
    rw [hH1]
    exact ChainAt.transfer w enc hag (by omega) hc
  have hrL : Repr w enc hb (hp + 4) mF (.list t) L hp :=
    repr_of_chain w enc (by omega) hbh (by omega) hH0 hfit hc'
  refine ⟨by omega, by omega, by omega, hP0, ?_⟩
  rw [show (hp + 2) + 1 = hp + 3 by omega, hP1]
  exact hrL

/-- **Found representation.** Starting at `P = hp_gm`, `H = P + 2`, `C_j = P + 4 + 2 * j`, and
`hpF = P + 6 + 2 * j` (`j = pref.length`, `L = pref ++ (x :: xs)`): `P` holds `[1, H]`, `H` holds
`L.length`, fresh prefix cells `0 .. j - 1` copy the first `j` cells from `q₀`, cell `C_j` holds
`[yw, q']` (`yw` representing `y`, `q'` chaining `xs`), and `[hb, P)` agrees with `m_gm`. Then `P`
represents `(true, pref ++ (y :: xs))` at `hpF`. -/
theorem repr_cfm_found {t : Ty S} {hb P q₀ q' yw : Nat} {m mF : Nat → Nat}
    {pref xs : List t.denote} {x y : t.denote}
    (hb0 : 0 < hb) (hbh : hb ≤ P) (hfit : Fits w (pref ++ (x :: xs)).length)
    (hcL : ChainAt w enc hb P m t (pref ++ (x :: xs)) q₀)
    (hry : Repr w enc hb P m t y yw)
    (hcxs : ChainAt w enc hb P m t xs q')
    (hag : AgreeOn hb P m mF)
    (hP0 : mF P = 1) (hP1 : mF (P + 1) = P + 2)
    (hH0 : mF (P + 2) = (pref ++ (x :: xs)).length)
    (hcells : ∀ i, i < pref.length →
      mF ((P + 2) + 1 + 2 * i) = (P + 2) + 2 + 2 * i ∧
      mF ((P + 2) + 2 + 2 * i) = m (cellPtr m q₀ i))
    (hCj_link : mF ((P + 2) + 1 + 2 * pref.length) = (P + 2) + 2 + 2 * pref.length)
    (hCj_val : mF ((P + 2) + 2 + 2 * pref.length) = yw)
    (hCj_nxt : mF ((P + 2) + 2 + 2 * pref.length + 1) = q') :
    Repr w enc hb (P + 6 + 2 * pref.length) mF (.prod .bool (.list t))
      (true, pref ++ (y :: xs)) P := by
  set j := pref.length
  set H := P + 2
  set hpF := P + 6 + 2 * j
  have hlen_eq : (pref ++ (y :: xs)).length = (pref ++ (x :: xs)).length := by simp
  have hcp : ∀ k, k ≤ j → cellPtr mF (mF (H + 1)) k = mF (H + 1 + 2 * k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [cellPtr_succ, ih (by omega), (hcells k (by omega)).1]
      congr 1; omega
  refine ⟨by omega, hbh, by omega, hP0, ?_⟩
  rw [hP1]
  refine ⟨by omega, by omega, by omega, by rw [hH0, hlen_eq], by rw [hlen_eq]; exact hfit,
    fun k hk => ?_⟩
  by_cases hkj : k < j
  · rw [hcp k hkj.le, (hcells k hkj).1, (hcells k hkj).2]
    have hkL : k < (pref ++ (x :: xs)).length := by simp; omega
    obtain ⟨-, -, hrk⟩ := hcL k hkL
    refine ⟨by omega, by omega, ?_⟩
    have htr := Repr_transfer w enc hag (by omega : P ≤ hpF) t _ _ hrk
    have hge1 : (pref ++ (y :: xs))[k]'hk = pref[k]'hkj := List.getElem_append_left hkj
    have hge2 : (pref ++ (x :: xs))[k]'hkL = pref[k]'hkj := List.getElem_append_left hkj
    simpa [List.get_eq_getElem, hge1, hge2] using htr
  · by_cases hkeq : k = j
    · subst hkeq
      rw [hcp j le_rfl, hCj_link]
      refine ⟨by omega, by omega, ?_⟩
      rw [hCj_val]
      have htr := Repr_transfer w enc hag (by omega : P ≤ hpF) t y yw hry
      have hge : (pref ++ (y :: xs))[j]'hk = y := by
        rw [List.getElem_append_right (le_refl j)]
        simp [j]
      simpa [List.get_eq_getElem, hge] using htr
    · obtain ⟨d, rfl⟩ : ∃ d, k = (j + 1) + d := ⟨k - (j + 1), by omega⟩
      have hd : d < xs.length := by simp [j] at hk; omega
      have hcp_j1 : cellPtr mF (mF (H + 1)) (j + 1) = q' := by
        rw [cellPtr_succ, hcp j le_rfl, hCj_link, hCj_nxt]
      have hcbd : cellPtr mF (mF (H + 1)) ((j + 1) + d) = cellPtr m q' d := by
        rw [cellPtr_add, hcp_j1]
        exact cellPtr_congr hag q' d (fun i hi =>
          ⟨(hcxs i (by omega)).1, (hcxs i (by omega)).2.1⟩)
      rw [hcbd]
      obtain ⟨c1, c2, c3⟩ := hcxs d hd
      refine ⟨c1, by omega, ?_⟩
      rw [hag _ c1 (by omega)]
      have htr := Repr_transfer w enc hag (by omega : P ≤ hpF) t _ _ c3
      have hge : (pref ++ (y :: xs))[(j + 1) + d]'hk = xs[d]'hd := by
        rw [List.getElem_append_right (by omega : pref.length ≤ (j + 1) + d)]
        have hidx : (j + 1) + d - pref.length = d + 1 := by omega
        simp [hidx]
      simpa [List.get_eq_getElem, hge] using htr

end ReprLemmas

/-! ## 3. Straight-line blocks and the prefix-copy finisher `foundTail` -/

section Blocks

theorem listLoopInit_r4 (K curSlot cntSlot : Nat) (c : RAMCfg numRegs) :
    (execs (listLoopInit K curSlot cntSlot) c).data.regs r4 = c.data.regs regFp + cntSlot := by
  simp [listLoopInit, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, regFp]

/-- Copy `q₀` (`slot(dst + 1)`) to `slot(dst + 3)` and `n` (`r2`) to `slot(dst + 4)`, entering with
`r4 = fp + (dst + 2)` from `listLoopInit K (dst + 1) (dst + 2)`. -/
@[expose] def cfmCopyInit : List (RAMInstr numRegs) :=
  [.const r6 1, .bin .sub r5 r4 r6, .load r5 r5,
   .bin .add r4 r4 r6, .store r4 r5,
   .bin .add r4 r4 r6, .store r4 r2]

@[simp] theorem cfmCopyInit_length : cfmCopyInit.length = 7 := rfl

theorem cfmCopyInit_facts {dst : Nat} (c : RAMCfg numRegs)
    (hr4 : c.data.regs r4 = c.data.regs regFp + (dst + 2)) :
    let fp := c.data.regs regFp
    (execs cfmCopyInit c).data.mem =
      Function.update (Function.update c.data.mem
        (fp + (dst + 3)) (c.data.mem (fp + (dst + 1))))
        (fp + (dst + 4)) (c.data.regs r2) ∧
    (execs cfmCopyInit c).data.regs regFp = fp ∧
    (execs cfmCopyInit c).data.regs regHp = c.data.regs regHp := by
  have ha1 : (c.data.regs regFp + (dst + 2)) + 1 = c.data.regs regFp + (dst + 3) := by omega
  have ha2 : (c.data.regs regFp + (dst + 3)) + 1 = c.data.regs regFp + (dst + 4) := by omega
  simp [r4, regFp] at hr4 ha1 ha2
  simp [cfmCopyInit, exec, RAMData.set, RAMBinOp.eval, r2, r4, r5, r6, regFp, regHp, hr4,
    ha1, ha2]

theorem cfmCopyInit_safe {w dst : Nat} (c : RAMCfg numRegs)
    (hr4 : c.data.regs r4 = c.data.regs regFp + (dst + 2))
    (h1 : Fits w 1) (ha : Fits w (c.data.regs regFp + (dst + 4))) :
    SafeAll w cfmCopyInit c := by
  simp only [Fits, regFp] at h1 ha
  have hw0 : w ≠ 0 := by rintro rfl; simp at ha
  simp [r4, regFp] at hr4
  simp [cfmCopyInit, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r4, r5, r6, Fits,
    hr4, hw0]
  omega

/-- Not-found allocation core (17 instructions, followed by `.jump o_end`): allocates `H = hp`
(`[n, q₀]`) and `P = hp + 2` (`[0, H]`), advances `hp` by `4`, writes `P` to `slot dst`. -/
@[expose] def nfCore (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r4 dst, .bin .add r4 regFp r4, .const r6 1,
   .bin .add r7 r4 r6, .load r5 r7,
   .bin .add r7 r7 r6, .load r2 r7,
   .store regHp r2,
   .bin .add r9 regHp r6, .store r9 r5,
   .bin .add r9 r9 r6, .const r3 0, .store r9 r3,
   .bin .add r10 r9 r6, .store r10 regHp,
   .bin .add regHp r10 r6, .store r4 r9]

@[simp] theorem nfCore_length (dst : Nat) : (nfCore dst).length = 17 := rfl

theorem nfCore_exec (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let hp := c.data.regs regHp
    (execs (nfCore dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update (Function.update
        c.data.mem hp (c.data.mem (fp + (dst + 2))))
        (hp + 1) (c.data.mem (fp + (dst + 1))))
        (hp + 2) 0)
        (hp + 3) hp)
        (fp + dst) (hp + 2) ∧
    (execs (nfCore dst) c).data.regs regFp = fp ∧
    (execs (nfCore dst) c).data.regs regHp = hp + 4 := by
  simp [nfCore, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r9, r10, regFp, regHp,
    Nat.add_assoc]

theorem nfCore_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (h1 : Fits w dst) (h2 : Fits w (c.data.regs regFp + (dst + 2)))
    (h3 : Fits w (c.data.regs regHp + 4)) :
    SafeAll w (nfCore dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 h3
  have hw0 : w ≠ 0 := by rintro rfl; simp at h3
  simp [nfCore, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r9, r10,
    regFp, regHp, Fits, Nat.add_assoc, hw0]
  omega

/-- Setup of the found finisher (24 instructions): loads `q₀`, `n`, `q'`, `j = n - k`, `yw`,
writes `P = hp` into `slot dst`, initializes `P = [1, H]` and `H = [n, _]` (`H = P + 2`), sets
`r14 = H + 1`, `regHp = P + 4`, `r10 = 0`, `r6 = 1`, `r11 = 2`. -/
@[expose] def foundSetup (dst : Nat) : List (RAMInstr numRegs) :=
  [.const r4 dst, .bin .add r4 regFp r4, .const r6 1, .const r11 2,
   .bin .add r2 r4 r6, .load r15 r2,
   .bin .add r2 r2 r6, .load r7 r2,
   .bin .add r2 r2 r6, .load r12 r2,
   .bin .add r2 r2 r6, .load r9 r2, .bin .sub r9 r7 r9,
   .bin .add r2 r2 r11, .load r5 r2,
   .store r4 regHp,
   .store regHp r6, .bin .add r3 regHp r6,
   .bin .add regHp regHp r11, .store r3 regHp,
   .store regHp r7, .bin .add r14 regHp r6,
   .bin .add regHp regHp r11, .const r10 0]

@[simp] theorem foundSetup_length (dst : Nat) : (foundSetup dst).length = 24 := rfl

theorem foundSetup_exec (dst : Nat) (c : RAMCfg numRegs) :
    let fp := c.data.regs regFp
    let P := c.data.regs regHp
    (execs (foundSetup dst) c).data.mem =
      Function.update (Function.update (Function.update (Function.update c.data.mem
        (fp + dst) P) P 1) (P + 1) (P + 2)) (P + 2) (c.data.mem (fp + (dst + 2))) ∧
    (execs (foundSetup dst) c).data.regs regFp = fp ∧
    (execs (foundSetup dst) c).data.regs regHp = P + 4 ∧
    (execs (foundSetup dst) c).data.regs r5 = c.data.mem (fp + (dst + 6)) ∧
    (execs (foundSetup dst) c).data.regs r6 = 1 ∧
    (execs (foundSetup dst) c).data.regs r9 =
      c.data.mem (fp + (dst + 2)) - c.data.mem (fp + (dst + 4)) ∧
    (execs (foundSetup dst) c).data.regs r10 = 0 ∧
    (execs (foundSetup dst) c).data.regs r11 = 2 ∧
    (execs (foundSetup dst) c).data.regs r12 = c.data.mem (fp + (dst + 3)) ∧
    (execs (foundSetup dst) c).data.regs r14 = P + 3 ∧
    (execs (foundSetup dst) c).data.regs r15 = c.data.mem (fp + (dst + 1)) := by
  simp [foundSetup, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r9, r10, r11, r12,
    r14, r15, regFp, regHp, Nat.add_assoc]

theorem foundSetup_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs)
    (h1 : Fits w dst) (h2 : Fits w (c.data.regs regFp + (dst + 6)))
    (hn : Fits w (c.data.mem (c.data.regs regFp + (dst + 2))))
    (hhp : Fits w (c.data.regs regHp + 4)) :
    SafeAll w (foundSetup dst) c := by
  simp only [Fits, regFp, regHp] at h1 h2 hn hhp
  have hw0 : w ≠ 0 := by rintro rfl; simp at hhp
  simp [foundSetup, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r9,
    r10, r11, r12, r14, r15, regFp, regHp, Fits, Nat.add_assoc, hw0]
  omega

/-- Final replacement cell `[yw, q']` at `C_j = regHp` (5 instructions). -/
@[expose] def foundFin : List (RAMInstr numRegs) :=
  [.store r14 regHp, .store regHp r5, .bin .add r3 regHp r6,
   .store r3 r12, .bin .add regHp regHp r11]

@[simp] theorem foundFin_length : foundFin.length = 5 := rfl

theorem foundFin_exec (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (h11 : c.data.regs r11 = 2) :
    let Cj := c.data.regs regHp
    (execs foundFin c).data.mem =
      Function.update (Function.update (Function.update c.data.mem
        (c.data.regs r14) Cj) Cj (c.data.regs r5)) (Cj + 1) (c.data.regs r12) ∧
    (execs foundFin c).data.regs regFp = c.data.regs regFp ∧
    (execs foundFin c).data.regs regHp = Cj + 2 := by
  simp [r6, r11] at h6 h11
  simp [foundFin, exec, RAMData.set, RAMBinOp.eval, r3, r5, r6, r11, r12, r14, regFp, regHp, h6,
    h11]

theorem foundFin_safe {w : Nat} (c : RAMCfg numRegs) (h6 : c.data.regs r6 = 1)
    (h11 : c.data.regs r11 = 2) (hhp : Fits w (c.data.regs regHp + 2)) :
    SafeAll w foundFin c := by
  simp only [Fits, regHp] at hhp
  simp [r6, r11] at h6 h11
  simp [foundFin, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r3, r5, r6, r11, r12, r14,
    regHp, Fits, h6, h11]
  omega

theorem appBody_r5 (c : RAMCfg numRegs) :
    (execs appBody c).data.regs r5 = c.data.regs r5 := by
  simp [appBody, exec, RAMData.set, r5, r6, r7, r8, r9, r11, r14, r15, regHp]

/-- Complete found finisher after `gm` (`24 + 10 + 5 = 39` instructions). -/
@[expose] def foundTail (dst o_ft : Nat) : List (RAMInstr numRegs) :=
  foundSetup dst ++ loopCode r9 r10 (o_ft + 24) appBody ++ foundFin

@[simp] theorem foundTail_length (dst o_ft : Nat) : (foundTail dst o_ft).length = 39 := by
  simp [foundTail, foundSetup_length, loopCode_length, appBody, foundFin_length]

/-- Deterministic model of `foundTail`. -/
@[expose] def foundTailG (dst o_ft : Nat) (c : RAMCfg numRegs) : RAMCfg numRegs :=
  let sc := execs (foundSetup dst) c
  execs foundFin (loopFn (o_ft + 24) (o_ft + 34) appBody (sc.data.regs r9) sc)

/-- Copy-loop invariant for `consumeFirstM`'s prefix rebuild (`H = P + 2`). -/
@[expose] def CfmCopyInv (w fp P q₀ q' yw j : Nat) (m0 : Nat → Nat) (k : Nat)
    (d : RAMData numRegs) : Prop :=
  let H := P + 2
  d.regs regFp = fp ∧ d.regs r5 = yw ∧ d.regs r6 = 1 ∧ d.regs r10 = 0 ∧ d.regs r11 = 2 ∧
  d.regs r12 = q' ∧ d.regs r9 = k ∧ k ≤ j ∧ P + 6 + 2 * j < 2 ^ w ∧
  (∀ i, i < j → cellPtr m0 q₀ i + 2 ≤ P) ∧
  d.regs regHp = H + 2 + 2 * (j - k) ∧ d.regs r14 = H + 1 + 2 * (j - k) ∧
  d.regs r15 = cellPtr m0 q₀ (j - k) ∧ (∀ a, a ≤ H → d.mem a = m0 a) ∧
  ∀ i, i < j - k → d.mem (H + 1 + 2 * i) = H + 2 + 2 * i ∧
    d.mem (H + 2 + 2 * i) = m0 (cellPtr m0 q₀ i)

theorem cfmCopy_step {w fp P q₀ q' yw j : Nat} {m0 : Nat → Nat} {k : Nat} (c : RAMCfg numRegs)
    (h : CfmCopyInv w fp P q₀ q' yw j m0 (k + 1) c.data) :
    SafeAll w appBody c ∧ CfmCopyInv w fp P q₀ q' yw j m0 k (execs appBody c).data := by
  obtain ⟨hfp, h5, h6, h10, h11, h12, h9, hk, hfit, hcb, hhp, h14, h15, hm, hcells⟩ := h
  have hq := hcb (j - (k + 1)) (by omega)
  obtain ⟨e1, e2, e3, -, -, e6, e7, e8, e9, e10, e11, e12⟩ := appBody_exec c h6 h11
  have er5 := appBody_r5 c
  refine ⟨appBody_safe c h6 h11 (by simp only [Fits]; omega) (by simp only [Fits]; omega)
    (by simp only [Fits]; omega), ?_⟩
  refine ⟨by omega, by omega, e6, by omega, e8, by omega, by omega, by omega, hfit, hcb,
    by omega, by omega, ?_, fun a ha => ?_, fun i hi => ?_⟩
  · rw [e12, h15, show j - k = j - (k + 1) + 1 by omega, cellPtr_succ, hm _ (by omega)]
  · rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm a ha]
  · rw [e1]
    by_cases hij : i < j - (k + 1)
    · obtain ⟨c1, c2⟩ := hcells i hij
      refine ⟨?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), c1]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), c2]
    · obtain rfl : i = j - (k + 1) := by omega
      refine ⟨?_, ?_⟩
      · rw [show (P + 2) + 1 + 2 * (j - (k + 1)) = c.data.regs r14 by omega,
          Function.update_self, hhp]
      · rw [Function.update_of_ne (by omega),
          show (P + 2) + 2 + 2 * (j - (k + 1)) = c.data.regs regHp by omega,
          Function.update_self, h15, hm _ (by omega)]

section TailSpecs

variable {S : Sig} {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}

theorem nfCore_post {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {L : List t.denote} {hb dst room s T : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 7 ≤ room) (hs : s + 18 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀) (hm : Mid dst room s c₀ c)
    (hfitL : Fits w L.length)
    (hslot2 : c.data.mem (c.data.regs regFp + (dst + 2)) = L.length)
    (hcL : ChainAt w enc hb (c.data.regs regHp) c.data.mem t L
      (c.data.mem (c.data.regs regFp + (dst + 1)))) :
    SafeAll w (nfCore dst) c ∧
      FrameDiscipline w enc (.prod .bool (.list t)) hb dst room T c₀ (false, L)
        (execs (nfCore dst) c) := by
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, hh, hb0, hw, hbh⟩ := pre_fits hP1
  have hf0 := hf 0 (by omega)
  have hf2 := hf 2 (by omega)
  have hh4 := hh 4 (by omega)
  have hsafe := nfCore_safe dst c (by simpa using hf0.1) (by simpa [Nat.add_assoc] using hf2.2) hh4
  obtain ⟨e1, e2, e3⟩ := nfCore_exec dst c
  set fp := c.data.regs regFp
  set hp := c.data.regs regHp
  have hag : AgreeOn hb hp c.data.mem (execs (nfCore dst) c).data.mem := by
    intro a ha1 ha2
    rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have hmid : Mid dst room (s + 4) c₀ (execs (nfCore dst) c) := by
    obtain ⟨m1, m2, m3, m4⟩ := hm
    refine ⟨e2.trans m1, by omega, by omega, fun a ha hwin => ?_⟩
    rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), m4 a ha hwin]
  refine ⟨hsafe, hmid.discipline (by omega) ?_⟩
  rw [← hm.1, e1, e3, Function.update_self]
  refine repr_cfm_notFound w enc hb0 hbh hfitL hcL hag ?_ ?_ ?_ ?_
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self,
      hslot2]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]

/-- Precondition of `foundTail` at `c` (right after `gm` wrote `y`'s word into `slot(dst + 6)`). -/
@[expose] def FoundTailPre {Γ : List (Ty S)} (ρ : Env Γ) (offs : Slots) (hb dst room s T : Nat)
    {t : Ty S} (pref xs : List t.denote) (x y : t.denote) (c₀ c : RAMCfg numRegs) : Prop :=
  FramePre w enc ρ offs hb dst room T c₀ ∧
  Mid dst room s c₀ c ∧
  s + (30 + 10 * pref.length) ≤ T ∧
  Fits w (pref ++ (x :: xs)).length ∧
  c.data.mem (c.data.regs regFp + (dst + 2)) = (pref ++ (x :: xs)).length ∧
  c.data.mem (c.data.regs regFp + (dst + 4)) = (x :: xs).length ∧
  ChainAt w enc hb (c.data.regs regHp) c.data.mem t (pref ++ (x :: xs))
    (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
  ChainAt w enc hb (c.data.regs regHp) c.data.mem t xs
    (c.data.mem (c.data.regs regFp + (dst + 3))) ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem t y
    (c.data.mem (c.data.regs regFp + (dst + 6)))

theorem foundTail_spec {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {p : RAMProgram numRegs}
    {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room s T o_ft : Nat} {pref xs : List t.denote} {x y : t.denote}
    {c₀ : RAMCfg numRegs} (hroom : 7 ≤ room)
    (hp : BlockAt p o_ft (foundTail dst o_ft)) :
    BlockSpec (spec := spec) w M p o_ft 39
      (FoundTailPre (w := w) (enc := enc) ρ offs hb dst room s T pref xs x y c₀)
      (fun c c' => c' = foundTailG dst o_ft c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.prod .bool (.list t)) hb dst room T c₀
          (true, pref ++ (y :: xs)) c')
      (30 + 10 * pref.length)
      (fun c => pure (some (foundTailG dst o_ft c))) := by
  set j := pref.length
  simp only [foundTail] at hp
  have hS := straight_det (spec := spec) (w := w) (M := M) (p := p) (foundSetup dst) (by blk_get hp)
  rw [foundSetup_length] at hS
  have hF := straight_det (spec := spec) (w := w) (M := M) (p := p) foundFin
    (by blk_get hp [foundSetup_length, loopCode_length, appBody])
  rw [foundFin_length] at hF
  let InvL : RAMCfg numRegs → Nat → RAMData numRegs → Prop := fun sc k d =>
    CfmCopyInv w (sc.data.regs regFp) (sc.data.regs regHp - 4) (sc.data.regs r15)
      (sc.data.regs r12) (sc.data.regs r5) j sc.data.mem k d
  let PreL : RAMCfg numRegs → Prop := fun sc => sc.data.regs r9 = j ∧ InvL sc j sc.data
  have hL := loop_det (spec := spec) (w := w) (M := M) (p := p) (o := o_ft + 24)
    r9 r10 appBody j (fun sc => sc.data.regs r9) PreL InvL (by blk_get hp [foundSetup_length])
    (fun sc hsc => hsc.1.le) (fun sc hsc => hsc.1 ▸ hsc.2)
    (fun _ _ _ hI => ⟨hI.2.2.2.2.2.2.1, hI.2.2.2.1⟩) (fun _ _ c1 hI => cfmCopy_step c1 hI)
  have hbL : appBody.length = 8 := rfl
  rw [hbL] at hL
  have hS' := hS.mono
    (Pre' := fun c => c.pc = o_ft ∧
      FoundTailPre (w := w) (enc := enc) ρ offs hb dst room s T pref xs x y c₀ c)
    (fun c ⟨hpc, hft⟩ => by
      obtain ⟨hP, hm, hs, hfitL, hs2, -, -, -, -⟩ := hft
      have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
      obtain ⟨hf, hh, -, -, -⟩ := pre_fits hP1
      exact ⟨hpc, foundSetup_safe dst c (by simpa using (hf 0 (by omega)).1)
        (by simpa [Nat.add_assoc] using (hf 6 (by omega)).2)
        (by rw [hs2]; exact hfitL) (hh 4 (by omega))⟩)
    (fun _ _ _ h => h) le_rfl
  have hSL := seq_det hS' hL
    (fun c _ hft _ => by
      obtain ⟨hP, hm, hs, hfitL, hs2, hs4, hcL, -, -⟩ := hft
      have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
      obtain ⟨-, hh, hb0, hw, hbh⟩ := pre_fits hP1
      have hh_all := hh (6 + 2 * j) (by omega)
      simp only [Fits] at hh_all
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := foundSetup_exec dst c
      have hj_eq : (execs (foundSetup dst) c).data.regs r9 = j := by
        rw [e6, hs2, hs4]; simp; rfl
      refine ⟨hj_eq, rfl, rfl, e5, e7, e8, rfl, hj_eq, le_rfl, ?_, ?_, ?_, ?_, ?_,
        fun _ _ => rfl, fun _ hi => by omega⟩
      · rw [e3]; omega
      · intro i hi
        have hiL : i < (pref ++ (x :: xs)).length := by simp at hi ⊢; omega
        obtain ⟨c1, c2, -⟩ := hcL i hiL
        have hag0 : AgreeOn hb (c.data.regs regHp) c.data.mem
            (execs (foundSetup dst) c).data.mem := by
          intro a ha1 ha2
          rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hcp_eq : cellPtr (execs (foundSetup dst) c).data.mem
            ((execs (foundSetup dst) c).data.regs r15) i =
            cellPtr c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1))) i := by
          rw [e11]
          exact cellPtr_congr hag0 _ i (fun u hu => by
            have huL : u < (pref ++ (x :: xs)).length := by omega
            exact ⟨(hcL u huL).1, (hcL u huL).2.1⟩)
        rw [hcp_eq, e3]; omega
      · rw [e3]; omega
      · rw [e3, e10]; omega
      · simp [cellPtr])
  have hAll := seq_det hSL hF (fun c _ _ ⟨_, hI⟩ => by
    obtain ⟨-, -, g6, -, g11, -, -, -, gfit, -, ghp, -, -, -, -⟩ := hI
    exact foundFin_safe _ g6 g11 (by simp only [Fits]; omega))
  rw [show 24 + (j * 10 + 1) + 5 = 30 + 10 * j by omega,
    show 24 + (8 + 2) + 5 = 39 by omega] at hAll
  refine (hAll.congr_f (fun _ _ => rfl)).mono (fun _ h => h) ?_ le_rfl
  rintro c c'' ⟨-, hft⟩ ⟨hpc'', rfl, ⟨-, hI⟩, -⟩
  refine ⟨hpc'', rfl, by simp [execs_queries, loopFn_queries], ?_⟩
  · set cL := loopFn (o_ft + 24) (o_ft + 24 + 8 + 2) appBody
      ((execs (foundSetup dst) c).data.regs r9) (execs (foundSetup dst) c)
    obtain ⟨hP, hm, hs, hfitL, hs2, hs4, hcL, hcxs, hry⟩ := hft
    have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
    obtain ⟨-, -, hb0, hw, hbh⟩ := pre_fits hP1
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := foundSetup_exec dst c
    obtain ⟨lfp, l5, l6, -, l11, l12, -, -, -, -, lhp, l14, -, lm, lcells⟩ := hI
    obtain ⟨f1, f2, f3⟩ := foundFin_exec cL l6 l11
    set fp := c.data.regs regFp
    set P := c.data.regs regHp
    have hP_sub : (execs (foundSetup dst) c).data.regs regHp - 4 = P := by rw [e3]; omega
    rw [hP_sub] at lhp l14 lm lcells
    rw [e2] at lfp
    rw [e4] at l5
    rw [e9] at l12
    have hCj_eq : cL.data.regs regHp = (P + 2) + 2 + 2 * j := by rw [lhp]; omega
    have hr14_eq : cL.data.regs r14 = (P + 2) + 1 + 2 * j := by rw [l14]; omega
    have hag_sc : AgreeOn hb P c.data.mem (execs (foundSetup dst) c).data.mem := by
      intro a ha1 ha2
      rw [e1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hag_F : AgreeOn hb P c.data.mem (execs foundFin cL).data.mem := by
      intro a ha1 ha2
      rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm a (by omega), hag_sc a ha1 ha2]
    have hmidF : Mid dst room (s + (6 + 2 * j)) c₀ (execs foundFin cL) := by
      obtain ⟨m1, m2, m3, m4⟩ := hm
      refine ⟨(f2.trans lfp).trans m1, by omega, by omega, fun a ha hwin => ?_⟩
      rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm a (by omega), e1,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), m4 a ha hwin]
    refine hmidF.discipline (by omega) ?_
    have hdst_eq : (execs foundFin cL).data.mem (c₀.data.regs regFp + dst) = P := by
      rw [← hm.1, f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm _ (by omega), e1,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    rw [hdst_eq, f3, hCj_eq]
    have heq_hp : (P + 2) + 2 + 2 * j + 2 = P + 6 + 2 * j := by omega
    rw [heq_hp]
    refine repr_cfm_found w enc hb0 hbh hfitL hcL hry hcxs hag_F ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm P (by omega), e1,
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm (P + 1) (by omega), e1,
        Function.update_of_ne (by omega), Function.update_self]
    · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), lm (P + 2) (le_refl _), e1, Function.update_self, hs2]
    · intro i hi
      obtain ⟨ci1, ci2⟩ := lcells i (by omega)
      have hcp_i : cellPtr (execs (foundSetup dst) c).data.mem
          ((execs (foundSetup dst) c).data.regs r15) i =
          cellPtr c.data.mem (c.data.mem (fp + (dst + 1))) i := by
        rw [e11]
        exact cellPtr_congr hag_sc _ i (fun u hu => by
          have huL : u < (pref ++ (x :: xs)).length := by simp at hi ⊢; omega
          exact ⟨(hcL u huL).1, (hcL u huL).2.1⟩)
      have hci_bound : cellPtr c.data.mem (c.data.mem (fp + (dst + 1))) i + 2 ≤ P := by
        have hiL : i < (pref ++ (x :: xs)).length := by simp at hi ⊢; omega
        exact (hcL i hiL).2.1
      refine ⟨?_, ?_⟩
      · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), ci1]
      · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), ci2, hcp_i, hag_sc _ ?_ (by omega)]
        have hiL : i < (pref ++ (x :: xs)).length := by simp at hi ⊢; omega
        exact (hcL i hiL).1
    · rw [f1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        ← hr14_eq, Function.update_self, hCj_eq]
    · rw [f1, Function.update_of_ne (by omega), ← hCj_eq, Function.update_self, l5]
    · rw [f1, ← hCj_eq, Function.update_self, l12]

end TailSpecs

end Blocks

/-! ## 4. The `consumeFirstM` template (`CompOKG_consumeFirstM`) -/

section RunInSteps

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

theorem runIn_straight {lo hi a : Nat} {is : List (RAMInstr numRegs)}
    (hblk : BlockAt p a is) (hsub : lo ≤ a ∧ a + is.length ≤ hi)
    {c : RAMCfg numRegs} (hpc : c.pc = a) (hsafe : SafeAll w is c) (Td' : Nat)
    (hTd' : c.time + is.length ≤ Td') :
    runIn (spec := spec) w M p lo hi Td' c = runIn w M p lo hi Td' (execs is c) := by
  have hS := straight_det (spec := spec) (w := w) (M := M) is hblk
  rw [runIn_sub (spec := spec) w M p (a := a) (b := a + is.length) Td' hsub c,
    hS.run c ⟨hpc, hsafe⟩ Td' hTd', obind_pure_some]

theorem runIn_det {lo hi a la tA : Nat} {Pre : RAMCfg numRegs → Prop}
    {P : RAMCfg numRegs → RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    (hS : BlockSpec (spec := spec) w M p a la Pre (fun c c' => c' = g c ∧ P c c') tA
      (fun c => pure (some (g c))))
    (hsub : lo ≤ a ∧ a + la ≤ hi) {c : RAMCfg numRegs} (hpc : c.pc = a) (hpre : Pre c) :
    ((g c).pc = a + la ∧ (g c).time ≤ c.time + tA ∧ P c (g c)) ∧
    ∀ Td', c.time + tA ≤ Td' →
      runIn (spec := spec) w M p lo hi Td' c = runIn w M p lo hi Td' (g c) := by
  obtain ⟨⟨g1, -, g3⟩, g2⟩ := hS.post c ⟨hpc, hpre⟩ (g c) (by simp)
  refine ⟨⟨g1, g2, g3⟩, fun Td' hTd' => ?_⟩
  rw [runIn_sub (spec := spec) w M p (a := a) (b := a + la) Td' hsub c,
    hS.run c ⟨hpc, hpre⟩ Td' hTd', obind_pure_some]

theorem runIn_branch {lo hi a t : Nat} {cnd : RAMCond numRegs}
    (hbr : p[a]? = some (.branch cnd t)) (ht : t ≠ a) (hsub : lo ≤ a ∧ a + 1 ≤ hi)
    {c : RAMCfg numRegs} (hpc : c.pc = a) (Td' : Nat) (hTd' : c.time + 1 ≤ Td') :
    runIn (spec := spec) w M p lo hi Td' c =
      runIn w M p lo hi Td' (goto c (if condHolds c cnd then t else a + 1)) := by
  have hS := spec_branch (spec := spec) (w := w) (M := M) (p := p) (o := a) cnd t hbr ht
  rw [runIn_sub (spec := spec) w M p (a := a) (b := a + 1) Td' hsub c,
    hS.run c hpc Td' hTd', obind_pure_some]

theorem runIn_jump {lo hi a t : Nat}
    (hj : p[a]? = some (.jump t)) (ht : t ≠ a) (hsub : lo ≤ a ∧ a + 1 ≤ hi)
    {c : RAMCfg numRegs} (hpc : c.pc = a) (Td' : Nat) (hTd' : c.time + 1 ≤ Td') :
    runIn (spec := spec) w M p lo hi Td' c = runIn w M p lo hi Td' (goto c t) := by
  have hS := spec_jump (spec := spec) (w := w) (M := M) (p := p) (o := a) t hj ht
  rw [runIn_sub (spec := spec) w M p (a := a) (b := a + 1) Td' hsub c,
    hS.run c hpc Td' hTd', obind_pure_some]

theorem runIn_jspec {α : Type} {lo hi a la tA : Nat}
    {Pre : RAMCfg numRegs → Prop} {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + spec) (Option (α × RAMCfg numRegs))}
    (hJ : JSpec (spec := spec) w M p a la Pre D tA F) (hsub : lo ≤ a ∧ a + la ≤ hi)
    {c : RAMCfg numRegs} (hpc : c.pc = a) (hpre : Pre c) (Td' : Nat)
    (hTd' : c.time + tA ≤ Td') :
    runIn (spec := spec) w M p lo hi Td' c =
      obind (F c) (fun vc => runIn w M p lo hi Td' vc.2) := by
  rw [runIn_sub (spec := spec) w M p (a := a) (b := a + la) Td' hsub c,
    hJ.run c hpc hpre Td' hTd', obind_map]

end RunInSteps

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem frameDisc_data {t : Ty S} {hb dst room Td : Nat} {c₀ c c' : RAMCfg numRegs} {v : t.denote}
    (hc : c.data = c'.data)
    (hd : FrameDiscipline w enc t hb dst room Td c₀ v c) :
    FrameDiscipline w enc t hb dst room Td c₀ v c' := by
  unfold FrameDiscipline at hd ⊢; rw [← hc]; exact hd

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem child_framePre {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots}
    {hb dst room s head Td : Nat} {y : t.denote} {c₀ c : RAMCfg numRegs}
    (hroom : 7 ≤ room) (hs : s + head ≤ Td)
    (hP : FramePre w enc ρ offs hb dst room Td c₀)
    (hm : Mid dst room s c₀ c)
    (hry : Repr w enc hb (c.data.regs regHp) c.data.mem t y
      (c.data.mem (c.data.regs regFp + (dst + 5))))
    (hvy : ValFitsW w enc t y) :
    FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) head c := by
  have hF' := FramePre.mono_head
    (pre_of_mid (dst' := dst + 6) (room' := room - 6) hP hm (by omega) (by omega) (by omega))
    (by omega : head ≤ Td - s)
  obtain ⟨-, ho, -⟩ := hP
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hF'
  refine ⟨⟨hry, hF1⟩, ?_, hb1, hw1, hbh1, hfit1, ⟨hvy, henv1⟩⟩
  intro o' ho'
  rcases List.mem_cons.mp ho' with rfl | ho'
  · omega
  · have := ho o' ho'; omega

/-- Joint RAM + value model of the `[o_loop, o_loop + (lp + lm + 81))` search region starting with
scanned prefix `pref` and non-empty remaining suffix `y :: xs`. -/
@[expose] def cfmLoopModel {α : Type} (dst o_loop lp lm : Nat)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : α → RAMCfg numRegs → RAMCfg numRegs)
    (mark : α → α) :
    List α → α → List α → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option ((Bool × List α) × RAMCfg numRegs))
  | pref, y, [], c =>
      let c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
      obind (Fp y c₁) (fun bc =>
        let c₂ := execs (iteHead (dst + 5)) bc.2
        if bc.1 then
          let c₃ := goto c₂ (o_loop + 42 + lp)
          pure (some ((true, pref ++ [mark y]),
            foundTailG dst (o_loop + 42 + lp + lm) (gM y c₃)))
        else
          let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
          let c₄ := execs (nfCore dst) (goto c₃ (o_loop + 24 + lp))
          pure (some ((false, pref ++ [y]), goto c₄ (o_loop + (lp + lm + 81)))))
  | pref, y, z :: zs, c =>
      let c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
      obind (Fp y c₁) (fun bc =>
        let c₂ := execs (iteHead (dst + 5)) bc.2
        if bc.1 then
          let c₃ := goto c₂ (o_loop + 42 + lp)
          pure (some ((true, pref ++ (mark y :: z :: zs)),
            foundTailG dst (o_loop + 42 + lp + lm) (gM y c₃)))
        else
          let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
          cfmLoopModel dst o_loop lp lm Fp gM mark (pref ++ [y]) z zs (goto c₃ o_loop))

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem guard_cfmLoopModel {α : Type} (dst o_loop lp lm : Nat)
    (f : α → OracleComp (unifSpec + wireSpec I) Bool)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : α → RAMCfg numRegs → RAMCfg numRegs)
    (mark : α → α)
    (hFp : ∀ y c, Option.map Prod.fst <$> guardRun I A (Fp y c) =
      (simulateQ (ansGuard I A) (f y)).run) :
    ∀ (xs : List α) (pref : List α) (y : α) (c : RAMCfg numRegs),
      Option.map Prod.fst <$>
        guardRun I A (cfmLoopModel dst o_loop lp lm Fp gM mark pref y xs c) =
      Option.map (fun r => (r.1, pref ++ r.2)) <$>
        (simulateQ (ansGuard I A) (consumeFirstML f mark (y :: xs))).run
  | [], pref, y, c => by
      simp only [cfmLoopModel]
      rw [guardRun_obind, guard_cfm_cons, guard_cfm_nil]
      let G : Bool → RAMCfg numRegs →
          OracleComp (unifSpec + wireSpec I) (Option ((Bool × List α) × RAMCfg numRegs)) :=
        fun b c' =>
          let c₂ := execs (iteHead (dst + 5)) c'
          guardRun I A
            (if b then
              pure (some ((true, pref ++ [mark y]),
                foundTailG dst (o_loop + 42 + lp + lm) (gM y (goto c₂ (o_loop + 42 + lp)))))
            else
              let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
              let c₄ := execs (nfCore dst) (goto c₃ (o_loop + 24 + lp))
              pure (some ((false, pref ++ [y]), goto c₄ (o_loop + (lp + lm + 81)))))
      let H : Bool → OracleComp (unifSpec + wireSpec I) (Option (Bool × List α)) := fun b =>
        if b then pure (some (true, pref ++ [mark y])) else pure (some (false, pref ++ [y]))
      refine (map_fst_obind (guardRun I A (Fp y _)) G H (fun b c' => ?_)).trans ?_
      · cases b <;> simp [G, H, guardRun_pure]
      · rw [hFp, map_obind]
        refine obind_congr _ (fun b _ => ?_)
        cases b <;> simp [H]
  | z :: zs, pref, y, c => by
      simp only [cfmLoopModel]
      rw [guardRun_obind, guard_cfm_cons]
      let G : Bool → RAMCfg numRegs →
          OracleComp (unifSpec + wireSpec I) (Option ((Bool × List α) × RAMCfg numRegs)) :=
        fun b c' =>
          let c₂ := execs (iteHead (dst + 5)) c'
          guardRun I A
            (if b then
              pure (some ((true, pref ++ (mark y :: z :: zs)),
                foundTailG dst (o_loop + 42 + lp + lm) (gM y (goto c₂ (o_loop + 42 + lp)))))
            else
              let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
              cfmLoopModel dst o_loop lp lm Fp gM mark (pref ++ [y]) z zs (goto c₃ o_loop))
      let H : Bool → OracleComp (unifSpec + wireSpec I) (Option (Bool × List α)) := fun b =>
        if b then pure (some (true, pref ++ (mark y :: z :: zs)))
        else Option.map (fun r => (r.1, (pref ++ [y]) ++ r.2)) <$>
          (simulateQ (ansGuard I A) (consumeFirstML f mark (z :: zs))).run
      refine (map_fst_obind (guardRun I A (Fp y _)) G H (fun b c' => ?_)).trans ?_
      · cases b with
        | true => simp [G, H, guardRun_pure]
        | false =>
            simpa [G, H] using guard_cfmLoopModel dst o_loop lp lm f Fp gM mark hFp zs
              (pref ++ [y]) z _
      · rw [hFp, map_obind]
        refine obind_congr _ (fun b _ => ?_)
        cases b with
        | true => simp [H]
        | false =>
            simp only [H, Bool.false_eq_true, ↓reduceIte, Functor.map_map, Option.map_map]
            congr 1; funext o'; cases o' <;> simp [List.append_assoc]

/-- Loop invariant at `o_loop` with scanned prefix `pref` and remaining non-empty suffix
`y :: xs`. -/
@[expose] def CfmSearchInv {Γ : List (Ty S)} {t : Ty S}
    (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (tp tm : Env (t :: Γ) → Nat)
    (ρ : Env Γ) (offs : Slots) (hb dst room s Td : Nat)
    (pref : List t.denote) (y : t.denote) (xs : List t.denote)
    (c₀ c : RAMCfg numRegs) : Prop :=
  FramePre w enc ρ offs hb dst room Td c₀ ∧
  Mid dst room s c₀ c ∧
  s + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) pref.length y xs ≤ Td ∧
  Fits w (pref ++ (y :: xs)).length ∧
  c.data.mem (c.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length ∧
  c.data.mem (c.data.regs regFp + (dst + 4)) = (y :: xs).length ∧
  ChainAt w enc hb (c.data.regs regHp) c.data.mem t (pref ++ (y :: xs))
    (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
  ChainAt w enc hb (c.data.regs regHp) c.data.mem t (y :: xs)
    (c.data.mem (c.data.regs regFp + (dst + 3))) ∧
  ∀ u ∈ y :: xs,
    ValFitsW w enc t u ∧ compFitsW w enc A pComp (.cons u ρ) ∧ exprFitsW w enc mk (.cons u ρ)

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
theorem CfmSearchInv.data {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td : Nat}
    {pref : List t.denote} {y : t.denote} {xs : List t.denote}
    {c₀ c c' : RAMCfg numRegs} (hc : c.data = c'.data)
    (h : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y xs c₀ c) :
    CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y xs c₀ c' := by
  unfold CfmSearchInv Mid at h ⊢; rw [← hc]; exact h

private theorem cfm_step_core {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat}
    {Fp : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td o_loop lp : Nat}
    {pref : List t.denote} {y : t.denote} {xs : List t.denote} {c₀ c : RAMCfg numRegs}
    (hroom : 7 ≤ room)
    (hJp : ∀ u : t.denote, JSpec (spec := wireSpec I) w M p (o_loop + 11) lp
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tp (.cons u ρ)) c ∧ compFitsW w enc A pComp (.cons u ρ))
      (fun c v c' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6) (tp (.cons u ρ)) c v c' ∧
        v ∈ gsupp I A (wireEval pComp (.cons u ρ)))
      (tp (.cons u ρ)) (Fp u))
    (hpc : c.pc = o_loop)
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y xs c₀ c) :
    let c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
    let tPy := tp (.cons y ρ)
    SafeAll w (stepCursor (dst + 3) (dst + 5)) c ∧
    (FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) tPy c₁ ∧
      compFitsW w enc A pComp (.cons y ρ)) ∧
    ∀ b c_p, some (b, c_p) ∈ support (Fp y c₁) →
      let c₂ := execs (iteHead (dst + 5)) c_p
      c_p.pc = o_loop + 11 + lp ∧
      c_p.time ≤ c.time + 11 + tPy ∧
      SafeAll w (iteHead (dst + 5)) c_p ∧
      condHolds c₂ (.lt r3 r2) = b ∧
      b ∈ gsupp I A (wireEval pComp (.cons y ρ)) ∧
      Mid dst room (s + tPy) c₀ c₂ ∧
      c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length ∧
      c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length ∧
      ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: xs))
        (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) ∧
      ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs
        (c₂.data.mem (c₂.data.regs regFp + (dst + 3))) ∧
      Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t y
        (c₂.data.mem (c₂.data.regs regFp + (dst + 5))) := by
  set tPy := tp (.cons y ρ)
  obtain ⟨hP, hm, hs, -, hs2, hs4, hcL, hc_cur, hall⟩ := hInv
  have htp_le : s + tPy ≤ Td := by cases xs <;> simp only [cfmSearchTime] at hs <;> omega
  obtain ⟨hvy, hcp_y, -⟩ := hall y (List.mem_cons_self ..)
  obtain ⟨hsafe_sc, hm₁, hry₁, hcxs₁, hfp₁, hhp₁, hag₁, hoth₁⟩ :=
    stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hP hm hc_cur
  set c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
  have hcL₁ : ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (pref ++ (y :: xs))
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) := by
    rw [hfp₁, hhp₁, hoth₁ _ (by omega) (by omega)]; exact ChainAt.stable w enc hag₁ hcL
  have hs2₁ : c₁.data.mem (c₁.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length := by
    rw [hfp₁, hoth₁ _ (by omega) (by omega), hs2]
  have hs4₁ : c₁.data.mem (c₁.data.regs regFp + (dst + 4)) = (y :: xs).length := by
    rw [hfp₁, hoth₁ _ (by omega) (by omega), hs4]
  have hPre_p := child_framePre hroom htp_le hP hm₁ hry₁ hvy
  have hc₁_pc : c₁.pc = o_loop + 11 := by simp [c₁, hpc]
  refine ⟨hsafe_sc, ⟨hPre_p, hcp_y⟩, fun b c_p hbp => ?_⟩
  obtain ⟨hp_pc, hp_tm, hd_p, hb_gs⟩ := (hJp y).post c₁ hc₁_pc ⟨hPre_p, hcp_y⟩ b c_p hbp
  have hm_p : Mid (dst + 6) (room - 6) tPy c₁ c_p := Mid.ofDisc hd_p
  have hm_cp : Mid dst room (s + tPy) c₀ c_p := hm₁.trans (hm_p.widen (by omega) (by omega))
  have hP_cp := pre_of_mid hP hm_cp (by omega) le_rfl le_rfl
  obtain ⟨hf_cp, -, -, -, -⟩ := pre_fits hP_cp
  have h0_fit : Fits w 0 := by have := fits_one hP_cp; unfold Fits at this ⊢; omega
  have h6_cp := hf_cp 6 (by omega)
  have hsafe_ite : SafeAll w (iteHead (dst + 5)) c_p :=
    iteHead_safe (dst + 5) c_p (by simpa [Nat.add_assoc] using h6_cp.1)
      (by simpa [Nat.add_assoc] using h6_cp.2) h0_fit
  obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) c_p
  have hslot6 : c_p.data.mem (c_p.data.regs regFp + ((dst + 5) + 1)) = if b then 1 else 0 := by
    rw [show (dst + 5) + 1 = dst + 6 by omega]; exact disc_repr hd_p
  have hcnd : condHolds (execs (iteHead (dst + 5)) c_p) (.lt r3 r2) = b := by
    simp only [condHolds, ir2, ir3, hslot6]; cases b <;> decide
  obtain ⟨-, -, -, hw₁, hbh₁, -, -⟩ := hPre_p
  have hcL_p := chain_keep w enc (curSlot := dst + 1) (by omega) hw₁ hbh₁ hm_p hcL₁
  have hcxs_p := chain_keep w enc (curSlot := dst + 3) (by omega) hw₁ hbh₁ hm_p hcxs₁
  have hry_p := repr_keep (j := dst + 5) (by omega) hw₁ hbh₁ hm_p hry₁
  have hs2_p : c_p.data.mem (c_p.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length := by
    rw [hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hs2₁]
  have hs4_p : c_p.data.mem (c_p.data.regs regFp + (dst + 4)) = (y :: xs).length := by
    rw [hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hs4₁]
  have hm₂ : Mid dst room (s + tPy) c₀ (execs (iteHead (dst + 5)) c_p) := by
    obtain ⟨m1, m2, m3, m4⟩ := hm_cp
    exact ⟨ifp.trans m1, by rw [ihp]; exact m2, by rw [ihp]; exact m3,
      fun a ha hw => by rw [im]; exact m4 a ha hw⟩
  refine ⟨hp_pc, by simp [c₁] at hp_tm; omega, hsafe_ite, hcnd, hb_gs, hm₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [im, ifp, hs2_p]
  · rw [im, ifp, hs4_p]
  · rw [im, ifp, ihp]; exact hcL_p
  · rw [im, ifp, ihp]; exact hcxs_p
  · rw [im, ifp, ihp]; exact hry_p

private theorem cfm_true_core {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat} {gM : t.denote → RAMCfg numRegs → RAMCfg numRegs}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td o_loop lp lm : Nat}
    {pref : List t.denote} {y : t.denote} {xs : List t.denote} {c₀ c c₂ : RAMCfg numRegs}
    (hroom : 7 ≤ room)
    (hgM : ∀ u : t.denote, BlockSpec (spec := wireSpec I) w M p (o_loop + 42 + lp) lm
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tm (.cons u ρ)) c ∧ exprFitsW w enc mk (.cons u ρ))
      (fun c c' => c' = gM u c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + 6) (room - 6) (tm (.cons u ρ)) c (mk.eval (.cons u ρ)) c')
      (tm (.cons u ρ)) (fun c => pure (some (gM u c))))
    (hft : BlockAt p (o_loop + 42 + lp + lm) (foundTail dst (o_loop + 42 + lp + lm)))
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y xs c₀ c)
    (hc₂_tm : c₂.time ≤ c.time + 15 + tp (.cons y ρ))
    (hm₂ : Mid dst room (s + tp (.cons y ρ)) c₀ c₂)
    (hs2₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length)
    (hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length)
    (hcL₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: xs))
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))))
    (hcxs₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs
      (c₂.data.mem (c₂.data.regs regFp + (dst + 3))))
    (hry₂ : Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t y
      (c₂.data.mem (c₂.data.regs regFp + (dst + 5)))) :
    let o_end := o_loop + (lp + lm + 81)
    let c₃ := goto c₂ (o_loop + 42 + lp)
    let c₅ := foundTailG dst (o_loop + 42 + lp + lm) (gM y c₃)
    (c₅.pc = o_end ∧
      c₅.time ≤ c.time + cfmSearchTime (fun u => tp (.cons u ρ))
        (fun u => tm (.cons u ρ)) pref.length y xs ∧
      FrameDiscipline w enc (.prod .bool (.list t)) hb dst room Td c₀
        (true, pref ++ (mk.eval (.cons y ρ) :: xs)) c₅) ∧
    ∀ Td', c.time + cfmSearchTime (fun u => tp (.cons u ρ))
        (fun u => tm (.cons u ρ)) pref.length y xs ≤ Td' →
      runIn (spec := wireSpec I) w M p o_loop o_end Td' c₃ = pure (some c₅) := by
  dsimp only
  set tPy := tp (.cons y ρ); set tMy := tm (.cons y ρ); set o_end := o_loop + (lp + lm + 81)
  obtain ⟨hP, -, hs, hfitL, -, -, -, -, hall⟩ := hInv
  have htm_le : (s + tPy) + tMy + (10 * pref.length + 30) ≤ Td := by
    cases xs with
    | nil => simp only [cfmSearchTime] at hs; have := le_max_left (tMy + 30 + 10 * pref.length) 26; omega
    | cons y' xs' =>
      simp only [cfmSearchTime] at hs
      have := le_max_left (tMy + 30 + 10 * pref.length) (8 + cfmSearchTime
        (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) (pref.length + 1) y' xs'); omega
  obtain ⟨hvy, -, hmk_y⟩ := hall y (List.mem_cons_self ..)
  set c₃ := goto c₂ (o_loop + 42 + lp)
  have hPre_m : FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) tMy c₃ :=
    child_framePre hroom (by omega) hP hm₂ hry₂ hvy
  obtain ⟨⟨hm_pc, hm_tm, -, hd_m⟩, hrun_m⟩ :=
    runIn_det (hgM y) (lo := o_loop) (hi := o_end) ⟨by omega, by omega⟩ (c := c₃) rfl ⟨hPre_m, hmk_y⟩
  set c₄ := gM y c₃
  have hm_d : Mid (dst + 6) (room - 6) tMy c₃ c₄ := Mid.ofDisc hd_m
  have hm₄ : Mid dst room (s + tPy + tMy) c₀ c₄ :=
    Mid.trans hm₂ (hm_d.widen (by omega) (by omega))
  obtain ⟨-, -, -, hw₃, hbh₃, -, -⟩ := hPre_m
  have hft_pre : FoundTailPre (w := w) (enc := enc) ρ offs hb dst room (s + tPy + tMy) Td
      pref xs y (mk.eval (.cons y ρ)) c₀ c₄ := by
    refine ⟨hP, hm₄, by omega, hfitL, ?_, ?_, ?_, ?_, disc_repr hd_m⟩
    · rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs2₂
    · rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs4₂
    · exact chain_keep w enc (curSlot := dst + 1) (by omega) hw₃ hbh₃ hm_d hcL₂
    · exact chain_keep w enc (curSlot := dst + 3) (by omega) hw₃ hbh₃ hm_d hcxs₂
  have hFT := foundTail_spec (spec := wireSpec I) (w := w) (M := M) (enc := enc)
    (ρ := ρ) (offs := offs) (hb := hb) (dst := dst) (room := room)
    (s := s + tPy + tMy) (T := Td) (pref := pref) (xs := xs) (x := y)
    (y := mk.eval (.cons y ρ)) (c₀ := c₀) hroom hft
  obtain ⟨⟨hft_pc, hft_tm, -, hd_ft⟩, hrun_ft⟩ :=
    runIn_det hFT (lo := o_loop) (hi := o_end) ⟨by omega, by omega⟩ (c := c₄) hm_pc hft_pre
  set c₅ := foundTailG dst (o_loop + 42 + lp + lm) c₄
  have hc₃_tm : c₃.time = c₂.time + 1 := rfl
  rw [hc₃_tm] at hm_tm
  have hbound : c.time + (16 + tPy + tMy + 30 + 10 * pref.length) ≤
      c.time + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        pref.length y xs := by
    cases xs with
    | nil => simp only [cfmSearchTime]; have := le_max_left (tMy + 30 + 10 * pref.length) 26; omega
    | cons y' xs' =>
      simp only [cfmSearchTime]
      have := le_max_left (tMy + 30 + 10 * pref.length) (8 + cfmSearchTime
        (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) (pref.length + 1) y' xs'); omega
  refine ⟨⟨by omega, by omega, hd_ft⟩, fun Td' hTd' => ?_⟩
  rw [hrun_m Td' (by rw [hc₃_tm]; omega), hrun_ft Td' (by omega),
    runIn_out w M p o_loop o_end Td' c₅ (by simp only [InR]; omega)]

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
private theorem cfm_falseNext_core {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td o_loop lp : Nat}
    {pref : List t.denote} {y z : t.denote} {zs : List t.denote} {c₀ c c₂ : RAMCfg numRegs}
    (hroom : 7 ≤ room)
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y (z :: zs) c₀ c)
    (hm₂ : Mid dst room (s + tp (.cons y ρ)) c₀ c₂)
    (hs2₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: z :: zs)).length)
    (hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: z :: zs).length)
    (hcL₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: z :: zs))
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))))
    (hcxs₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (z :: zs)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 3)))) :
    let c₃_pre := goto c₂ (o_loop + 16 + lp)
    let c₃ := execs (cntDec (dst + 4)) c₃_pre
    SafeAll w (cntDec (dst + 4)) c₃_pre ∧
    condHolds c₃ (.lt r3 r2) = true ∧
    CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room
      (s + tp (.cons y ρ)) Td (pref ++ [y]) z zs c₀ (goto c₃ o_loop) := by
  set tPy := tp (.cons y ρ)
  obtain ⟨hP, -, hs, hfitL, -, -, -, -, hall⟩ := hInv
  simp only [cfmSearchTime] at hs
  have hmx2 : 8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      (pref.length + 1) z zs ≤
      max (tm (.cons y ρ) + 30 + 10 * pref.length)
        (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
          (pref.length + 1) z zs) := le_max_right _ _
  set c₃_pre := goto c₂ (o_loop + 16 + lp)
  have hm₂' : Mid dst room (s + tPy) c₀ c₃_pre := hm₂
  have hP₂ := pre_of_mid hP hm₂' (by omega) le_rfl le_rfl
  obtain ⟨hf₂, -, -, hw₂, -⟩ := pre_fits hP₂
  have h4₂ := hf₂ 4 (by omega)
  have h1_fit := fits_one hP₂
  have hfit_k : Fits w (c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4))) := by
    change Fits w (c₂.data.mem (c₂.data.regs regFp + (dst + 4)))
    rw [hs4₂]; unfold Fits at hfitL ⊢; simp at hfitL ⊢; omega
  have hsafe_dec : SafeAll w (cntDec (dst + 4)) c₃_pre :=
    cntDec_safe (dst + 4) c₃_pre h4₂.1 h4₂.2 h1_fit hfit_k
  obtain ⟨dm, dfp, dhp, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
  set c₃ := execs (cntDec (dst + 4)) c₃_pre
  have hm₃ : Mid dst room (s + tPy) c₀ c₃ :=
    mid_upd (j := dst + 4) hm₂' (by omega) (by omega) dfp dhp dm
  have hk_dec : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length := by
    change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length; rw [hs4₂]; simp
  have hcnd_b : condHolds c₃ (.lt r3 r2) = true := by simp [condHolds, dr2, dr3, hk_dec]
  have hap : (pref ++ [y]) ++ (z :: zs) = pref ++ (y :: z :: zs) := by simp [List.append_assoc]
  have hInv_c₃ : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst
      room (s + tPy) Td (pref ++ [y]) z zs c₀ c₃ := by
    refine ⟨hP, hm₃, by simp only [List.length_append, List.length_singleton] at hs ⊢; omega,
      by rw [hap]; exact hfitL, ?_, ?_, ?_, ?_, fun u hu => hall u (List.mem_cons_of_mem y hu)⟩
    · rw [hap, dm, dfp, Function.update_of_ne (by omega)]; exact hs2₂
    · rw [dm, dfp, Function.update_self, hk_dec]
    · rw [hap, dm, dfp, dhp, Function.update_of_ne (by omega)]
      exact ChainAt.update w enc (Or.inl (by omega)) hcL₂
    · rw [dm, dfp, dhp, Function.update_of_ne (by omega)]
      exact ChainAt.update w enc (Or.inl (by omega)) hcxs₂
  exact ⟨hsafe_dec, hcnd_b, CfmSearchInv.data (goto_data c₃ o_loop).symm hInv_c₃⟩

/-- Joint block spec for the `[o_loop, o_loop + (lp + lm + 81))` search region. -/
theorem cfmSearch_jspec {Γ : List (Ty S)} {t : Ty S}
    (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (tp tm : Env (t :: Γ) → Nat)
    (Fp : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : t.denote → RAMCfg numRegs → RAMCfg numRegs)
    (ρ : Env Γ) (offs : Slots) (hb dst room Td o_loop lp lm : Nat) (c₀ : RAMCfg numRegs)
    (hroom : 7 ≤ room)
    (hsc : BlockAt p o_loop (stepCursor (dst + 3) (dst + 5)))
    (hJp : ∀ u : t.denote, JSpec (spec := wireSpec I) w M p (o_loop + 11) lp
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tp (.cons u ρ)) c ∧ compFitsW w enc A pComp (.cons u ρ))
      (fun c v c' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6) (tp (.cons u ρ)) c v c' ∧
        v ∈ gsupp I A (wireEval pComp (.cons u ρ)))
      (tp (.cons u ρ)) (Fp u))
    (hite : BlockAt p (o_loop + 11 + lp) (iteHead (dst + 5)))
    (hbrF : p[o_loop + 15 + lp]? = some (.branch (.lt r3 r2) (o_loop + 42 + lp)))
    (hdec : BlockAt p (o_loop + 16 + lp) (cntDec (dst + 4)))
    (hbrB : p[o_loop + 23 + lp]? = some (.branch (.lt r3 r2) o_loop))
    (hnf : BlockAt p (o_loop + 24 + lp) (nfCore dst))
    (hjnf : p[o_loop + 41 + lp]? = some (.jump (o_loop + (lp + lm + 81))))
    (hgM : ∀ u : t.denote, BlockSpec (spec := wireSpec I) w M p (o_loop + 42 + lp) lm
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tm (.cons u ρ)) c ∧ exprFitsW w enc mk (.cons u ρ))
      (fun c c' => c' = gM u c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + 6) (room - 6) (tm (.cons u ρ)) c (mk.eval (.cons u ρ)) c')
      (tm (.cons u ρ)) (fun c => pure (some (gM u c))))
    (hft : BlockAt p (o_loop + 42 + lp + lm) (foundTail dst (o_loop + 42 + lp + lm))) :
    ∀ (xs : List t.denote) (pref : List t.denote) (y : t.denote) (s : Nat),
      JSpec (spec := wireSpec I) w M p o_loop (lp + lm + 81)
        (CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
          pref y xs c₀)
        (fun _ v c' =>
          (∃ r ∈ gsupp I A (consumeFirstML (fun u => wireEval pComp (.cons u ρ))
              (fun u => mk.eval (.cons u ρ)) (y :: xs)),
            v = (r.1, pref ++ r.2)) ∧
          FrameDiscipline w enc (.prod .bool (.list t)) hb dst room Td c₀ v c')
        (cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) pref.length y xs)
        (cfmLoopModel dst o_loop lp lm Fp gM (fun u => mk.eval (.cons u ρ)) pref y xs) := by
  set o_end := o_loop + (lp + lm + 81)
  intro xs
  induction xs with
  | nil =>
      intro pref y s
      set tPy := tp (.cons y ρ)
      have hmx2 : 26 ≤ max (tm (.cons y ρ) + 30 + 10 * pref.length) 26 := le_max_right _ _
      have hFalse : ∀ (c c₂ : RAMCfg numRegs),
          CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
            pref y [] c₀ c →
          c₂.time ≤ c.time + 15 + tPy → Mid dst room (s + tPy) c₀ c₂ →
          c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ [y]).length →
          c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = 1 →
          ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ [y])
            (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) →
          let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
          let c₅ := goto (execs (nfCore dst) (goto c₃ (o_loop + 24 + lp))) o_end
          (c₅.pc = o_end ∧
            c₅.time ≤ c.time + cfmSearchTime (fun u => tp (.cons u ρ))
              (fun u => tm (.cons u ρ)) pref.length y [] ∧
            FrameDiscipline w enc (.prod .bool (.list t)) hb dst room Td c₀
              (false, pref ++ [y]) c₅) ∧
          ∀ Td', c.time + cfmSearchTime (fun u => tp (.cons u ρ))
              (fun u => tm (.cons u ρ)) pref.length y [] ≤ Td' →
            runIn (spec := wireSpec I) w M p o_loop o_end Td' (goto c₂ (o_loop + 16 + lp)) =
              pure (some c₅) := by
        intro c c₂ hInv hc₂_tm hm₂ hs2₂ hs4₂ hcL₂
        obtain ⟨hP, -, hs, hfitL, -, -, -, -, -⟩ := hInv
        simp only [cfmSearchTime] at hs
        set c₃_pre := goto c₂ (o_loop + 16 + lp)
        have hP₂ := pre_of_mid hP (c := c₃_pre) hm₂ (by omega) le_rfl le_rfl
        obtain ⟨hf₂, -, -, hw₂, -⟩ := pre_fits hP₂
        have h4₂ := hf₂ 4 (by omega); have h1_fit := fits_one hP₂
        have hsafe_dec : SafeAll w (cntDec (dst + 4)) c₃_pre :=
          cntDec_safe (dst + 4) c₃_pre h4₂.1 h4₂.2 h1_fit
            (by change Fits w (c₂.data.mem (c₂.data.regs regFp + (dst + 4))); rw [hs4₂]; exact h1_fit)
        obtain ⟨dm, dfp, dhp, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
        set c₃ := execs (cntDec (dst + 4)) c₃_pre
        have hm₃ : Mid dst room (s + tPy) c₀ c₃ :=
          mid_upd (j := dst + 4) hm₂ (by omega) (by omega) dfp dhp dm
        have hcnd_b : condHolds c₃ (.lt r3 r2) = false := by
          have hsub0 : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = 0 := by
            change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = 0; rw [hs4₂]
          simp [condHolds, dr2, dr3, hsub0]
        set c₄_pre := goto c₃ (o_loop + 24 + lp)
        have hs2₃ : c₄_pre.data.mem (c₄_pre.data.regs regFp + (dst + 2)) = (pref ++ [y]).length := by
          change c₃.data.mem (c₃.data.regs regFp + (dst + 2)) = _
          rw [dm, dfp, Function.update_of_ne (by omega)]; exact hs2₂
        have hcL₃ : ChainAt w enc hb (c₄_pre.data.regs regHp) c₄_pre.data.mem t (pref ++ [y])
            (c₄_pre.data.mem (c₄_pre.data.regs regFp + (dst + 1))) := by
          change ChainAt w enc hb (c₃.data.regs regHp) c₃.data.mem t (pref ++ [y])
            (c₃.data.mem (c₃.data.regs regFp + (dst + 1)))
          rw [dm, dfp, dhp, Function.update_of_ne (by omega)]
          exact ChainAt.update w enc (Or.inl (by omega)) hcL₂
        obtain ⟨hsafe_nf, hd_nf⟩ :=
          nfCore_post (T := Td) hroom (by omega : (s + tPy) + 18 ≤ Td) hP (c := c₄_pre) hm₃ hfitL hs2₃ hcL₃
        set c₄ := execs (nfCore dst) c₄_pre; set c₅ := goto c₄ o_end
        have hc₃_tm : c₃.time = c₂.time + 8 := by simp [c₃, c₃_pre]
        have hc₄_tm : c₄.time = c₃.time + 18 := by simp [c₄, c₄_pre]
        refine ⟨⟨rfl, by change c₅.time ≤ _; simp only [cfmSearchTime, c₅, goto_time]; omega,
            frameDisc_data (goto_data c₄ o_end).symm hd_nf⟩, fun Td' hTd' => ?_⟩
        simp only [cfmSearchTime] at hTd'
        rw [runIn_straight hdec ⟨by omega, by simp [o_end]; omega⟩ rfl hsafe_dec Td' (by simp [c₃_pre]; omega)]
        change runIn w M p o_loop o_end Td' c₃ = pure (some c₅)
        rw [runIn_branch hbrB (by omega) ⟨by omega, by omega⟩ (by simp [c₃, c₃_pre]; omega) Td' (by omega),
            hcnd_b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show o_loop + 23 + lp + 1 = o_loop + 24 + lp by omega]
        change runIn w M p o_loop o_end Td' c₄_pre = pure (some c₅)
        rw [runIn_straight hnf ⟨by omega, by simp [o_end]; omega⟩ rfl hsafe_nf Td' (by simp [c₄_pre]; omega)]
        change runIn w M p o_loop o_end Td' c₄ = pure (some c₅)
        rw [runIn_jump hjnf (by omega) ⟨by omega, by omega⟩ (by simp [c₄, c₄_pre]; omega) Td' (by omega)]
        exact runIn_out w M p o_loop o_end Td' c₅ (by simp only [c₅, InR, goto_pc, o_end]; omega)
      refine ⟨fun c hpc hInv Td' hTd' => ?_, fun c hpc hInv v c' hv => ?_⟩
      · obtain ⟨hsafe_sc, hPre_p, hCont⟩ := cfm_step_core hroom hJp hpc hInv
        simp only [cfmSearchTime] at hTd'; simp only [cfmLoopModel, map_obind]
        rw [runIn_straight hsc ⟨le_rfl, by simp only [stepCursor_length]; omega⟩ hpc hsafe_sc Td' (by simp; omega),
            runIn_jspec (hJp y) ⟨by omega, by omega⟩ (by simp [hpc]) hPre_p Td' (by simp; omega)]
        refine obind_congr _ fun ⟨b, c_p⟩ hbc => ?_
        obtain ⟨hp_pc, hp_tm, hsafe_ite, hcnd, -, hm₂, hs2₂, hs4₂, hcL₂, hcxs₂, hry₂⟩ := hCont b c_p hbc
        rw [runIn_straight hite ⟨by omega, by simp only [iteHead_length]; omega⟩ hp_pc hsafe_ite Td' (by simp; omega),
            runIn_branch hbrF (by omega) ⟨by omega, by omega⟩ (by simp [hp_pc]; omega) Td' (by simp; omega), hcnd]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, Option.map_some]
          rw [show o_loop + 15 + lp + 1 = o_loop + 16 + lp by omega]
          exact (hFalse c _ hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂).2 Td' (by simp only [cfmSearchTime]; omega)
        · simp only [↓reduceIte, map_pure, Option.map_some]
          exact (cfm_true_core hroom hgM hft hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂ hcxs₂ hry₂).2 Td' (by simp only [cfmSearchTime]; omega)
      · obtain ⟨-, -, hCont⟩ := cfm_step_core hroom hJp hpc hInv
        simp only [cfmLoopModel] at hv
        obtain ⟨⟨b, c_p⟩, hbc, hrest⟩ := mem_support_obind hv
        obtain ⟨-, hp_tm, -, -, hb_gs, hm₂, hs2₂, hs4₂, hcL₂, hcxs₂, hry₂⟩ := hCont b c_p hbc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          obtain ⟨⟨h1, h2, h3⟩, -⟩ := hFalse c _ hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂
          exact ⟨h1, h2, ⟨(false, [y]), gsupp_cfm_false A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ)) hb_gs
            (gsupp_cfm_nil A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ))), rfl⟩, h3⟩
        · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          obtain ⟨⟨h1, h2, h3⟩, -⟩ := cfm_true_core hroom hgM hft hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂ hcxs₂ hry₂
          exact ⟨h1, h2, ⟨(true, [mk.eval (.cons y ρ)]), gsupp_cfm_true A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ)) hb_gs, rfl⟩, h3⟩
  | cons z zs ih =>
      intro pref y s; set tPy := tp (.cons y ρ)
      have hmx2 := le_max_right (tm (.cons y ρ) + 30 + 10 * pref.length)
        (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) (pref.length + 1) z zs)
      refine ⟨fun c hpc hInv Td' hTd' => ?_, fun c hpc hInv v c' hv => ?_⟩
      · obtain ⟨hsafe_sc, hPre_p, hCont⟩ := cfm_step_core hroom hJp hpc hInv
        simp only [cfmSearchTime] at hTd'; simp only [cfmLoopModel, map_obind]
        rw [runIn_straight hsc ⟨le_rfl, by simp only [stepCursor_length]; omega⟩ hpc hsafe_sc Td' (by simp; omega),
            runIn_jspec (hJp y) ⟨by omega, by omega⟩ (by simp [hpc]) hPre_p Td' (by simp; omega)]
        refine obind_congr _ fun ⟨b, c_p⟩ hbc => ?_
        obtain ⟨hp_pc, hp_tm, hsafe_ite, hcnd, -, hm₂, hs2₂, hs4₂, hcL₂, hcxs₂, hry₂⟩ := hCont b c_p hbc
        rw [runIn_straight hite ⟨by omega, by simp only [iteHead_length]; omega⟩ hp_pc hsafe_ite Td' (by simp; omega),
            runIn_branch hbrF (by omega) ⟨by omega, by omega⟩ (by simp [hp_pc]; omega) Td' (by simp; omega), hcnd]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show o_loop + 15 + lp + 1 = o_loop + 16 + lp by omega]
          obtain ⟨hsafe_dec, hcnd_b, hInv_next⟩ := cfm_falseNext_core (o_loop := o_loop) (lp := lp) hroom hInv hm₂ hs2₂ hs4₂ hcL₂ hcxs₂
          set c₃_pre := goto (execs (iteHead (dst + 5)) c_p) (o_loop + 16 + lp); set c₃ := execs (cntDec (dst + 4)) c₃_pre
          have hc₃_tm : c₃.time ≤ c.time + 23 + tPy := by simp [c₃, c₃_pre]; omega
          rw [runIn_straight hdec ⟨by omega, by simp; omega⟩ rfl hsafe_dec Td' (by simp [c₃_pre]; omega)]
          change runIn w M p o_loop o_end Td' c₃ = _
          rw [runIn_branch hbrB (by omega) ⟨by omega, by omega⟩ (by simp [c₃, c₃_pre]; omega) Td' (by omega), hcnd_b]
          simp only [↓reduceIte]
          exact (ih (pref ++ [y]) z (s + tPy)).run (goto c₃ o_loop) rfl hInv_next Td' (by simp only [List.length_append, List.length_singleton, goto_time]; omega)
        · simp only [↓reduceIte, map_pure, Option.map_some]
          exact (cfm_true_core hroom hgM hft hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂ hcxs₂ hry₂).2 Td' (by simp only [cfmSearchTime]; omega)
      · obtain ⟨-, -, hCont⟩ := cfm_step_core hroom hJp hpc hInv
        simp only [cfmLoopModel] at hv
        obtain ⟨⟨b, c_p⟩, hbc, hrest⟩ := mem_support_obind hv
        obtain ⟨-, hp_tm, -, -, hb_gs, hm₂, hs2₂, hs4₂, hcL₂, hcxs₂, hry₂⟩ := hCont b c_p hbc
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrest
          obtain ⟨-, -, hInv_next⟩ := cfm_falseNext_core (o_loop := o_loop) (lp := lp) hroom hInv hm₂ hs2₂ hs4₂ hcL₂ hcxs₂
          set c_next := goto (execs (cntDec (dst + 4)) (goto (execs (iteHead (dst + 5)) c_p) (o_loop + 16 + lp))) o_loop
          obtain ⟨g1, g2, ⟨r', hr', rfl⟩, gd⟩ := (ih (pref ++ [y]) z (s + tPy)).post c_next rfl hInv_next v c' hrest
          have hc_next_tm : c_next.time ≤ c.time + 24 + tPy := by simp [c_next]; omega
          simp only [List.length_append, List.length_singleton] at g2
          exact ⟨g1, by simp only [cfmSearchTime]; omega, ⟨(r'.1, y :: r'.2), gsupp_cfm_false A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ)) hb_gs hr', by simp [List.append_assoc]⟩, gd⟩
        · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          obtain ⟨⟨h1, h2, h3⟩, -⟩ := cfm_true_core hroom hgM hft hInv (by simp; omega) hm₂ hs2₂ hs4₂ hcL₂ hcxs₂ hry₂
          exact ⟨h1, h2, ⟨(true, mk.eval (.cons y ρ) :: z :: zs), gsupp_cfm_true A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ)) hb_gs, rfl⟩, h3⟩

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- From `CfmSearchInv` at `c.pc = o_loop`, `stepCursor (dst + 3) (dst + 5)` reaches `o_loop + 11`
and establishes `pComp`'s `FramePre` and `compFitsW`. -/
theorem cfm_stepPre {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat} {ρ : Env Γ} {offs : Slots}
    {hb dst room s Td o_loop : Nat} {pref : List t.denote} {y : t.denote} {xs : List t.denote}
    {c₀ c : RAMCfg numRegs} (hroom : 7 ≤ room) (hpc : c.pc = o_loop)
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y xs c₀ c) :
    let c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
    c₁.pc = o_loop + 11 ∧
      FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) (tp (.cons y ρ)) c₁ ∧
      compFitsW w enc A pComp (.cons y ρ) := by
  obtain ⟨hP, hm, hs, -, -, -, -, hc_cur, hall⟩ := hInv
  have htp_le : s + tp (.cons y ρ) ≤ Td := by
    cases xs <;> simp only [cfmSearchTime] at hs <;> omega
  obtain ⟨hvy, hcp_y, -⟩ := hall y (List.mem_cons_self ..)
  obtain ⟨-, hm₁, hry₁, -, -, -, -, -⟩ :=
    stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hP hm hc_cur
  exact ⟨by simp [hpc], child_framePre hroom htp_le hP hm₁ hry₁ hvy, hcp_y⟩

/-- In the `z :: zs` search case, a `false` outcome of `Fp y` steps through `iteHead` and `cntDec`
back to `o_loop` with `CfmSearchInv` on `(pref ++ [y])`, `z`, `zs`. -/
theorem cfm_falseNext {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t}
    {tp tm : Env (t :: Γ) → Nat}
    {Fp : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td o_loop lp : Nat}
    {pref : List t.denote} {y z : t.denote} {zs : List t.denote}
    {c₀ c c_p : RAMCfg numRegs} (hroom : 7 ≤ room)
    (hJp : ∀ u : t.denote, JSpec (spec := wireSpec I) w M p (o_loop + 11) lp
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tp (.cons u ρ)) c ∧ compFitsW w enc A pComp (.cons u ρ))
      (fun c v c' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6) (tp (.cons u ρ)) c v c' ∧
        v ∈ gsupp I A (wireEval pComp (.cons u ρ)))
      (tp (.cons u ρ)) (Fp u))
    (hpc : c.pc = o_loop)
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
      pref y (z :: zs) c₀ c)
    (hfp : some (false, c_p) ∈ support (Fp y (execs (stepCursor (dst + 3) (dst + 5)) c))) :
    let c₂ := execs (iteHead (dst + 5)) c_p
    let c₃ := execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp))
    (goto c₃ o_loop).pc = o_loop ∧
      CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room
        (s + tp (.cons y ρ)) Td (pref ++ [y]) z zs c₀ (goto c₃ o_loop) := by
  obtain ⟨-, -, hCont⟩ := cfm_step_core hroom hJp hpc hInv
  obtain ⟨-, -, -, -, -, hm₂, hs2₂, hs4₂, hcL₂, hcxs₂, -⟩ := hCont false c_p hfp
  exact ⟨rfl, (cfm_falseNext_core (o_loop := o_loop) (lp := lp) hroom hInv hm₂ hs2₂ hs4₂ hcL₂ hcxs₂).2.2⟩

/-- Named block model of the `consumeFirstM K l pComp mk` template. -/
@[expose] def consumeFirstMModel {α : Type} (K dst o ll lp lm : Nat) (L : List α)
    (gL : RAMCfg numRegs → RAMCfg numRegs)
    (Fp : α → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : α → RAMCfg numRegs → RAMCfg numRegs)
    (mark : α → α) (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option ((Bool × List α) × RAMCfg numRegs)) :=
  let c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c)
  match L with
  | [] =>
      pure (some ((false, []),
        goto (execs (nfCore dst) (goto c_i (o + ll + 47 + lp))) (o + (ll + lp + lm + 104))))
  | y :: xs =>
      cfmLoopModel dst (o + ll + 23) lp lm Fp gM mark [] y xs
        (execs cfmCopyInit (goto c_i (o + ll + 16)))

/-- **`consumeFirstM` template, exposing form.** Names the witness `consumeFirstMModel` and
certifies the loop-entry `CfmSearchInv` when `(l.eval ρ).take K = y :: xs`. -/
theorem CompOKG_consumeFirstM_of {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (offs : Slots) (dst room o ll lp lm : Nat)
    (tL : Env Γ → Nat) (tp tm : Env (t :: Γ) → Nat)
    (hroom : 7 ≤ room) (ρ : Env Γ) (hb : Nat)
    {gL : RAMCfg numRegs → RAMCfg numRegs}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tL ρ) c (l.eval ρ) c')
      (tL ρ) (fun c => pure (some (gL c))))
    (hinit : BlockAt p (o + ll) (listLoopInit K (dst + 1) (dst + 2)))
    (hbr0 : p[o + ll + 15]? = some (.branch (.eq r2 r3) (o + ll + 47 + lp)))
    (hcopy : BlockAt p (o + ll + 16) cfmCopyInit)
    (hsc : BlockAt p (o + ll + 23) (stepCursor (dst + 3) (dst + 5)))
    {Fp : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    (hP : ∀ u, CompOKGAt w M enc A p (o + ll + 34) lp pComp ((dst + 5) :: offs) (dst + 6)
      (room - 6) tp (.cons u ρ) hb (Fp u))
    (hite : BlockAt p (o + ll + 34 + lp) (iteHead (dst + 5)))
    (hbrF : p[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) (o + ll + 65 + lp)))
    (hdec : BlockAt p (o + ll + 39 + lp) (cntDec (dst + 4)))
    (hbrB : p[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) (o + ll + 23)))
    (hnf : BlockAt p (o + ll + 47 + lp) (nfCore dst))
    (hjnf : p[o + ll + 64 + lp]? = some (.jump (o + (ll + lp + lm + 104))))
    {gM : t.denote → RAMCfg numRegs → RAMCfg numRegs}
    (hgM : ∀ u, BlockSpec (spec := wireSpec I) w M p (o + ll + 65 + lp) lm
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
        (tm (.cons u ρ)) c ∧ exprFitsW w enc mk (.cons u ρ))
      (fun c c' => c' = gM u c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + 6) (room - 6) (tm (.cons u ρ)) c (mk.eval (.cons u ρ)) c')
      (tm (.cons u ρ)) (fun c => pure (some (gM u c))))
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm))) :
    CompOKGAt w M enc A p o (ll + lp + lm + 104) (Comp.consumeFirstM K l pComp mk) offs dst room
      (fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        ((l.eval ρ).take K)) ρ hb
      (consumeFirstMModel K dst o ll lp lm ((l.eval ρ).take K) gL Fp gM
        (fun u => mk.eval (.cons u ρ))) ∧
    ∀ c₀ y xs, c₀.pc = o →
      FramePre w enc ρ offs hb dst room
        (tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
          ((l.eval ρ).take K)) c₀ →
      compFitsW w enc A (Comp.consumeFirstM K l pComp mk) ρ →
      (l.eval ρ).take K = y :: xs →
      let c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀)
      let c_loop := execs cfmCopyInit (goto c_i (o + ll + 16))
      c_loop.pc = o + ll + 23 ∧
        CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room (tL ρ)
          (tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
            ((l.eval ρ).take K)) [] y xs c₀ c_loop := by
  unfold CompOKGAt consumeFirstMModel
  beta_reduce
  have hFp := fun u => (hP u).1
  have hJp := fun u => (hP u).2
  set o_loop := o + ll + 23
  set o_nf := o + ll + 47 + lp
  set o_end := o + (ll + lp + lm + 104)
  set Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
    ((l.eval ρ).take K)
  have hL_pos : 34 ≤ cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      ((l.eval ρ).take K) := by
    cases (l.eval ρ).take K with
    | nil => simp [cfmListTime]
    | cons y xs =>
        cases xs with
        | nil =>
            have := le_max_right (tm (.cons y ρ) + 30 + 10 * 0) 26
            simp only [cfmListTime, cfmSearchTime]; omega
        | cons z zs =>
            have : 16 ≤ cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) 1 z zs :=
              by cases zs <;> simp only [cfmSearchTime] <;> omega
            have := le_max_right (tm (.cons y ρ) + 30 + 10 * 0)
              (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) 1 z zs)
            simp only [cfmListTime, cfmSearchTime]; omega
  -- Shared setup from `c₀` through `gL`, `listLoopInit`, and (for `cons`) `cfmCopyInit` -> `CfmSearchInv`.
  have hInit : ∀ c₀, c₀.pc = o → FramePre w enc ρ offs hb dst room Td c₀ →
      compFitsW w enc A (Comp.consumeFirstM K l pComp mk) ρ →
      let c_l := gL c₀
      let c_i := execs (listLoopInit K (dst + 1) (dst + 2)) c_l
      (c_l.pc = o + ll ∧ c_l.time ≤ c₀.time + tL ρ ∧
        (∀ Td', c₀.time + tL ρ ≤ Td' →
          runIn (spec := wireSpec I) w M p o o_end Td' c₀ = runIn w M p o o_end Td' c_l)) ∧
      SafeAll w (listLoopInit K (dst + 1) (dst + 2)) c_l ∧
      Mid dst room (tL ρ) c₀ c_i ∧
      Fits w ((l.eval ρ).take K).length ∧
      c_i.data.mem (c_i.data.regs regFp + (dst + 2)) = ((l.eval ρ).take K).length ∧
      c_i.data.regs r2 = ((l.eval ρ).take K).length ∧
      c_i.data.regs r3 = 0 ∧
      (∀ y xs, (l.eval ρ).take K = y :: xs →
        let c_cp0 := goto c_i (o + ll + 16)
        let c_loop := execs cfmCopyInit c_cp0
        SafeAll w cfmCopyInit c_cp0 ∧
        c_loop.pc = o_loop ∧
        CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room (tL ρ)
          Td [] y xs c₀ c_loop) := by
    intro c₀ hpc hPre0 ⟨hK, hfl, hbody_fits⟩
    have henv : EnvFitsW w enc ρ := hPre0.2.2.2.2.2.2
    have hPre_l : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hPre0
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    obtain ⟨⟨hl_pc, hl_tm, -, hd_l⟩, hrun_l⟩ :=
      runIn_det hgL (lo := o) (hi := o_end) ⟨le_rfl, by omega⟩ hpc ⟨hPre_l, hfl⟩
    set c_l := gL c₀
    have hm_l : Mid dst room (tL ρ) c₀ c_l := (Mid.ofDisc hd_l).widen (by omega) (by omega)
    have hr_l := disc_repr hd_l
    obtain ⟨hsafe_init, hm_i, hc_L, hs2_i, hr2_i, hr3_i, hfp_i, -, -, -⟩ :=
      listLoopInit_chain (curSlot := dst + 1) (cntSlot := dst + 2) (T := Td) hK
        (by omega : tL ρ ≤ Td) (by omega) (by omega) (by omega) (by omega) (by omega)
        hPre0 hm_l hr_l
    set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) c_l
    have hr4_i : c_i.data.regs r4 = c_i.data.regs regFp + (dst + 2) := by
      rw [hfp_i]; exact listLoopInit_r4 K (dst + 1) (dst + 2) c_l
    have hfit_L : Fits w ((l.eval ρ).take K).length := by
      have hfl_len := hr_l.2.2.2.2.1; unfold Fits at hfl_len ⊢; rw [List.length_take]; omega
    refine ⟨⟨hl_pc, hl_tm, hrun_l⟩, hsafe_init, hm_i, hfit_L, hs2_i, hr2_i, hr3_i, fun y xs hLk => ?_⟩
    set c_cp0 := goto c_i (o + ll + 16)
    have hP_i := pre_of_mid hPre0 (c := c_cp0) hm_i (by omega) le_rfl le_rfl
    obtain ⟨hf_i, -, -, hw_i, -⟩ := pre_fits hP_i
    have h4_i := hf_i 4 (by omega)
    have hsafe_cp : SafeAll w cfmCopyInit c_cp0 := cfmCopyInit_safe c_cp0 hr4_i (fits_one hP_i) h4_i.2
    obtain ⟨cm, cfp, chp⟩ := cfmCopyInit_facts (dst := dst) c_cp0 hr4_i
    set c_loop := execs cfmCopyInit c_cp0
    have hm_cp1 : Mid dst room (tL ρ) c₀
        { c_cp0 with data := ⟨c_cp0.data.regs,
            Function.update c_cp0.data.mem (c_cp0.data.regs regFp + (dst + 3))
              (c_cp0.data.mem (c_cp0.data.regs regFp + (dst + 1)))⟩ } :=
      mid_upd (j := dst + 3) hm_i (by omega) (by omega) rfl rfl rfl
    have hm_loop : Mid dst room (tL ρ) c₀ c_loop :=
      mid_upd (j := dst + 4) hm_cp1 (by omega) (by omega) cfp chp cm
    rw [hLk] at hc_L hs2_i hr2_i hfit_L
    have htd_eq : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ))
        (fun u => tm (.cons u ρ)) 0 y xs) := by simp [Td, hLk, cfmListTime]
    refine ⟨hsafe_cp, by dsimp only [c_loop, c_cp0, o_loop]; simp,
      hPre0, hm_loop, by simp only [List.length_nil]; omega, hfit_L, ?_, ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [cm, cfp, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hs2_i
    · rw [cm, cfp, Function.update_self]; exact hr2_i
    · rw [cm, cfp, chp, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ChainAt.update w enc (Or.inl (by omega)) (ChainAt.update w enc (Or.inl (by omega)) hc_L)
    · rw [cm, cfp, chp, Function.update_of_ne (by omega), Function.update_self]
      exact ChainAt.update w enc (Or.inl (by omega)) (ChainAt.update w enc (Or.inl (by omega)) hc_L)
    · have hu' : u ∈ (l.eval ρ).take K := by rw [hLk]; exact hu
      exact ⟨valFitsW_of_mem_take w enc henv hfl hu', (hbody_fits u hu').1, (hbody_fits u hu').2⟩
  refine ⟨⟨fun c => ?_, ?_⟩, fun c₀ y xs hpc hPre0 hfits hLk => ?_⟩
  · unfold wireEvalA
    rw [wireEval_consumeFirstM]
    cases hLk : (l.eval ρ).take K with
    | nil => simp [guardRun_pure, guard_cfm_nil]
    | cons y xs =>
        dsimp only
        rw [guard_cfmLoopModel dst o_loop lp lm (fun u => wireEval pComp (.cons u ρ)) Fp gM
          (fun u => mk.eval (.cons u ρ)) (fun u c' => hFp u c') xs [] y]
        simp [List.nil_append]
  · refine JSpec_ofPointwise (fun c₀ => ?_)
    by_cases hP0 : FramePre w enc ρ offs hb dst room Td c₀ ∧
        compFitsW w enc A (Comp.consumeFirstM K l pComp mk) ρ
    swap
    · exact JSpec.vacuous (fun c h => hP0 (h.1 ▸ h.2))
    obtain ⟨hPre0, hfits⟩ := hP0
    have hSearch := cfmSearch_jspec (w := w) (M := M) (enc := enc) (A := A) (p := p)
      pComp mk tp tm Fp gM ρ offs hb dst room Td o_loop lp lm c₀ hroom hsc
      (fun u => by rw [show o_loop + 11 = o + ll + 34 by omega]; exact hJp u)
      (by rw [show o_loop + 11 + lp = o + ll + 34 + lp by omega]; exact hite)
      (by rw [show o_loop + 15 + lp = o + ll + 38 + lp by omega,
              show o_loop + 42 + lp = o + ll + 65 + lp by omega]; exact hbrF)
      (by rw [show o_loop + 16 + lp = o + ll + 39 + lp by omega]; exact hdec)
      (by rw [show o_loop + 23 + lp = o + ll + 46 + lp by omega]; exact hbrB)
      (by rw [show o_loop + 24 + lp = o + ll + 47 + lp by omega]; exact hnf)
      (by rw [show o_loop + 41 + lp = o + ll + 64 + lp by omega,
              show o_loop + (lp + lm + 81) = o + (ll + lp + lm + 104) by omega]; exact hjnf)
      (fun u => by rw [show o_loop + 42 + lp = o + ll + 65 + lp by omega]; exact hgM u)
      (by rw [show o_loop + 42 + lp + lm = o + ll + 65 + lp + lm by omega]; exact hft)
    refine ⟨fun c hpc ⟨rfl, _⟩ Td' hTd' => ?_, fun c hpc ⟨rfl, _⟩ v c' hv => ?_⟩
    · obtain ⟨⟨hl_pc, hl_tm, hrun_l⟩, hsafe_init, hm_i, hfit_L, hs2_i, hr2_i, hr3_i, hcons⟩ :=
        hInit c hpc hPre0 hfits
      set c_l := gL c; set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) c_l
      have hc_i_tm : c_i.time = c_l.time + 15 := by simp [c_i]
      rw [hrun_l Td' (by omega),
          runIn_straight hinit ⟨by omega, by simp only [listLoopInit_length]; omega⟩ hl_pc hsafe_init Td' (by simp; omega)]
      change runIn w M p o o_end Td' c_i = _
      rw [runIn_branch hbr0 (by omega) ⟨by omega, by omega⟩ (by simp [c_i, hl_pc]) Td' (by omega)]
      cases hLk : (l.eval ρ).take K with
      | nil =>
          have hcnd0 : condHolds c_i (.eq r2 r3) = true := by simp [condHolds, hr2_i, hr3_i, hLk]
          simp only [hcnd0, ↓reduceIte, map_pure, Option.map_some]
          set c_nf0 := goto c_i o_nf
          have hs2_nf : c_nf0.data.mem (c_nf0.data.regs regFp + (dst + 2)) = ([] : List t.denote).length := by
            change c_i.data.mem (c_i.data.regs regFp + (dst + 2)) = 0; rw [hs2_i, hLk]; rfl
          obtain ⟨hsafe_nf, -⟩ := nfCore_post (T := Td) hroom (by omega : tL ρ + 18 ≤ Td) hPre0
            (c := c_nf0) hm_i (by rw [← hLk]; exact hfit_L) hs2_nf (ChainAt.nil w enc)
          set c_nf1 := execs (nfCore dst) c_nf0
          change runIn w M p o o_end Td' c_nf0 = pure (some (goto c_nf1 o_end))
          rw [runIn_straight hnf ⟨by omega, by simp only [nfCore_length]; omega⟩ rfl hsafe_nf Td' (by simp [c_nf0]; omega)]
          change runIn w M p o o_end Td' c_nf1 = pure (some (goto c_nf1 o_end))
          rw [runIn_jump hjnf (by omega) ⟨by omega, by omega⟩ (by simp [c_nf1, c_nf0, o_nf]; omega) Td' (by simp [c_nf1, c_nf0]; omega),
              runIn_out w M p o o_end Td' _ (by simp only [InR, goto_pc, o_end]; omega)]
      | cons y xs =>
          have hcnd0 : condHolds c_i (.eq r2 r3) = false := by simp [condHolds, hr2_i, hr3_i, hLk]
          simp only [hcnd0, Bool.false_eq_true, ↓reduceIte]
          rw [show o + ll + 15 + 1 = o + ll + 16 by omega]
          obtain ⟨hsafe_cp, hc_loop_pc, hInv0⟩ := hcons y xs hLk
          set c_cp0 := goto c_i (o + ll + 16); set c_loop := execs cfmCopyInit c_cp0
          have hc_loop_tm : c_loop.time ≤ c.time + tL ρ + 23 := by simp [c_loop, c_cp0]; omega
          have htd'_le : c_loop.time + cfmSearchTime (fun u => tp (.cons u ρ))
              (fun u => tm (.cons u ρ)) ([] : List t.denote).length y xs ≤ Td' := by
            have : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ))
                (fun u => tm (.cons u ρ)) 0 y xs) := by simp [Td, hLk, cfmListTime]
            simp only [List.length_nil]; omega
          change runIn w M p o o_end Td' c_cp0 = _
          rw [runIn_straight hcopy ⟨by omega, by simp only [cfmCopyInit_length]; omega⟩ rfl hsafe_cp Td' (by simp [c_cp0]; omega)]
          change runIn w M p o o_end Td' c_loop = _
          rw [runIn_jspec (hSearch xs [] y (tL ρ)) ⟨by omega, by omega⟩ hc_loop_pc hInv0 Td' htd'_le,
              ← obind_pure_comp]
          refine obind_congr _ (fun vc hvc => ?_)
          obtain ⟨g1, -, -⟩ := (hSearch xs [] y (tL ρ)).post c_loop hc_loop_pc hInv0 vc.1 vc.2 hvc
          exact runIn_out w M p o o_end Td' vc.2 (by simp only [InR, o_loop, o_end] at g1 ⊢; omega)
    · obtain ⟨⟨-, hl_tm, -⟩, -, hm_i, hfit_L, hs2_i, -, -, hcons⟩ := hInit c hpc hPre0 hfits
      set c_l := gL c; set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) c_l
      cases hLk : (l.eval ρ).take K with
      | nil =>
          simp only [hLk, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hv
          obtain ⟨rfl, rfl⟩ := hv
          set c_nf0 := goto c_i o_nf
          have hs2_nf : c_nf0.data.mem (c_nf0.data.regs regFp + (dst + 2)) = ([] : List t.denote).length := by
            change c_i.data.mem (c_i.data.regs regFp + (dst + 2)) = 0; rw [hs2_i, hLk]; rfl
          obtain ⟨-, hd_nf⟩ := nfCore_post (T := Td) hroom (by omega : tL ρ + 18 ≤ Td) hPre0
            (c := c_nf0) hm_i (by rw [← hLk]; exact hfit_L) hs2_nf (ChainAt.nil w enc)
          set c_nf1 := execs (nfCore dst) c_nf0
          refine ⟨rfl, ?_, frameDisc_data (goto_data c_nf1 o_end).symm hd_nf, ?_⟩
          · have : Td = tL ρ + 34 := by simp [Td, hLk, cfmListTime]
            simp [c_nf1, c_nf0, c_i]; omega
          · rw [wireEval_consumeFirstM, hLk]
            exact gsupp_cfm_nil A (fun u => wireEval pComp (.cons u ρ)) (fun u => mk.eval (.cons u ρ))
      | cons y xs =>
          simp only [hLk] at hv
          obtain ⟨-, hc_loop_pc, hInv0⟩ := hcons y xs hLk
          set c_loop := execs cfmCopyInit (goto c_i (o + ll + 16))
          have htd_eq : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ))
              (fun u => tm (.cons u ρ)) 0 y xs) := by simp [Td, hLk, cfmListTime]
          obtain ⟨g1, g2, ⟨r, hr, rfl⟩, gd⟩ := (hSearch xs [] y (tL ρ)).post c_loop hc_loop_pc hInv0 v c' hv
          have hc_loop_tm : c_loop.time ≤ c.time + tL ρ + 23 := by simp [c_loop, c_i]; omega
          simp only [List.length_nil, o_loop] at g1 g2 ⊢
          refine ⟨by omega, by omega, gd, ?_⟩
          rw [wireEval_consumeFirstM, hLk]; simpa using hr
  · exact (hInit c₀ hpc hPre0 hfits).2.2.2.2.2.2.2 y xs hLk |>.2

/-- **`consumeFirstM` template.** Evaluates `Comp.consumeFirstM K l pComp mk` in window
`[dst, dst + room)` (`7 ≤ room`) at code `[o, o + (ll + lp + lm + 104))` in time
`tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K)`. -/
theorem CompOKG_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (offs : Slots) (dst room o ll lp lm : Nat)
    (tL : Env Γ → Nat) (tp tm : Env (t :: Γ) → Nat)
    (hroom : 7 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hinit : BlockAt p (o + ll) (listLoopInit K (dst + 1) (dst + 2)))
    (hbr0 : p[o + ll + 15]? = some (.branch (.eq r2 r3) (o + ll + 47 + lp)))
    (hcopy : BlockAt p (o + ll + 16) cfmCopyInit)
    (hsc : BlockAt p (o + ll + 23) (stepCursor (dst + 3) (dst + 5)))
    (hP : CompOKG w M enc A p (o + ll + 34) lp pComp ((dst + 5) :: offs) (dst + 6) (room - 6) tp)
    (hite : BlockAt p (o + ll + 34 + lp) (iteHead (dst + 5)))
    (hbrF : p[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) (o + ll + 65 + lp)))
    (hdec : BlockAt p (o + ll + 39 + lp) (cntDec (dst + 4)))
    (hbrB : p[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) (o + ll + 23)))
    (hnf : BlockAt p (o + ll + 47 + lp) (nfCore dst))
    (hjnf : p[o + ll + 64 + lp]? = some (.jump (o + (ll + lp + lm + 104))))
    (hM : ExprOK w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm))) :
    CompOKG w M enc A p o (ll + lp + lm + 104) (Comp.consumeFirstM K l pComp mk) offs dst room
      (fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        ((l.eval ρ).take K)) := by
  intro ρ hb
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  choose Fp hP' using fun u : t.denote => hP (.cons u ρ) hb
  choose gM hgM using fun u : t.denote => hM (.cons u ρ) hb (spec := wireSpec I)
  exact ⟨_, (CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm hroom ρ hb
    hgL hinit hbr0 hcopy hsc hP' hite hbrF hdec hbrB hnf hjnf hgM hft).1⟩

end Template

/-! ## 5. Generator (`genC_consumeFirstM`, `35 ≤ B`) and code-size (`genW_consumeFirstM`) -/

section Gen

/-- `consumeFirstM` code generator (`EC.consumeFirstM`). -/
@[expose] def codeConsumeFirstM (K : Nat) (gl : Gen) (ll : Nat) (gp : Gen) (lp : Nat) (gm : Gen) (lm : Nat) :
    Gen := fun offs dst o =>
  let o_loop := o + ll + 23
  let o_nf := o + ll + 47 + lp
  let o_found := o + ll + 65 + lp
  let o_end := o + (ll + lp + lm + 104)
  gl offs (dst + 1) o ++
    listLoopInit K (dst + 1) (dst + 2) ++
    [.branch (.eq r2 r3) o_nf] ++
    cfmCopyInit ++
    stepCursor (dst + 3) (dst + 5) ++
    gp ((dst + 5) :: offs) (dst + 6) (o + ll + 34) ++
    iteHead (dst + 5) ++
    [.branch (.lt r3 r2) o_found] ++
    cntDec (dst + 4) ++
    [.branch (.lt r3 r2) o_loop] ++
    nfCore dst ++
    [.jump o_end] ++
    gm ((dst + 5) :: offs) (dst + 6) o_found ++
    foundTail dst (o_found + lm)

/-- `EC.consumeFirstMLen`: code length `ll + lp + lm + 104`. -/
@[expose] def consumeFirstMLen (_K ll lp lm : Nat) : Nat := ll + lp + lm + 104

/-- `EC.consumeFirstMReq`: frame window requirement `max 7 (max (rl + 1) (max (rp + 6) (rm + 6)))`. -/
@[expose] def consumeFirstMReq (_K rl rp rm : Nat) : Nat := max 7 (max (rl + 1) (max (rp + 6) (rm + 6)))

theorem consumeFirstMLen_le {C : Nat} (hC : 104 ≤ C) (K la lb lc : Nat) :
    consumeFirstMLen K la lb lc ≤ la + lb + lc + C := by
  simp only [consumeFirstMLen]; omega

section GenOKCSec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

/-- **`consumeFirstM` generator** (field `CompCompile.ExtOKC.consumeFirstM_ok`, for `35 ≤ B`). -/
theorem genC_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm : Gen} {ll rl lp rp lm rm : Nat} {Xl : Env Γ → Nat}
    {Xp Xm : Env (t :: Γ) → Nat}
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hP : GenOKC w M enc A B gp lp rp Xp p)
    (hM : GenOK w M enc B gm lm rm Xm mk)
    (hB35 : 35 ≤ B) :
    GenOKC w M enc A B (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlP, tp, hbP, okP⟩ := hP
  obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun offs dst o => by
      simp [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM]; omega,
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      ((l.eval ρ).take K),
    fun ρ => ?_, ?_⟩
  · have h1 := hbL ρ
    have h2 := cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B p.cost mk.cost hB35 (expr_cost_pos mk)
      (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
    have key : B * (Comp.consumeFirstM K l p mk).cost =
        B * l.cost + K * (B * (p.cost + mk.cost + 1)) + B := by
      simp only [Comp.cost]; ring
    dsimp only [Ty.denote] at h2 ⊢
    omega
  intro prog offs dst room o hr hblk
  simp only [consumeFirstMReq] at hr; simp only [codeConsumeFirstM] at hblk
  have hll := hlL offs (dst + 1) o
  have hlp := hlP ((dst + 5) :: offs) (dst + 6) (o + ll + 34)
  have hlm := hlM ((dst + 5) :: offs) (dst + 6) (o + ll + 65 + lp)
  exact CompOKG_consumeFirstM K l p mk offs dst room o ll lp lm tL tp tm (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk [hll])
    (by blk_get hblk [hll, listLoopInit_length])
    (by blk_get hblk [hll, listLoopInit_length])
    (by blk_get hblk [hll, listLoopInit_length, cfmCopyInit_length])
    (okP prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by omega)
      (by blk_get hblk [hll, listLoopInit_length, cfmCopyInit_length, stepCursor_length]))
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length])
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length])
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length])
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length])
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length])
    (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length])
    (okM prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 65 + lp) (by omega)
      (by blk_get hblk [hll, hlp, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length]))
    (by blk_get hblk [hll, hlp, hlm, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length])

end GenOKCSec

section Size

theorem sp_cfmCopyInit {N : Nat} (h1 : 1 ≤ N) : SmallP N cfmCopyInit := by
  simp only [cfmCopyInit, SmallP, SmallF, and_true]; omega

theorem sp_nfCore {N dst : Nat} (h1 : 1 ≤ N) (hd : dst ≤ N) : SmallP N (nfCore dst) := by
  simp only [nfCore, SmallP, SmallF, true_and, and_true]; omega

theorem sp_foundTail {N dst o_ft : Nat} (h2 : 2 ≤ N) (hd : dst ≤ N) (ho : o_ft + 39 ≤ N) :
    SmallP N (foundTail dst o_ft) := by
  simp only [foundTail, foundSetup, loopCode, appBody, foundFin,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil,
    SmallP, SmallF, true_and, and_true]
  omega

/-- **`consumeFirstM` code-size bound** (field `CodeSizeComp.ExtWC.consumeFirstM`). -/
theorem genW_consumeFirstM {N : Nat} (hN : 15 ≤ N) (K : Nat)
    (gl : Gen) (ll rl La : Nat) (gp : Gen) (lp rp Lb : Nat) (gm : Gen) (lm rm Lc : Nat)
    (hL : GenW N gl ll rl La) (hP : GenW N gp lp rp Lb) (hM : GenW N gm lm rm Lc) :
    GenW N (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (2 * bits K + 2 + La + Lb + Lc) := by
  intro offs dst o ho hd hl
  simp only [consumeFirstMReq] at hd
  simp only [consumeFirstMLen] at hl
  have ho5 : ∀ k ∈ (dst + 5) :: offs, k ≤ N := offs_cons (by omega) ho
  obtain ⟨lenL, wL⟩ := hL offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨lenP, wP⟩ := hP ((dst + 5) :: offs) (dst + 6) (o + ll + 34) ho5 (by omega) (by omega)
  obtain ⟨lenM, wM⟩ := hM ((dst + 5) :: offs) (dst + 6) (o + ll + 65 + lp) ho5 (by omega) (by omega)
  have wInit := wideSum_listLoopInit (K := K) (curSlot := dst + 1) (cntSlot := dst + 2)
    hN (by omega) (by omega)
  have hsp : ∀ is, SmallP N is → wideSum N is = 0 := fun _ => wideSum_of_smallP hN
  refine ⟨by simp only [codeConsumeFirstM, consumeFirstMLen, List.length_append, List.length_cons,
      List.length_nil, lenL, lenP, lenM, listLoopInit_length, cfmCopyInit_length,
      stepCursor_length, iteHead_length, cntDec_length, nfCore_length, foundTail_length]; omega, ?_⟩
  simp only [codeConsumeFirstM, wideSum_append,
    hsp [.branch (.eq r2 r3) (o + ll + 47 + lp)] (sp_branch _ (by omega)),
    hsp [.branch (.lt r3 r2) (o + ll + 65 + lp)] (sp_branch _ (by omega)),
    hsp [.branch (.lt r3 r2) (o + ll + 23)] (sp_branch _ (by omega)),
    hsp cfmCopyInit (sp_cfmCopyInit (by omega)),
    hsp (stepCursor (dst + 3) (dst + 5)) (sp_stepCursor (by omega) (by omega) (by omega)),
    hsp (iteHead (dst + 5)) (sp_iteHead (by omega)),
    hsp (cntDec (dst + 4)) (sp_cntDec (by omega) (by omega)),
    hsp (nfCore dst) (sp_nfCore (by omega) (by omega)),
    hsp [.jump (o + (ll + lp + lm + 104))] (sp_jump (by omega)),
    hsp (foundTail dst (o + ll + 65 + lp + lm)) (sp_foundTail (by omega) (by omega) (by omega))]
  omega

end Size

end Gen

end Computational.Proofs.WordRAM.Compile.CompConsumeFirst
