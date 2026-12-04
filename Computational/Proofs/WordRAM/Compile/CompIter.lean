/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompLoop  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.Comp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: the `iter` template (`CompOKG_iter`, `genC_iter`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompIter

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond RAMBinOp RAMData Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_congr)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW wireSpec wireEval AnsPred guardRun wireEvalA gsupp ansGuard)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe safeAll_append execs_append
  loadSlot storeSlot constR Repr_transfer)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  straight_det seq_det FinPost FinPost.discipline)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits copyFin copyFin_spec
  copyFin_length r2 r3 r4 constFin)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt map_fst_obind guardRun_obind
  guardRun_pure obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.CompLoop (loopJ loopT LoopExit JSpec_loop condHolds_goto)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)

/-! ## 1. `iterM` algebra and its guarded run -/

section Alg

theorem iterM_succ' {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (f : α → m α) :
    ∀ (j : Nat) (x : α), iterM f (j + 1) x = iterM f j x >>= f
  | 0, x => by simp [iterM]
  | j + 1, x => by
    rw [iterM, iterM, bind_assoc]
    exact bind_congr (fun y => iterM_succ' f j y)

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem gsupp_bind' (A : AnsPred I) {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β} (hx : x ∈ gsupp I A oa)
    (hy : y ∈ gsupp I A (f x)) : y ∈ gsupp I A (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

theorem gsupp_iterM_succ (A : AnsPred I) {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    {j : Nat} {x a b : α} (ha : a ∈ gsupp I A (iterM f j x)) (hb : b ∈ gsupp I A (f a)) :
    b ∈ gsupp I A (iterM f (j + 1) x) := by
  rw [iterM_succ']; exact gsupp_bind' A ha hb

/-- Guarded run of `iterM`, one round peeled off the front. -/
theorem guard_iterM_succ (A : AnsPred I) {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    (k : Nat) (s : α) :
    (simulateQ (ansGuard I A) (iterM f (k + 1) s)).run =
      obind (simulateQ (ansGuard I A) (f s)).run
        (fun a => (simulateQ (ansGuard I A) (iterM f k a)).run) := by
  simp only [iterM, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  refine bind_congr (fun o => ?_)
  rcases o with _ | a <;> rfl

theorem guard_iterM_zero (A : AnsPred I) {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    (s : α) : (simulateQ (ansGuard I A) (iterM f 0 s)).run = pure (some s) := by
  simp [iterM]

end Alg

/-! ## 2. Fuel-only loop model -/

section LoopN

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : Nat}

/-- Fuel-only loop model (no test of the branch condition): `k` rounds of the body model, each
followed by the back jump, then the exit branch. Agrees with `loopJ` under an invariant that makes
the condition hold exactly at fuel `0` (`JSpec_loopN`). -/
@[expose] def loopN {σ : Type} (o lb : Nat)
    (FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))) :
    Nat → σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))
  | 0, s, c => pure (some (s, goto c (o + lb + 2)))
  | k + 1, s, c => obind (FB s (goto c (o + 1))) (fun sc => loopN o lb FB k sc.1 (goto sc.2 o))

theorem loopJ_eq_loopN {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    ∀ K s c, Inv K s c → loopJ o lb cnd FB K s c = loopN o lb FB K s c
  | 0, s, c, _ => rfl
  | K + 1, s, c, hI => by
    have hc := hcnd K s c hI
    simp only [loopJ, loopN, hc, Bool.false_eq_true, ↓reduceIte]
    refine obind_congr _ (fun sc hsc => ?_)
    have hpre : Inv (K + 1) s (goto c (o + 1)) ∧ condHolds (goto c (o + 1)) cnd = false :=
      ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hc⟩
    have h3 := ((hB K s).post _ rfl hpre sc.1 sc.2 hsc).2.2
    exact loopJ_eq_loopN hInvData hcnd hB K sc.1 (goto sc.2 o) (hInvData _ _ sc.2 _ rfl h3)

/-- `JSpec_loop` with the fuel-only model. -/
theorem JSpec_loopN {σ : Type} {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o lb K : Nat}
    {cnd : RAMCond r} {Inv : Nat → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : Nat → Nat}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s)) :
    JSpec (spec := spec) w M p o (lb + 2) (fun c => Inv K (s0 c) c)
      (fun _ s' c' => LoopExit o lb cnd Inv s' c') (loopT tB K)
      (fun c => loopN o lb FB K (s0 c) c) :=
  (JSpec_loop (s0 := s0) hbr hjmp hInvData h0 hB).congr_F
    (fun c _ hc => loopJ_eq_loopN hInvData hcnd hB K (s0 c) c hc)

theorem loopT_const (a : Nat) : ∀ K, loopT (fun _ => a) K = 1 + K * (a + 2)
  | 0 => by simp [loopT]
  | K + 1 => by rw [loopT, loopT_const a K, Nat.succ_mul]; omega

end LoopN

/-! ## 3. Straight-line pieces -/

section Straight

/-- Counter setup: `mem[fp + dst + 2] := n` (via `r2`), `r3 := 0`. -/
@[expose] def iterInit (n dst : Nat) : List (RAMInstr numRegs) := constFin n (dst + 2) ++ constR r3 0

@[simp] theorem iterInit_length (n dst : Nat) : (iterInit n dst).length = 5 := by simp [iterInit, constFin]

/-- Counter step: `r2 := mem[fp + dst + 2] - 1`, store it back, `r3 := 0`. -/
@[expose] def iterDec (dst : Nat) : List (RAMInstr numRegs) :=
  loadSlot r2 r4 (dst + 2) ++ constR r3 1 ++ [.bin .sub r2 r2 r3] ++ storeSlot r2 r4 (dst + 2) ++
    constR r3 0

@[simp] theorem iterDec_length (dst : Nat) : (iterDec dst).length = 9 := by simp [iterDec]

theorem iterInit_facts (n dst : Nat) (c : RAMCfg numRegs) :
    (execs (iterInit n dst) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + (dst + 2)) n ∧
    (execs (iterInit n dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (iterInit n dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (iterInit n dst) c).data.regs r2 = n ∧
    (execs (iterInit n dst) c).data.regs r3 = 0 := by
  simp [iterInit, constFin, storeSlot, constR, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4,
    regFp, regHp]

theorem iterInit_safe {w : Nat} (n dst : Nat) (c : RAMCfg numRegs) (hn : Fits w n)
    (hk : Fits w (dst + 2)) (ha : Fits w (c.data.regs regFp + (dst + 2))) (h0 : Fits w 0) :
    SafeAll w (iterInit n dst) c := by
  simp only [regFp] at ha
  simp [iterInit, constFin, storeSlot, constR, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
    r2, r3, r4, regFp, hn, hk, ha, h0]

theorem iterDec_facts (dst : Nat) (c : RAMCfg numRegs) :
    (execs (iterDec dst) c).data.mem =
      Function.update c.data.mem (c.data.regs regFp + (dst + 2))
        (c.data.mem (c.data.regs regFp + (dst + 2)) - 1) ∧
    (execs (iterDec dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (iterDec dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (iterDec dst) c).data.regs r2 = c.data.mem (c.data.regs regFp + (dst + 2)) - 1 ∧
    (execs (iterDec dst) c).data.regs r3 = 0 := by
  simp [iterDec, loadSlot, storeSlot, constR, exec, RAMData.set, RAMBinOp.eval, r2, r3, r4,
    regFp, regHp]

theorem iterDec_safe {w : Nat} (dst : Nat) (c : RAMCfg numRegs) (hk : Fits w (dst + 2))
    (ha : Fits w (c.data.regs regFp + (dst + 2))) (h0 : Fits w 0) (h1 : Fits w 1)
    (hv : Fits w (c.data.mem (c.data.regs regFp + (dst + 2)))) :
    SafeAll w (iterDec dst) c := by
  simp only [regFp] at ha hv
  simp [iterDec, loadSlot, storeSlot, constR, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
    r2, r3, r4, regFp, hk, ha, h0, h1]
  unfold Fits at hv ⊢; omega

end Straight

/-! ## 4. The `iter` template -/

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem fits_iter {Γ : List (Ty S)} {t : Ty S} {n : Nat} {e : Expr O Γ t}
    {body : Comp O I (t :: Γ) t} {ρ : Env Γ} :
    compFitsW w enc A (Comp.iter n e body) ρ ↔ Fits w n ∧ exprFitsW w enc e ρ ∧
      ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
        ValFitsW w enc _ a ∧ compFitsW w enc A body (.cons a ρ) :=
  Iff.rfl

theorem wireEval_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (ρ : Env Γ) :
    wireEval (Comp.iter n e body) ρ = iterM (fun a => wireEval body (.cons a ρ)) n (e.eval ρ) := by
  simp only [wireEval]

/-- The guarded run of the fuel-only loop model is the guarded `iterM`. -/
theorem guard_loopN {σ α : Type} (o lb : Nat) (f : α → OracleComp (unifSpec + wireSpec I) α)
    (FB : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × σ)))
    (G : σ → RAMCfg numRegs)
    (hFB : ∀ s c, Option.map Prod.fst <$> guardRun I A (FB s c) =
      (simulateQ (ansGuard I A) (f s)).run) :
    ∀ k s c, Option.map Prod.fst <$> guardRun I A
        (loopN (spec := wireSpec I) o lb (fun s c => obind (FB s c)
          (fun sc => pure (some (sc.1, G sc.2)))) k s c) =
      (simulateQ (ansGuard I A) (iterM f k s)).run
  | 0, s, c => by simp [loopN, guard_iterM_zero]
  | k + 1, s, c => by
    simp only [loopN]
    rw [guardRun_obind, guard_iterM_succ]
    have hB : ∀ s c, Option.map Prod.fst <$> guardRun I A (obind (FB s c)
        (fun sc => pure (some (sc.1, G sc.2)))) = (simulateQ (ansGuard I A) (f s)).run := by
      intro s c
      rw [guardRun_obind]
      simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
      exact hFB s c
    refine (map_fst_obind _ (fun a c' => guardRun I A (loopN (spec := wireSpec I) o lb
      (fun s c => obind (FB s c) (fun sc => pure (some (sc.1, G sc.2)))) k a (goto c' o))) _
      (fun a c' => guard_loopN o lb f FB G hFB k a (goto c' o))).trans ?_
    rw [← hB s (goto c (o + 1))]

/-- Loop invariant of the `iter` template, at counter `k` (`k` rounds left), accumulator `s`:
`r2 = k`, `r3 = 0`, the counter slot `dst + 2` holds `k`, `s` (reachable after `n - k` rounds) is
represented in slot `dst + 1`, and the run from the template entry `c₀` stays in the window with
allocation `m + (n - k) * X`. -/
@[expose] def IterInv {t : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) (x0 : t.denote)
    (n hb dst room m X : Nat) (c₀ : RAMCfg numRegs) (k : Nat) (s : t.denote)
    (c : RAMCfg numRegs) : Prop :=
  k ≤ n ∧ s ∈ gsupp I A (iterM f (n - k) x0) ∧ c.data.regs r2 = k ∧ c.data.regs r3 = 0 ∧
    c.data.mem (c.data.regs regFp + (dst + 2)) = k ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem t s (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
    Mid dst room (m + (n - k) * X) c₀ c

theorem IterInv.data {t : Ty S} {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    {x0 : t.denote} {n hb dst room m X : Nat} {c₀ : RAMCfg numRegs} {k : Nat} {s : t.denote}
    {c c' : RAMCfg numRegs} (hc : c.data = c'.data)
    (h : IterInv w enc A f x0 n hb dst room m X c₀ k s c) :
    IterInv w enc A f x0 n hb dst room m X c₀ k s c' := by
  unfold IterInv Mid at h ⊢; rw [← hc]; exact h

/-- A window run is not disturbed by a write to slot `j` inside the window. -/
theorem mid_upd {dst room s j v : Nat} {c₀ c c' : RAMCfg numRegs} (h : Mid dst room s c₀ c)
    (hj1 : dst ≤ j) (hj2 : j < dst + room)
    (hfp : c'.data.regs regFp = c.data.regs regFp) (hhp : c'.data.regs regHp = c.data.regs regHp)
    (hm : c'.data.mem = Function.update c.data.mem (c.data.regs regFp + j) v) :
    Mid dst room s c₀ c' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨hfp.trans h1, by omega, by omega, fun a ha hw => ?_⟩
  rw [hm, Function.update_of_ne (by rw [h1]; omega), h4 a ha hw]

/-- `FinPost.mid` for a finisher writing a slot `dst'` inside the window. -/
theorem finPost_mid_in {t : Ty S} {hb dst room s k dst' : Nat} {c₀ c c' : RAMCfg numRegs}
    {v : t.denote} (h : Mid dst room s c₀ c) (h1 : dst ≤ dst') (h2 : dst' < dst + room)
    (hf : FinPost w enc t hb dst' k v c c') : Mid dst room (s + k) c₀ c' := by
  obtain ⟨g1, g2, g3, g4⟩ := h
  obtain ⟨f1, f2, f3, f4, -⟩ := hf
  refine ⟨f1.trans g1, by omega, by omega, fun a ha hw => ?_⟩
  rw [f4 a (by omega) (by rw [g1]; omega), g4 a ha hw]

theorem mul_sub_succ (n k X : Nat) (hk : k + 1 ≤ n) : (n - (k + 1)) * X + X = (n - k) * X := by
  rw [show n - k = n - (k + 1) + 1 by omega, Nat.add_one_mul]

theorem mul_sub_le (n k X : Nat) : (n - k) * X ≤ n * X := Nat.mul_le_mul_right _ (by omega)

/-- Entry of the loop: after the accumulator block and `iterInit`, the invariant holds with
`k = n`, allocation `m = tE`. -/
theorem iter_init {Γ : List (Ty S)} {t : Ty S} (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote)
    {ρ : Env Γ} {offs : Slots} {x0 : t.denote} {n hb dst room tE T X : Nat}
    {c₀ c₁ : RAMCfg numRegs} (hroom : 3 ≤ room) (hT : tE + n * X ≤ T) (hn : Fits w n)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hd : FrameDiscipline w enc t hb (dst + 1) (room - 1) tE c₀ x0 c₁) :
    SafeAll w (iterInit n dst) c₁ ∧
      IterInv w enc A f x0 n hb dst room tE X c₀ n x0 (execs (iterInit n dst) c₁) := by
  have hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, -, -⟩ := pre_fits hP1
  have hbw := (pre_fits hP1).2.2.2.1
  have h0 : Fits w 0 := by have := (hf 0 (by omega)).1; unfold Fits at this ⊢; omega
  obtain ⟨i1, i2, i3, i4, i5⟩ := iterInit_facts n dst c₁
  refine ⟨iterInit_safe n dst c₁ hn (hf 2 (by omega)).1 (hf 2 (by omega)).2 h0, ?_⟩
  refine ⟨le_rfl, by simp [gsupp, iterM], i4, i5, by rw [i1, i2]; simp, ?_, ?_⟩
  · rw [i1, i2, i3, Function.update_of_ne (by omega)]
    refine Repr_transfer w enc (hp := c₁.data.regs regHp) ?_ le_rfl _ _ _ (disc_repr hd)
    intro a ha1 ha2
    exact Function.update_of_ne (by have := hm.1; have := i2; omega) _ _
  · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact mid_upd (j := dst + 2) hm (by omega) (by omega) i2 i3 (by rw [i1, hm.1])

/-- The body's precondition from the invariant at `k + 1` (window `[dst + 3, dst + room)`, frame
`(dst + 1) :: offs`). -/
theorem iter_bodyPre {Γ : List (Ty S)} {t : Ty S}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote} {ρ : Env Γ} {offs : Slots}
    {x0 s : t.denote} {n hb dst room m X T tb k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + n * X ≤ T) (htb : tb ≤ X)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ (k + 1) s c) (hv : ValFitsW w enc t s) :
    FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c := by
  obtain ⟨hk, -, -, -, -, hr, hm⟩ := hI
  have h1 := mul_sub_succ n k X hk
  have h2 := mul_sub_le n k X
  have hP' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hP hm (by omega) (by omega)
    (by omega)
  obtain ⟨-, ho, -⟩ := hP
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv, henv1⟩⟩
  · intro o' ho'
    rcases List.mem_cons.mp ho' with h | h
    · omega
    · have := ho o' h; omega
  · unfold Fits at hfit1 ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit1

/-- One round's tail: after the body (result in slot `dst + 3`), `copyFin (dst + 3) (dst + 1)`
then `iterDec` re-establish the invariant at `k`. -/
theorem iter_step {Γ : List (Ty S)} {t : Ty S}
    (f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote) {ρ : Env Γ} {offs : Slots}
    {x0 s s' : t.denote} {n hb dst room m X T tb k : Nat} {c₀ c c' : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + n * X ≤ T) (htb : tb + 6 ≤ X) (hn : Fits w n)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ (k + 1) s c)
    (hPb : FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) tb c)
    (hd : FrameDiscipline w enc t hb (dst + 3) (room - 3) tb c s' c')
    (hs' : s' ∈ gsupp I A (f s)) :
    SafeAll w (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c' ∧
      IterInv w enc A f x0 n hb dst room m X c₀ k s'
        (execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst) c') := by
  obtain ⟨hk, hsupp, -, -, hcnt, -, hm⟩ := hI
  have e1 := mul_sub_succ n k X hk
  have e2 := mul_sub_le n k X
  have hmb := Mid.ofDisc hd
  obtain ⟨-, -, -, hwb, hbhb, hfitb, -⟩ := hPb
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, hw1, hbh1⟩ := pre_fits hP1
  have hfp' : c'.data.regs regFp = c.data.regs regFp := hmb.1
  have hfx : ∀ j, j ≤ dst + 3 → Fits w j ∧ Fits w (c'.data.regs regFp + j) := by
    intro j hj
    rw [hfp']
    unfold Fits at hfitb ⊢; constructor <;> omega
  have hC := copyFin_spec (enc := enc) (dst + 3) hb (dst + 1) s' c' (hfx _ le_rfl).1
    (hfx _ le_rfl).2 (hfx _ (by omega)).1 (hfx _ (by omega)).2 (by rw [hfp']; omega)
    (disc_repr hd)
  obtain ⟨hsC, hfC⟩ := hC
  set c₂ := execs (copyFin (dst + 3) (dst + 1)) c' with hc₂
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfC
  have hcnt2 : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = k + 1 := by
    rw [f1, f4 _ (by have := hmb.2.1; omega) (by omega), hfp',
      hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt]
  obtain ⟨d1, d2, d3, d4, d5⟩ := iterDec_facts dst c₂
  have hsD : SafeAll w (iterDec dst) c₂ := by
    refine iterDec_safe dst c₂ (hfx (dst + 2) (by omega)).1
      (by rw [f1]; exact (hfx (dst + 2) (by omega)).2)
      (by have := (hfx 0 (by omega)).1; unfold Fits at this ⊢; omega)
      (by have := (hfx 1 (by omega)).1; unfold Fits at this ⊢; omega) ?_
    rw [hcnt2]; unfold Fits at hn ⊢; omega
  refine ⟨(safeAll_append w _ _ c').2 ⟨hsC, hsD⟩, ?_⟩
  rw [execs_append]
  refine ⟨by omega, ?_, by rw [d4, hcnt2]; simp, d5, by rw [d1, d2, hcnt2]; simp, ?_, ?_⟩
  · rw [show n - k = n - (k + 1) + 1 by omega]
    exact gsupp_iterM_succ A f hsupp hs'
  · rw [d1, d2, d3, Function.update_of_ne (by omega), f1]
    refine Repr_transfer w enc (hp := c₂.data.regs regHp) ?_ le_rfl _ _ _ f5
    intro a ha1 ha2
    exact Function.update_of_ne (by have := f1; omega) _ _
  · have hm1 := hmb.widen (dst := dst) (room := room) (by omega) (by omega)
    have hm2 := finPost_mid_in (hm.trans hm1) (dst' := dst + 1) (by omega) (by omega)
      ⟨f1, f2, f3, f4, f5⟩
    have hm3 := mid_upd (j := dst + 2) hm2 (by omega) (by omega) d2 d3
      (by rw [d1, hcnt2])
    refine hm3.mono ?_
    rw [copyFin_length]; omega

/-- Loop exit: the counter is `0`, so the accumulator is a guarded result of the `n` rounds; the
exit copy closes the parent's frame discipline. -/
theorem iter_exit {Γ : List (Ty S)} {t : Ty S}
    {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote} {ρ : Env Γ} {offs : Slots}
    {x0 s : t.denote} {n hb dst room m X T k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 3 ≤ room) (hT : m + n * X + 6 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ k s c) (hk0 : k = 0) :
    s ∈ gsupp I A (iterM f n x0) ∧ SafeAll w (copyFin (dst + 1) dst) c ∧
      FrameDiscipline w enc t hb dst room T c₀ s (execs (copyFin (dst + 1) dst) c) := by
  subst hk0
  obtain ⟨-, hsupp, -, -, -, hr, hm⟩ := hI
  simp only [Nat.sub_zero] at hsupp hm
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, hw1, -⟩ := pre_fits hP1
  have hC := copyFin_spec (enc := enc) (dst + 1) hb dst s c (hf 1 (by omega)).1
    (hf 1 (by omega)).2 (by simpa using (hf 0 (by omega)).1)
    (by simpa using (hf 0 (by omega)).2) (by omega) hr
  refine ⟨hsupp, hC.1, FinPost.discipline hm (by omega) hC.2 ?_⟩
  rw [copyFin_length]; omega

theorem iterInv_k0 {t : Ty S} {f : t.denote → OracleComp (unifSpec + wireSpec I) t.denote}
    {x0 s : t.denote} {n hb dst room m X k : Nat} {c₀ c : RAMCfg numRegs}
    (hI : IterInv w enc A f x0 n hb dst room m X c₀ k s c)
    (h : k = 0 ∨ condHolds c (.eq r2 r3) = true) : k = 0 := by
  obtain ⟨-, -, h2, h3, -⟩ := hI
  rcases h with h | h
  · exact h
  · simp only [condHolds, decide_eq_true_eq, h2, h3] at h; exact h

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- A joint spec proved separately for every entry configuration `c₀` (with `c = c₀` in the
precondition). -/
theorem JSpec_ofPointwise {o len t : Nat} {α : Type} {Pre : RAMCfg numRegs → Prop}
    {D : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    (h : ∀ c₀, JSpec (spec := wireSpec I) w M p o len (fun c => c = c₀ ∧ Pre c) D t F) :
    JSpec (spec := wireSpec I) w M p o len Pre D t F where
  run c hpc hc T hT := (h c).run c hpc ⟨rfl, hc⟩ T hT
  post c hpc hc v c' hv := (h c).post c hpc ⟨rfl, hc⟩ v c' hv

/-- One round of the `iter` template: the body model, then the step code
`copyFin (dst + 3) (dst + 1) ++ iterDec dst`. -/
@[expose] def iterRound {t : Ty S} (dst : Nat)
    (Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (s : t.denote) (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  obind (Fb s c)
    (fun vc => pure (some (vc.1, execs (copyFin (dst + 3) (dst + 1) ++ iterDec dst) vc.2)))

/-- The block model of the `iter n e body` template, from the accumulator code `gE` and the body
sub-witness `Fb`: `n` rounds of `loopN` from the initialised counter, then the exit copy. -/
@[expose] def iterModel {t : Ty S} (n : Nat) (x0 : t.denote) (dst o le lb : Nat)
    (gE : RAMCfg numRegs → RAMCfg numRegs)
    (Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)))
    (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs)) :=
  obind (loopN (spec := wireSpec I) (o + (le + 5)) (lb + 15) (iterRound dst Fb) n x0
      (execs (iterInit n dst) (gE c)))
    (fun ac => pure (some (ac.1, execs (copyFin (dst + 1) dst) ac.2)))

/-- **One round of `iter` (joint spec).** Under the loop invariant at `k + 1` (and the loop
condition false), `iterRound` re-establishes it at `k`. -/
theorem iterRound_JSpec {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (ρ : Env Γ) (hb : Nat) (c₀ : RAMCfg numRegs)
    (hP : FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀)
    (hfit : compFitsW w enc A (Comp.iter n e body) ρ)
    {Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hB : ∀ s, CompOKGAt w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb (.cons s ρ) hb (Fb s))
    (k : Nat) (s : t.denote) :
    JSpec (spec := wireSpec I) w M p (o + (le + 5) + 1) (lb + 15)
      (fun c => IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room
        (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ s' c' => IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
        room (tE ρ) (tK ρ + 17) c₀ k s' c')
      (tK ρ + 15) (iterRound dst Fb s) := by
  obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit
  have hJb := fun s => (hB s).2
  let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
  have hS := straight_det (spec := wireSpec I) (w := w) (M := M) stp hstp
  have hlen : stp.length = 15 := by simp [stp]
  rw [hlen] at hS
  have hsI : ∀ c, IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c →
      ValFitsW w enc t s ∧ compFitsW w enc A body (.cons s ρ) ∧ tb (.cons s ρ) ≤ tK ρ := by
    intro c hI
    obtain ⟨hk, hs, -⟩ := hI
    have := hfb (n - (k + 1)) (by omega) s hs
    exact ⟨this.1, this.2, htk ρ _ (by omega) s hs⟩
  have hpre : ∀ c, IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst
      room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false →
      FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3)
        (tb (.cons s ρ)) c ∧ compFitsW w enc A body (.cons s ρ) := by
    intro c h
    obtain ⟨hv, hc, ht⟩ := hsI c h.1
    exact ⟨iter_bodyPre (X := tK ρ + 17) hroom (by omega) (by omega) hP h.1 hv, hc⟩
  have hAll := JSpec.bind ((hJb s).mono' hpre (fun _ _ _ _ h => h)
      (fun c h => (hsI c h.1).2.2))
    (fun v => JSpec.ofDet v (execs stp) hS)
    (fun c₁ v c₂ _ h _ hd => by
      obtain ⟨-, -, ht⟩ := hsI c₁ h.1
      exact (iter_step (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
        (by omega) (by omega) hn hP h.1 (hpre c₁ h).1 hd.1 hd.2).1)
  refine hAll.mono (fun _ h => h) ?_ le_rfl
  rintro c v c' h ⟨a, c₁, -, ⟨hd, hg⟩, -, rfl, rfl, -⟩
  obtain ⟨-, -, ht⟩ := hsI c h.1
  exact (iter_step (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
    (by omega) (by omega) hn hP h.1 (hpre c h).1 hd hg).2

/-- **`iter n e body` template, exposing form.** As `CompOKG_iter` at a fixed `ρ`/`hb`, with
the accumulator code `gE` and body sub-witness `Fb` named; the witness is `iterModel`, and the
loop-head invariant holds after the counter setup. -/
theorem CompOKG_iter_of {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (ρ : Env Γ) (hb : Nat) {gE : RAMCfg numRegs → RAMCfg numRegs}
    (hgE : BlockSpec (spec := wireSpec I) w M p o le
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c ∧ exprFitsW w enc e ρ)
      (fun c c' => c' = gE c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc t hb (dst + 1) (room - 1) (tE ρ) c (e.eval ρ) c')
      (tE ρ) (fun c => pure (some (gE c))))
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    {Fb : t.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hB : ∀ s, CompOKGAt w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb (.cons s ρ) hb (Fb s))
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGAt w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) ρ hb (iterModel n (e.eval ρ) dst o le lb gE Fb) ∧
    ∀ c₀, c₀.pc = o → FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀ →
      compFitsW w enc A (Comp.iter n e body) ρ →
      IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
        (tK ρ + 17) c₀ n (e.eval ρ) (execs (iterInit n dst) (gE c₀)) := by
  unfold CompOKGAt iterModel
  beta_reduce
  have hFb := fun s => (hB s).1
  have hJb := fun s => (hB s).2
  let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
  let fin := copyFin (dst + 1) dst
  let G := iterRound dst Fb
  refine ⟨⟨fun c => ?_, ?_⟩, ?_⟩
  · -- the guard equation
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    unfold wireEvalA
    rw [wireEval_iter]
    exact guard_loopN (o + (le + 5)) (lb + 15) (fun a => wireEval body (.cons a ρ)) Fb
      (execs stp) (fun s c => hFb s c) n (e.eval ρ) _
  · -- the joint spec, for each entry configuration
    refine JSpec_ofPointwise (fun c₀ => ?_)
    by_cases hP0 : FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c₀ ∧
        compFitsW w enc A (Comp.iter n e body) ρ
    swap
    · exact JSpec.vacuous (fun c h => hP0 (h.1 ▸ h.2))
    obtain ⟨hP, hfit⟩ := hP0
    obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit
    -- accumulator, then counter setup
    have hX' := hgE.mono
      (Pre' := fun c => c.pc = o ∧ (c = c₀ ∧
        FramePre w enc ρ offs hb dst room (tE ρ + n * (tK ρ + 17) + 12) c ∧
        compFitsW w enc A (Comp.iter n e body) ρ))
      (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
        h.2.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfe⟩)
      (fun _ _ _ h => h) le_rfl
    have hIn := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
    rw [iterInit_length] at hIn
    have hXI := seq_det hX' hIn (fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
        (by omega) hn hP' hq.2).1)
    -- one round
    have hBody := iterRound_JSpec n e body offs dst room o le lb tE tb tK hroom htk hstp ρ hb c₀
      hP hfit hB
    -- the loop
    have hLoop := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (le + 5))
      (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
      (Inv := IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
        (tK ρ + 17) c₀)
      (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := G)
      hbr hjmp (fun k s c c' hc h => IterInv.data hc h)
      (fun s c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun k s c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hBody
    -- the exit copy
    have hF := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin (dst + 1) dst) hfin
    rw [copyFin_length] at hF
    have hmid : ∀ (c : RAMCfg numRegs) (a : t.denote) (c₁ : RAMCfg numRegs),
        LoopExit (o + (le + 5)) (lb + 15) (.eq r2 r3)
          (IterInv w enc A (fun a => wireEval body (.cons a ρ)) (e.eval ρ) n hb dst room (tE ρ)
            (tK ρ + 17) c₀) a c₁ →
        SafeAll w (copyFin (dst + 1) dst) c₁ := by
      intro c a c₁ hx
      obtain ⟨k, c', hI, hk, rfl⟩ := hx
      exact (iter_exit (X := tK ρ + 17) hroom (by omega) hP
        (IterInv.data (goto_data c' (o + (le + 5) + (lb + 15) + 2)).symm hI)
        (iterInv_k0 hI hk)).2.1
    have hLF := JSpec.bind hLoop (fun v => JSpec.ofDet v (execs (copyFin (dst + 1) dst)) hF)
      (fun c a c₁ _ _ _ hx => hmid c a c₁ hx)
    have hAll := JSpec_pre hXI hLF (fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
        (by omega) hn hP' hq.1.2).2)
    rw [show le + 5 + (lb + 15 + 2 + 6) = le + lb + 28 by omega, loopT_const,
      show tK ρ + 15 + 2 = tK ρ + 17 by omega] at hAll
    refine hAll.mono (fun c h => h) ?_ (by omega)
    rintro c v c' ⟨rfl, hP', -⟩ ⟨-, a, c₁, -, ⟨k, c₂, hI, hk, rfl⟩, -, rfl, rfl, -⟩
    obtain ⟨hs, -, hd⟩ := iter_exit (X := tK ρ + 17) hroom
      (by omega) hP' (IterInv.data (goto_data c₂ (o + (le + 5) + (lb + 15) + 2)).symm hI)
      (iterInv_k0 hI hk)
    exact ⟨hd, by rw [wireEval_iter]; exact hs⟩
  · -- the loop-head invariant certificate
    intro c₀ hpc hP hfit
    obtain ⟨hn, hfe, -⟩ := fits_iter.1 hfit
    have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    have hd := (hgE.post c₀ ⟨hpc, hPe, hfe⟩ (gE c₀) (by simp)).1.2.2.2
    exact (iter_init (A := A) (fun a => wireEval body (.cons a ρ)) (X := tK ρ + 17) hroom
      (by omega) hn hP hd).2

/-- **`iter n e body` template.** Layout (offsets relative to `o`): `e` into slot `dst + 1` (`le`);
`iterInit` (5); loop head `branch (r2 = r3) exit` at `le + 5`; `body` in frame `(dst + 1) :: offs`
into slot `dst + 3` (`lb`); `copyFin (dst + 3) (dst + 1) ++ iterDec dst` (15); `jump` back; exit
`copyFin (dst + 1) dst` (6). Total length `le + lb + 28`. Time `tE ρ + n * (tK ρ + 17) + 12`,
where `tK ρ` bounds the body time at every accumulator reachable in fewer than `n` rounds. The code
size does not depend on `n` (a real counted loop). -/
theorem CompOKG_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat) (tE : Env Γ → Nat)
    (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hE : ExprOK w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKG w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3) (room - 3)
      tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKG w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) := by
  intro ρ hb
  obtain ⟨gE, hgE⟩ := hE ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB (.cons s ρ) hb
  exact ⟨_, (CompOKG_iter_of n e body offs dst room o le lb tE tb tK hroom htk ρ hb hgE hinit hbr
    hB' hstp hjmp hfin).1⟩

end Template

/-! ## 5. The `iter` generator (field `CompCompile.ExtOKC.iter_ok`) -/

section Gen

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

/-- `iter` code (`EC.iter n ge le gb lb := codeIter n ge le gb lb`), the `CompOKG_iter` layout. -/
@[expose] def codeIter (n : Nat) (ge : Gen) (le : Nat) (gb : Gen) (lb : Nat) : Gen := fun offs dst o =>
  ge offs (dst + 1) o ++ iterInit n dst ++
    [.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)] ++
    gb ((dst + 1) :: offs) (dst + 3) (o + (le + 5) + 1) ++
    (copyFin (dst + 3) (dst + 1) ++ iterDec dst) ++ [.jump (o + (le + 5))] ++
    copyFin (dst + 1) dst

theorem genC_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : Nat} {Xe : Env Γ → Nat}
    {Xb : Env (t :: Γ) → Nat} (Y : Env Γ → Nat)
    (hE : GenOK w M enc B ge le re Xe e) (hB : GenOKC w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenOKC w M enc A B (codeIter n ge le gb lb) (le + lb + 28) (max 3 (max (re + 1) (rb + 3)))
      (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + n * ((B * body.cost + Y ρ) + 17) + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn : n * ((B * body.cost + Y ρ) + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk; simp only [codeIter] at hblk
  exact CompOKG_iter n e body offs dst room o le lb tE tb (fun ρ => B * body.cost + Y ρ)
    (by omega) (fun ρ j hj a ha => by have := hbB (.cons a ρ); have := hY ρ j hj a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iterInit_length])
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) (by blk_get hblk [iterInit_length]))
    (by blk_get hblk [iterInit_length])
    (by blk_get hblk [iterInit_length, copyFin_length, iterDec_length])
    (by blk_get hblk [iterInit_length, copyFin_length, iterDec_length])

end Gen

end Computational.Proofs.WordRAM.Compile.CompIter
