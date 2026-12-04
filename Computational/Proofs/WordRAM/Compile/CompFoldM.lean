/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompListLoop  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: the `foldM` template (`CompOKG_foldM`, `genC_foldM`, `genW_foldM`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompFoldM

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface foldML bits)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW wireSpec wireEval AnsPred guardRun wireEvalA gsupp ansGuard)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (execs SafeAll safeAll_append execs_append
  Repr_transfer AgreeOn)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  repr_keep straight_det seq_det FinPost)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (pre_fits copyFin copyFin_spec
  copyFin_length r2 r3 fits_one)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt guardRun_obind
  guardRun_pure obind_pure_comp map_obind obind_map)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit)
open Computational.Proofs.WordRAM.Compile.CompIter (gsupp_bind' loopN JSpec_loopN loopT_const
  JSpec_ofPointwise mid_upd finPost_mid_in mul_sub_succ mul_sub_le)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt drop_sub_succ take_sub_succ
  take_K_elem valFitsW_of_mem_take listLoopInit listLoopInit_length stepCursor stepCursor_length
  cntDec cntDec_length cntDec_facts cntDec_safe wideSum_listLoopInit sp_stepCursor sp_cntDec
  listLoopInit_chain stepCursor_chain chain_keep)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW offs_cons wideSum_of_smallP
  wideSum_branch wideSum_jump sp_copyFin)

/-! ## 1. `foldML` algebra and its guarded run -/

section Alg

theorem foldML_append_singleton {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (f : α → β → m β) :
    ∀ (xs : List α) (x : α) (b : β),
      foldML f b (xs ++ [x]) = foldML f b xs >>= f x
  | [], _, _ => by simp [foldML]
  | _ :: xs, x, b => by
    simp only [List.cons_append, foldML, bind_assoc]
    exact bind_congr (fun b' => foldML_append_singleton f xs x b')

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem gsupp_foldML_snoc (A : AnsPred I) {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    {xs : List α} {x : α} {z acc acc' : β}
    (hacc : acc ∈ gsupp I A (foldML f z xs)) (hacc' : acc' ∈ gsupp I A (f x acc)) :
    acc' ∈ gsupp I A (foldML f z (xs ++ [x])) := by
  rw [foldML_append_singleton]
  exact gsupp_bind' A hacc hacc'

theorem guard_foldML_nil (A : AnsPred I) {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β) (b : β) :
    (simulateQ (ansGuard I A) (foldML f b [])).run = pure (some b) := by
  simp [foldML]

theorem guard_foldML_cons (A : AnsPred I) {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec I) β) (b : β) (x : α) (xs : List α) :
    (simulateQ (ansGuard I A) (foldML f b (x :: xs))).run =
      obind (simulateQ (ansGuard I A) (f x b)).run
        (fun b' => (simulateQ (ansGuard I A) (foldML f b' xs)).run) := by
  simp only [foldML, simulateQ_bind, OptionT.run_bind, Option.elimM, obind]
  refine bind_congr (fun o => ?_)
  rcases o with _ | b' <;> rfl

/-- One-round model of `foldM` over state `(acc, xs)` (`xs` = remaining elements). -/
@[expose] def foldStep {ι' : Type} {spec : OracleSpec ι'} {α β : Type}
    (Fb : α → β → RAMCfg numRegs → OracleComp (unifSpec + spec) (Option (β × RAMCfg numRegs)))
    (preF postF : RAMCfg numRegs → RAMCfg numRegs) :
    (β × List α) → RAMCfg numRegs →
      OracleComp (unifSpec + spec) (Option ((β × List α) × RAMCfg numRegs))
  | (_, []), _ => pure none
  | (acc, x :: xs), c =>
      obind (Fb x acc (preF c)) (fun vc => pure (some ((vc.1, xs), postF vc.2)))

/-- The guarded run of `loopN` with `foldStep` over `xs.length` rounds projects to the guarded
`foldML`. -/
theorem guard_loopN_foldML (A : AnsPred I) {α β : Type} (o lb : Nat)
    (f : α → β → OracleComp (unifSpec + wireSpec I) β)
    (Fb : α → β → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (β × RAMCfg numRegs)))
    (preF postF : RAMCfg numRegs → RAMCfg numRegs)
    (hFb : ∀ x acc c, Option.map Prod.fst <$> guardRun I A (Fb x acc c) =
      (simulateQ (ansGuard I A) (f x acc)).run) :
    ∀ (xs : List α) (acc : β) (c : RAMCfg numRegs),
      Option.map (fun sc => sc.1.1) <$>
        guardRun I A (loopN (spec := wireSpec I) o lb (foldStep Fb preF postF) xs.length
          (acc, xs) c) =
      (simulateQ (ansGuard I A) (foldML f acc xs)).run
  | [], acc, c => by simp [loopN, guard_foldML_nil]
  | x :: xs, acc, c => by
    have ih := guard_loopN_foldML A o lb f Fb preF postF hFb xs
    simp only [List.length_cons, loopN, foldStep]
    rw [guardRun_obind, guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp]
    rw [obind_map, map_obind]
    simp only [ih]
    rw [← obind_map Prod.fst _ (fun b' => (simulateQ (ansGuard I A) (foldML f b' xs)).run),
      hFb, ← guard_foldML_cons]

end Alg

/-! ## 2. Loop invariant and transitions for `foldM` -/

section Template

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem fits_foldM {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} {ρ : Env Γ} :
    compFitsW w enc A (Comp.foldM K l z f) ρ ↔
      Fits w K ∧ exprFitsW w enc l ρ ∧ exprFitsW w enc z ρ ∧
      ∀ j < K, ∀ (x : t.denote), (l.eval ρ)[j]? = some x →
        ∀ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)),
          ValFitsW w enc _ acc ∧ compFitsW w enc A f (.cons x (.cons acc ρ)) :=
  Iff.rfl

theorem wireEval_foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (ρ : Env Γ) :
    wireEval (Comp.foldM K l z f) ρ =
      foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
        ((l.eval ρ).take K) := by
  simp only [wireEval]

/-- Loop invariant of `foldM` at counter `k` (`k` items left) and state `s = (acc, xs)`, for
`L = (l.eval ρ).take K`: `xs = L.drop (|L| - k)`, `acc` is reachable after folding `L.take (|L| - k)`,
`r2 = k`, `r3 = 0`, slot `dst + 3` holds `k`, slot `dst + 1` holds a `ChainAt` for `xs`, slot
`dst + 2` represents `acc`, and the run stays in `[dst, dst + room)` with allocation
`m + (|L| - k) * X`. -/
@[expose] def FoldInv {t u : Ty S} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    (L : List t.denote) (z0 : u.denote) (hb dst room m X : Nat) (c₀ : RAMCfg numRegs)
    (k : Nat) (s : u.denote × List t.denote) (c : RAMCfg numRegs) : Prop :=
  k ≤ L.length ∧
  s.2 = L.drop (L.length - k) ∧
  s.1 ∈ gsupp I A (foldML f z0 (L.take (L.length - k))) ∧
  c.data.regs r2 = k ∧
  c.data.regs r3 = 0 ∧
  c.data.mem (c.data.regs regFp + (dst + 3)) = k ∧
  ChainAt w enc hb (c.data.regs regHp) c.data.mem t s.2
    (c.data.mem (c.data.regs regFp + (dst + 1))) ∧
  Repr w enc hb (c.data.regs regHp) c.data.mem u s.1
    (c.data.mem (c.data.regs regFp + (dst + 2))) ∧
  Mid dst room (m + (L.length - k) * X) c₀ c

theorem FoldInv.data {t u : Ty S}
    {f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {z0 : u.denote} {hb dst room m X : Nat} {c₀ : RAMCfg numRegs}
    {k : Nat} {s : u.denote × List t.denote} {c c' : RAMCfg numRegs}
    (hc : c.data = c'.data)
    (h : FoldInv w enc A f L z0 hb dst room m X c₀ k s c) :
    FoldInv w enc A f L z0 hb dst room m X c₀ k s c' := by
  unfold FoldInv Mid at h ⊢; rw [← hc]; exact h

/-- Precondition for `z` (into `dst + 2`, room `room - 2`) after `l` ran into `dst + 1`. -/
theorem fold_pre_z {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {offs : Slots} {lval : List t.denote}
    {hb dst room tL tZ T : Nat} {c₀ c₁ : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hT : tL + tZ ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hdL : FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) tL c₀ lval c₁) :
    FramePre w enc ρ offs hb (dst + 2) (room - 2) tZ c₁ := by
  have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  exact FramePre.mono_head
    (pre_of_mid (dst' := dst + 2) (room' := room - 2) hP hmL (by omega) (by omega) (by omega))
    (by omega)

/-- Loop entry: after `l` (into `dst + 1`), `z` (into `dst + 2`), and
`listLoopInit K (dst + 1) (dst + 3)`, `FoldInv` holds at `k = (lval.take K).length` with
`m = tL + tZ`. -/
theorem fold_init {Γ : List (Ty S)} {t u : Ty S}
    (f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    {ρ : Env Γ} {offs : Slots} {lval : List t.denote} {z0 : u.denote}
    {K hb dst room tL tZ T X : Nat} {c₀ c₁ c₂ : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hK : Fits w K) (hT : tL + tZ + (lval.take K).length * X ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hdL : FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) tL c₀ lval c₁)
    (hdZ : FrameDiscipline w enc u hb (dst + 2) (room - 2) tZ c₁ z0 c₂) :
    SafeAll w (listLoopInit K (dst + 1) (dst + 3)) c₂ ∧
      FoldInv w enc A f (lval.take K) z0 hb dst room (tL + tZ) X c₀ (lval.take K).length
        (z0, lval.take K) (execs (listLoopInit K (dst + 1) (dst + 3)) c₂) := by
  have hPz := fold_pre_z (tZ := tZ) hroom (by omega) hP hdL
  obtain ⟨-, -, -, hw1, hbh1, -, -⟩ := hPz
  have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
  have hmZ := Mid.ofDisc hdZ
  have hmLZ : Mid dst room (tL + tZ) c₀ c₂ :=
    hmL.trans (hmZ.widen (dst := dst) (room := room) (by omega) (by omega))
  have hrL := repr_keep (j := dst + 1) (by omega) hw1 hbh1 hmZ (disc_repr hdL)
  have hrZ := disc_repr hdZ
  obtain ⟨hsafe, hmid, hchain, hcnt, hr2, hr3, hfp, hhp, hag, hoth⟩ :=
    listLoopInit_chain (K := K) (curSlot := dst + 1) (cntSlot := dst + 3) hK (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hP hmLZ hrL
  refine ⟨hsafe, le_rfl, by simp, by simp [gsupp, foldML], hr2, hr3, hcnt, hchain, ?_, ?_⟩
  · rw [hfp, hhp, hoth _ (by omega) (by omega)]
    exact Repr_transfer w enc hag le_rfl u z0 _ hrZ
  · simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact hmid

/-- Pre-body cursor advance: from `FoldInv` at `k + 1` and `(acc, x :: xs')`, running
`stepCursor (dst + 1) (dst + 4)` is safe, preserves `Mid`, advances `dst + 1` to `xs'`, keeps the
counter in `dst + 3`, and establishes `FramePre` for `f` in frame `(dst + 4) :: (dst + 2) :: offs`
at window `[dst + 5, dst + room)`. -/
theorem fold_pre_body {Γ : List (Ty S)} {t u : Ty S}
    {f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {ρ : Env Γ} {offs : Slots} {L : List t.denote} {z0 acc : u.denote}
    {x : t.denote} {xs' : List t.denote} {hb dst room m X T tf_val k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hT : m + L.length * X ≤ T) (htf : tf_val ≤ X)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : FoldInv w enc A f L z0 hb dst room m X c₀ (k + 1) (acc, x :: xs') c)
    (hvx : ValFitsW w enc t x) (hvacc : ValFitsW w enc u acc) :
    let c₁ := execs (stepCursor (dst + 1) (dst + 4)) c
    SafeAll w (stepCursor (dst + 1) (dst + 4)) c ∧
    FramePre w enc (.cons x (.cons acc ρ)) ((dst + 4) :: (dst + 2) :: offs) hb (dst + 5)
      (room - 5) tf_val c₁ ∧
    Mid dst room (m + (L.length - (k + 1)) * X) c₀ c₁ ∧
    ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t xs'
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) ∧
    c₁.data.mem (c₁.data.regs regFp + (dst + 3)) = k + 1 := by
  obtain ⟨hk, -, -, -, -, hcnt, hchain, hrAcc, hm⟩ := hI
  have e1 := mul_sub_succ L.length k X hk
  have e2 := mul_sub_le L.length k X
  obtain ⟨hsafe, hm1, hrX1, hchain1, hfp1, hhp1, hag1, hoth1⟩ :=
    stepCursor_chain (curSlot := dst + 1) (elemSlot := dst + 4) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hP hm hchain
  set c₁ := execs (stepCursor (dst + 1) (dst + 4)) c
  have hrAcc1 : Repr w enc hb (c₁.data.regs regHp) c₁.data.mem u acc
      (c₁.data.mem (c₁.data.regs regFp + (dst + 2))) := by
    rw [hfp1, hhp1, hoth1 _ (by omega) (by omega)]
    exact Repr_transfer w enc hag1 le_rfl u acc _ hrAcc
  have hcnt1 : c₁.data.mem (c₁.data.regs regFp + (dst + 3)) = k + 1 := by
    rw [hfp1, hoth1 _ (by omega) (by omega), hcnt]
  have hP' := pre_of_mid (dst' := dst + 5) (room' := room - 5) hP hm1 (by omega) (by omega)
    (by omega)
  obtain ⟨-, ho, -⟩ := hP
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  refine ⟨hsafe, ⟨⟨hrX1, ⟨hrAcc1, hF1⟩⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hvx, ⟨hvacc, henv1⟩⟩⟩,
    hm1, hchain1, hcnt1⟩
  · intro o' ho'
    rcases List.mem_cons.mp ho' with rfl | ho'
    · omega
    · rcases List.mem_cons.mp ho' with rfl | ho'
      · omega
      · have := ho o' ho'; omega
  · unfold Fits at hfit1 ⊢
    exact Nat.lt_of_le_of_lt (by omega) hfit1

/-- Post-body step: after `stepCursor` and the body `f` (writing `acc'` to `dst + 5`),
`copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)` is safe and re-establishes `FoldInv` at `k` with
`(acc', xs')`. -/
theorem fold_post_step {Γ : List (Ty S)} {t u : Ty S}
    (f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote)
    {ρ : Env Γ} {offs : Slots} {L : List t.denote} {z0 acc acc' : u.denote}
    {x : t.denote} {xs' : List t.denote} {K hb dst room m X T tf_val k : Nat}
    {c₀ c c₂ : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hK : Fits w K) (hKL : L.length ≤ K)
    (hT : m + L.length * X ≤ T) (htf : tf_val + 6 ≤ X)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : FoldInv w enc A f L z0 hb dst room m X c₀ (k + 1) (acc, x :: xs') c)
    (hvx : ValFitsW w enc t x) (hvacc : ValFitsW w enc u acc)
    (hd : FrameDiscipline w enc u hb (dst + 5) (room - 5) tf_val
      (execs (stepCursor (dst + 1) (dst + 4)) c) acc' c₂)
    (hacc' : acc' ∈ gsupp I A (f x acc)) :
    SafeAll w (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) c₂ ∧
      FoldInv w enc A f L z0 hb dst room m X c₀ k (acc', xs')
        (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) c₂) := by
  obtain ⟨-, hPb, hm1, hchain1, hcnt1⟩ :=
    fold_pre_body hroom hT (by omega) hP hI hvx hvacc (tf_val := tf_val)
  obtain ⟨hk, hxs, hsupp, -⟩ := hI
  have hd_eq := drop_sub_succ L hk
  rw [← hxs] at hd_eq
  obtain ⟨hx_eq, hxs'_eq⟩ := List.cons.inj hd_eq
  have e1 := mul_sub_succ L.length k X hk
  have e2 := mul_sub_le L.length k X
  have hmb := Mid.ofDisc hd
  have ⟨_, _, _, hwb, hbhb, hfitb, _⟩ := hPb
  have hfp2 : c₂.data.regs regFp =
      (execs (stepCursor (dst + 1) (dst + 4)) c).data.regs regFp := hmb.1
  have hchain2 := chain_keep w enc (curSlot := dst + 1) (by omega) hwb hbhb hmb hchain1
  have hcnt2 : c₂.data.mem (c₂.data.regs regFp + (dst + 3)) = k + 1 := by
    rw [hfp2, hmb.2.2.2 _ (by omega) (Or.inl (by omega)), hcnt1]
  have hfx : ∀ j, j ≤ dst + 5 → Fits w j ∧ Fits w (c₂.data.regs regFp + j) := by
    intro j hj
    rw [hfp2]
    unfold Fits at hfitb ⊢; constructor <;> omega
  have hC := copyFin_spec (enc := enc) (dst + 5) hb (dst + 2) acc' c₂
    (hfx _ le_rfl).1 (hfx _ le_rfl).2 (hfx _ (by omega)).1 (hfx _ (by omega)).2
    (by rw [hfp2]; omega) (disc_repr hd)
  obtain ⟨hsC, hfC⟩ := hC
  set c₃ := execs (copyFin (dst + 5) (dst + 2)) c₂
  obtain ⟨f1, f2, f3, f4, f5⟩ := hfC
  have hhp2_pos : c₂.data.regs regFp + (dst + 5) < c₂.data.regs regHp := by
    have := hmb.2.1; omega
  have hcnt3 : c₃.data.mem (c₃.data.regs regFp + (dst + 3)) = k + 1 := by
    rw [f1, f4 _ (by omega) (by omega), hcnt2]
  have hchain3 : ChainAt w enc hb (c₃.data.regs regHp) c₃.data.mem t xs'
      (c₃.data.mem (c₃.data.regs regFp + (dst + 1))) := by
    rw [f1, f4 _ (by omega) (by omega)]
    exact ChainAt.transfer w enc (fun a _ ha2 => f4 a ha2 (by omega)) f2 hchain2
  have hsD : SafeAll w (cntDec (dst + 3)) c₃ := by
    refine cntDec_safe (dst + 3) c₃ (hfx (dst + 3) (by omega)).1
      (by rw [f1]; exact (hfx (dst + 3) (by omega)).2)
      (fits_one hPb) ?_
    rw [hcnt3]; unfold Fits at hK ⊢; omega
  obtain ⟨d1, d2, d3, d4, d5⟩ := cntDec_facts (dst + 3) c₃
  refine ⟨(safeAll_append w _ _ c₂).2 ⟨hsC, hsD⟩, ?_⟩
  rw [execs_append]
  refine ⟨by omega, hxs'_eq, ?_, by rw [d4, hcnt3]; simp, d5,
    by rw [d1, d2, Function.update_self, hcnt3]; simp, ?_, ?_, ?_⟩
  · rw [take_sub_succ L hk, ← hx_eq]
    exact gsupp_foldML_snoc A f hsupp hacc'
  · rw [d1, d2, d3, Function.update_of_ne (by omega)]
    exact ChainAt.update w enc (Or.inl (by omega)) hchain3
  · rw [d1, d2, d3, Function.update_of_ne (by omega)]
    exact Repr_transfer w enc (AgreeOn.update (Or.inl (by omega))) le_rfl u acc' _ f5
  · have hm_b := hmb.widen (dst := dst) (room := room) (by omega) (by omega)
    have hm_c := finPost_mid_in (hm1.trans hm_b) (dst' := dst + 2) (by omega) (by omega)
      ⟨f1, f2, f3, f4, f5⟩
    have hm_d := mid_upd (j := dst + 3) hm_c (by omega) (by omega) d2 d3 d1
    refine hm_d.mono ?_
    rw [copyFin_length]; omega

/-- Loop exit: at `k = 0`, `s.1` is in the guarded support of `foldML f z0 L`, and
`copyFin (dst + 2) dst` closes the parent's frame discipline. -/
theorem fold_exit {Γ : List (Ty S)} {t u : Ty S}
    {f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {ρ : Env Γ} {offs : Slots} {L : List t.denote} {z0 : u.denote}
    {s : u.denote × List t.denote} {hb dst room m X T k : Nat} {c₀ c : RAMCfg numRegs}
    (hroom : 6 ≤ room) (hT : m + L.length * X + 6 ≤ T)
    (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI : FoldInv w enc A f L z0 hb dst room m X c₀ k s c) (hk0 : k = 0) :
    s.1 ∈ gsupp I A (foldML f z0 L) ∧ SafeAll w (copyFin (dst + 2) dst) c ∧
      FrameDiscipline w enc u hb dst room T c₀ s.1 (execs (copyFin (dst + 2) dst) c) := by
  subst hk0
  obtain ⟨-, -, hsupp, -, -, -, -, hr, hm⟩ := hI
  simp only [Nat.sub_zero, List.take_length] at hsupp hm
  have hP1 := pre_of_mid hP hm (by omega) le_rfl le_rfl
  obtain ⟨hf, -, -, hw1, -⟩ := pre_fits hP1
  have hC := copyFin_spec (enc := enc) (dst + 2) hb dst s.1 c
    (hf 2 (by omega)).1 (hf 2 (by omega)).2
    (by simpa using (hf 0 (by omega)).1) (by simpa using (hf 0 (by omega)).2)
    (by omega) hr
  refine ⟨hsupp, hC.1, FinPost.discipline hm (by omega) hC.2 ?_⟩
  rw [copyFin_length]; omega

theorem foldInv_k0 {t u : Ty S}
    {f : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {z0 : u.denote} {s : u.denote × List t.denote}
    {hb dst room m X k : Nat} {c₀ c : RAMCfg numRegs}
    (hI : FoldInv w enc A f L z0 hb dst room m X c₀ k s c)
    (h : k = 0 ∨ condHolds c (.eq r2 r3) = true) : k = 0 := by
  obtain ⟨-, -, -, h2, h3, -⟩ := hI
  rcases h with h | h
  · exact h
  · simp only [condHolds, decide_eq_true_eq, h2, h3] at h; exact h

/-- Active-round fits and body-time extraction from `FoldInv` at `k + 1` and `(acc, x :: xs')`. -/
theorem fold_bodyFits {Γ : List (Ty S)} {t u : Ty S} {K : Nat} {l : Expr O Γ (.list t)}
    {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u} {offs : Slots}
    {hb dst room : Nat} {tL tZ : Env Γ → Nat} {tf : Env (t :: u :: Γ) → Nat}
    {tK : Env Γ → Nat} {ρ : Env Γ} {c₀ c : RAMCfg numRegs} {k : Nat}
    {acc : u.denote} {x : t.denote} {xs' : List t.denote}
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (hP : FramePre w enc ρ offs hb dst room
      (tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) c₀)
    (hfit : compFitsW w enc A (Comp.foldM K l z f) ρ)
    (hI : FoldInv w enc A (fun x acc => wireEval f (.cons x (.cons acc ρ)))
      ((l.eval ρ).take K) (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀
      (k + 1) (acc, x :: xs') c) :
    ValFitsW w enc t x ∧ ValFitsW w enc u acc ∧
      compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
      tf (.cons x (.cons acc ρ)) ≤ tK ρ := by
  set L := (l.eval ρ).take K
  obtain ⟨-, hfl, -, hff⟩ := fits_foldM.1 hfit
  obtain ⟨hk, hxs, hsupp, -⟩ := hI
  have hd_eq := drop_sub_succ L hk
  rw [← hxs] at hd_eq
  obtain ⟨hx_eq, -⟩ := List.cons.inj hd_eq
  have hj_lt : L.length - (k + 1) < L.length := by omega
  obtain ⟨hjK, hlj, hx_mem, htake_eq⟩ :=
    take_K_elem (l.eval ρ) K (L.length - (k + 1)) hj_lt
  change (l.eval ρ)[L.length - (k + 1)]? = some (L[L.length - (k + 1)]'hj_lt) at hlj
  change (L[L.length - (k + 1)]'hj_lt) ∈ (l.eval ρ).take K at hx_mem
  change L.take (L.length - (k + 1)) = (l.eval ρ).take (L.length - (k + 1)) at htake_eq
  rw [← hx_eq] at hlj hx_mem
  rw [htake_eq] at hsupp
  obtain ⟨hvacc, hcf⟩ := hff _ hjK x hlj acc hsupp
  have hvx := valFitsW_of_mem_take w enc hP.2.2.2.2.2.2 hfl hx_mem
  exact ⟨hvx, hvacc, hcf, htk ρ _ hjK x hx_mem acc hsupp⟩

/-- One round of the `foldM` loop model. -/
@[expose] def foldRound {t u : Ty S} (dst : Nat)
    (Fb : t.denote → u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))) :
    (u.denote × List t.denote) → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option ((u.denote × List t.denote) × RAMCfg numRegs)) :=
  foldStep Fb (execs (stepCursor (dst + 1) (dst + 4)))
    (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))

/-- Named block model of the `foldM K l z f` template. -/
@[expose] def foldMModel {t u : Ty S} (K dst o ll lz lf : Nat) (z0 : u.denote) (L : List t.denote)
    (gL gZ : RAMCfg numRegs → RAMCfg numRegs)
    (Fb : t.denote → u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)))
    (c : RAMCfg numRegs) :
    OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs)) :=
  obind (loopN (spec := wireSpec I) (o + (ll + lz + 15)) (11 + lf + 13) (foldRound dst Fb)
      L.length (z0, L) (execs (listLoopInit K (dst + 1) (dst + 3)) (gZ (gL c))))
    (fun sc => pure (some (sc.1.1, execs (copyFin (dst + 2) dst) sc.2)))

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **One round of `foldM` (joint spec).** Under `FoldInv` at `k + 1` (and `r2 ≠ r3`),
`foldRound` re-establishes `FoldInv` at `k`. -/
theorem foldRound_JSpec {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (offs : Slots)
    (dst room o ll lz lf : Nat) (tL tZ : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 6 ≤ room)
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (hpre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)))
    (hstp : BlockAt p (o + (ll + lz + 15) + 12 + lf)
      (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
    (ρ : Env Γ) (hb : Nat) (c₀ : RAMCfg numRegs)
    (hP : FramePre w enc ρ offs hb dst room
      (tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) c₀)
    (hfit : compFitsW w enc A (Comp.foldM K l z f) ρ)
    {Fb : t.denote → u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hF : ∀ x acc, CompOKGAt w M enc A p (o + (ll + lz + 15) + 12) lf f
      ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) tf (.cons x (.cons acc ρ)) hb
      (Fb x acc))
    (k : Nat) (s : u.denote × List t.denote) :
    JSpec (spec := wireSpec I) w M p (o + (ll + lz + 15) + 1) (11 + lf + 13)
      (fun c => FoldInv w enc A (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k + 1) s c ∧
        condHolds c (.eq r2 r3) = false)
      (fun _ s' c' => FoldInv w enc A (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ k s' c')
      (11 + (tK ρ + 13)) (foldRound dst Fb s) := by
  obtain ⟨hK, -, -, -⟩ := fits_foldM.1 hfit
  set L := (l.eval ρ).take K with hL_def
  have hKL : L.length ≤ K := by rw [hL_def, List.length_take]; omega
  let fsem : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote :=
    fun x acc => wireEval f (.cons x (.cons acc ρ))
  let pre := stepCursor (dst + 1) (dst + 4)
  let post := copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)
  have hJb := fun x acc => (hF x acc).2
  rcases s with ⟨acc, _ | ⟨x, xs'⟩⟩
  · refine JSpec.vacuous (fun c h => ?_)
    obtain ⟨hk, hxs, -⟩ := h.1
    dsimp only at hxs
    have hd_eq := drop_sub_succ L hk
    rw [← hxs] at hd_eq
    simp at hd_eq
  · have hsI : ∀ c, FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
        c₀ (k + 1) (acc, x :: xs') c →
        ValFitsW w enc t x ∧ ValFitsW w enc u acc ∧
          compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
          tf (.cons x (.cons acc ρ)) ≤ tK ρ :=
      fun c hI => fold_bodyFits htk hP hfit hI
    have hPreS := straight_det (spec := wireSpec I) (w := w) (M := M) pre hpre
    rw [show pre.length = 11 from stepCursor_length _ _] at hPreS
    have hPreRound : BlockSpec (spec := wireSpec I) w M p (o + (ll + lz + 15) + 1) 11
        (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
          c₀ (k + 1) (acc, x :: xs') c ∧ condHolds c (.eq r2 r3) = false)
        (fun c c' => c' = execs pre c ∧
          FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
            c₀ (k + 1) (acc, x :: xs') c)
        11 (fun c => pure (some (execs pre c))) :=
      hPreS.mono
        (fun c h => by
          obtain ⟨hvx, hvacc, -, htf⟩ := hsI c h.2.1
          exact ⟨h.1, (fold_pre_body hroom (by omega) (by omega) hP h.2.1 hvx hvacc
            (tf_val := tf (.cons x (.cons acc ρ)))).1⟩)
        (fun c c' h hq => ⟨hq.1, hq.2.1, h.2.1⟩) le_rfl
    have hPostS := straight_det (spec := wireSpec I) (w := w) (M := M) post hstp
    have hpost_len : post.length = 13 := by simp [post]
    rw [hpost_len] at hPostS
    have hFb' : JSpec (spec := wireSpec I) w M p ((o + (ll + lz + 15) + 1) + 11) lf
        (fun c₁ => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 4) :: (dst + 2) :: offs)
          hb (dst + 5) (room - 5) (tf (.cons x (.cons acc ρ))) c₁ ∧
          compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
          tf (.cons x (.cons acc ρ)) ≤ tK ρ)
        (fun c₁ v c₂ => FrameDiscipline w enc u hb (dst + 5) (room - 5)
          (tf (.cons x (.cons acc ρ))) c₁ v c₂ ∧ v ∈ gsupp I A (fsem x acc))
        (tK ρ) (Fb x acc) := by
      have hJb0 := hJb x acc
      rw [show o + (ll + lz + 15) + 12 = (o + (ll + lz + 15) + 1) + 11 by omega] at hJb0
      exact hJb0.mono' (fun _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ _ h => h) (fun _ h => h.2.2)
    have hBodyPost : JSpec (spec := wireSpec I) w M p ((o + (ll + lz + 15) + 1) + 11) (lf + 13)
        (fun c₁ => ∃ c, c₁ = execs pre c ∧
          FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
            c₀ (k + 1) (acc, x :: xs') c)
        (fun c₁ s' c' => ∀ c, c₁ = execs pre c →
          FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
            c₀ (k + 1) (acc, x :: xs') c →
          FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
            c₀ k s' c')
        (tK ρ + 13)
        (fun c₁ => obind (Fb x acc c₁) (fun vc => pure (some ((vc.1, xs'), execs post vc.2)))) := by
      have hBind := JSpec.bind
        (hFb'.mono
          (Pre' := fun c₁ => ∃ c, c₁ = execs pre c ∧
            FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26)
              c₀ (k + 1) (acc, x :: xs') c)
          (fun c₁ ⟨c, hc₁, hI⟩ => by
            subst hc₁
            obtain ⟨hvx, hvacc, hcf, htf⟩ := hsI c hI
            exact ⟨(fold_pre_body hroom (by omega) (by omega) hP hI hvx hvacc).2.1, hcf, htf⟩)
          (fun _ _ _ _ h => h) le_rfl)
        (fun v => JSpec.ofDet (v, xs') (execs post)
          (by rw [show o + (ll + lz + 15) + 12 + lf =
                (o + (ll + lz + 15) + 1) + 11 + lf by omega] at hPostS
              exact hPostS))
        (fun c₁ v c₂ _ ⟨c, hc₁, hI⟩ _ ⟨hd, hacc'⟩ => by
          subst hc₁
          obtain ⟨hvx, hvacc, -, htf⟩ := hsI c hI
          exact (fold_post_step (A := A) fsem (K := K) (X := tK ρ + 26) hroom hK hKL
            (by omega) (by omega) hP hI hvx hvacc hd hacc').1)
      refine hBind.mono (fun _ h => h) ?_ le_rfl
      rintro c₁ s' c' - ⟨v, c₂, -, ⟨hd, hacc'⟩, -, rfl, rfl, -⟩ c hc₁ hI
      subst hc₁
      obtain ⟨hvx, hvacc, -, htf⟩ := hsI c hI
      exact (fold_post_step (A := A) fsem (K := K) (X := tK ρ + 26) hroom hK hKL
        (by omega) (by omega) hP hI hvx hvacc hd hacc').2
    have hRound := JSpec_pre hPreRound hBodyPost (fun c _ _ hI => ⟨c, rfl, hI⟩)
    rw [show 11 + (lf + 13) = 11 + lf + 13 by omega] at hRound
    exact hRound.mono (fun _ h => h) (fun c s' c' _ ⟨hI, hstep⟩ => hstep c rfl hI) le_rfl

/-- **`foldM K l z f` template, exposing form.** Names the witness `foldMModel` and certifies
the loop-head `FoldInv` after `l`, `z`, and `listLoopInit`. -/
theorem CompOKG_foldM_of {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (offs : Slots)
    (dst room o ll lz lf : Nat) (tL tZ : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 6 ≤ room)
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (ρ : Env Γ) (hb : Nat)
    {gL gZ : RAMCfg numRegs → RAMCfg numRegs}
    (hgL : BlockSpec (spec := wireSpec I) w M p o ll
      (fun c => FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c ∧ exprFitsW w enc l ρ)
      (fun c c' => c' = gL c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tL ρ) c (l.eval ρ) c')
      (tL ρ) (fun c => pure (some (gL c))))
    (hgZ : BlockSpec (spec := wireSpec I) w M p (o + ll) lz
      (fun c => FramePre w enc ρ offs hb (dst + 2) (room - 2) (tZ ρ) c ∧ exprFitsW w enc z ρ)
      (fun c c' => c' = gZ c ∧ c'.queries = c.queries ∧
        FrameDiscipline w enc u hb (dst + 2) (room - 2) (tZ ρ) c (z.eval ρ) c')
      (tZ ρ) (fun c => pure (some (gZ c))))
    (hinit : BlockAt p (o + (ll + lz)) (listLoopInit K (dst + 1) (dst + 3)))
    (hbr : p[o + (ll + lz + 15)]? =
      some (.branch (.eq r2 r3) (o + (ll + lz + 15) + (11 + lf + 13) + 2)))
    (hpre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)))
    {Fb : t.denote → u.denote → RAMCfg numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (u.denote × RAMCfg numRegs))}
    (hF : ∀ x acc, CompOKGAt w M enc A p (o + (ll + lz + 15) + 12) lf f
      ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) tf (.cons x (.cons acc ρ)) hb
      (Fb x acc))
    (hstp : BlockAt p (o + (ll + lz + 15) + 12 + lf)
      (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
    (hjmp : p[o + (ll + lz + 15) + (11 + lf + 13) + 1]? = some (.jump (o + (ll + lz + 15))))
    (hfin : BlockAt p (o + (ll + lz + 15) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst)) :
    CompOKGAt w M enc A p o (ll + lz + lf + 47) (Comp.foldM K l z f) offs dst room
      (fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) ρ hb
      (foldMModel K dst o ll lz lf (z.eval ρ) ((l.eval ρ).take K) gL gZ Fb) ∧
    ∀ c₀, c₀.pc = o →
      FramePre w enc ρ offs hb dst room
        (tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) c₀ →
      compFitsW w enc A (Comp.foldM K l z f) ρ →
      FoldInv w enc A (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀
        ((l.eval ρ).take K).length (z.eval ρ, (l.eval ρ).take K)
        (execs (listLoopInit K (dst + 1) (dst + 3)) (gZ (gL c₀))) := by
  unfold CompOKGAt foldMModel foldRound
  beta_reduce
  have hFb := fun x acc => (hF x acc).1
  set L := (l.eval ρ).take K with hL_def
  let fsem : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote :=
    fun x acc => wireEval f (.cons x (.cons acc ρ))
  let pre := stepCursor (dst + 1) (dst + 4)
  let post := copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)
  let fin := copyFin (dst + 2) dst
  let G := foldStep Fb (execs pre) (execs post)
  refine ⟨⟨fun c => ?_, ?_⟩, ?_⟩
  · -- Guard equation
    rw [guardRun_obind]
    simp only [guardRun_pure, obind_pure_comp, Functor.map_map, Option.map_map]
    unfold wireEvalA
    rw [wireEval_foldM, ← hL_def]
    exact guard_loopN_foldML A (o + (ll + lz + 15)) (11 + lf + 13) fsem Fb (execs pre)
      (execs post) (fun x acc c => hFb x acc c) L (z.eval ρ) _
  · -- Joint spec, pointwise in c₀
    refine JSpec_ofPointwise (fun c₀ => ?_)
    by_cases hP0 : FramePre w enc ρ offs hb dst room
        (tL ρ + tZ ρ + L.length * (tK ρ + 26) + 22) c₀ ∧
        compFitsW w enc A (Comp.foldM K l z f) ρ
    swap
    · exact JSpec.vacuous (fun c h => hP0 (h.1 ▸ h.2))
    obtain ⟨hP, hfit⟩ := hP0
    obtain ⟨hK, hfl, hfz, -⟩ := fits_foldM.1 hfit
    -- 1. Prefix: l, then z, then listLoopInit
    have hL' := hgL.mono
      (Pre' := fun c => c.pc = o ∧ (c = c₀ ∧ FramePre w enc ρ offs hb dst room
        (tL ρ + tZ ρ + L.length * (tK ρ + 26) + 22) c ∧
        compFitsW w enc A (Comp.foldM K l z f) ρ))
      (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
        h.2.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfl⟩)
      (fun _ _ _ h => h) le_rfl
    have hLZ := seq_det hL' hgZ (fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact ⟨fold_pre_z hroom (by omega) hP' hq.2, hfz⟩)
    have hIn := straight_det (spec := wireSpec I) (w := w) (M := M)
      (listLoopInit K (dst + 1) (dst + 3)) hinit
    rw [listLoopInit_length] at hIn
    have hPreInit := seq_det hLZ hIn (fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      exact (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK (by rw [← hL_def]; omega)
        hP' hq.1.2 hq.2.2).1)
    -- 2. One loop round
    have hBody := foldRound_JSpec K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk hpre
      hstp ρ hb c₀ hP hfit hF
    -- 3. Loop + exit copy
    have hLoop := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (cnd := .eq r2 r3)
      (Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀)
      (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + (tK ρ + 13)) (FB := G)
      hbr hjmp (fun k s c c' hc h => FoldInv.data hc h)
      (fun s c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun k s c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hBody
    have hF_exit := straight_det (spec := wireSpec I) (w := w) (M := M) fin hfin
    rw [show fin.length = 6 from copyFin_length _ _] at hF_exit
    have hmid_exit : ∀ (c : RAMCfg numRegs) (s : u.denote × List t.denote) (c₁ : RAMCfg numRegs),
        LoopExit (o + (ll + lz + 15)) (11 + lf + 13) (.eq r2 r3)
          (FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀) s c₁ →
        SafeAll w fin c₁ := by
      intro c s c₁ hx
      obtain ⟨k, c', hI, hk, rfl⟩ := hx
      exact (fold_exit (X := tK ρ + 26) hroom (by omega) hP
        (FoldInv.data (goto_data c' (o + (ll + lz + 15) + (11 + lf + 13) + 2)).symm hI)
        (foldInv_k0 hI hk)).2.1
    have hLF := JSpec.bind hLoop (fun s => JSpec.ofDet s.1 (execs fin) hF_exit)
      (fun c s c₁ _ _ _ hx => hmid_exit c s c₁ hx)
    have hAll := JSpec_pre hPreInit hLF (fun c _ h hq => by
      obtain ⟨rfl, hP', -⟩ := h
      simpa only [← hL_def] using
        (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK (by rw [← hL_def]; omega) hP'
          hq.1.1.2 hq.1.2.2).2)
    rw [show (ll + lz) + 15 + (11 + lf + 13 + 2 + 6) = ll + lz + lf + 47 by omega,
      loopT_const, show 11 + (tK ρ + 13) + 2 = tK ρ + 26 by omega] at hAll
    refine hAll.mono (fun c h => h) ?_ (by omega)
    rintro c v c' ⟨rfl, hP', -⟩ ⟨-, s, c₁, -, ⟨k, c₂, hI, hk, rfl⟩, -, rfl, rfl, -⟩
    obtain ⟨hs, -, hd⟩ := fold_exit (X := tK ρ + 26) hroom (by omega) hP'
      (FoldInv.data (goto_data c₂ (o + (ll + lz + 15) + (11 + lf + 13) + 2)).symm hI)
      (foldInv_k0 hI hk)
    exact ⟨hd, by rw [wireEval_foldM, ← hL_def]; exact hs⟩
  · -- Loop-head invariant certificate
    intro c₀ hpc hP hfit
    obtain ⟨hK, hfl, hfz, -⟩ := fits_foldM.1 hfit
    have hPl : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    obtain ⟨⟨hpc1, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc, hPl, hfl⟩ (gL c₀) (by simp)
    have hPz := fold_pre_z (tZ := tZ ρ) hroom (by omega) hP hdL
    obtain ⟨⟨-, -, -, hdZ⟩, -⟩ := hgZ.post (gL c₀) ⟨hpc1, hPz, hfz⟩ (gZ (gL c₀)) (by simp)
    exact (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK (by rw [← hL_def]; omega) hP hdL hdZ).2

/-- **`foldM K l z f` template.** Layout (`o_hd = o + (ll + lz + 15)`): `l` into `dst + 1` (`ll`);
`z` into `dst + 2` (`lz`); `listLoopInit K (dst + 1) (dst + 3)` (15); loop head
`branch (r2 = r3) exit` at `o_hd`; `stepCursor (dst + 1) (dst + 4)` (11); `f` in frame
`(dst + 4) :: (dst + 2) :: offs` into `dst + 5` (`lf`);
`copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)` (13); `jump o_hd` (1); exit
`copyFin (dst + 2) dst` (6). Total length `ll + lz + lf + 47`. Time
`tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22`. -/
theorem CompOKG_foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (offs : Slots)
    (dst room o ll lz lf : Nat) (tL tZ : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 6 ≤ room)
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hZ : ExprOK w M enc p (o + ll) lz z offs (dst + 2) (room - 2) tZ)
    (hinit : BlockAt p (o + (ll + lz)) (listLoopInit K (dst + 1) (dst + 3)))
    (hbr : p[o + (ll + lz + 15)]? =
      some (.branch (.eq r2 r3) (o + (ll + lz + 15) + (11 + lf + 13) + 2)))
    (hpre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)))
    (hF : CompOKG w M enc A p (o + (ll + lz + 15) + 12) lf f
      ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) tf)
    (hstp : BlockAt p (o + (ll + lz + 15) + 12 + lf)
      (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
    (hjmp : p[o + (ll + lz + 15) + (11 + lf + 13) + 1]? = some (.jump (o + (ll + lz + 15))))
    (hfin : BlockAt p (o + (ll + lz + 15) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst)) :
    CompOKG w M enc A p o (ll + lz + lf + 47) (Comp.foldM K l z f) offs dst room
      (fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) := by
  intro ρ hb
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  obtain ⟨gZ, hgZ⟩ := hZ ρ hb (spec := wireSpec I)
  choose Fb hF' using fun (x : t.denote) (acc : u.denote) => hF (.cons x (.cons acc ρ)) hb
  exact ⟨_, (CompOKG_foldM_of K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk ρ hb hgL hgZ
    hinit hbr hpre hF' hstp hjmp hfin).1⟩

end Template

/-! ## 3. Generator (`ExtOKC.foldM_ok`, `ExtWC.foldM`, `ExtLC.foldM`) -/

section Gen

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {B : Nat}

/-- `foldM` code (`EC.foldM K gl ll gz lz gf lf := codeFoldM K gl ll gz lz gf lf`). -/
@[expose] def codeFoldM (K : Nat) (gl : Gen) (ll : Nat) (gz : Gen) (lz : Nat) (gf : Gen) (lf : Nat) : Gen :=
  fun offs dst o =>
    let o_hd := o + (ll + lz + 15)
    gl offs (dst + 1) o ++
    gz offs (dst + 2) (o + ll) ++
    listLoopInit K (dst + 1) (dst + 3) ++
    [.branch (.eq r2 r3) (o_hd + (11 + lf + 13) + 2)] ++
    stepCursor (dst + 1) (dst + 4) ++
    gf ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (o_hd + 12) ++
    (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)) ++
    [.jump o_hd] ++
    copyFin (dst + 2) dst

/-- `EC.foldMLen K ll lz lf`. -/
@[expose] def foldMLen (_K ll lz lf : Nat) : Nat := ll + lz + lf + 47

/-- `EC.foldMReq K rl rz rf`. -/
@[expose] def foldMReq (_K rl rz rf : Nat) : Nat := max 6 (max (rl + 1) (max (rz + 2) (rf + 5)))

theorem foldMLen_le (K ll lz lf : Nat) : foldMLen K ll lz lf ≤ ll + lz + lf + 52 := by
  simp only [foldMLen]; omega

/-- **`foldM` generator** (`ExtOKC.foldM_ok`, with `EC.foldM := codeFoldM`,
`EC.foldMLen := foldMLen`, `EC.foldMReq := foldMReq`). Fits `B = 28` (`26 ≤ B`). -/
theorem genC_foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {gl gz gf : Gen}
    {ll rl lz rz lf rf : Nat} {Xl Xz : Env Γ → Nat} {Xf : Env (t :: u :: Γ) → Nat}
    (Y : Env Γ → Nat)
    (hL : GenOK w M enc B gl ll rl Xl l) (hZ : GenOK w M enc B gz lz rz Xz z)
    (hF : GenOKC w M enc A B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ)
        ((l.eval ρ).take k)), Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
    (hB26 : 26 ≤ B) :
    GenOKC w M enc A B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf)
      (foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ
  obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by
      simp [codeFoldM, foldMLen, hlL, hlZ, hlF, copyFin_length]; omega,
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) + 22,
    fun ρ => ?_, ?_⟩
  · have := hbL ρ
    have := hbZ ρ
    have hKL : ((l.eval ρ).take K).length ≤ K := by rw [List.length_take]; omega
    have h1 : ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) ≤
        K * ((B * f.cost + Y ρ) + 26) :=
      Nat.mul_le_mul_right _ hKL
    have h2 : K * ((B * f.cost + Y ρ) + 26) ≤ K * (B * f.cost + B) + K * Y ρ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K (by omega)
    have key : B * (Comp.foldM K l z f).cost =
        B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce
    omega
  intro p offs dst room o hr hblk; simp only [codeFoldM, foldMReq] at hr hblk
  simpa only [foldMLen] using
    CompOKG_foldM K l z f offs dst room o ll lz lf tL tZ tf (fun ρ => B * f.cost + Y ρ) (by omega)
      (fun ρ j hj x hx acc hacc => by have := hbF (.cons x (.cons acc ρ)); have := hY ρ j hj x hx acc hacc; omega)
      (okL p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
      (okZ p offs (dst + 2) (room - 2) (o + ll) (by omega) (by blk_get hblk))
      (by blk_get hblk) (by blk_get hblk [listLoopInit_length]) (by blk_get hblk [listLoopInit_length])
      (okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) (o + (ll + lz + 15) + 12) (by omega)
        (by blk_get hblk [listLoopInit_length, stepCursor_length]))
      (by blk_get hblk [listLoopInit_length, stepCursor_length])
      (by blk_get hblk [listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length])
      (by blk_get hblk [listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length])

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- Code-size / wide-bits bound for `codeFoldM` (`CodeSizeComp.ExtWC.foldM`). -/
theorem genW_foldM {N : Nat} (hN : 15 ≤ N) (K : Nat)
    (gl : Gen) (ll rl Ll : Nat) (gz : Gen) (lz rz Lz : Nat) (gf : Gen) (lf rf Lf : Nat)
    (hL : GenW N gl ll rl Ll) (hZ : GenW N gz lz rz Lz) (hF : GenW N gf lf rf Lf) :
    GenW N (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf) (foldMReq K rl rz rf)
      (2 * bits K + 2 + Ll + Lz + Lf) := by
  intro offs dst o ho hd hl
  simp only [foldMLen, foldMReq] at hd hl ⊢
  obtain ⟨h1, h2⟩ := hL offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hZ offs (dst + 2) (o + ll) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hF ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (o + (ll + lz + 15) + 12)
    (offs_cons (by omega) (offs_cons (by omega) ho)) (by omega) (by omega)
  have eI := wideSum_listLoopInit (N := N) (K := K) (curSlot := dst + 1) (cntSlot := dst + 3)
    hN (by omega) (by omega)
  have eBr := wideSum_branch hN (.eq r2 r3) (t := o + (ll + lz + 15) + (11 + lf + 13) + 2)
    (by omega)
  have ePre := wideSum_of_smallP hN (sp_stepCursor (N := N) (curSlot := dst + 1)
    (elemSlot := dst + 4) (by omega) (by omega) (by omega))
  have eC1 := wideSum_of_smallP hN (sp_copyFin (N := N) (k := dst + 5) (dst := dst + 2)
    (by omega) (by omega))
  have eDec := wideSum_of_smallP hN (sp_cntDec (N := N) (cntSlot := dst + 3) (by omega) (by omega))
  have eJmp := wideSum_jump hN (t := o + (ll + lz + 15)) (by omega)
  have eFin := wideSum_of_smallP hN (sp_copyFin (N := N) (k := dst + 2) (dst := dst)
    (by omega) (by omega))
  simp only [codeFoldM, List.length_append, List.length_cons, List.length_nil, wideSum_append,
    listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length,
    h1, h3, h5, eBr, ePre, eC1, eDec, eJmp, eFin]
  exact ⟨by omega, by omega⟩

end Gen

end Computational.Proofs.WordRAM.Compile.CompFoldM
