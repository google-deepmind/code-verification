/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompGen  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import

/-!
# Form-1: input-specialized (per-query) time of compiled computations

Untrusted. `CompCompile.compileComp_ok` bounds the RAM time of a compiled `Comp` by the *static*
`B * cm.cost + X ρ`: branches are charged the `max` of their arms. For per-kind handler fuels we
need the time of the arm actually taken. This file provides:

* `GenOKCF … F cm`: `GenOKC` with an arbitrary time bound `F : Env Γ → Nat` (`GenOKC` is the
  instance `F ρ = B * cm.cost + X ρ`, `GenOKC.toF`); `GenOKCF.mono`.
* `genCF_bind`, `genCF_ite`, `genCF_caseOpt`, `genCF_caseSum`: the concrete generators with the
  children's time bounds threaded through (taken arm only).
* `costAtS`: the input-specialized cost certified by the compiler: like the trusted
  `Comp.costAt`, but expression children are charged their static `Expr.cost` (expressions are
  compiled with the static bound); `costAtS_le_cost`.
* `ExtOKCAt`: the three branch-hole fields in `GenOKCF` form; `asmExtOKCAt` proves them for every
  assembled `asmExtCodeC` (in particular `pqEC`) at `24 ≤ B`.
* `compileComp_okAt_on`: for every `CompXB` derivation of a computation querying only tags in `U`,
  given static correctness of such sub-computations, the compiled code is `GenOKCF` with
  `F ρ = B * cm.costAtS ρ + X ρ`; instances `compileComp_okAt` (global `ExtOKC`),
  `asmCompileComp_okAt_on` and `concreteTagCompileComp_okAt_on` (tag-relativized, as used by PQ).
* `DispatchesToS` (`DispatchesTo` with static scrutinee costs) and
  `costAtS_le_arm_cost_of_dispatchesToS`: `cm.costAtS ρ ≤ arm.cost + d` along a pure dispatch.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.GenOKCAt

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr)
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots wireSpec wireEval AnsPred gsupp)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_ite CompOKG_caseOpt
  CompOKG_caseSum CompOKG_bind)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead_length sumHead_length
  payloadCopy_length caseOptArm caseSumArm)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK ExtCode ExtOK codeIte codeCaseOpt
  codeCaseSum codeLet blockAt_cast compileExpr_ok exprExtra)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC ExtCodeC ExtOKC CompXB compileComp
  compLen compReq compileComp_ok)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode SampCodeOK QueryCode
  QueryTagCode CompMapCfmCode CompMapCfmOK asmExtCodeC concreteTagExtCodeC concreteCompMapCfmCode
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.ValFlatQuery (QueryTagOKLoose)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn queriesIn_true
  queryCodeOKOn_ofTagCode_loose asmCompileComp_ok_on)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-! ## 1. The certified input-specialized cost -/

/-- Input-specialized cost certified by the compiler: `Comp.costAt` with static expression costs
(branches charge the taken arm; `bind` specializes its continuation on a pure prefix; loops,
samplers and queries are static). -/
@[expose] def costAtS : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Env Γ → Nat
  | _, _, .ret e, _ => e.cost + 1
  | _, _, .bind c k, ρ =>
    costAtS c ρ + (match c.pureEval? ρ with
      | Option.some x => costAtS k (.cons x ρ)
      | Option.none => k.cost) + 1
  | _, _, .ite b c d, ρ => b.cost + (if b.eval ρ then costAtS c ρ else costAtS d ρ) + 1
  | _, _, .caseOpt e n s, ρ =>
    e.cost + (match e.eval ρ with
      | Option.none => costAtS n ρ
      | Option.some x => costAtS s (.cons x ρ)) + 1
  | _, _, .caseSum e l r, ρ =>
    e.cost + (match e.eval ρ with
      | Sum.inl x => costAtS l (.cons x ρ)
      | Sum.inr y => costAtS r (.cons y ρ)) + 1
  | _, _, .sample s e, _ => (Comp.sample (I := I) s e).cost
  | _, _, .query g e, _ => (Comp.query (O := O) g e).cost
  | _, _, .iter n e body, _ => (Comp.iter n e body).cost
  | _, _, .findM K l p, _ => (Comp.findM K l p).cost
  | _, _, .anyM K l p, _ => (Comp.anyM K l p).cost
  | _, _, .mapM K l f, _ => (Comp.mapM K l f).cost
  | _, _, .consumeFirstM K l p mk, _ => (Comp.consumeFirstM K l p mk).cost
  | _, _, .foldM K l z f, _ => (Comp.foldM K l z f).cost

theorem costAtS_le_cost :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ), costAtS c ρ ≤ c.cost
  | _, _, .ret _, _ => le_rfl
  | _, _, .bind c k, ρ => by
    have hc := costAtS_le_cost c ρ
    simp only [costAtS, Comp.cost]
    rcases c.pureEval? ρ with _ | x <;> dsimp only
    · omega
    · have hk := costAtS_le_cost k (.cons x ρ); omega
  | _, _, .ite b c d, ρ => by
    have hc := costAtS_le_cost c ρ; have hd := costAtS_le_cost d ρ
    simp only [costAtS, Comp.cost]; split <;> omega
  | _, _, .caseOpt e n s, ρ => by
    have hn := costAtS_le_cost n ρ
    simp only [costAtS, Comp.cost]
    rcases e.eval ρ with _ | x <;> dsimp only
    · omega
    · have hs := costAtS_le_cost s (.cons x ρ); omega
  | _, _, .caseSum e l r, ρ => by
    simp only [costAtS, Comp.cost]
    rcases e.eval ρ with x | y <;> dsimp only
    · have hl := costAtS_le_cost l (.cons x ρ); omega
    · have hr := costAtS_le_cost r (.cons y ρ); omega
  | _, _, .sample _ _, _ | _, _, .query _ _, _ | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _
  | _, _, .anyM _ _ _, _ | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _
  | _, _, .foldM _ _ _ _, _ => le_rfl

/-- On a pure prefix the wire semantics is `pure`. -/
theorem wireEval_eq_pure_of_pureEval? :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) {x : t.denote},
      c.pureEval? ρ = some x → wireEval c ρ = pure x
  | _, _, .ret e, ρ, _, h => by
    simp only [Comp.pureEval?, Option.some.injEq] at h
    subst h; rfl
  | _, _, .bind c k, ρ, _, h => by
    simp only [Comp.pureEval?, Option.bind_eq_some_iff] at h
    obtain ⟨y, hc, hk⟩ := h
    simp only [wireEval, wireEval_eq_pure_of_pureEval? c ρ hc, pure_bind,
      wireEval_eq_pure_of_pureEval? k (.cons y ρ) hk]
  | _, _, .ite b c d, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    cases hb : b.eval ρ <;> simp only [hb] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? d ρ h
    · exact wireEval_eq_pure_of_pureEval? c ρ h
  | _, _, .caseOpt e n s, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    rcases he : e.eval ρ with _ | y <;> simp only [he] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? n ρ h
    · exact wireEval_eq_pure_of_pureEval? s (.cons y ρ) h
  | _, _, .caseSum e l r, ρ, _, h => by
    simp only [Comp.pureEval?, wireEval] at h ⊢
    rcases he : e.eval ρ with y | y <;> simp only [he] at h ⊢
    · exact wireEval_eq_pure_of_pureEval? l (.cons y ρ) h
    · exact wireEval_eq_pure_of_pureEval? r (.cons y ρ) h
  | _, _, .sample _ _, _, _, h | _, _, .query _ _, _, _, h | _, _, .iter _ _ _, _, _, h
  | _, _, .findM _ _ _, _, _, h | _, _, .anyM _ _ _, _, _, h | _, _, .mapM _ _ _, _, _, h
  | _, _, .consumeFirstM _ _ _ _, _, _, h | _, _, .foldM _ _ _ _, _, _, h => by
    simp [Comp.pureEval?] at h

/-- The guarded support of a pure prefix is its value. -/
theorem eq_of_mem_gsupp_of_pureEval? (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} {ρ : Env Γ} {x x' : t.denote} (hp : c.pureEval? ρ = some x)
    (hx : x' ∈ gsupp I A (wireEval c ρ)) : x' = x := by
  rw [wireEval_eq_pure_of_pureEval? c ρ hp] at hx
  simpa [gsupp] using hx

/-! ## 2. Generators with arbitrary time bounds -/

section Correct

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Correct generator with time bound `F`** (`GenOKC` with `B * cm.cost + X ρ` replaced by an
arbitrary `F ρ`). -/
@[expose] def GenOKCF (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : Nat) (F : Env Γ → Nat)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → Nat, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKG w M enc A p o len cm offs dst room time

variable {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

theorem GenOKC.toF {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat} {X : Env Γ → Nat}
    {cm : Comp O I Γ t} (h : GenOKC w M enc A B g len req X cm) :
    GenOKCF w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm := h

theorem GenOKCF.mono {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : Nat}
    {F F' : Env Γ → Nat} {cm : Comp O I Γ t} (h : GenOKCF w M enc A g len req F cm)
    (hF : ∀ ρ, F ρ ≤ F' ρ) : GenOKCF w M enc A g len req F' cm := by
  obtain ⟨hl, time, hb, ok⟩ := h
  exact ⟨hl, time, fun ρ => (hb ρ).trans (hF ρ), ok⟩

/-- `bind` generator with time bounds: `Fc ρ + Y ρ + 6`, `Y ρ` bounding the continuation's
bound over the guarded support of `c`. -/
theorem genCF_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u)
    {gc gk : Gen} {lc lk rc rk : Nat} {Fc : Env Γ → Nat} {Fk : Env (t :: Γ) → Nat}
    (Y : Env Γ → Nat) (hC : GenOKCF w M enc A gc lc rc Fc c)
    (hK : GenOKCF w M enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenOKCF w M enc A (codeLet gc gk lc lk) (lc + lk + 6) (max 3 (max (rc + 1) (rk + 2)))
      (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, hlK]; omega)
  exact CompOKG_bind c k offs dst room o lc lk tc tk Y (by omega)
    (fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx))
    (okC p offs (dst + 1) (room - 1) o (by omega) h1)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2) h3

/-- `ite` generator with time bounds (taken arm). -/
theorem genCF_ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : Nat} {Xb : Env Γ → Nat} {Fc Fd : Env Γ → Nat}
    (hBc : GenOK w M enc B gb lb rb Xb b) (hC : GenOKCF w M enc A gc lc rc Fc c)
    (hD : GenOKCF w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCF w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbB ρ; have := hbC ρ; have := hbD ρ
    dsimp only
    split_ifs <;> omega
  intro p offs dst room o hr hblk
  simp only [codeIte] at hblk
  have hB' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlB, iteHead_length]))
  have hD' := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]
        omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega))
  have hC' := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega)
  exact CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) hB') hH hbr
    (okD p offs dst room _ (by omega) hD') hj (okC p offs dst room _ (by omega) hC')

/-- `caseOpt` generator with time bounds (taken arm). -/
theorem genCF_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Fn : Env Γ → Nat}
    {Fs : Env (t :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hN : GenOKCF w M enc A gn ln rn Fn n)
    (hS : GenOKCF w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCF w M enc A (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseOptArm e tN tS ρ ≤
        Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
      unfold caseOptArm
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ
    dsimp only
    omega
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]
        omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  exact CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
    (okN p offs dst room _ (by omega) hN') hj hpc
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

/-- `caseSum` generator with time bounds (taken arm). -/
theorem genCF_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Fl : Env (t :: Γ) → Nat} {Fr : Env (u :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hL : GenOKCF w M enc A gl ll rl Fl l)
    (hR : GenOKCF w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCF w M enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseSumArm e tL tR ρ ≤
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ
    dsimp only
    omega
  intro p offs dst room o hr hblk
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right
    (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]
        omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length,
      payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  exact CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

/-! ## 3. Branch holes with time bounds, and the main theorem -/

/-- The branch holes of `EC` in time-bound form (taken arm, constant overhead `B`). -/
structure ExtOKCAt (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (B : Nat) (EC : ExtCodeC O I) : Prop where
  ite_okF : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t) (gb : Gen)
    (lb rb : Nat) (Xb : Env Γ → Nat) (gc : Gen) (lc rc : Nat) (Fc : Env Γ → Nat) (gd : Gen)
    (ld rd : Nat) (Fd : Env Γ → Nat),
    GenOK w M enc B gb lb rb Xb b → GenOKCF w M enc A gc lc rc Fc c →
    GenOKCF w M enc A gd ld rd Fd d →
    GenOKCF w M enc A (EC.ite gb lb gc lc gd ld) (EC.iteLen lb lc ld) (EC.iteReq rb rc rd)
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d)
  caseOpt_okF : ∀ {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) (ge : Gen) (le re : Nat) (Xe : Env Γ → Nat) (gn : Gen)
    (ln rn : Nat) (Fn : Env Γ → Nat) (gs : Gen) (ls rs : Nat) (Fs : Env (t :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKCF w M enc A gn ln rn Fn n →
    GenOKCF w M enc A gs ls rs Fs s →
    GenOKCF w M enc A (EC.caseOpt ge le gn ln gs ls) (EC.caseOptLen le ln ls)
      (EC.caseOptReq re rn rs)
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s)
  caseSum_okF : ∀ {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (ge : Gen) (le re : Nat)
    (Xe : Env Γ → Nat) (gl : Gen) (ll rl : Nat) (Fl : Env (t :: Γ) → Nat) (gr : Gen)
    (lr rr : Nat) (Fr : Env (u :: Γ) → Nat),
    GenOK w M enc B ge le re Xe e → GenOKCF w M enc A gl ll rl Fl l →
    GenOKCF w M enc A gr lr rr Fr r →
    GenOKCF w M enc A (EC.caseSum ge le gl ll gr lr) (EC.caseSumLen le ll lr)
      (EC.caseSumReq re rl rr)
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r)

/-- The branch holes of every assembled `asmExtCodeC` (in particular `pqEC`) at `24 ≤ B`. -/
theorem asmExtOKCAt (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (hB : 24 ≤ B) :
    ExtOKCAt w M enc A B (asmExtCodeC (O := O) sc qc mc) where
  ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ hb hc hd := genCF_ite b c d hb hc hd (by omega)
  caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ he hn hs := genCF_caseOpt e n s he hn hs (by omega)
  caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ he hl hr := genCF_caseSum e l r he hl hr hB

/-- **Input-specialized correctness of the computation compiler, relativized.** Given the branch
holes `ExtOKCAt` and *static* correctness `hStatic` of every sub-computation querying only tags in
`U` (e.g. `CompCompile.compileComp_ok`, or the tag-relativized
`CompCompileOn.asmCompileComp_ok_on`), the compiled code of `cm` (querying only tags in `U`) runs at
`ρ` within `B * cm.costAtS ρ + X ρ`. Only the branch nodes and `bind` are re-proved; all other
nodes use `hStatic` (where `costAtS` is the static cost). -/
theorem compileComp_okAt_on (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOK w M enc B E)
    (hECAt : ExtOKCAt w M enc A B EC) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (U : I.Tag → Prop)
    (hStatic : ∀ {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → Nat},
      CompXB A E EC cm' X' → QueriesIn U cm' →
      GenOKC w M enc A B (compileComp w E EC cm') (compLen E EC cm') (compReq E EC cm') X' cm')
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}
    {X : Env Γ → Nat} (hX : CompXB A E EC cm X) (hU : QueriesIn U cm) :
    GenOKCF w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') =>
    compileExpr_ok (M := M) (enc := enc) E hE hB hw e
  induction hX with
  | ret e X h => exact GenOKC.toF (hStatic (CompXB.ret e X h) hU)
  | bind c k Xc Xk X _ _ h ihc ihk =>
    refine (genCF_bind c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => costAtS k (.cons x ρ)
        | Option.none => k.cost) + (X ρ - Xc ρ)) (ihc hU.1) (ihk hU.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx
        subst hxx
        dsimp only
        omega
    · intro ρ
      have h1 := (h ρ).1
      simp only [costAtS, Nat.mul_add, Nat.mul_one]
      omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    refine (hECAt.ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ (hExpr b) (ihc hU.1) (ihd hU.2)).mono
      fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    refine (hECAt.caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e) (ihn hU.1)
      (ihs hU.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    refine (hECAt.caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ (hExpr e) (ihl hU.1)
      (ihr hU.2)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [costAtS]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => exact GenOKC.toF (hStatic (CompXB.sample s e X h) hU)
  | query g e X h => exact GenOKC.toF (hStatic (CompXB.query g e X h) hU)
  | iter n e body Xb Y X hb hY h _ =>
    exact GenOKC.toF (hStatic (CompXB.iter n e body Xb Y X hb hY h) hU)
  | findM K l p Xp X hp h _ =>
    exact GenOKC.toF (hStatic (CompXB.findM K l p Xp X hp h) hU)
  | anyM K l p Xp X hp h _ =>
    exact GenOKC.toF (hStatic (CompXB.anyM K l p Xp X hp h) hU)
  | mapM K l f Xf X hf h _ =>
    exact GenOKC.toF (hStatic (CompXB.mapM K l f Xf X hf h) hU)
  | consumeFirstM K l p mk Xp X hp h _ =>
    exact GenOKC.toF (hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hU)
  | foldM K l z f Xf Y X hf hY h _ =>
    exact GenOKC.toF (hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hU)

/-- **Input-specialized correctness of the computation compiler** (global `ExtOKC`). -/
theorem compileComp_okAt (E : ExtCode O) (EC : ExtCodeC O I) (hE : ExtOK w M enc B E)
    (hEC : ExtOKC w M enc A B E EC) (hECAt : ExtOKCAt w M enc A B EC) (hB : 28 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B) {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}
    {X : Env Γ → Nat} (hX : CompXB A E EC cm X) :
    GenOKCF w M enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm :=
  compileComp_okAt_on E EC hE hECAt hB hw (fun _ => True)
    (fun h _ => compileComp_ok E EC hE hEC hB hw h) hX (queriesIn_true cm)

/-- **Tag-relativized input-specialized correctness for `asmExtCodeC sc qc mc`** (`28 ≤ B` for the
static holes, `24 ≤ B` for the branches): the `okAt` analogue of
`CompCompileOn.asmCompileComp_ok_on`. -/
theorem asmCompileComp_okAt_on (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (mc : CompMapCfmCode) (U : I.Tag → Prop) (hE : ExtOK w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc) (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hU : QueriesIn U cm) :
    GenOKCF w M enc A (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm :=
  compileComp_okAt_on E _ hE (asmExtOKCAt sc qc mc (by omega)) hB hw U
    (fun h h' => asmCompileComp_ok_on E sc qc mc U hE hsc hqc hmc hB hw h h') hX hU

/-- **Tag-relativized input-specialized correctness for `concreteTagExtCodeC sc qi`**
(`35 ≤ B`): the `okAt` analogue of `CompCompileOn.concreteTagCompileComp_ok_on`. -/
theorem concreteTagCompileComp_okAt_on (E : ExtCode O) (sc : SampCode I)
    (qi : (g : I.Tag) → QueryTagCode I g) (U : I.Tag → Prop) (hw0 : 0 < w)
    (hE : ExtOK w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqi : ∀ g, U g → QueryTagOKLoose w M enc A g (qi g)) (hB : 35 ≤ B)
    (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (concreteTagExtCodeC sc qi) cm X) (hU : QueriesIn U cm) :
    GenOKCF w M enc A (compileComp w E (concreteTagExtCodeC sc qi) cm)
      (compLen E (concreteTagExtCodeC sc qi) cm) (compReq E (concreteTagExtCodeC sc qi) cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm :=
  asmCompileComp_okAt_on E sc _ concreteCompMapCfmCode U hE hsc
    (queryCodeOKOn_ofTagCode_loose hw0 qi hqi) (concreteCompMapCfmCode_ok hB) (by omega) hw hX hU

end Correct

/-! ## 4. Pure dispatch with static scrutinee costs -/

/-- `KindedDispatch.DispatchesTo` with the scrutinee (and pure prefix) charged by `costAtS`
conventions: static `Expr.cost` for scrutinees, `costAtS` for a pure `bind` prefix. -/
inductive DispatchesToS :
    ∀ {Γ Δ : List (Ty S)} {u : Ty S},
      Comp O I Γ u → Env Γ → Nat → Comp O I Δ u → Env Δ → Prop where
  | refl {Γ : List (Ty S)} {u : Ty S} (arm : Comp O I Γ u) (ρ : Env Γ) :
      DispatchesToS arm ρ 0 arm ρ
  | caseSum_inl {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {x : t₁.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inl x) (h : DispatchesToS l (.cons x ρ) d arm ρ') :
      DispatchesToS (.caseSum e l r) ρ (d + e.cost + 1) arm ρ'
  | caseSum_inr {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
      {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
      {ρ : Env Γ} {y : t₂.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = .inr y) (h : DispatchesToS r (.cons y ρ) d arm ρ') :
      DispatchesToS (.caseSum e l r) ρ (d + e.cost + 1) arm ρ'
  | ite_true {Γ Δ : List (Ty S)} {u : Ty S} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hb : b.eval ρ = true) (h : DispatchesToS c₁ ρ d arm ρ') :
      DispatchesToS (.ite b c₁ c₂) ρ (d + b.cost + 1) arm ρ'
  | ite_false {Γ Δ : List (Ty S)} {u : Ty S} {b : Expr O Γ .bool} {c₁ c₂ : Comp O I Γ u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hb : b.eval ρ = false) (h : DispatchesToS c₂ ρ d arm ρ') :
      DispatchesToS (.ite b c₁ c₂) ρ (d + b.cost + 1) arm ρ'
  | caseOpt_none {Γ Δ : List (Ty S)} {t u : Ty S}
      {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = none) (h : DispatchesToS n ρ d arm ρ') :
      DispatchesToS (.caseOpt e n s) ρ (d + e.cost + 1) arm ρ'
  | caseOpt_some {Γ Δ : List (Ty S)} {t u : Ty S}
      {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {x : t.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (he : e.eval ρ = some x) (h : DispatchesToS s (.cons x ρ) d arm ρ') :
      DispatchesToS (.caseOpt e n s) ρ (d + e.cost + 1) arm ρ'
  | bind_pure {Γ Δ : List (Ty S)} {t u : Ty S} {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u}
      {ρ : Env Γ} {x : t.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
      (hc : c.pureEval? ρ = some x) (h : DispatchesToS k (.cons x ρ) d arm ρ') :
      DispatchesToS (.bind c k) ρ (d + costAtS c ρ + 1) arm ρ'

theorem DispatchesToS.letV_var {Γ Δ : List (Ty S)} {t u : Ty S}
    {v : Var Γ t} {k : Comp O I (t :: Γ) u}
    {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (h : DispatchesToS k (.cons (ρ.get v) ρ) d arm ρ') :
    DispatchesToS ((Comp.ret (.var v)).bind k) ρ (d + 3) arm ρ' :=
  DispatchesToS.bind_pure (c := Comp.ret (.var v)) rfl h

theorem DispatchesToS.caseSum_var_inl {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
    {v : Var Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {x : t₁.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (hv : ρ.get v = .inl x) (h : DispatchesToS l (.cons x ρ) d arm ρ') :
    DispatchesToS (.caseSum (.var v) l r) ρ (d + 2) arm ρ' :=
  DispatchesToS.caseSum_inl (e := .var v) hv h

theorem DispatchesToS.caseSum_var_inr {Γ Δ : List (Ty S)} {t₁ t₂ u : Ty S}
    {v : Var Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {y : t₂.denote} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (hv : ρ.get v = .inr y) (h : DispatchesToS r (.cons y ρ) d arm ρ') :
    DispatchesToS (.caseSum (.var v) l r) ρ (d + 2) arm ρ' :=
  DispatchesToS.caseSum_inr (e := .var v) hv h

theorem costAtS_eq_of_dispatchesToS {Γ Δ : List (Ty S)} {u : Ty S}
    {c : Comp O I Γ u} {ρ : Env Γ} {d : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (h : DispatchesToS c ρ d arm ρ') : costAtS c ρ = costAtS arm ρ' + d := by
  induction h with
  | refl => omega
  | caseSum_inl he _ ih => simp only [costAtS, he]; rw [ih]; omega
  | caseSum_inr he _ ih => simp only [costAtS, he]; rw [ih]; omega
  | ite_true hb _ ih => simp only [costAtS, hb, ↓reduceIte]; rw [ih]; omega
  | ite_false hb _ ih => simp only [costAtS, hb, Bool.false_eq_true, ↓reduceIte]; rw [ih]; omega
  | caseOpt_none he _ ih => simp only [costAtS, he]; rw [ih]; omega
  | caseOpt_some he _ ih => simp only [costAtS, he]; rw [ih]; omega
  | bind_pure hc _ ih => simp only [costAtS, hc]; rw [ih]; omega

theorem costAtS_le_arm_cost_of_dispatchesToS {Γ Δ : List (Ty S)} {u : Ty S}
    {c : Comp O I Γ u} {ρ : Env Γ} {d cDisp : Nat} {arm : Comp O I Δ u} {ρ' : Env Δ}
    (h : DispatchesToS c ρ d arm ρ') (hd : d ≤ cDisp) : costAtS c ρ ≤ arm.cost + cDisp := by
  have hEq := costAtS_eq_of_dispatchesToS h
  have hArm := costAtS_le_cost arm ρ'
  omega

end Computational.Proofs.WordRAM.Form1.GenOKCAt
