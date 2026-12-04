/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# DSL → word-RAM compiler: generators for the computation holes (Phase R, Phase 2)

Untrusted. For each `Comp` hole of `CompCompile.ExtCodeC` (owned by H4: `ite caseOpt caseSum sample
query`), a concrete code generator and its `GenOKC` lemma, in exactly the shape of the matching
`CompCompile.ExtOKC` field, so that `EC.ite := codeIte` (etc.) and `ite_ok := genC_ite …`.

* `genC_ite`: `codeIte` (the expression layout), length `lb + 4 + (ld + 2 + lc)`, window
  `max 2 (max (rb + 1) (max rc rd))`, extra time `Xb ρ + if b.eval ρ then Xc ρ else Xd ρ`
  (needs `6 ≤ B`).
* `genC_caseOpt`: `codeCaseOpt`, length `le + 4 + (ln + 2 + (9 + ls + 6))`, window
  `max 4 (max (re + 1) (max rn (rs + 3)))`, extra time
  `Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))` (needs `21 ≤ B`).
* `genC_caseSum`: `codeCaseSum`, length `le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))`, window
  `max 4 (max (re + 1) (max (rl + 3) (rr + 3)))`, extra time
  `Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ)`
  (needs `24 ≤ B`).
* `genC_sample` / `genC_query`: `codePrim ge le (gS s)` (argument into `dst + 1`, the primitive
  block on the head variable into `dst + 2`, `copyFin`), length `le + lS s + 6`, window
  `max 3 (max (re + 1) (rS s + 2))`, extra time `Xe ρ + (XS s (e.eval ρ) + 6)`, from the
  per-sampler / per-tag hypotheses `SampOK` / `QueryOK` (via the generic `genC_prim`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompGen

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead iteHead_length sumHead_length
  payloadCopy_length caseOptArm caseSumArm)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_ite CompOKG_caseOpt
  CompOKG_caseSum CompOKG_bind)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Interface (wireEval wireEvalA gsupp EnvFitsW)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen GenOK codeIte codeCaseOpt codeCaseSum
  blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (GenOKC)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {B : Nat}

/-- **`ite` generator** (field `ExtOKC.ite_ok` with `EC.ite gb lb gc lc gd ld := codeIte gb gc gd
lb lc ld`). -/
theorem genC_ite {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I Γ t)
    {gb gc gd : Gen} {lb rb lc rc ld rd : Nat} {Xb Xc Xd : Env Γ → Nat}
    (hBc : GenOK w M enc B gb lb rb Xb b) (hC : GenOKC w M enc A B gc lc rc Xc c)
    (hD : GenOKC w M enc A B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GenOKC w M enc A B (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd))) (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ)
      (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6, fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
      have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
      have := hbB ρ; have := hbC ρ; have := hbD ρ
      simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
      cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeIte] at hblk
  exact CompOKG_ite b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okD p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length])
    (okC p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))

/-- **`caseOpt` generator** (field `ExtOKC.caseOpt_ok` with `EC.caseOpt ge le gn ln gs ls :=
codeCaseOpt ge gn gs le ln ls`). -/
theorem genC_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t)) (n : Comp O I Γ u)
    (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le ln ls re rn rs : Nat} {Xe Xn : Env Γ → Nat}
    {Xs : Env (t :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hN : GenOKC w M enc A B gn ln rn Xn n)
    (hS : GenOKC w M enc A B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOKC w M enc A B (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
      have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
      have := hbE ρ; simp only [Comp.cost, caseOptArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseOpt] at hblk
  exact CompOKG_caseOpt e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [iteHead_length])
    (okN p offs dst room _ (by omega) (by blk_get hblk [iteHead_length]))
    (by blk_get hblk [iteHead_length]) (by blk_get hblk [iteHead_length])
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [iteHead_length, payloadCopy_length]))
    (by blk_get hblk [iteHead_length, payloadCopy_length])

/-- **`caseSum` generator** (field `ExtOKC.caseSum_ok` with `EC.caseSum ge le gl ll gr lr :=
codeCaseSum ge gl gr le ll lr`). -/
theorem genC_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat}
    (hE : GenOK w M enc B ge le re Xe e) (hL : GenOKC w M enc A B gl ll rl Xl l)
    (hR : GenOKC w M enc A B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOKC w M enc A B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => by
      have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
      have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
      have := hbE ρ; simp only [Comp.cost, caseSumArm, Nat.mul_add, Nat.mul_one]
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega, ?_⟩
  intro p offs dst room o hr hblk; simp only [codeCaseSum] at hblk
  exact CompOKG_caseSum e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk))
    (by blk_get hblk) (by blk_get hblk [sumHead_length])
    (by blk_get hblk [sumHead_length])
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length]))
    (by blk_get hblk [sumHead_length, payloadCopy_length, copyFin_length])

/-! ## Primitive computations: `sample`, `query` -/

/-- Transfer of a computation contract along equal wire semantics (and a fits condition that the
target implies). -/
theorem CompOKG.congr {Γ : List (Ty S)} {t : Ty S} {p : RAMProgram numRegs} {o len : Nat}
    {cm cm' : Comp O I Γ t} {offs : Slots} {dst room : Nat} {time : Env Γ → Nat}
    (h : CompOKG w M enc A p o len cm offs dst room time)
    (hW : ∀ ρ, wireEval cm ρ = wireEval cm' ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm' ρ → compFitsW w enc A cm ρ) :
    CompOKG w M enc A p o len cm' offs dst room time := by
  intro ρ hb
  obtain ⟨F, hF, hJ⟩ := h ρ hb
  refine ⟨F, fun c => by rw [hF c]; unfold wireEvalA; rw [hW], ?_⟩
  refine hJ.mono (fun c hc => ⟨hc.1, ?_⟩) (fun c v c' _ hd => ⟨hd.1, ?_⟩) le_rfl
  · obtain ⟨-, -, -, -, -, -, he⟩ := hc.1
    exact hfit ρ he hc.2
  · have := hd.2
    unfold gsupp at this ⊢
    rw [← hW]
    exact this

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
/-- The guarded support of `ret e` is `{e.eval ρ}`. -/
theorem eq_of_mem_gsupp_ret {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {ρ : Env Γ}
    {x : t.denote} (hx : x ∈ gsupp I A (wireEval (Comp.ret e : Comp O I Γ t) ρ)) :
    x = e.eval ρ := by
  simpa [gsupp, wireEval] using hx

/-- **Primitive block hypothesis.** `g` (length `len`, window `req`) compiles the computation
`cmP Δ` (in every context `d :: Δ`, reading its argument from the head variable, i.e. from frame slot
`offs[0]`) within time `Y x` on head value `x`. Instantiated by the per-sampler code (`sample`) and
by the serialize/query/guard/deserialize chain (`query`). -/
@[expose] def PrimOKC (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : Gen) (len req : Nat) {d u : Ty S} (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u)
    (Y : d.denote → Nat) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ Δ : List (Ty S), ∃ time : Env (d :: Δ) → Nat, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) (offs : Slots) (dst room o : Nat), req ≤ room →
      BlockAt p o (g offs dst o) → CompOKG w M enc A p o len (cmP Δ) offs dst room time

/-- Layout of a primitive computation on an evaluated argument: the argument expression into slot
`dst + 1`, the primitive block in frame `(dst + 1) :: offs` into slot `dst + 2`, then
`copyFin (dst + 2) dst`. -/
@[expose] def codePrim (gE : Gen) (lE : Nat) (gP : Gen) : Gen := fun offs dst o =>
  gE offs (dst + 1) o ++ gP ((dst + 1) :: offs) (dst + 2) (o + lE) ++ copyFin (dst + 2) dst

/-- **Generic primitive generator**: `cm` behaves as `bind (ret e) (cmP Γ)` (same wire semantics,
fits transfer), so it compiles as `codePrim`. Length `lE + lP + 6`, window
`max 3 (max (rE + 1) (rP + 2))`, time `tE ρ + tP (e.eval ρ :: ρ) + 6`. -/
theorem genC_prim {Γ : List (Ty S)} {d u : Ty S} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : Nat} {XE X : Env Γ → Nat} {Y : d.denote → Nat}
    (hE : GenOK w M enc B gE lE rE XE e) (hP : PrimOKC w M enc A gP lP rP cmP Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKC w M enc A B (codePrim gE lE gP) (lE + lP + 6) (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ
    show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ
    omega
  intro p offs dst room o hr hblk; simp only [codePrim] at hblk
  exact CompOKG.congr (CompOKG_bind (Comp.ret e) (cmP Γ) offs dst room o lE lP tE tP
    (fun ρ => tP (.cons (e.eval ρ) ρ)) (by omega)
    (fun ρ x hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKG_ret e (okE p offs (dst + 1) (room - 1) o (by omega) (by blk_get hblk)))
    (okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by omega) (by blk_get hblk))
    (by blk_get hblk)) hW hfit

/-- **Per-sampler hypothesis**: the sampler block `gS s` (length `lS s`, window `rS s`) compiles
`sample s` on its head variable within `B * sCost s + XS s x`. -/
@[expose] def SampOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (gS : I.smp.Samp → Gen) (lS rS : I.smp.Samp → Nat)
    (XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat) : Prop :=
  ∀ s, PrimOKC (O := O) w M enc A (gS s) (lS s) (rS s)
    (fun _ => Comp.sample s (.var .zero)) (fun x => B * I.smp.sCost s + XS s x)

/-- **`sample` generator** (field `ExtOKC.sample_ok` with
`EC.sample s ge le := codePrim ge le (gS s)`, `EC.sampleLen s le := le + lS s + 6`,
`EC.sampleReq s re := max 3 (max (re + 1) (rS s + 2))`, `EC.sampX s x := XS s x + 6`). -/
theorem genC_sample {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    (hS : SampOK (O := O) w M enc A B gS lS rS XS) (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (codePrim ge le (gS s)) (le + lS s + 6) (max 3 (max (re + 1) (rS s + 2)))
      (fun ρ => Xe ρ + (XS s (e.eval ρ) + 6)) (Comp.sample s e) := by
  refine genC_prim e (fun _ => Comp.sample s (.var .zero)) _ hE (hS s)
    (fun ρ => by simp [wireEval, Expr.eval, Env.get]) ?_
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

/-- **Per-tag query hypothesis**: the query block `gQ g` (length `lQ g`, window `rQ g`) compiles
`query g` on its head variable within `B * qCost g + XQ g x`: serialize the argument, the `query`
instruction, the answer guard (`AGuardOK`), deserialize the answer (see `queryPrimOK`). -/
@[expose] def QueryOK (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (gQ : I.Tag → Gen) (lQ rQ : I.Tag → Nat)
    (XQ : (g : I.Tag) → (I.dom g).denote → Nat) : Prop :=
  ∀ g, PrimOKC (O := O) w M enc A (gQ g) (lQ g) (rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ g x)

/-- **`query` generator** (field `ExtOKC.query_ok` with
`EC.query g ge le := codePrim ge le (gQ g)`, `EC.queryLen g le := le + lQ g + 6`,
`EC.queryReq g re := max 3 (max (re + 1) (rQ g + 2))`, `EC.queryX g x := XQ g x + 6`). -/
theorem genC_query {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat} {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    (hQ : QueryOK (O := O) w M enc A B gQ lQ rQ XQ) (hE : GenOK w M enc B ge le re Xe e) :
    GenOKC w M enc A B (codePrim ge le (gQ g)) (le + lQ g + 6) (max 3 (max (re + 1) (rQ g + 2)))
      (fun ρ => Xe ρ + (XQ g (e.eval ρ) + 6)) (Comp.query g e) := by
  refine genC_prim e (fun _ => Comp.query g (.var .zero)) _ hE (hQ g)
    (fun ρ => by simp only [wireEval, Expr.eval]; rfl) ?_
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

end Computational.Proofs.WordRAM.Compile.CompGen
