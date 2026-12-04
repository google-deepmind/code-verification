/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK  -- proof-setup: allow-public-import

/-!
# Query-local static byte bounds for the `sigDdhPullQ (AuthSigDdhArgLen N)` argument cap

Untrusted, proof-side only.

`exprLB` computes a syntactic length bound `LB` for an expression over `pqAtomicOps`. The bound is
query-local: free variables get `LB.top`. The byte producers it bounds are `pbytesTakeK _ k`
(bound `k`), `pbytesLit _ v` (bound `v.length`), `pbytesCons` (bound `+ 1`), `pbytesCat` (sum of
the operand bounds) and `pbytesWiden` (unchanged), together with their `bytes*` counterparts. It
also tracks pairs, projections, `letE`, and the branches of `ite`/`caseOpt`/`caseSum` (joined).

`compQB N c` checks every `.query g e` in `c` with `qArgB N g (exprLB [] e)`. `compQB_sound` turns
`compQB N c = true` into `compQFit A (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ` for every answer guard
`A` and environment `ρ`. `compQFails` lists the failing query sites, for reporting.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB

open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr Ty Var pqAtomicOps pqAtomicSig
  pqSigAndDdhIface PTag)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (sigDdhPullQ AuthSigDdhArgLen
  AuthPTagArgLen)

/-! ## 1. Length-bound shapes -/

/-- A static length-bound shape: no information, a byte-length bound, or a pair of shapes. -/
inductive LB where
  | top
  | len (n : ℕ)
  | pair (a b : LB)
  deriving Repr, Inhabited

/-- Least upper bound of two shapes (used for branches). -/
@[expose] def LB.join : LB → LB → LB
  | .len m, .len n => .len (max m n)
  | .pair a b, .pair c d => .pair (a.join c) (b.join d)
  | _, _ => .top

@[expose] def LB.fst : LB → LB
  | .pair a _ => a
  | _ => .top

@[expose] def LB.snd : LB → LB
  | .pair _ b => b
  | _ => .top

/-- Meaning of a shape at a value of type `t`: a byte-string leaf has at most `n` bytes. -/
@[expose] def LBOK : LB → (t : Ty pqAtomicSig) → t.denote → Prop
  | .top => fun _ _ => True
  | .len n => fun t => match t with
    | .base (.pbytes _) => fun x => List.length x ≤ n
    | .base (.bytes _) => fun x => List.length x ≤ n
    | _ => fun _ => True
  | .pair a b => fun t => match t with
    | .prod s u => fun v => LBOK a s v.1 ∧ LBOK b u v.2
    | _ => fun _ => True

theorem LBOK_join_left : ∀ (a b : LB) (t : Ty pqAtomicSig) (v : t.denote),
    LBOK a t v → LBOK (a.join b) t v
  | .len m, .len n, t, v, h => by
    cases t with
    | base s =>
      cases s <;> simp only [LB.join, LBOK] at h ⊢ <;> first | trivial | omega
    | _ => trivial
  | .pair a b, .pair c d, t, v, h => by
    cases t with
    | prod s u =>
      simp only [LB.join, LBOK] at h ⊢
      exact ⟨LBOK_join_left a c s v.1 h.1, LBOK_join_left b d u v.2 h.2⟩
    | _ => trivial
  | .top, _, _, _, _ => trivial
  | .len _, .top, _, _, _ => trivial
  | .len _, .pair _ _, _, _, _ => trivial
  | .pair _ _, .top, _, _, _ => trivial
  | .pair _ _, .len _, _, _, _ => trivial

theorem LBOK_join_right : ∀ (a b : LB) (t : Ty pqAtomicSig) (v : t.denote),
    LBOK b t v → LBOK (a.join b) t v
  | .len m, .len n, t, v, h => by
    cases t with
    | base s =>
      cases s <;> simp only [LB.join, LBOK] at h ⊢ <;> first | trivial | omega
    | _ => trivial
  | .pair a b, .pair c d, t, v, h => by
    cases t with
    | prod s u =>
      simp only [LB.join, LBOK] at h ⊢
      exact ⟨LBOK_join_right a c s v.1 h.1, LBOK_join_right b d u v.2 h.2⟩
    | _ => trivial
  | .top, _, _, _, _ => trivial
  | .len _, .top, _, _, _ => trivial
  | .len _, .pair _ _, _, _, _ => trivial
  | .pair _ _, .top, _, _, _ => trivial
  | .pair _ _, .len _, _, _, _ => trivial

theorem LBOK_fst (b : LB) (t u : Ty pqAtomicSig) (v : (Ty.prod t u).denote)
    (h : LBOK b (.prod t u) v) : LBOK b.fst t v.1 := by
  cases b with
  | pair a c => exact h.1
  | _ => trivial

theorem LBOK_snd (b : LB) (t u : Ty pqAtomicSig) (v : (Ty.prod t u).denote)
    (h : LBOK b (.prod t u) v) : LBOK b.snd u v.2 := by
  cases b with
  | pair a c => exact h.2
  | _ => trivial

/-! ## 2. Operators -/

/-- Output shape of an operator from its input shape. -/
@[expose] def opLB : AtomicPureOp → LB → LB
  | .pbytesTakeK _ k => fun _ => .len k
  | .bytesTakeK _ k => fun _ => .len k
  | .pbytesLit _ v => fun _ => .len v.length
  | .bytesLit _ v => fun _ => .len v.length
  | .pbytesCons _ _ => fun b => match b with
    | .len n => .len (n + 1)
    | _ => .top
  | .bytesCons _ _ => fun b => match b with
    | .len n => .len (n + 1)
    | _ => .top
  | .pbytesCat _ _ => fun b => match b with
    | .pair (.len m) (.len n) => .len (m + n)
    | _ => .top
  | .bytesCat _ _ => fun b => match b with
    | .pair (.len m) (.len n) => .len (m + n)
    | _ => .top
  | .pbytesWiden _ _ => fun b => b
  | .bytesWiden _ _ => fun b => b
  | _ => fun _ => .top

theorem opLB_sound (o : AtomicPureOp) (b : LB) (v : (pqAtomicOps.dom o).denote)
    (h : LBOK b (pqAtomicOps.dom o) v) :
    LBOK (opLB o b) (pqAtomicOps.cod o) (pqAtomicOps.eval o v) := by
  cases o
  case pbytesTakeK w k =>
    show List.length (List.take (k : ℕ) v) ≤ (k : ℕ)
    exact List.length_take_le _ _
  case bytesTakeK w k =>
    show List.length (List.take (k : ℕ) v) ≤ (k : ℕ)
    exact List.length_take_le _ _
  case pbytesLit w x => exact Nat.le_refl _
  case bytesLit w x => exact Nat.le_refl _
  case pbytesCons c w =>
    cases b with
    | len n =>
      show List.length (c :: v) ≤ n + 1
      have : List.length v ≤ n := h
      simp only [List.length_cons]; omega
    | _ => trivial
  case bytesCons c w =>
    cases b with
    | len n =>
      show List.length (c :: v) ≤ n + 1
      have : List.length v ≤ n := h
      simp only [List.length_cons]; omega
    | _ => trivial
  case pbytesCat m n =>
    rcases b with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;> try trivial
    rename_i p q
    obtain ⟨x, y⟩ := v
    have h1 : List.length x ≤ p := h.1
    have h2 : List.length y ≤ q := h.2
    show List.length (x ++ y) ≤ p + q
    have := List.length_append (as := x) (bs := y)
    omega
  case bytesCat m n =>
    rcases b with _ | _ | ⟨_ | _ | _, _ | _ | _⟩ <;> try trivial
    rename_i p q
    obtain ⟨x, y⟩ := v
    have h1 : List.length x ≤ p := h.1
    have h2 : List.length y ≤ q := h.2
    show List.length (x ++ y) ≤ p + q
    have := List.length_append (as := x) (bs := y)
    omega
  case pbytesWiden w d =>
    cases b with
    | len n => exact h
    | _ => trivial
  case bytesWiden w d =>
    cases b with
    | len n => exact h
    | _ => trivial
  all_goals trivial

/-! ## 3. Expressions -/

/-- De Bruijn index of a variable. -/
@[expose] def varIdx : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

/-- Static shape of an expression, given shapes `ctx` for the context variables (missing
entries are `top`). -/
@[expose] def exprLB : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    List LB → Expr pqAtomicOps Γ t → LB
  | _, _, ctx, .var x => ctx.getD (varIdx x) .top
  | _, _, ctx, .op o a => opLB o (exprLB ctx a)
  | _, _, ctx, .pair a b => .pair (exprLB ctx a) (exprLB ctx b)
  | _, _, ctx, .fst a => (exprLB ctx a).fst
  | _, _, ctx, .snd a => (exprLB ctx a).snd
  | _, _, ctx, .ite _ a b => (exprLB ctx a).join (exprLB ctx b)
  | _, _, ctx, .letE a b => exprLB (exprLB ctx a :: ctx) b
  | _, _, ctx, .caseOpt _ n s => (exprLB ctx n).join (exprLB (.top :: ctx) s)
  | _, _, ctx, .caseSum _ l r => (exprLB (.top :: ctx) l).join (exprLB (.top :: ctx) r)
  | _, _, _, _ => .top

/-- The environment satisfies the context shapes. -/
@[expose] def EnvOK {Γ : List (Ty pqAtomicSig)} (ctx : List LB) (ρ : Env Γ) : Prop :=
  ∀ (t : Ty pqAtomicSig) (x : Var Γ t), LBOK (ctx.getD (varIdx x) .top) t (ρ.get x)

theorem envOK_nil {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) : EnvOK [] ρ :=
  fun _ _ => trivial

theorem envOK_cons {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} {ctx : List LB} {ρ : Env Γ}
    (h : EnvOK ctx ρ) (b : LB) (y : u.denote) (hy : LBOK b u y) :
    EnvOK (b :: ctx) (Env.cons y ρ) := by
  intro t x
  cases x with
  | zero => exact hy
  | succ x => exact h t x

theorem exprLB_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    ∀ (ctx : List LB) (ρ : Env Γ), EnvOK ctx ρ → LBOK (exprLB ctx e) t (e.eval ρ) := by
  induction e with
  | var x => intro ctx ρ h; exact h _ x
  | op o a ih => intro ctx ρ h; exact opLB_sound o _ _ (ih ctx ρ h)
  | pair a b iha ihb => intro ctx ρ h; exact ⟨iha ctx ρ h, ihb ctx ρ h⟩
  | fst a ih => intro ctx ρ h; exact LBOK_fst _ _ _ _ (ih ctx ρ h)
  | snd a ih => intro ctx ρ h; exact LBOK_snd _ _ _ _ (ih ctx ρ h)
  | ite c a b _ iha ihb =>
    intro ctx ρ h
    show LBOK _ _ (if c.eval ρ then a.eval ρ else b.eval ρ)
    split
    · exact LBOK_join_left _ _ _ _ (iha ctx ρ h)
    · exact LBOK_join_right _ _ _ _ (ihb ctx ρ h)
  | letE a b iha ihb =>
    intro ctx ρ h
    exact ihb _ _ (envOK_cons h _ _ (iha ctx ρ h))
  | caseOpt e n s _ ihn ihs =>
    intro ctx ρ h
    simp only [exprLB, Expr.eval]
    split
    · exact LBOK_join_left _ _ _ _ (ihn ctx ρ h)
    · exact LBOK_join_right _ _ _ _ (ihs _ _ (envOK_cons h .top _ trivial))
  | caseSum e l r _ ihl ihr =>
    intro ctx ρ h
    simp only [exprLB, Expr.eval]
    split
    · exact LBOK_join_left _ _ _ _ (ihl _ _ (envOK_cons h .top _ trivial))
    · exact LBOK_join_right _ _ _ _ (ihr _ _ (envOK_cons h .top _ trivial))
  | _ => intro _ _ _; trivial

/-! ## 4. Query arguments -/

/-- Per-tag check of the argument shape against the cap `N` (`AuthSigDdhArgLen N`, pulled back). -/
@[expose] def qArgB (N : ℕ) : (g : pqSigAndDdhIface.Tag) → LB → Bool
  | .inl (.sigSign _) => fun b => match b with
    | .pair _ (.pair (.len n) _) => decide (n ≤ N)
    | _ => false
  | .inl (.sigVerify _) => fun b => match b with
    | .pair _ (.pair (.len n) _) => decide (n ≤ N)
    | _ => false
  | .inl (.hkdfDerive96 _) => fun b => match b with
    | .len n => decide (n ≤ N)
    | _ => false
  | .inl _ => fun _ => true
  | .inr (.inl _) => fun b => match b with
    | .len n => decide (n ≤ N)
    | _ => false
  | .inr (.inr _) => fun _ => true

theorem qArgB_sound (N : ℕ) (g : pqSigAndDdhIface.Tag) (b : LB)
    (x : (pqSigAndDdhIface.dom g).denote) (hb : qArgB N g b = true)
    (hx : LBOK b (pqSigAndDdhIface.dom g) x) : sigDdhPullQ (AuthSigDdhArgLen N) g x := by
  rcases g with t | (m | u)
  · cases t
    case sigSign m =>
      rcases b with _ | _ | ⟨_, _ | _ | ⟨_ | n | _, _⟩⟩ <;> simp [qArgB] at hb
      have : List.length x.2.1 ≤ n := hx.2.1
      show List.length x.2.1 ≤ N
      omega
    case sigVerify m =>
      rcases b with _ | _ | ⟨_, _ | _ | ⟨_ | n | _, _⟩⟩ <;> simp [qArgB] at hb
      have : List.length x.2.1 ≤ n := hx.2.1
      show List.length x.2.1 ≤ N
      omega
    case hkdfDerive96 w =>
      rcases b with _ | n | _ <;> simp [qArgB] at hb
      have : List.length x ≤ n := hx
      show List.length x ≤ N
      omega
    all_goals trivial
  · rcases b with _ | n | _ <;> simp [qArgB] at hb
    have : List.length x ≤ n := hx
    show List.length x ≤ N
    omega
  · trivial

/-! ## 5. Computations -/

/-- Every query argument in `c` passes `qArgB N` at its query-local shape. -/
@[expose] def compQB (N : ℕ) : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqSigAndDdhIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g e => qArgB N g (exprLB [] e)
  | _, _, .bind c k => compQB N c && compQB N k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => compQB N c && compQB N d
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body
  | _, _, .mapM _ _ body => compQB N body
  | _, _, .consumeFirstM _ _ q _ => compQB N q
  | _, _, .foldM _ _ _ f => compQB N f

/-- **Soundness**: a passing check gives the pulled-back argument cap at every reached query. -/
theorem compQB_sound (N : ℕ) (A : AnsPred pqSigAndDdhIface) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ),
      compQB N c = true → compQFit A (sigDdhPullQ (AuthSigDdhArgLen N)) c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e =>
    intro ρ h
    exact qArgB_sound N g _ _ h (exprLB_sound e [] ρ (envOK_nil ρ))
  | bind c k ihc ihk =>
    intro ρ h
    simp only [compQB, Bool.and_eq_true] at h
    exact ⟨ihc ρ h.1, fun x _ => ihk _ h.2⟩
  | ite b c d ihc ihd =>
    intro ρ h
    simp only [compQB, Bool.and_eq_true] at h
    simp only [compQFit]
    split
    · exact ihc ρ h.1
    · exact ihd ρ h.2
  | caseOpt e n s ihn ihs =>
    intro ρ h
    simp only [compQB, Bool.and_eq_true] at h
    simp only [compQFit]
    split
    · exact ihn ρ h.1
    · exact ihs _ h.2
  | caseSum e l r ihl ihr =>
    intro ρ h
    simp only [compQB, Bool.and_eq_true] at h
    simp only [compQFit]
    split
    · exact ihl _ h.1
    · exact ihr _ h.2
  | iter n e body ihb => intro ρ h j _ a _; exact ihb _ h
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp => intro ρ h x _; exact ihp _ h
  | consumeFirstM K l p mk ihp => intro ρ h x _; exact ihp _ h
  | foldM K l z f ihf => intro ρ h j _ x _ acc _; exact ihf _ h

/-! ## 6. Failure report -/

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenB
