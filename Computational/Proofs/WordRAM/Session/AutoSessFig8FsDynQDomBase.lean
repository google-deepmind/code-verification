/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import mapCtx, mapTy, auxVar appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import WireBij, TEmbed, OpQTbl, SampQTbl, withOpQ, liftC, liftE, qFree appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import sessTblL appears in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, compilePureAuxComp, compilePureAuxExpr appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, wireEval appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampC, reSampI appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import dropSamplePtC, inlOpsC, isSamplePt, noSamp, sessBaseIface, sessPtIface, sessReSampFn, withAtomicSmp, withBaseSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import GsuppQDom, IdFig8TightExtra, sessChalQDomWhere, sessFsQPred appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import LiftQFree appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsHdrToQ, fsaeadHeaderWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC, liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsQueryFit, sessQueryMaxFs appear in exported signatures
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.LiftOpsOn

/-!
# Shared `GPost`, `GsuppQDom`, `WireQDom`, & `liftReC` Combinators (`AutoSessFig8FsDynQDomBase`)

**Not trusted.** Reusable shard-internal engine shared by `Fig8DynTightOutAndQDomCore`,
`Fig8DynTightOutAndQDomFs`, and `Fig8DynTightOutAndQDomFsAuth`:
- §1. Structural `compTagsIn`, `WireQDom`, `dropSamplePtC`/`reSampC`/`noSamp`/`qFree` `renameM`
  commutation, and non-`LiftQFree` `liftReC`/`liftReE` splitting lemmas.
- §2. `GPost` / `GPostRe` combinators over `liftReE` & `liftReC` (including nested `Option`
  handlers and `compilePureAuxComp` wrappers) + top-down Lean 4 tactics.
- §3. `GsuppQDom` combinators over `liftReE` & `liftReC` + `gsupp` inverters
  (`gsupp_liftReE_pair_fst_of_qFree`, `mem_of_gsupp_liftReE_let_findB`,
  `gsupp_liftReE_caseOpt_none`, `gsupp_liftReE_caseOpt3_ret`, `mem_gsupp_liftReE_callPureMacro`,
  `mem_gsupp_liftReE_cpa_op`) + top-down Lean 4 tactics.

LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (AtomicSymOp Comp CostedReduction Env Expr FSAEADTag Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig findML foldML fsaeadHeaderIface iterM liftRen
  fig8SmCodec)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase

open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_pure)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_liftE)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (GsuppQDom IdFig8TightExtra
  sessChalQDomWhere sessFsQPred sessFsQPred_cs wireQDom_anyML wireQDom_consumeFirstML
  wireQDom_findML wireQDom_mapML wireQDom_query wireQDom_sample)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxFs)

attribute [local irreducible] sessReSampFn

/-! ## §1. Environment, `compTagsIn`, `WireQDom`, `renameM`, & `liftReC` Splitting -/

section BasicHelpers

theorem envGet_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

theorem envGet_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S} (x : u.denote) (ρ : Env Γ)
    (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envHd (Env.cons x ρ) = x := rfl

theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envTl (Env.cons x ρ) = ρ := rfl

theorem envGet_zero_eq_hd {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl

theorem envGet_succ_eq_tl {S : Sig} {a u : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ))
    (v : Var Γ u) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

theorem expr_eval_ite {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (c : Expr O Γ .bool) (a b : Expr O Γ t) (ρ : Env Γ) :
    (Expr.ite c a b).eval ρ = if c.eval ρ then a.eval ρ else b.eval ρ := rfl

theorem expr_eval_letE {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (body : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE e body).eval ρ = body.eval (.cons (e.eval ρ) ρ) := rfl

theorem sub_succ_lt_self {q k : ℕ} (hk : k < q) : q - (k + 1) < q := by omega
theorem sub_succ_add_one_eq_sub {q k : ℕ} (hk : k < q) : q - (k + 1) + 1 = q - k := by omega

theorem ptLen_of_hPtF {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k0, hk0, hEq⟩ := hPtF; exact fun p => (hEq p).trans_le hk0

theorem IdFig8TightExtra.ite {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop} {n_out : ℕ} {qPredOut : W.Domain → Prop}
    (P : Prop) [Decidable P]
    {R₁ R₂ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hPos : P → IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut R₁)
    (hNeg : ¬ P → IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans
      qPredIn n_out qPredOut R₂) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut (if P then R₁ else R₂) := by
  split_ifs with hP
  · exact hPos hP
  · exact hNeg hP

theorem guardQ_of_false {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl I T'} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (m : Comp O (withOpQ I Emb tbl stbl) Γ t)
    (hf : qFree tbl e = false) : guardQ tbl e m = m := by
  unfold guardQ; rw [hf]; rfl

theorem mem_gsupp_pure_self {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by simp [gsupp]

theorem wireQDom_foldML {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (f : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (b : β),
      (∀ x ∈ xs, ∀ acc, WireQDom I A Q (f x acc)) →
      WireQDom I A Q (foldML f b xs)
  | [], _, _ => trivial
  | x :: xs, b, h =>
      (wireQDom_bind_iff I (f x b) _).2
        ⟨h x List.mem_cons_self b,
          fun acc _ => wireQDom_foldML f xs acc fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem wireQDom_iterM {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α : Type} (f : α → OracleComp (unifSpec + wireSpec I) α)
    (hf : ∀ a, WireQDom I A Q (f a)) :
    ∀ (n : ℕ) (a : α), WireQDom I A Q (iterM f n a)
  | 0, _ => trivial
  | n + 1, a => (wireQDom_bind_iff I (f a) _).2 ⟨hf a, fun a' _ => wireQDom_iterM f hf n a'⟩

theorem wireQDom_bind_pure_right {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (f : α → β) :
    WireQDom I A Q (oa >>= fun a => pure (f a)) ↔ WireQDom I A Q oa := by
  rw [wireQDom_bind_iff]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => wireQDom_pure _ _⟩⟩

theorem wireQDom_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {U : I.Tag → Prop} (hUQ : ∀ g, U g → ∀ x, Q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesIn U cm → ∀ ρ : Env Γ, WireQDom I A Q (wireEval cm ρ)
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample s e, _, ρ => wireQDom_sample s e ρ
  | _, _, .query g e, hU, ρ => wireQDom_query g e ρ (hUQ g hU (e.eval ρ))
  | _, _, .bind c k, hU, ρ =>
      (wireQDom_bind_iff I (wireEval c ρ) _).2
        ⟨wireQDom_of_queriesIn hUQ c hU.1 ρ,
          fun x _ => wireQDom_of_queriesIn hUQ k hU.2 (.cons x ρ)⟩
  | _, _, .ite b c d, hU, ρ => by
      dsimp only [wireEval]; cases b.eval ρ
      · exact wireQDom_of_queriesIn hUQ d hU.2 ρ
      · exact wireQDom_of_queriesIn hUQ c hU.1 ρ
  | _, _, .caseOpt e n s, hU, ρ => by
      dsimp only [wireEval]; cases e.eval ρ with
      | none => exact wireQDom_of_queriesIn hUQ n hU.1 ρ
      | some x => exact wireQDom_of_queriesIn hUQ s hU.2 (.cons x ρ)
  | _, _, .caseSum e l r, hU, ρ => by
      dsimp only [wireEval]; cases e.eval ρ with
      | inl x => exact wireQDom_of_queriesIn hUQ l hU.1 (.cons x ρ)
      | inr y => exact wireQDom_of_queriesIn hUQ r hU.2 (.cons y ρ)
  | _, _, .iter n e body, hU, ρ =>
      wireQDom_iterM (fun x => wireEval body (.cons x ρ))
        (fun x => wireQDom_of_queriesIn hUQ body hU (.cons x ρ)) n (e.eval ρ)
  | _, _, .findM K l p, hU, ρ =>
      wireQDom_findML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
        fun x _ => wireQDom_of_queriesIn hUQ p hU (.cons x ρ)
  | _, _, .anyM K l p, hU, ρ =>
      wireQDom_anyML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)
        fun x _ => wireQDom_of_queriesIn hUQ p hU (.cons x ρ)
  | _, _, .mapM K l f, hU, ρ =>
      wireQDom_mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)
        fun x _ => wireQDom_of_queriesIn hUQ f hU (.cons x ρ)
  | _, _, .consumeFirstM K l p mk, hU, ρ =>
      wireQDom_consumeFirstML (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take K)
        fun x _ => wireQDom_of_queriesIn hUQ p hU (.cons x ρ)
  | _, _, .foldM K l z f, hU, ρ =>
      wireQDom_foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ)
        fun x _ acc => wireQDom_of_queriesIn hUQ f hU (.cons x (.cons acc ρ))

/-- Structural tag-containment predicate on `Comp` (identical to `QueriesIn`). -/
@[expose] def compTagsIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .query g _ => U g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compTagsIn U c ∧ compTagsIn U k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compTagsIn U b

theorem compTagsIn_mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g → U₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}, compTagsIn U₁ c → compTagsIn U₂ c := by
  intro Γ t c hc
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => exact h g hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

theorem compTagsIn_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (U : I.Tag → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compTagsIn U (c.renameM ξ) ↔ compTagsIn U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => Iff.rfl
  | _, _, _, ξ, .bind c k | _, _, _, ξ, .caseOpt _ c k =>
      and_congr (compTagsIn_renameM U ξ c) (compTagsIn_renameM U (liftRen ξ) k)
  | _, _, _, ξ, .ite _ c k =>
      and_congr (compTagsIn_renameM U ξ c) (compTagsIn_renameM U ξ k)
  | _, _, _, ξ, .caseSum _ c k =>
      and_congr (compTagsIn_renameM U (liftRen ξ) c) (compTagsIn_renameM U (liftRen ξ) k)
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .findM _ _ b | _, _, _, ξ, .anyM _ _ b
  | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ =>
      compTagsIn_renameM U (liftRen ξ) b
  | _, _, _, ξ, .foldM _ _ _ b => compTagsIn_renameM U (liftRen (liftRen ξ)) b

theorem queriesIn_of_compTagsIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U : I.Tag → Prop} : ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t},
      compTagsIn U c → QueriesIn U c := by
  intro Γ t c hc
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

theorem wireQDom_of_compTagsIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {U : I.Tag → Prop}
    (hUQ : ∀ g, U g → ∀ x, Q g x) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (hc : compTagsIn U c) (ρ : Env Γ) : WireQDom I A Q (wireEval c ρ) :=
  wireQDom_of_queriesIn hUQ c (queriesIn_of_compTagsIn hc) ρ

theorem compTagsIn_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compTagsIn U (inlOpsC (O₂ := O₂) c) ↔ compTagsIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (compTagsIn_inlOpsC U c) (compTagsIn_inlOpsC U k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compTagsIn_inlOpsC U b

theorem compTagsIn_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    {U₁ : I₁.Tag → Prop} {U₂ : I₂.Tag → Prop}
    (hSamp : ∀ s, compTagsIn U₂ (M.sampMacro s))
    (hQuery : ∀ g, U₁ g → compTagsIn U₂ (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t},
      compTagsIn U₁ c → compTagsIn U₂ (compilePureAuxComp M c) := by
  intro Γ t c hc
  induction c with
  | ret _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hc.1, ih2 hc.2⟩
  | sample s _ => exact ⟨trivial, (compTagsIn_renameM U₂ _ (M.sampMacro s)).2 (hSamp s)⟩
  | query g _ => exact ⟨trivial, (compTagsIn_renameM U₂ _ (M.queryMacro g)).2 (hQuery g hc)⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

@[expose] def liftNoChalPred {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') : (withOpQ I Emb tbl stbl).Tag → Prop
  | .inr (.inr _) => False
  | _ => True

@[expose] def liftChalPred {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (U : I.Tag → Prop) : (withOpQ I Emb tbl stbl).Tag → Prop
  | .inr (.inr g₀) => U g₀
  | _ => True

theorem liftNoChal_imp {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl I T'} {U : I.Tag → Prop} (qg : (withOpQ I Emb tbl stbl).Tag)
    (h : liftNoChalPred I Emb tbl stbl qg) : liftChalPred I Emb tbl stbl U qg := by
  rcases qg with _ | (_ | _) <;> first | exact trivial | exact False.elim h

theorem compTagsIn_liftE {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compTagsIn (liftNoChalPred I Emb tbl stbl) (liftE I Emb tbl stbl e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a ih =>
      dsimp only [liftE]; split_ifs
      · exact ⟨ih, trivial, trivial⟩
      · unfold guardQ; split_ifs <;> simp [compTagsIn, ih]
  | _ =>
      dsimp only [liftE, guardQ]
      split_ifs <;> simp [compTagsIn, Comp.wk1, Comp.wk2, compTagsIn_renameM, *]

theorem compTagsIn_liftC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t},
      compTagsIn U c → compTagsIn (liftChalPred I Emb tbl stbl U) (liftC I Emb tbl stbl c) := by
  intro Γ t c hc
  induction c with
  | ret e => exact compTagsIn_mono liftNoChal_imp (compTagsIn_liftE I Emb tbl stbl e)
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | sample s e =>
      have he := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl e)
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compTagsIn, liftChalPred]
        · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn,
            liftChalPred, he, and_self]
      · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compTagsIn]
        · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn, he, and_true]
  | query g e =>
      have he := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl e)
      dsimp only [liftC, guardQ]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compTagsIn, liftChalPred]; exact hc
      · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn,
          liftChalPred]; exact ⟨he, hc⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl e)
      dsimp only [liftC]; split_ifs <;> simp [compTagsIn, compTagsIn_renameM, he, ih hc]
  | consumeFirstM _ e _ mk ih =>
      have he := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl e)
      have hmk := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl mk)
      dsimp only [liftC]; split_ifs <;> simp [compTagsIn, compTagsIn_renameM, he, hmk, ih hc]
  | foldM _ l z _ ih =>
      have hl := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl l)
      have hz := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl z)
      dsimp only [liftC]; split_ifs <;> simp [compTagsIn, Comp.wk1, compTagsIn_renameM, hl, hz, ih hc]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := compTagsIn_mono (U₂ := liftChalPred I Emb tbl stbl U) liftNoChal_imp
        (compTagsIn_liftE I Emb tbl stbl b)
      dsimp only [liftC]; split_ifs <;> simp [compTagsIn, Comp.wk1, compTagsIn_renameM, hb, ihc hc.1, ihd hc.2]

theorem compTagsIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp J) Γ t) (hd : noSamp isSamplePt d = true),
      compTagsIn (I := withBaseSmp J) U (dropSamplePtC (J := J) d hd) ↔
        compTagsIn (I := withAtomicSmp J) U d
  | _, _, .ret _, _ | _, _, .query _ _, _ => Iff.rfl
  | _, _, .sample s _, hd => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch hd
  | _, _, .bind c k, _ | _, _, .ite _ c k, _
  | _, _, .caseOpt _ c k, _ | _, _, .caseSum _ c k, _ =>
      and_congr (compTagsIn_dropSamplePtC U c _) (compTagsIn_dropSamplePtC U k _)
  | _, _, .iter _ _ b, _ | _, _, .findM _ _ b, _ | _, _, .anyM _ _ b, _
  | _, _, .mapM _ _ b, _ | _, _, .consumeFirstM _ _ b _, _ | _, _, .foldM _ _ _ b, _ =>
      compTagsIn_dropSamplePtC U b _

theorem compTagsIn_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compTagsIn (I := reSampI I f) U (reSampC f c) ↔ compTagsIn (I := I) U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      simp only [reSampC, compTagsIn, compTagsIn_reSampC f U c, compTagsIn_reSampC f U k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [reSampC, compTagsIn, compTagsIn_reSampC f U b]

theorem dropSamplePtC_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ
  | _, _, _, _, .ret _, _, _ | _, _, _, _, .query _ _, _, _ => rfl
  | _, _, _, _, .sample s _, h, _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, _, ξ, .bind c k, _, _ => congrArg₂ Comp.bind (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM (liftRen ξ) k _ _)
  | _, _, _, ξ, .ite b c d, _, _ => congrArg₂ (Comp.ite (b.renameM ξ)) (dropSamplePtC_renameM ξ c _ _) (dropSamplePtC_renameM ξ d _ _)
  | _, _, _, ξ, .caseOpt e n s, _, _ => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (dropSamplePtC_renameM ξ n _ _) (dropSamplePtC_renameM (liftRen ξ) s _ _)
  | _, _, _, ξ, .caseSum e l r, _, _ => congrArg₂ (Comp.caseSum (e.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) l _ _) (dropSamplePtC_renameM (liftRen ξ) r _ _)
  | _, _, _, ξ, .iter n e b, _, _ => congrArg (Comp.iter n (e.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) b _ _)
  | _, _, _, ξ, .findM K l p, _, _ => congrArg (Comp.findM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .anyM K l p, _, _ => congrArg (Comp.anyM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .mapM K l f, _, _ => congrArg (Comp.mapM K (l.renameM ξ)) (dropSamplePtC_renameM (liftRen ξ) f _ _)
  | _, _, _, ξ, .consumeFirstM K l p mk, _, _ => congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (dropSamplePtC_renameM (liftRen ξ) p _ _)
  | _, _, _, ξ, .foldM K l z f, _, _ => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (dropSamplePtC_renameM (liftRen (liftRen ξ)) f _ _)

theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k => congrArg₂ Comp.bind (reSampC_renameM f ξ c) (reSampC_renameM f (liftRen ξ) k)
  | _, _, _, ξ, .ite b c d => congrArg₂ (Comp.ite (b.renameM ξ)) (reSampC_renameM f ξ c) (reSampC_renameM f ξ d)
  | _, _, _, ξ, .caseOpt e n s => congrArg₂ (Comp.caseOpt (e.renameM ξ)) (reSampC_renameM f ξ n) (reSampC_renameM f (liftRen ξ) s)
  | _, _, _, ξ, .caseSum e l r => congrArg₂ (Comp.caseSum (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) l) (reSampC_renameM f (liftRen ξ) r)
  | _, _, _, ξ, .iter n e b => congrArg (Comp.iter n (e.renameM ξ)) (reSampC_renameM f (liftRen ξ) b)
  | _, _, _, ξ, .findM K l p => congrArg (Comp.findM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .anyM K l p => congrArg (Comp.anyM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .mapM K l g => congrArg (Comp.mapM K (l.renameM ξ)) (reSampC_renameM f (liftRen ξ) g)
  | _, _, _, ξ, .consumeFirstM K l p mk => congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ))) (reSampC_renameM f (liftRen ξ) p)
  | _, _, _, ξ, .foldM K l z g => congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (reSampC_renameM f (liftRen (liftRen ξ)) g)

theorem noSamp_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : I.smp.Samp → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      noSamp p (c.renameM ξ) = noSamp p c
  | _, _, _, _, .ret _ | _, _, _, _, .query _ _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, ξ, .bind c k | _, _, _, ξ, .caseOpt _ c k => by
      simp only [Comp.renameM, noSamp, noSamp_renameM p ξ c, noSamp_renameM p (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
      simp only [Comp.renameM, noSamp, noSamp_renameM p ξ c, noSamp_renameM p ξ d]
  | _, _, _, ξ, .caseSum _ c d => by
      simp only [Comp.renameM, noSamp, noSamp_renameM p (liftRen ξ) c, noSamp_renameM p (liftRen ξ) d]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .findM _ _ b | _, _, _, ξ, .anyM _ _ b
  | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ => by
      simp only [Comp.renameM, noSamp, noSamp_renameM p (liftRen ξ) b]
  | _, _, _, ξ, .foldM _ _ _ b => by
      simp only [Comp.renameM, noSamp, noSamp_renameM p (liftRen (liftRen ξ)) b]

theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .op o a => congrArg (!(tbl o).isSome && ·) (qFree_renameM tbl ξ a)
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a
  | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a | _, _, _, ξ, .some a
  | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a => qFree_renameM tbl ξ a
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b
  | _, _, _, ξ, .eqN a b | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b
  | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b | _, _, _, ξ, .appendL _ a b
  | _, _, _, ξ, .tget a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b]
  | _, _, _, ξ, .findB _ a b | _, _, _, ξ, .anyB _ a b | _, _, _, ξ, .mapB _ a b
  | _, _, _, ξ, .letE a b => by
      dsimp only [Expr.renameM, qFree]; rw [qFree_renameM tbl ξ a, qFree_renameM tbl (liftRen ξ) b]
  | _, _, _, ξ, .ite a b c | _, _, _, ξ, .tset a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b, qFree_renameM tbl ξ c]
  | _, _, _, ξ, .caseOpt a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b, qFree_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .caseSum a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl (liftRen ξ) b, qFree_renameM tbl (liftRen ξ) c]
  | _, _, _, ξ, .foldrB _ a b c => by
      dsimp only [Expr.renameM, qFree]
      rw [qFree_renameM tbl ξ a, qFree_renameM tbl ξ b, qFree_renameM tbl (liftRen (liftRen ξ)) c]

theorem reDrop_congr {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    reSampC f (dropSamplePtC c₁ h₁) = reSampC f (dropSamplePtC c₂ h₂) := by subst hc; rfl

theorem reDrop_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (f : SampFn (withBaseSmp J))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC f (dropSamplePtC (c.renameM ξ) h') = (reSampC f (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_renameM ξ c h h', reSampC_renameM f ξ (dropSamplePtC c h)]

abbrev toSessOpsC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t :=
  inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
      (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)

end BasicHelpers

section LiftReSplit

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}

local notation "ReI" =>
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

theorem compTagsIn_liftReC {U : I.Tag → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : compTagsIn (I := withAtomicSmp I) U c) :
    compTagsIn (I := ReI)
      (liftChalPred (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) U)
      (liftReC C K Dh encPt encT decT lam I hw0 c) := by
  unfold liftReC
  exact (compTagsIn_reSampC _ _ _).2 ((compTagsIn_dropSamplePtC _ _ _).2
    (compTagsIn_liftC _ _ _ _ ((compTagsIn_inlOpsC (I := withAtomicSmp I) U _).2
      ((compTagsIn_inlOpsC (I := withAtomicSmp I) U c).2 hc))))

theorem wireQDom_liftReE [BitCodec W.Domain] (hI : WireBij W I)
    (Ans : AnsPred ReI) (n_out : ℕ) (qPredOut : W.Domain → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ρ : Env Γ) :
    WireQDom ReI Ans (sessChalQDomWhere hI n_out qPredOut)
      (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ) := by
  refine wireQDom_of_compTagsIn ?_ (liftReE C K Dh encPt encT decT lam I hw0 e)
    (compTagsIn_liftReC (U := fun _ => False) (c := .ret e) trivial) ρ
  rintro (_ | (_ | _)) h _ <;> first | exact trivial | exact False.elim h

omit [BitCodec Pt] in
private theorem noSamplePt_liftE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    noSamp (J := withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) isSamplePt
      (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) e) = true :=
  noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (.ret e)

theorem liftReC_eq_reDrop {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {rhs : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
    (heq : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c)) = rhs) :
    liftReC C K Dh encPt encT decT lam I hw0 c =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC rhs
          (heq ▸ noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (inlOpsC (inlOpsC c)))) :=
  reDrop_congr _ heq _ _

theorem liftReC_ite_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam b) :
    liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 b)
        (.ite (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 c).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReC C K Dh encPt encT decT lam I hw0 d).renameM (fun ⦃_⦄ v => .succ v))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam b) = false :=
    Bool.eq_false_iff.mpr hq
  rw [liftReC_eq_reDrop (c := .ite b c d) (by
    simp only [inlOpsC, liftC]; change (if qFree _ (liftReX _ _ _ _ _ _ _ b) then _ else _) = _
    simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC c))) _)
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC d))) _))

theorem liftReC_caseOpt_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t)
    (s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseOpt (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 n).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReC C K Dh encPt encT decT lam I hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam e) = false :=
    Bool.eq_false_iff.mpr hq
  rw [liftReC_eq_reDrop (c := .caseOpt e n s) (by
    simp only [inlOpsC, liftC]; change (if qFree _ (liftReX _ _ _ _ _ _ _ e) then _ else _) = _
    simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC n))) _)
    (reDrop_renameM _ (liftRen (fun ⦃_⦄ v => .succ v)) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC s))) _))

theorem liftReC_caseSum_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    (l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t)
    (r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam e) :
    liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseSum (.var .zero)
          ((liftReC C K Dh encPt encT decT lam I hw0 l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
          ((liftReC C K Dh encPt encT decT lam I hw0 r).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam e) = false :=
    Bool.eq_false_iff.mpr hq
  rw [liftReC_eq_reDrop (c := .caseSum e l r) (by
    simp only [inlOpsC, liftC]; change (if qFree _ (liftReX _ _ _ _ _ _ _ e) then _ else _) = _
    simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseSum (.var .zero))
    (reDrop_renameM _ (liftRen (fun ⦃_⦄ v => .succ v)) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC l))) _)
    (reDrop_renameM _ (liftRen (fun ⦃_⦄ v => .succ v)) _
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC r))) _))

theorem liftReE_letE_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a)
    (body : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.letE e body)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.letE e body) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (liftReE C K Dh encPt encT decT lam I hw0 body) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.letE e body)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.letE e body)) = _
  rw [liftReC_eq_reDrop (c := .ret (.letE e body)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  rfl

theorem liftReE_ite_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    (a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 c)
        (.ite (.var .zero)
          ((liftReE C K Dh encPt encT decT lam I hw0 a).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.ite c a b)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.ite c a b)) = _
  rw [liftReC_eq_reDrop (c := .ret (.ite c a b)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE a))) _)
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE b))) _))

theorem liftReE_caseOpt_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (n : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (s : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.caseOpt e n s)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.caseOpt (.var .zero)
          ((liftReE C K Dh encPt encT decT lam I hw0 n).renameM (fun ⦃_⦄ v => .succ v))
          ((liftReE C K Dh encPt encT decT lam I hw0 s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.caseOpt e n s)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.caseOpt e n s)) = _
  rw [liftReC_eq_reDrop (c := .ret (.caseOpt e n s)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE n))) _)
    (reDrop_renameM _ (liftRen (fun ⦃_⦄ v => .succ v)) _ (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE s))) _))

theorem liftReE_pair_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ta)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ tb)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.pair a b)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.pair a b) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
        (.bind ((liftReE C K Dh encPt encT decT lam I hw0 b).renameM (fun ⦃_⦄ v => .succ v))
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.pair a b)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair a b)) = _
  rw [liftReC_eq_reDrop (c := .ret (.pair a b)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ v) _ (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE b))) _) rfl)

theorem liftReE_some_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam a) :
    liftReE C K Dh encPt encT decT lam I hw0 (.some a) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 a) (.ret (.some (.var .zero))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam a) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.some a)) = _
  rw [liftReC_eq_reDrop (c := .ret (.some a)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  rfl

theorem liftReE_findB_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (L : ℕ) (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (p : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) .bool)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.findB L l p)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.findB L l p) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
        (.findM L (.var .zero)
          ((liftReE C K Dh encPt encT decT lam I hw0 p).renameM (liftRen (fun ⦃_⦄ u => .succ u)))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.findB L l p)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.findB L l p)) = _
  rw [liftReC_eq_reDrop (c := .ret (.findB L l p)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl
    (congrArg (Comp.findM L (.var .zero))
      (reDrop_renameM _ (liftRen (fun ⦃_⦄ u => .succ u)) _
        (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE p))) _))

theorem liftReE_foldrB_notQFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u)
    (f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: u :: Γ) u)
    (hq : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.foldrB Kc l z f)) :
    liftReE C K Dh encPt encT decT lam I hw0 (.foldrB Kc l z f) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
        (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind ((liftReE C K Dh encPt encT decT lam I hw0 z).renameM (fun ⦃_⦄ v => .succ (.succ v)))
            (.foldM Kc (.var (.succ .zero)) (.var .zero)
              ((liftReE C K Dh encPt encT decT lam I hw0 f).renameM
                (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.foldrB Kc l z f)) = false := Bool.eq_false_iff.mpr hq
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret (.foldrB Kc l z f)) = _
  rw [liftReC_eq_reDrop (c := .ret (.foldrB Kc l z f)) (by
    dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
  exact congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind
    (reDrop_renameM _ (fun ⦃_⦄ v => .succ (.succ v)) _
      (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE z))) _)
    (congrArg (Comp.foldM Kc (.var (.succ .zero)) (.var .zero))
      (reDrop_renameM _ (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))) _
        (noSamplePt_liftE (W := W) (I := I) (inlOpsE (inlOpsE f))) _))))

theorem liftReE_op_sym_eq {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicSymOp)
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicSymOp.dom ℓ Pt o)) :
    liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inr o))) a) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 a)
        (.bind
          (Comp.query (I := ReI)
            (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) (.var .zero))
          (.ret (((sessTblL ℓ Pt W C K Dh encPt encT decT lam
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))))).get rfl).postE Γ))) := by
  change liftReC C K Dh encPt encT decT lam I hw0 (.ret _) = _
  rw [liftReC_eq_reDrop (c := .ret _) rfl]
  rfl

end LiftReSplit

/-! ## §2. `GPost` / `GPostRe` Combinators & Top-Down Tactics -/

/-- Pure support postcondition (zero `exprFitsW` / `EnvFitsW` / `dynX` obligations). -/
@[expose] def GPost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (J : Iface S T) (A : AnsPred J) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O J Γ t) (Post : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp J A (wireEval cm ρ), Post ρ y

abbrev GPostFlip {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (P : Env Γ → Prop)
    (Post : Env Γ → t.denote → Prop) : Prop :=
  GPost (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A P cm Post

scoped macro "GPostRe " a:term:arg p:term:arg cm:term:arg post:term:arg : term =>
  `(GPostFlip $cm $a $p $post)

section GPostCore

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T} {A : AnsPred J}

theorem GPost.trivial {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t} :
    GPost J A P cm (fun _ _ => True) := fun _ _ _ _ => True.intro

theorem GPost.conseq {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post₁ Post₂ : Env Γ → t.denote → Prop} (h : GPost J A P₁ cm Post₁)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) :
    GPost J A P₂ cm Post₂ := fun ρ hp y hy => hPost ρ y hp (h ρ (hP ρ hp) y hy)

theorem GPost.mapPost {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post₁ Post₂ : Env Γ → t.denote → Prop} (h : GPost J A P cm Post₁)
    (hPost : ∀ ρ y, P ρ → Post₁ ρ y → Post₂ ρ y) : GPost J A P cm Post₂ :=
  h.conseq (fun _ hp => hp) hPost

theorem GPost.run {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} (h : GPost J A P cm Post) (ρ : Env Γ) (hp : P ρ)
    {y : t.denote} (hy : y ∈ gsupp J A (wireEval cm ρ)) : Post ρ y := h ρ hp y hy

theorem GPost.ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Post : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GPost J A P (.ret e) Post := fun ρ hp _ hy => by cases mem_gsupp_pure hy; exact h ρ hp

theorem GPost.bind {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop}
    {c : Comp O J Γ a} {k : Comp O J (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPost J A P c Qa)
    (hk : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) :
    GPost J A P (.bind c k) Qb := fun ρ hp y hy => by
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hyk

theorem GPost.ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O J Γ t} {Post : Env Γ → t.denote → Prop}
    (hc : GPost J A (fun ρ => P ρ ∧ b.eval ρ = true) c Post)
    (hd : GPost J A (fun ρ => P ρ ∧ b.eval ρ = false) d Post) :
    GPost J A P (.ite b c d) Post := fun ρ hp y hy => by
  dsimp only [wireEval] at hy; cases hb : b.eval ρ
  · rw [hb] at hy; exact hd ρ ⟨hp, hb⟩ y hy
  · rw [hb] at hy; exact hc ρ ⟨hp, hb⟩ y hy

theorem GPost.caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O J Γ t} {s : Comp O J (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPost J A (fun ρ => P ρ ∧ e.eval ρ = none) n Post)
    (hs : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Post (envTl ρ') y)) :
    GPost J A P (.caseOpt e n s) Post := fun ρ hp y hy => by
  dsimp only [wireEval] at hy; cases hx : e.eval ρ with
  | none => rw [hx] at hy; exact hn ρ ⟨hp, hx⟩ y hy
  | some x => rw [hx] at hy; exact hs (.cons x ρ) ⟨hp, he ρ x hp hx⟩ y hy

theorem GPost.caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O J (a :: Γ) t} {r : Comp O J (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l (fun ρ' z => Post (envTl ρ') z))
    (hr : GPost J A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r (fun ρ' z => Post (envTl ρ') z)) :
    GPost J A P (.caseSum e l r) Post := fun ρ hp z hz => by
  dsimp only [wireEval] at hz; cases hx : e.eval ρ with
  | inl x => rw [hx] at hz; exact hl (.cons x ρ) ⟨hp, hInl ρ x hp hx⟩ z hz
  | inr y => rw [hx] at hz; exact hr (.cons y ρ) ⟨hp, hInr ρ y hp hx⟩ z hz

theorem GPost.query {Γ : List (Ty S)} {P : Env Γ → Prop} (g : J.Tag) (e : Expr O Γ (J.dom g))
    {Post : Env Γ → (J.cod g).denote → Prop}
    (ha : ∀ ρ y, P ρ → A g (e.eval ρ) y → Post ρ y) :
    GPost J A P (.query g e) Post :=
  fun ρ hp y hy => ha ρ y hp (gsupp_query_inr_subset A g (e.eval ρ) hy)

theorem GPost.renameM {Γ Δ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} {Post' : Env Δ → t.denote → Prop}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ)
    (hpull : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pull ρ').get v)
    (hc : GPost J A P c Post) (hP : ∀ ρ', P' ρ' → P (pull ρ'))
    (hPost : ∀ ρ' y, P' ρ' → Post (pull ρ') y → Post' ρ' y) :
    GPost J A P' (c.renameM ξ) Post' := fun ρ' hp' y hy => by
  rw [wireEval_renameM c ξ (pull ρ') ρ' (hpull ρ')] at hy
  exact hPost ρ' y hp' (hc (pull ρ') (hP ρ' hp') y hy)

theorem GPost.wk1 {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {c : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} (hc : GPost J A P c Post) :
    GPost J A (fun ρ' : Env (a :: Γ) => P (envTl ρ'))
      (c.renameM (fun ⦃_⦄ v => .succ v)) (fun ρ' y => Post (envTl ρ') y) :=
  GPost.renameM _ envTl (fun ρ' _ _ => by cases ρ'; rfl) hc (fun _ h => h) (fun _ _ _ h => h)

theorem GPost.liftWk1 {Γ : List (Ty S)} {a b t : Ty S} {P : Env (a :: Γ) → Prop}
    {c : Comp O J (a :: Γ) t} {Post : Env (a :: Γ) → t.denote → Prop}
    (hc : GPost J A P c Post) :
    GPost J A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ' y => Post (.cons (envHd ρ') (envTl (envTl ρ'))) y) :=
  GPost.renameM _ (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ')))
    (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)
    hc (fun _ h => h) (fun _ _ _ h => h)

theorem GPost.foldML_step {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec J) β) (Inv : ℕ → β → Prop) :
    ∀ (xs : List α) (j : ℕ) (acc : β), Inv j acc →
      (∀ (k : ℕ) (x : α) (a : β), k < j + xs.length → Inv k a →
        ∀ a' ∈ gsupp J A (f x a), Inv (k + 1) a') →
      ∀ y ∈ gsupp J A (foldML f acc xs), Inv (j + xs.length) y
  | [], _, _, hacc, _, _, hy => by cases mem_gsupp_pure hy; simpa using hacc
  | x :: xs, j, acc, hacc, hstep, y, hy => by
      obtain ⟨acc', h1, h2⟩ := mem_gsupp_bind hy
      have hacc' := hstep j x acc (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hacc acc' h1
      have hrec := GPost.foldML_step f Inv xs (j + 1) acc' hacc'
        (fun k z a hk => hstep k z a (by simp [List.length_cons] at hk ⊢; omega)) y h2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

end GPostCore

section GPostLiftRe

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

theorem GPost.liftReE_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Post := by
  intro ρ hp y hy
  change y ∈ gsupp _ A (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ) at hy
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] at hy
  dsimp only [wireEval] at hy; rw [liftReX_eval] at hy
  cases mem_gsupp_pure hy; exact h ρ hp

theorem GPost.eval_of_liftReE_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Q)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {ρ : Env Γ} (hp : P ρ) : Q ρ (e.eval ρ) := by
  refine he ρ hp (e.eval ρ) ?_
  change (e.eval ρ) ∈ gsupp _ A (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ)
  rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq]
  dsimp only [wireEval]; rw [liftReX_eval]; simp [gsupp]

theorem GPost.liftReC_ret_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Post :=
  GPost.liftReE_qFree e hq h

theorem GPost.liftReE_letE {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ a}
    {body : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) b}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qa)
    (hb : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 body) (fun ρ' y => Qb (envTl ρ') y)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.letE e body)) Qb := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE e body)
  · have hqeb := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqeb
    refine GPost.liftReE_qFree (.letE e body) hq fun ρ hp =>
      hb.eval_of_liftReE_qFree hqeb.2 (ρ := .cons (e.eval ρ) ρ) ⟨hp, he.eval_of_liftReE_qFree hqeb.1 hp⟩
  · rw [liftReE_letE_notQFree e body hq]; exact GPost.bind he hb

theorem GPost.liftReE_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qc : Env Γ → Bool → Prop} {Post : Env Γ → t.denote → Prop}
    {c : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {a b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hc : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 c) Qc)
    (ha : GPostRe A (fun ρ => P ρ ∧ Qc ρ true) (liftReE C K Dh encPt encT decT lam I hw0 a) Post)
    (hb : GPostRe A (fun ρ => P ρ ∧ Qc ρ false) (liftReE C K Dh encPt encT decT lam I hw0 b) Post) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.ite c a b)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.ite c a b)
  · have hqabc := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqabc
    refine GPost.liftReE_qFree (.ite c a b) hq fun ρ hp => ?_
    have hcv := hc.eval_of_liftReE_qFree hqabc.1.1 hp
    dsimp only [Expr.eval]; cases hbval : c.eval ρ
    · rw [hbval] at hcv; exact hb.eval_of_liftReE_qFree hqabc.2 ⟨hp, hcv⟩
    · rw [hbval] at hcv; exact ha.eval_of_liftReE_qFree hqabc.1.2 ⟨hp, hcv⟩
  · rw [liftReE_ite_notQFree c a b hq]
    refine GPost.bind hc (GPost.ite
      ((GPost.wk1 ha).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      ((GPost.wk1 hb).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {s : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) t}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ Qe ρ none) (liftReE C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReE C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.caseOpt e n s)
  · have hqens := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqens
    refine GPost.liftReE_qFree (.caseOpt e n s) hq fun ρ hp => ?_
    have hev := he.eval_of_liftReE_qFree hqens.1.1 hp
    dsimp only [Expr.eval]; cases hx : e.eval ρ with
    | none => rw [hx] at hev; exact hn.eval_of_liftReE_qFree hqens.1.2 ⟨hp, hev⟩
    | some x => rw [hx] at hev; exact hs.eval_of_liftReE_qFree hqens.2 (ρ := .cons x ρ) ⟨hp, hSome ρ x hp hev⟩
  · rw [liftReE_caseOpt_notQFree e n s hq]
    refine GPost.bind he (GPost.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      ((GPost.wk1 hn).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      ((GPost.liftWk1 hs).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {Qb : Env Γ → tb.denote → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ta}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ tb}
    (ha : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa)
    (hb : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b))
      (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.pair a b)
  · have hqab := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqab
    exact GPost.liftReE_qFree (.pair a b) hq fun ρ hp =>
      ⟨ha.eval_of_liftReE_qFree hqab.1 hp, hb.eval_of_liftReE_qFree hqab.2 hp⟩
  · rw [liftReE_pair_notQFree a b hq]
    exact GPost.bind ha (GPost.bind ((GPost.wk1 hb).conseq (fun _ h => h.1) (fun _ _ _ h => h))
      (GPost.ret fun ρ'' h => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.2, h.2⟩))

theorem GPost.liftReE_some {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → t.denote → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (ha : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.some a))
      (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam a
  · exact GPost.liftReE_qFree (.some a) hq fun ρ hp => ⟨a.eval ρ, rfl, ha.eval_of_liftReE_qFree hq hp⟩
  · rw [liftReE_some_notQFree a hq]
    exact GPost.bind ha (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, h.2⟩)

theorem GPost.liftReE_inl {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop}
    {a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ ta}
    (ha : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 a) Qa) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.inl a : Expr _ Γ (.sum ta tb)))
      (fun ρ y => ∃ x, y = .inl x ∧ Qa ρ x) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam a
  · exact GPost.liftReE_qFree (.inl a) hq fun ρ hp => ⟨a.eval ρ, rfl, ha.eval_of_liftReE_qFree hq hp⟩
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam a) = false :=
      Bool.eq_false_iff.mpr hq
    change GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.inl a : Expr _ Γ (.sum ta tb)))) _
    rw [liftReC_eq_reDrop (c := .ret (.inl a : Expr _ Γ (.sum ta tb))) (by
      dsimp only [liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact GPost.bind ha (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, h.2⟩)

theorem GPost.liftReE_inr {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → tb.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ tb}
    (hb : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.inr b : Expr _ Γ (.sum ta tb)))
      (fun ρ y => ∃ x, y = .inr x ∧ Qb ρ x) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · exact GPost.liftReE_qFree (.inr b) hq fun ρ hp => ⟨b.eval ρ, rfl, hb.eval_of_liftReE_qFree hq hp⟩
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam b) = false :=
      Bool.eq_false_iff.mpr hq
    change GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.inr b : Expr _ Γ (.sum ta tb)))) _
    rw [liftReC_eq_reDrop (c := .ret (.inr b : Expr _ Γ (.sum ta tb))) (by
      dsimp only [liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact GPost.bind hb (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨x, rfl, h.2⟩)

theorem GPost.liftReE_fst {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod ta tb)}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) (fun ρ xy => Qa ρ xy.1)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.fst e)) Qa := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · exact GPost.liftReE_qFree (.fst e) hq fun ρ hp => he.eval_of_liftReE_qFree hq hp
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam e) = false :=
      Bool.eq_false_iff.mpr hq
    change GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.fst e))) _
    rw [liftReC_eq_reDrop (c := .ret (.fst e)) (by
      dsimp only [liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact GPost.bind he (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact h.2)

theorem GPost.liftReE_snd {Γ : List (Ty (atomicSig ℓ Pt))} {ta tb : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → tb.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.prod ta tb)}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) (fun ρ xy => Qb ρ xy.2)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.snd e)) Qb := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · exact GPost.liftReE_qFree (.snd e) hq fun ρ hp => he.eval_of_liftReE_qFree hq hp
  · have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam e) = false :=
      Bool.eq_false_iff.mpr hq
    change GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.snd e))) _
    rw [liftReC_eq_reDrop (c := .ret (.snd e)) (by
      dsimp only [liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]
    exact GPost.bind he (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact h.2)

theorem GPost.liftReE_foldrB {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ) (Inv : Env Γ → ℕ → u.denote → Prop)
    {l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a)}
    {z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u}
    {f : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: u :: Γ) u}
    (hz : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 z) (fun ρ acc0 => Inv ρ 0 acc0))
    (hf : ∀ j < Kc, GPostRe A
      (fun ρ' : Env (a :: u :: Γ) => P (envTl (envTl ρ')) ∧ Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (liftReE C K Dh encPt encT decT lam I hw0 f)
      (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y)) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (.foldrB Kc l z f))
      (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.foldrB Kc l z f)
  · have hqlzf := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqlzf
    refine GPost.liftReE_qFree (.foldrB Kc l z f) hq fun ρ hp => ?_
    have hz0 : Inv ρ 0 (z.eval ρ) := hz.eval_of_liftReE_qFree hqlzf.1.2 hp
    have hstep : ∀ ys : List a.denote, ys.length ≤ Kc →
        Inv ρ ys.length (ys.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) := by
      intro ys hys; induction ys with
      | nil => exact hz0
      | cons x ys ih =>
          simp only [List.length_cons] at hys
          exact (hf ys.length (by omega)).eval_of_liftReE_qFree hqlzf.2
            (ρ := .cons x (.cons _ ρ)) (by simpa only [envTl_cons, envHd_cons] using And.intro hp (ih (by omega)))
    exact ⟨((l.eval ρ).take Kc).length, List.length_take_le Kc _, hstep _ (List.length_take_le Kc _)⟩
  · rw [liftReE_foldrB_notQFree Kc l z f hq]
    intro ρ hp y hy
    obtain ⟨xs, _, hy1⟩ := mem_gsupp_bind hy
    obtain ⟨rev, hrev, hy2⟩ := mem_gsupp_bind hy1
    have hrev_len : rev.length ≤ Kc := by
      dsimp only [wireEval, Expr.eval, Env.get] at hrev
      have hr := GPost.foldML_step (A := A) (fun x (acc : List a.denote) => pure (x :: acc))
        (fun j acc => acc.length = j) (xs.take Kc) 0 [] rfl
        (fun _ _ _ _ hk _ hacc' => by cases mem_gsupp_pure hacc'; simp [hk]) rev hrev
      have := List.length_take_le Kc xs; omega
    obtain ⟨z0, hz0_mem, hy3⟩ := mem_gsupp_bind hy2
    rw [wireEval_renameM _ (fun ⦃_⦄ v => .succ (.succ v)) ρ (.cons rev (.cons xs ρ)) (fun _ _ => rfl)] at hz0_mem
    have hfin := GPost.foldML_step (A := A)
      (fun x acc => wireEval ((liftReE C K Dh encPt encT decT lam I hw0 f).renameM
        (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
        (.cons x (.cons acc (.cons z0 (.cons rev (.cons xs ρ))))))
      (fun j acc => Inv ρ j acc) (rev.take Kc) 0 z0 (hz ρ hp z0 hz0_mem)
      (fun k x acc hk hinv acc' hacc' => by
        have hkKc : k < Kc := lt_of_lt_of_le (by simpa using hk) (List.length_take_le Kc rev)
        rw [wireEval_renameM _ _ (.cons x (.cons acc ρ)) _
          (fun _ v => by rcases v with _ | (_ | v) <;> rfl)] at hacc'
        exact hf k hkKc (.cons x (.cons acc ρ)) ⟨hp, hinv⟩ acc' hacc')
      y hy3
    exact ⟨(rev.take Kc).length, List.length_take_le Kc rev, by simpa using hfin⟩

theorem GPost.liftReE_op_sym {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : AtomicSymOp)
    {Post : Env Γ → (AtomicSymOp.cod ℓ Pt o).denote → Prop}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (AtomicSymOp.dom ℓ Pt o))
    (hans : ∀ ρ x y, P ρ →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) x y → Post ρ y) :
    GPostRe A P
      (liftReE C K Dh encPt encT decT lam I hw0
        (Expr.op (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (Sum.inl (Sum.inr (Sum.inr o))) a))
      Post := by
  let qtag : (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).Tag :=
    Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩
  rw [liftReE_op_sym_eq o a]
  exact GPost.bind GPost.trivial (GPost.bind
    (Qa := fun ρ' y => A qtag (envHd ρ') y)
    (GPost.query qtag (.var .zero) fun ρ' _ _ hy => by rcases ρ' with _ | ⟨_, _⟩; exact hy)
    (GPost.ret fun ρ'' h => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hans ρ x y h.1.1 h.2))

theorem GPost.liftReE_compilePureAuxExpr_op {S₁ : Sig} {O₁ : Ops S₁}
    {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} (o : O₁.Op) (a : Expr O₁ Γ (O₁.dom o))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {OpPre : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop}
    {OpPost : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    {Post : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    (ha : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M a)) Qa)
    (hop : GPostRe A (fun ρ => OpPre (envHd ρ) (envHd (envTl ρ)))
      (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro o))
      (fun ρ y => OpPost (envHd ρ) (envHd (envTl ρ)) y))
    (hpre : ∀ ρ x, P ρ → Qa ρ x → OpPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → OpPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Post ρ y) :
    GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 (compilePureAuxExpr M (.op o a))) Post := by
  dsimp only [compilePureAuxExpr, callPureMacroAux]
  refine GPost.liftReE_letE ha ?_
  rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 _ (M.opMacro o)]
  exact GPost.renameM _
    (fun ρ' => .cons (envHd ρ') (.cons ((envTl ρ').get (auxVar M.fSort auxT Γ)) .nil))
    (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _⟩; rcases v with _ | (_ | v) <;> first | rfl | nomatch v)
    hop (fun ρ' hp' => hpre (envTl ρ') (envHd ρ') hp'.1 hp'.2)
    (fun ρ' y hp' hy => hpost (envTl ρ') (envHd ρ') y hp'.1 hp'.2 hy)

theorem GPost.liftReC_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 c) Qa)
    (hk : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 k) (fun ρ' y => Qb (envTl ρ') y)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.bind c k)) Qb := by
  rw [Computational.Proofs.WordRAM.Session.LiftReC.liftReC_bind]; exact GPost.bind hc hk

theorem GPost.liftReC_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hb : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb)
    (hc : GPostRe A (fun ρ => P ρ ∧ Qb ρ true) (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GPostRe A (fun ρ => P ρ ∧ Qb ρ false) (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    exact GPost.ite
      (hc.conseq (fun ρ ⟨hp, hbv⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam b ρ ▸ hbv) ▸ hb.eval_of_liftReE_qFree hq hp⟩) (fun _ _ _ h => h))
      (hd.conseq (fun ρ ⟨hp, hbv⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam b ρ ▸ hbv) ▸ hb.eval_of_liftReE_qFree hq hp⟩) (fun _ _ _ h => h))
  · rw [liftReC_ite_notQFree b c d hq]
    exact GPost.bind hb (GPost.ite
      ((GPost.wk1 hc).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      ((GPost.wk1 hd).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReC_ite_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam b)
    (hc : GPostRe A (fun ρ => P ρ ∧ b.eval ρ = true) (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GPostRe A (fun ρ => P ρ ∧ b.eval ρ = false) (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post := by
  rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
  exact GPost.ite
    (hc.conseq (fun ρ ⟨hp, hbv⟩ => ⟨hp, by rw [liftReX_eval] at hbv; exact hbv⟩) (fun _ _ _ h => h))
    (hd.conseq (fun ρ ⟨hp, hbv⟩ => ⟨hp, by rw [liftReX_eval] at hbv; exact hbv⟩) (fun _ _ _ h => h))

theorem GPost.liftReC_ite_triv {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post :=
  GPost.liftReC_ite GPost.trivial
    (hc.conseq (fun _ h => h.1) (fun _ _ _ h => h))
    (hd.conseq (fun _ h => h.1) (fun _ _ _ h => h))

theorem GPost.liftReC_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ Qe ρ none) (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    refine GPost.caseOpt (Qa := Qa)
      (fun ρ x hp hx => hSome ρ x hp ((liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp))
      (hn.conseq (fun ρ ⟨hp, hx⟩ => ⟨hp, (liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp⟩) (fun _ _ _ h => h))
      hs
  · rw [liftReC_caseOpt_notQFree e n s hq]
    exact GPost.bind he (GPost.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      ((GPost.wk1 hn).conseq (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ _ h => h))
      ((GPost.liftWk1 hs).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReC_caseOpt_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hSome : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ e.eval ρ = none) (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post :=
  GPost.liftReC_caseOpt (GPost.liftReE_qFree e hq fun _ _ => rfl)
    (fun ρ x hp hx => hSome ρ x hp hx)
    (hn.conseq (fun _ h => h) (fun _ _ _ h => h)) hs

theorem GPost.liftReC_caseOpt_triv {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hn : GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post :=
  GPost.liftReC_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    GPost.trivial (fun _ _ _ _ => True.intro)
    (hn.conseq (fun _ h => h.1) (fun _ _ _ h => h))
    (hs.conseq (fun _ h => h.1) (fun _ _ _ h => h))

/-- Unwrap nested `Option (Option α)` match (`caseOpt e n1 (caseOpt (.var .zero) n2 s2)`):
eliminates 30+ lines of boilerplate per engine call site (`vRecv`, `deliver`, `inject`, `chall`, `transmit`). -/
theorem GPost.liftReC_caseOpt2_v0 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt (.opt a))}
    {n1 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {n2 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (.opt a :: Γ) t}
    {s2 : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: .opt a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hSome2 : ∀ ρ x, P ρ → e.eval ρ = some (some x) → Qa ρ x)
    (hn1 : GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 n1) Post)
    (hn2 : GPostRe A (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 n2) (fun ρ' y => Post (envTl ρ') y))
    (hs2 : GPostRe A (fun ρ'' => P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd ρ''))
      (liftReC C K Dh encPt encT decT lam I hw0 s2) (fun ρ'' y => Post (envTl (envTl ρ'')) y)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0
      (.caseOpt e n1 (.caseOpt (.var .zero) n2 s2))) Post :=
  GPost.liftReC_caseOpt_qFree (Qa := fun ρ o => ∀ x, o = some x → Qa ρ x) hq
    (fun ρ o hp ho x hx => hSome2 ρ x hp (ho.trans (congrArg some hx)))
    (hn1.conseq (fun _ h => h.1) (fun _ _ _ h => h))
    (GPost.liftReC_caseOpt_qFree (Qa := fun ρ' x => Qa (envTl ρ') x) rfl
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.2 x hx)
      (hn2.conseq (fun _ h => h.1.1) (fun _ _ _ h => h))
      (hs2.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReC_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (he : GPostRe A P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Post (envTl ρ') z))
    (hr : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Post (envTl ρ') z)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
    refine GPost.caseSum (Qa := Qa) (Qb := Qb)
      (fun ρ x hp hx => hInl ρ x hp ((liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp))
      (fun ρ y hp hy => hInr ρ y hp ((liftReX_eval C K Dh encPt encT decT lam e ρ ▸ hy) ▸ he.eval_of_liftReE_qFree hq hp))
      hl hr
  · rw [liftReC_caseSum_notQFree e l r hq]
    exact GPost.bind he (GPost.caseSum
      (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hInl ρ x hp'.1 (hx ▸ hp'.2))
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; exact hInr ρ y hp'.1 (hy ▸ hp'.2))
      ((GPost.liftWk1 hl).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h))
      ((GPost.liftWk1 hr).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h)))

theorem GPost.liftReC_caseSum_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Post (envTl ρ') z))
    (hr : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Post (envTl ρ') z)) :
    GPostRe A P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Post :=
  GPost.liftReC_caseSum (GPost.liftReE_qFree e hq fun _ _ => rfl)
    (fun ρ x hp hx => hInl ρ x hp hx)
    (fun ρ y hp hy => hInr ρ y hp hy) hl hr

end GPostLiftRe

/-! ## §3. `GsuppQDom` Combinators & Parametric `gsupp` Inverters -/

section GsuppQDomLiftRe

theorem GsuppQDom.mk_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → WireQDom I A Q (wireEval c ρ) ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Post ρ y) :
    GsuppQDom A Q P c Post := h

theorem GsuppQDom.run {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Q : ∀ g : J.Tag, (J.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop}
    (h : GsuppQDom A Q P cm Post) (ρ : Env Γ) (hp : P ρ) :
    WireQDom J A Q (wireEval cm ρ) ∧ ∀ y ∈ gsupp J A (wireEval cm ρ), Post ρ y := h ρ hp

theorem GsuppQDom.of_false {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Q : ∀ g : J.Tag, (J.dom g).denote → Prop}
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop}
    (hFalse : ∀ ρ, P ρ → False) : GsuppQDom A Q P cm Post := fun ρ hp => False.elim (hFalse ρ hp)

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

theorem gsupp_liftReE_eq_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ)) :
    y = e.eval ρ :=
  (GPost.liftReE_qFree (A := Ans) (P := fun _ => True) (Post := fun ρ' y' => y' = e.eval ρ')
    e hq fun _ _ => rfl).run ρ True.intro hy

theorem gsupp_liftReE_pair_fst_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂)
    (hqa : LiftQFree (W := W) C K Dh encPt encT decT lam a)
    (ρ : Env Γ) {v : (Ty.prod t₁ t₂).denote}
    (hv : v ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 (.pair a b)) ρ)) :
    v.1 = a.eval ρ :=
  (GPost.liftReE_pair (Qa := fun ρ' x => x = a.eval ρ')
    (GPost.liftReE_qFree (A := Ans) (P := fun _ => True) a hqa fun _ _ => rfl)
    (GPost.trivial (A := Ans))).run ρ True.intro hv |>.1

theorem mem_of_gsupp_findML {S : Sig} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec J) Bool) :
    ∀ (xs : List α) {o : Option α}, o ∈ gsupp J A (findML p xs) → ∀ r, o = some r → r ∈ xs
  | [], _, ho, _, hr => by rw [mem_gsupp_pure ho] at hr; cases hr
  | x :: xs, o, ho, r, hr => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind ho
      cases b with
      | false => exact List.mem_cons_of_mem x (mem_of_gsupp_findML p xs hb r hr)
      | true =>
          have hsome := mem_gsupp_pure hb; rw [hr] at hsome
          injection hsome with hrx; exact hrx ▸ List.mem_cons_self

theorem mem_of_gsupp_liftReE_let_findB {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    (L : ℕ) (tupE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (trE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₁ :: Γ) (.list t₂))
    (predE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₂ :: t₁ :: Γ) .bool)
    (hqTup : LiftQFree (W := W) C K Dh encPt encT decT lam tupE)
    (hqTr : LiftQFree (W := W) C K Dh encPt encT decT lam trE)
    (ρ : Env Γ) {o : Option t₂.denote}
    (ho : o ∈ gsupp _ Ans (wireEval
      (liftReE C K Dh encPt encT decT lam I hw0 (.letE tupE (.findB L trE predE))) ρ))
    {r1 : t₂.denote} (hr1 : o = some r1) : r1 ∈ trE.eval (.cons (tupE.eval ρ) ρ) := by
  by_cases hqf : LiftQFree (W := W) C K Dh encPt encT decT lam (.findB L trE predE)
  · have hqOuter : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE tupE (.findB L trE predE)) :=
      Bool.and_eq_true_iff.2 ⟨hqTup, hqf⟩
    have hval := gsupp_liftReE_eq_eval (.letE tupE (.findB L trE predE)) hqOuter ρ ho
    rw [hr1] at hval; exact List.mem_of_mem_take (List.mem_of_find?_eq_some hval.symm)
  · have hqNot : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.letE tupE (.findB L trE predE)) := by
      intro h; exact hqf (Bool.and_eq_true_iff.1 h).2
    rw [liftReE_letE_notQFree tupE (.findB L trE predE) hqNot] at ho
    obtain ⟨tup, htup, hfind⟩ := mem_gsupp_bind ho
    have htupEq : tup = tupE.eval ρ := gsupp_liftReE_eq_eval tupE hqTup ρ htup
    rw [liftReE_findB_notQFree L trE predE hqf] at hfind
    obtain ⟨trs, htrs, hfm⟩ := mem_gsupp_bind hfind
    have htrsEq : trs = trE.eval (.cons tup ρ) := gsupp_liftReE_eq_eval trE hqTr (.cons tup ρ) htrs
    have hmem := List.mem_of_mem_take (mem_of_gsupp_findML _ _ hfm r1 hr1)
    rwa [htrsEq, htupEq] at hmem

theorem gsupp_liftReE_caseOpt_none {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    (sBr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a :: Γ) (.opt b))
    (ρ : Env Γ) {v : b.denote}
    (hv : some v ∈ gsupp _ Ans (wireEval
      (liftReE C K Dh encPt encT decT lam I hw0 (.caseOpt e .none sBr)) ρ)) :
    ∃ x, some x ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 e) ρ) ∧
      some v ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 sBr) (.cons x ρ)) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.caseOpt e .none sBr)
  · have hqes := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqes
    have hval := gsupp_liftReE_eq_eval (.caseOpt e .none sBr) hq ρ hv
    dsimp only [Expr.eval] at hval
    cases he : e.eval ρ with
    | none => rw [he] at hval; cases hval
    | some x =>
        rw [he] at hval; dsimp only at hval
        refine ⟨x, ?_, ?_⟩
        · change some x ∈ gsupp _ Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) ρ)
          rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hqes.1.1]
          dsimp only [wireEval]; rw [liftReX_eval, he]; exact mem_gsupp_pure_self Ans _
        · change some v ∈ gsupp _ Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret sBr)) (.cons x ρ))
          rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 sBr hqes.2]
          dsimp only [wireEval]; rw [liftReX_eval, ← hval]; exact mem_gsupp_pure_self Ans _
  · rw [liftReE_caseOpt_notQFree e .none sBr hq] at hv
    obtain ⟨optVal, hopt, hbr⟩ := mem_gsupp_bind hv
    simp only [wireEval, Expr.eval, envGet_zero] at hbr
    cases optVal with
    | none =>
        have hno : (liftReE C K Dh encPt encT decT lam I hw0 (.none : Expr _ Γ (.opt b))) =
            .ret .none := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 .none rfl
        rw [hno] at hbr; cases mem_gsupp_pure hbr
    | some x =>
        dsimp only at hbr
        rw [wireEval_renameM (liftReE C K Dh encPt encT decT lam I hw0 sBr)
          (liftRen (fun ⦃_⦄ v => .succ v)) (.cons x ρ) _
          (fun _ v => by cases v <;> rfl)] at hbr
        exact ⟨x, hopt, hbr⟩

theorem gsupp_liftReE_caseOpt3_ret {Γ₀ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ t₃ tb : Ty (atomicSig ℓ Pt)}
    {e₁ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₀ (.opt t₁)}
    {e₂ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₁ :: Γ₀) (.opt t₂)}
    {e₃ : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₂ :: t₁ :: Γ₀) (.opt t₃)}
    {retE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (t₃ :: t₂ :: t₁ :: Γ₀) (.opt tb)}
    (hq₁ : LiftQFree (W := W) C K Dh encPt encT decT lam e₁)
    (hqRet : LiftQFree (W := W) C K Dh encPt encT decT lam retE)
    (ρ₀ : Env Γ₀) {v : tb.denote}
    (hres : some v ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0
      (.caseOpt e₁ .none (.caseOpt e₂ .none (.caseOpt e₃ .none retE)))) ρ₀)) :
    ∃ x₁ x₂ x₃, e₁.eval ρ₀ = some x₁ ∧
      retE.eval (.cons x₃ (.cons x₂ (.cons x₁ ρ₀))) = some v := by
  obtain ⟨x₁, hx₁, hb1⟩ := gsupp_liftReE_caseOpt_none e₁ _ ρ₀ hres
  obtain ⟨x₂, _, hb2⟩ := gsupp_liftReE_caseOpt_none e₂ _ (.cons x₁ ρ₀) hb1
  obtain ⟨x₃, _, hb3⟩ := gsupp_liftReE_caseOpt_none e₃ retE (.cons x₂ (.cons x₁ ρ₀)) hb2
  exact ⟨x₁, x₂, x₃, (gsupp_liftReE_eq_eval e₁ hq₁ ρ₀ hx₁).symm,
    (gsupp_liftReE_eq_eval retE hqRet (.cons x₃ (.cons x₂ (.cons x₁ ρ₀))) hb3).symm⟩

theorem mem_gsupp_liftReE_callPureMacro {Γ₁ : List (Ty (atomicSig ℓ Pt))}
    {t₁ auxT t₂ : Ty (atomicSig ℓ Pt)}
    (argE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ t₁)
    (hqArg : LiftQFree (W := W) C K Dh encPt encT decT lam argE)
    (auxV : Var Γ₁ auxT)
    (macBase : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) [t₁, auxT] t₂)
    {renAux : ∀ ⦃u⦄, Var [t₁, auxT] u → Var (t₁ :: Γ₁) u}
    (hren0 : renAux .zero = .zero) (hren1 : renAux (.succ .zero) = .succ auxV)
    (ρ₁ : Env Γ₁) {o : t₂.denote}
    (ho : o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0
      (.letE argE (macBase.renameM renAux))) ρ₁)) :
    o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 macBase)
      (.cons (argE.eval ρ₁) (.cons (ρ₁.get auxV) .nil))) := by
  have hrenEval : ∀ (x0 : t₁.denote) ⦃u⦄ (v : Var [t₁, auxT] u),
      (Env.cons x0 ρ₁).get (renAux v) = (Env.cons x0 (.cons (ρ₁.get auxV) .nil)).get v := fun _ _ v => by
    rcases v with _ | (_ | v)
    · rw [hren0]; rfl
    · rw [hren1]; rfl
    · exact nomatch v
  have hinl : ∀ {O₁ O₂ : Ops (atomicSig ℓ Pt)} {Γa Γb} (ξ : ∀ ⦃u⦄, Var Γa u → Var Γb u) {ta}
      (ea : Expr O₁ Γa ta), inlOpsE (O₂ := O₂) (ea.renameM ξ) = (inlOpsE (O₂ := O₂) ea).renameM ξ := by
    intro O₁ O₂ Γa Γb ξ ta ea; induction ea generalizing Γb with
    | op _ _ ih => exact congrArg _ (ih ξ)
    | _ => simp only [Expr.renameM, inlOpsE, *]
  have hqMacIff : LiftQFree (W := W) C K Dh encPt encT decT lam (macBase.renameM renAux) ↔
      LiftQFree (W := W) C K Dh encPt encT decT lam macBase := by
    dsimp only [LiftQFree, liftReX]; rw [hinl, hinl, qFree_renameM]
  by_cases hqfBase : LiftQFree (W := W) C K Dh encPt encT decT lam macBase
  · have hqLet : LiftQFree (W := W) C K Dh encPt encT decT lam (.letE argE (macBase.renameM renAux)) :=
      Bool.and_eq_true_iff.2 ⟨hqArg, hqMacIff.2 hqfBase⟩
    have hoEq := gsupp_liftReE_eq_eval (.letE argE (macBase.renameM renAux)) hqLet ρ₁ ho
    change o ∈ gsupp _ Ans (wireEval (liftReC C K Dh encPt encT decT lam I hw0 (.ret macBase)) _)
    rw [liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 macBase hqfBase]
    dsimp only [wireEval]; rw [liftReX_eval]
    have hevRen := Expr.renameM_eval (ξ := renAux) macBase
      (ρ₁ := .cons (argE.eval ρ₁) (.cons (ρ₁.get auxV) .nil)) (ρ₂ := .cons (argE.eval ρ₁) ρ₁)
      (fun ⦃_⦄ v => hrenEval (argE.eval ρ₁) v)
    dsimp only [Expr.eval] at hoEq; rw [← hoEq.trans hevRen]; exact mem_gsupp_pure_self Ans o
  · have hqNot : ¬ LiftQFree (W := W) C K Dh encPt encT decT lam (.letE argE (macBase.renameM renAux)) :=
      fun h => hqfBase (hqMacIff.1 (Bool.and_eq_true_iff.1 h).2)
    rw [liftReE_letE_notQFree argE _ hqNot, liftReE_renameM C K Dh encPt encT decT lam I hw0 renAux macBase] at ho
    obtain ⟨argVal, hargVal, hmacro⟩ := mem_gsupp_bind ho
    have hargEq : argVal = argE.eval ρ₁ := gsupp_liftReE_eq_eval argE hqArg ρ₁ hargVal
    rw [wireEval_renameM _ renAux (.cons argVal (.cons (ρ₁.get auxV) .nil)) (.cons argVal ρ₁)
      (fun ⦃_⦄ v => hrenEval argVal v), hargEq] at hmacro
    exact hmacro

theorem mem_gsupp_liftReE_cpa_op {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {I₂ : Iface (atomicSig ℓ Pt) (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
      I₂ auxT)
    {Γ : List (Ty S₁)} (op : O₁.Op) (a : Expr O₁ Γ (O₁.dom op))
    (hqArg : LiftQFree (W := W) C K Dh encPt encT decT lam (compilePureAuxExpr M a))
    (ρ : Env (mapCtx M.fSort auxT Γ)) {o : (mapTy M.fSort (O₁.cod op)).denote}
    (ho : o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0
      (compilePureAuxExpr M (.op op a))) ρ)) :
    o ∈ gsupp _ Ans (wireEval (liftReE C K Dh encPt encT decT lam I hw0 (M.opMacro op))
      (.cons ((compilePureAuxExpr M a).eval ρ) (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil))) :=
  mem_gsupp_liftReE_callPureMacro (compilePureAuxExpr M a) hqArg (auxVar M.fSort auxT Γ)
    (M.opMacro op) rfl rfl ρ ho

variable [BitCodec W.Domain] {n_out : ℕ} {qPredOut : W.Domain → Prop}

theorem GsuppQDom.liftReC_bind (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a}
    {k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 c) Qa)
    (hk : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 k) (fun ρ' y => Qb (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.bind c k)) Qb := by
  rw [Computational.Proofs.WordRAM.Session.LiftReC.liftReC_bind]; exact GsuppQDom.bind hc hk

theorem GsuppQDom.liftReE_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReE C K Dh encPt encT decT lam I hw0 e) Post :=
  fun ρ hp => ⟨wireQDom_liftReE hI Ans n_out qPredOut e ρ,
    fun _ hy => (GPost.liftReE_qFree e hq h).run ρ hp hy⟩

theorem GsuppQDom.liftReE_trivial (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReE C K Dh encPt encT decT lam I hw0 e) (fun _ _ => True) :=
  fun ρ _ => ⟨wireQDom_liftReE hI Ans n_out qPredOut e ρ, fun _ _ => trivial⟩

theorem GsuppQDom.liftReC_ret_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Post :=
  GsuppQDom.liftReE_qFree hI e hq h

theorem GsuppQDom.liftReC_ret_pair_fst_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t₁.denote → Prop}
    (a : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₁)
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t₂)
    (hqa : LiftQFree (W := W) C K Dh encPt encT decT lam a)
    (hPost : ∀ ρ, P ρ → Post ρ (a.eval ρ)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ret (.pair a b))) (fun ρ v => Post ρ v.1) :=
  fun ρ hp => ⟨wireQDom_liftReE hI Ans n_out qPredOut (.pair a b) ρ, fun _ hv => by
    dsimp only; rw [gsupp_liftReE_pair_fst_of_qFree a b hqa ρ hv]; exact hPost ρ hp⟩

theorem GsuppQDom.liftReC_ite_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool}
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam b)
    (hc : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ b.eval ρ = true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ b.eval ρ = false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post := by
  rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
  exact GsuppQDom.ite
    (hc.conseq (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
    (hd.conseq (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩) (fun _ _ h => h) (fun _ _ _ h => h))

theorem GsuppQDom.liftReC_ite_any (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hc : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 c) Post)
    (hd : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 d) Post) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam b
  · exact GsuppQDom.liftReC_ite_qFree hI hq
      (hc.conseq (fun _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h))
      (hd.conseq (fun _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h))
  · rw [liftReC_ite_notQFree b c d hq]
    exact GsuppQDom.bind (GsuppQDom.liftReE_trivial hI b) (GsuppQDom.ite
      (hc.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl) (fun _ h => h.1.1) (fun _ _ _ h => h))
      (hd.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl) (fun _ h => h.1.1) (fun _ _ _ h => h)))

theorem GsuppQDom.liftReC_caseOpt_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a)}
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ e.eval ρ = none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
  exact GsuppQDom.caseOpt
    (fun ρ x hp hx => he ρ x hp (by rwa [liftReX_eval] at hx))
    (hn.conseq (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
    hs

theorem GsuppQDom.liftReC_caseOpt_any (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {Post : Env Γ → b.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ b}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b}
    (he : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReE C K Dh encPt encT decT lam I hw0 e) Qa)
    (hn : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ => P ρ ∧ Qa ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (some (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam e
  · intro ρ hp
    have hmid : Qa ρ (e.eval ρ) :=
      (GPost.eval_of_liftReE_qFree (fun ρ' hp' => (he ρ' hp').2) hq hp)
    exact GsuppQDom.liftReC_caseOpt_qFree hI (P := fun ρ => P ρ ∧ Qa ρ (e.eval ρ))
      (Qa := fun ρ x => Qa ρ (some x)) hq (fun _ _ h hx => hx ▸ h.2)
      (hn.conseq (fun _ h => ⟨h.1.1, h.2 ▸ h.1.2⟩) (fun _ _ h => h) (fun _ _ _ h => h))
      (hs.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ h => h) (fun _ _ _ h => h)) ρ ⟨hp, hmid⟩
  · rw [liftReC_caseOpt_notQFree e n s hq]
    exact GsuppQDom.bind he (GsuppQDom.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') (some x))
      (fun ρ' x hp' hsome => by rcases ρ' with _ | ⟨o, _⟩; exact (hsome : o = some x) ▸ hp'.2)
      (hn.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨o, _⟩; exact ⟨hp'.1.1, (hp'.2 : o = none) ▸ hp'.1.2⟩)
        (fun _ _ _ h => h))
      (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v))
        (fun ρ'' => .cons (envHd ρ'') (envTl (envTl ρ'')))
        (fun ρ'' _ v => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)
        (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp''.1.1, hp''.2⟩)
        (fun _ _ _ h => h)))

theorem GsuppQDom.liftReC_caseOpt_any_triv (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (hn : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 n) Post)
    (hs : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) (fun ρ' => P (envTl ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Post (envTl ρ') y)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Post :=
  GsuppQDom.liftReC_caseOpt_any hI e (GsuppQDom.liftReE_trivial hI e)
    (hn.conseq (fun _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h))
    (hs.conseq (fun _ h => h.1) (fun _ _ h => h) (fun _ _ _ h => h))

theorem GsuppQDom.liftReC_caseSum_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b)}
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' z => Post (envTl ρ') z))
    (hr : GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)
      (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' z => Post (envTl ρ') z)) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Post := by
  rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
  exact GsuppQDom.caseSum
    (fun ρ hp => ⟨fun x hx => hInl ρ x hp (by rwa [liftReX_eval] at hx),
      fun y hy => hInr ρ y hp (by rwa [liftReX_eval] at hy)⟩) hl hr

theorem GsuppQDom.liftReC_query_qFree (hI : WireBij W I)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (I.dom g))
    (hqf : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    {Post : Env Γ → (I.cod g).denote → Prop}
    (hq : ∀ ρ, P ρ → (BitCodec.encode (hI.toQ g (e.eval ρ))).length ≤ n_out ∧
      qPredOut (hI.toQ g (e.eval ρ)))
    (ha : ∀ ρ y, P ρ →
      Ans (.inr (.inr g)) (e.eval ρ) y → Post ρ y) :
    GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut) P
      (liftReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g e)) Post := by
  rw [liftReC_query_of_qFree C K Dh encPt encT decT lam I hw0 g e hqf]
  exact GsuppQDom.query
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    (.inr (.inr g)) (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp => by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact hq ρ hp)
    (fun ρ y hp hy => ha ρ y hp (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

end GsuppQDomLiftRe

/-! ## §4. Shared `FsG` `WireQDom` Discharges (`sessFsQPred_cr`, `wireQDom_liftReC_csCr/noQuery`) -/

section FsQDomShared

theorem sessFsQPred_cr {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) :
    sessFsQPred (Pt := Pt) ℓ n (.inl (.inl (.inr ()))) := by
  refine ⟨?_, trivial⟩
  dsimp only [fsQueryFit, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr ())) : (FsG Pt ℓ).Domain)).length = 3 := rfl
  rw [hlen]; omega

theorem sessChalQDomWhere_fs_cs {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (n : ℕ) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .cs)) () := by
  refine ⟨?_, sessFsQPred_cs ℓ n⟩
  dsimp only [fsaeadHeaderWireBij, fsHdrToQ, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))) : (FsG Pt ℓ).Domain)).length = 4 := rfl
  rw [hlen]; omega

theorem sessChalQDomWhere_fs_cr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (n : ℕ) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
      (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)
      (.inr (.inr .cr)) () := by
  refine ⟨?_, sessFsQPred_cr ℓ n⟩
  dsimp only [fsaeadHeaderWireBij, fsHdrToQ, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr ())) : (FsG Pt ℓ).Domain)).length = 3 := rfl
  rw [hlen]; omega

theorem wireQDom_liftReC_csCr {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun g : FSAEADTag => g = .cs ∨ g = .cr) c) (ρ : Env Γ) :
    WireQDom (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ) := by
  refine wireQDom_of_compTagsIn ?_ _ (compTagsIn_liftReC hc) ρ
  rintro (_ | (_ | g)) hg x
  · exact trivial
  · exact trivial
  · rcases hg with rfl | rfl
    · cases x; exact sessChalQDomWhere_fs_cs n
    · cases x; exact sessChalQDomWhere_fs_cr n

theorem wireQDom_liftReC_noQuery {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun _ : FSAEADTag => False) c) (ρ : Env Γ) :
    WireQDom (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
      Ans (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ) :=
  wireQDom_liftReC_csCr C K Dh encPt encT decT lam hw0 Ans
    (compTagsIn_mono (fun _ h => False.elim h) hc) ρ

end FsQDomShared

/-! ## §5. Top-Down `GPost` / `GsuppQDom` Tactics -/

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_bind` with postcondition `qa`. -/
macro "gp_bind " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_bind (Qa := $qa)))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_ite_triv`. -/
macro "gp_ite_triv" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ite_triv))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_ite_qFree`. -/
macro "gp_ite_qf " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ite_qFree $hq))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_caseOpt_triv`. -/
macro "gp_caseOpt_triv" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt_triv))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_caseOpt_qFree` with `Qa`. -/
macro "gp_caseOpt_qf " hq:term " , " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt_qFree (Qa := $qa) $hq))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_caseOpt2_v0`. -/
macro "gp_caseOpt2 " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt2_v0 (Qa := $qa) rfl))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_ret_qFree`. -/
macro "gp_ret " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ret_qFree $hq))

/-- Unfold head `compilePureAuxComp` and apply `GPost.liftReC_ret_qFree rfl`. -/
macro "gp_ret_rfl" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ret_qFree rfl))

/-- Unfold head `compilePureAuxComp` and apply `GsuppQDom.liftReC_bind` with `hI` and `Qa`. -/
macro "gq_bind " hI:term " , " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GsuppQDom.liftReC_bind $hI (Qa := $qa)))

/-- Unfold head `compilePureAuxComp` and apply `GsuppQDom.liftReC_ret_qFree`. -/
macro "gq_ret " hI:term " , " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GsuppQDom.liftReC_ret_qFree $hI $hq))

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
