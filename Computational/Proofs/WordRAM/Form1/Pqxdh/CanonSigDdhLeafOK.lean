/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFits  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns  -- proof-setup: allow-public-import

/-!
# Argument-aware `compFitsW` transfer along `CompSim`

Untrusted, proof-side only.

`CompSim.fitsW` (in `CanonGsuppTransfer`) transfers `compFitsW` along a structural rewrite when
each leaf does so *unconditionally*. The canonical normalizers insert `pbytesWiden` nodes on query
arguments, whose `exprFitsW` needs the word-width headroom
`Fits w (opFitsK * w * (ioW + 1))`, i.e. a bound on the *runtime* byte length of the argument.
Raw `compFitsW` does not provide one (`exprFitsW` of a variable is `True`). This file therefore
carries the guarded per-query argument predicate `compQFit A Q c ρ` (`Compile/CompileSim.lean`)
alongside:

* `CompSim.qfit`: `compQFit` transfers along `CompSim` when it does at the leaves;
* `CompSim.fitsW_args`: `compQFit A Q c ρ → compFitsW … A c ρ → compFitsW … A' c' ρ` when each
  leaf transfers `compFitsW` *under* `compQFit` at that leaf;
* `compQFit_pqSigDdhToAuthC`: `compQFit` from the raw `pqSigAndDdhIface` to its embedding.

All of these are generic in the interfaces. On top of them:

* `exprFitsW_widenPBE` / `exprFitsW_widen{Sig,SpqrRecv,Dmk,Aead}Dom`: the canonical wideners fit
  under a runtime byte bound `N` and the explicit cap condition `WidenRoom w N`
  (`widenRoom_64_2pow17`: `w = 64`, `N = 2 ^ 17`);
* `AuthPTagArgLen B` / `AuthSigDdhArgLen B`: the argument byte caps (parametric in `B`);
* `canonAuthSigDdhQuery_gsupp` / `canonAuthSigDdhQuery_fitsW`: the per-query sig/gdh leaf at
  `keyIndNativeSigDdhAns cap` on non-root (resp. in-range non-root) tags;
* `compFitsW_canonSigDdhReSamp`: `compFitsW` of `reSampC f (canonAuthSigDdhC W (pqSigDdhToAuthC c))`
  from `compFitsW` and `compQFit … (sigDdhPullQ (AuthSigDdhArgLen N))` on the raw `c`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK

open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM findML anyML mapML consumeFirstML
  foldML)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec wireCoins wireEval AnsPred ansGuard
  gsupp ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim CompSim.fitsW
  CompSim.gsupp_subset compFitsW_reSampC compSim_pqSigDdhToAuthC gsupp_coins_eq gsupp_foldML_mono
  gsupp_iterM_mono pqSigDdhToAuthC_leafOK)
open OracleComp OracleSpec

/-! ## Generic transfers along `CompSim` -/

section Sim

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {I' : Iface S T'}
variable {L : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Comp O I' Γ t → Prop}

/-- **`compQFit` transfers along `CompSim`** when guarded supports shrink and `compQFit`
transfers at the leaves. -/
theorem CompSim.qfit (A : AnsPred I) (A' : AnsPred I')
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (Q' : ∀ g : I'.Tag, (I'.dom g).denote → Prop)
    (hL : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ))
    (hLq : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, compQFit A Q c ρ → compQFit A' Q' c' ρ)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} (h : CompSim L c c') :
    ∀ ρ : Env Γ, compQFit A Q c ρ → compQFit A' Q' c' ρ := by
  induction h with
  | leaf hl => exact hLq _ _ hl
  | ret e => intro ρ _; trivial
  | bind hc hk ih1 ih2 =>
    intro ρ hq
    exact ⟨ih1 ρ hq.1, fun x hx => ih2 _ (hq.2 x (CompSim.gsupp_subset A A' hL hc ρ hx))⟩
  | ite b _ _ ih1 ih2 =>
    intro ρ hq
    by_cases hb : b.eval ρ = true
    · simp only [compQFit, hb] at hq ⊢; exact ih1 ρ hq
    · simp only [compQFit, hb] at hq ⊢; exact ih2 ρ hq
  | caseOpt e _ _ ih1 ih2 =>
    intro ρ hq
    simp only [compQFit] at hq ⊢
    rcases hx : e.eval ρ with _ | x <;> simp only [hx] at hq ⊢
    · exact ih1 ρ hq
    · exact ih2 _ hq
  | caseSum e _ _ ih1 ih2 =>
    intro ρ hq
    simp only [compQFit] at hq ⊢
    rcases hx : e.eval ρ with x | y <;> simp only [hx] at hq ⊢
    · exact ih1 _ hq
    · exact ih2 _ hq
  | iter n e hb ih =>
    intro ρ hq j hj a ha
    exact ih _ (hq j hj a
      (gsupp_iterM_mono A A' (fun a => CompSim.gsupp_subset A A' hL hb (.cons a ρ)) j _ ha))
  | findM K l _ ih =>
    intro ρ hq x hx; exact ih _ (hq x hx)
  | anyM K l _ ih =>
    intro ρ hq x hx; exact ih _ (hq x hx)
  | mapM K l _ ih =>
    intro ρ hq x hx; exact ih _ (hq x hx)
  | consumeFirstM K l mk _ ih =>
    intro ρ hq x hx; exact ih _ (hq x hx)
  | foldM K l z hf ih =>
    intro ρ hq j hj x hx acc hacc
    exact ih _ (hq j hj x hx acc
      (gsupp_foldML_mono A A' (fun x acc => CompSim.gsupp_subset A A' hL hf
        (.cons x (.cons acc ρ))) _ _ hacc))

/-- **Argument-aware `compFitsW` transfer along `CompSim`**: as `CompSim.fitsW`, but the leaf
obligation may assume the guarded argument predicate `compQFit A Q` at the leaf, and the
conclusion assumes it for the whole computation. -/
theorem CompSim.fitsW_args (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (A' : AnsPred I') (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (hL : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, gsupp I' A' (wireEval c' ρ) ⊆ gsupp I A (wireEval c ρ))
    (hLf : ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (c' : Comp O I' Γ t), L c c' →
      ∀ ρ : Env Γ, compQFit A Q c ρ → compFitsW w enc A c ρ → compFitsW w enc A' c' ρ)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {c' : Comp O I' Γ t} (h : CompSim L c c') :
    ∀ ρ : Env Γ, compQFit A Q c ρ → compFitsW w enc A c ρ → compFitsW w enc A' c' ρ := by
  induction h with
  | leaf hl => exact hLf _ _ hl
  | ret e => intro ρ _ hc; exact hc
  | bind hc hk ih1 ih2 =>
    intro ρ hq hf
    refine ⟨ih1 ρ hq.1 hf.1, fun x hx => ?_⟩
    have hx' := CompSim.gsupp_subset A A' hL hc ρ hx
    exact ⟨(hf.2 x hx').1, ih2 _ (hq.2 x hx') (hf.2 x hx').2⟩
  | ite b _ _ ih1 ih2 =>
    intro ρ hq hf
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    by_cases hb : b.eval ρ = true
    · simp only [compQFit, hb] at hq h2 ⊢; exact ih1 ρ hq h2
    · simp only [compQFit, hb] at hq h2 ⊢; exact ih2 ρ hq h2
  | caseOpt e _ _ ih1 ih2 =>
    intro ρ hq hf
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    simp only [compQFit] at hq
    rcases hx : e.eval ρ with _ | x <;> simp only [hx] at hq h2 ⊢
    · exact ih1 ρ hq h2
    · exact ih2 _ hq h2
  | caseSum e _ _ ih1 ih2 =>
    intro ρ hq hf
    refine ⟨hf.1, ?_⟩
    have h2 := hf.2
    simp only [compQFit] at hq
    rcases hx : e.eval ρ with x | y <;> simp only [hx] at hq h2 ⊢
    · exact ih1 _ hq h2
    · exact ih2 _ hq h2
  | iter n e hb ih =>
    intro ρ hq hf
    refine ⟨hf.1, hf.2.1, fun j hj a ha => ?_⟩
    have ha' := gsupp_iterM_mono A A' (fun a => CompSim.gsupp_subset A A' hL hb (.cons a ρ)) j _ ha
    exact ⟨(hf.2.2 j hj a ha').1, ih _ (hq j hj a ha') (hf.2.2 j hj a ha').2⟩
  | findM K l _ ih =>
    intro ρ hq hf
    exact ⟨hf.1, hf.2.1, fun x hx => ih _ (hq x hx) (hf.2.2 x hx)⟩
  | anyM K l _ ih =>
    intro ρ hq hf
    exact ⟨hf.1, hf.2.1, fun x hx => ih _ (hq x hx) (hf.2.2 x hx)⟩
  | mapM K l _ ih =>
    intro ρ hq hf
    exact ⟨hf.1, hf.2.1, fun x hx => ih _ (hq x hx) (hf.2.2 x hx)⟩
  | consumeFirstM K l mk _ ih =>
    intro ρ hq hf
    exact ⟨hf.1, hf.2.1, fun x hx => ⟨ih _ (hq x hx) (hf.2.2 x hx).1, (hf.2.2 x hx).2⟩⟩
  | foldM K l z hf' ih =>
    intro ρ hq hf
    refine ⟨hf.1, hf.2.1, hf.2.2.1, fun j hj x hx acc hacc => ?_⟩
    have hacc' := gsupp_foldML_mono A A' (fun x acc => CompSim.gsupp_subset A A' hL hf'
      (.cons x (.cons acc ρ))) _ _ hacc
    exact ⟨(hf.2.2.2 j hj x hx acc hacc').1,
      ih _ (hq j hj x hx acc hacc') (hf.2.2.2 j hj x hx acc hacc').2⟩

end Sim

/-! ## `compQFit` along the `pqSigAndDdhIface → pqAuthSigAndDdhIface` embedding -/

section Embed

open _root_.ReductionDsl (pqAtomicSig pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)

/-- Pull an argument predicate on `pqAuthSigAndDdhIface` back along the tag embedding used by
`pqSigDdhToAuthC`. -/
@[expose] def sigDdhPullQ
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop) :
    ∀ g : pqSigAndDdhIface.Tag, (pqSigAndDdhIface.dom g).denote → Prop
  | .inl t, x => Q (.inl (.inl t)) x
  | .inr (.inl m), x => Q (.inr (.inl m)) x
  | .inr (.inr ()), x => Q (.inr (.inr ())) x

/-- **`compQFit` from the raw `pqSigAndDdhIface` to its `pqAuthSigAndDdhIface` embedding**, at the
pulled-back argument and answer predicates. -/
theorem compQFit_pqSigDdhToAuthC {O : Ops pqAtomicSig} (A : AnsPred pqAuthSigAndDdhIface)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp O pqSigAndDdhIface Γ t)
    (ρ : Env Γ) (h : compQFit (authPullA A) (sigDdhPullQ Q) c ρ) :
    compQFit A Q (pqSigDdhToAuthC c) ρ := by
  refine CompSim.qfit (L := fun {Γ} {t} (c : Comp O pqSigAndDdhIface Γ t)
      (c' : Comp O pqAuthSigAndDdhIface Γ t) =>
      (∀ ρ : Env Γ, gsupp pqAuthSigAndDdhIface A (wireEval c' ρ) ⊆
        gsupp pqSigAndDdhIface (authPullA A) (wireEval c ρ)) ∧
      (∀ ρ : Env Γ, compQFit (authPullA A) (sigDdhPullQ Q) c ρ → compQFit A Q c' ρ))
    (authPullA A) A (sigDdhPullQ Q) Q (fun _ _ hl => hl.1) (fun _ _ hl => hl.2)
    (compSim_pqSigDdhToAuthC (fun s e => ⟨fun ρ y hy => ?_, fun _ _ => trivial⟩)
      (fun g e => ⟨fun ρ y hy => ?_, fun ρ hq => ?_⟩) c) ρ h
  · have h1 := gsupp_coins_eq A (pqSigAndDdhIface.smp.samp s (e.eval ρ))
    have h2 := gsupp_coins_eq (authPullA A) (pqSigAndDdhIface.smp.samp s (e.eval ρ))
    simp only [pqSigDdhToAuthC, wireEval] at hy ⊢
    rw [h2]; rw [h1] at hy; exact hy
  · rcases g with t | (m | ⟨⟩) <;>
      exact mem_gsupp_query _ _ _ y (gsupp_query_inr_subset _ _ _ hy)
  · rcases g with t | (m | ⟨⟩) <;> exact hq

end Embed

/-! ## `exprFitsW` of the `pbytesWiden` widener under a runtime length bound -/

section Widen

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT castPB widenPBE)

/-- **Widening headroom at byte bound `N`**: the word-width side conditions of one
`pbytesWiden` call on a byte string of length `≤ N` (`ioW ≤ 2 * ((N + 31) / 32 + 1)`), plus
`ValFitsW` of its result (`9 * N + 1` serialized bits). -/
@[expose] def WidenRoom (w N : ℕ) : Prop :=
  Fits w (opFitsK * w * (2 * ((N + 31) / 32 + 1) + 1)) ∧ Fits w (9 * N + 1)

theorem WidenRoom.mono {w N N' : ℕ} (h : WidenRoom w N') (hN : N ≤ N') : WidenRoom w N := by
  refine ⟨lt_of_le_of_lt ?_ h.1, lt_of_le_of_lt (by omega) h.2⟩
  apply Nat.mul_le_mul_left
  have : (N + 31) / 32 ≤ (N' + 31) / 32 := Nat.div_le_div_right (by omega)
  omega

theorem exprFitsW_castPB {w : ℕ} {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) (ρ : Env Γ) :
    exprFitsW w sEnc (castPB h e) ρ ↔ exprFitsW w sEnc e ρ := by
  cases h; exact Iff.rfl

/-- **`exprFitsW` of `widenPBE k M e`** (`k ≤ M`) at environment `ρ`, from `exprFitsW e ρ`, a
runtime length bound `(e.eval ρ).length ≤ N`, and `WidenRoom w N`. -/
theorem exprFitsW_widenPBE {w N : ℕ} (hN : WidenRoom w N) {k M : ℕ+} (hk : k.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (hl : (e.eval ρ).length ≤ N) :
    exprFitsW w sEnc (widenPBE k M e) ρ := by
  unfold widenPBE
  split_ifs with h hlt
  · exact (exprFitsW_castPB h e ρ).2 he
  · refine (exprFitsW_castPB _ _ ρ).2 ⟨he, ?_, ?_⟩
    · show Fits w (sEnc _ (e.eval ρ)).length
      rw [sEnc_pbytes_length]
      exact lt_of_le_of_lt (by omega) hN.2
    · refine lt_of_le_of_lt ?_ hN.1
      apply Nat.mul_le_mul_left
      show ((e.eval ρ).length + 31) / 32 + 1 + (((e.eval ρ).length + 31) / 32 + 1) + 1 ≤ _
      have : ((e.eval ρ).length + 31) / 32 ≤ (N + 31) / 32 := Nat.div_le_div_right (by omega)
      omega
  · exfalso
    have hne : k.val ≠ M.val := fun he => h (Subtype.ext he)
    omega

end Widen

/-! ## Domain wideners under runtime length bounds -/

section WidenDom

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh.Costed (msgKeysT)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (PBT widenPBE widenSigDom widenSpqrRecvDom
  widenDmkDom widenAeadDom)

theorem exprFitsW_widenSigDom {w N : ℕ} (hN : WidenRoom w N) {m M : ℕ+} (hm : m.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64))))
    (ρ : Env Γ) (he : exprFitsW w sEnc e ρ) (hl : (e.eval ρ).2.1.length ≤ N) :
    exprFitsW w sEnc (widenSigDom m M e) ρ := by
  unfold widenSigDom
  split_ifs with h
  · cases h; exact he
  · exact ⟨he, trivial, exprFitsW_widenPBE hN hm _ _ trivial hl, trivial⟩

theorem exprFitsW_widenSpqrRecvDom {w N : ℕ} (hN : WidenRoom w N) {c M : ℕ+} (hc : c.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (hl : (e.eval ρ).2.length ≤ N) :
    exprFitsW w sEnc (widenSpqrRecvDom c M e) ρ := by
  unfold widenSpqrRecvDom
  split_ifs with h
  · cases h; exact he
  · exact ⟨he, trivial, exprFitsW_widenPBE hN hc _ _ trivial hl⟩

theorem exprFitsW_widenDmkDom {w N : ℕ} (hN : WidenRoom w N) {s M : ℕ+} (hs : s.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s))))
    (ρ : Env Γ) (he : exprFitsW w sEnc e ρ) (hl : ∀ bs ∈ (e.eval ρ).2, bs.length ≤ N) :
    exprFitsW w sEnc (widenDmkDom s M e) ρ := by
  unfold widenDmkDom
  split_ifs with h
  · cases h; exact he
  · refine ⟨he, trivial, trivial, ?_⟩
    rcases hx : (e.eval ρ).2 with _ | bs
    · simp only [Expr.eval, Env.get, hx]; trivial
    · simp only [Expr.eval, Env.get, hx]
      exact exprFitsW_widenPBE hN hs _ _ trivial (hl bs (by rw [hx]; rfl))

theorem exprFitsW_widenAeadDom {w N : ℕ} (hN : WidenRoom w N) {a b A B : ℕ+} (ha : a.val ≤ A.val)
    (hb : b.val ≤ B.val) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod msgKeysT (.prod (PBT a) (PBT b)))) (ρ : Env Γ)
    (he : exprFitsW w sEnc e ρ) (hla : (e.eval ρ).2.1.length ≤ N)
    (hlb : (e.eval ρ).2.2.length ≤ N) :
    exprFitsW w sEnc (widenAeadDom a b A B e) ρ := by
  unfold widenAeadDom
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h; cases h1; cases h2; exact he
  · exact ⟨he, trivial, exprFitsW_widenPBE hN ha _ _ trivial hla,
      exprFitsW_widenPBE hN hb _ _ trivial hlb⟩

end WidenDom

/-! ## Argument byte-length predicates -/

section ArgLen

open _root_.SignalPqxdh.Costed (AuthPTag pqAuthSigAndDdhIface)

/-- **Byte-length cap `B` on the variable-width arguments of an `AuthPTag` query** (exactly the
fields the canonical domain wideners touch): signed / verified message, HKDF input, SPQR receive
message, `deriveMsgKeys` salt, AEAD associated data and payload. All other tags: `True`. -/
@[expose] def AuthPTagArgLen (B : ℕ) : (t : AuthPTag) → t.dom.denote → Prop
  | .inl (.sigSign _), x => x.2.1.length ≤ B
  | .inl (.sigVerify _), x => x.2.1.length ≤ B
  | .inl (.hkdfDerive96 _), x => x.length ≤ B
  | .inr (.spqrInitRecv _ _), x => x.2.length ≤ B
  | .inr (.deriveMsgKeys _), x => ∀ bs ∈ x.2, bs.length ≤ B
  | .inr (.aeadEnc _ _ _), x => x.2.1.length ≤ B ∧ x.2.2.length ≤ B
  | .inr (.aeadDec _ _ _), x => x.2.1.length ≤ B ∧ x.2.2.length ≤ B
  | _, _ => True

/-- `AuthPTagArgLen B` on `.inl t`, plus the signing-oracle message `≤ B` on `.inr (.inl m)`. -/
@[expose] def AuthSigDdhArgLen (B : ℕ) :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl t, x => AuthPTagArgLen B t x
  | .inr (.inl _), x => x.length ≤ B
  | .inr (.inr ()), _ => True

end ArgLen

/-! ## `mapQueryComp` on in-range computations, generic leaf relation -/

section MapIn

open _root_.ReductionDsl (pqAtomicSig pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp)

theorem queriesIn_and {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {U V : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), QueriesIn U cm → QueriesIn V cm →
      QueriesIn (fun g => U g ∧ V g) cm
  | _, _, .ret _, _, _ => trivial
  | _, _, .bind c k, h, h' => ⟨queriesIn_and c h.1 h'.1, queriesIn_and k h.2 h'.2⟩
  | _, _, .ite _ c d, h, h' => ⟨queriesIn_and c h.1 h'.1, queriesIn_and d h.2 h'.2⟩
  | _, _, .caseOpt _ n s, h, h' => ⟨queriesIn_and n h.1 h'.1, queriesIn_and s h.2 h'.2⟩
  | _, _, .caseSum _ l r, h, h' => ⟨queriesIn_and l h.1 h'.1, queriesIn_and r h.2 h'.2⟩
  | _, _, .sample _ _, _, _ => trivial
  | _, _, .query _ _, h, h' => ⟨h, h'⟩
  | _, _, .iter _ _ body, h, h' => queriesIn_and body h h'
  | _, _, .findM _ _ p, h, h' => queriesIn_and p h h'
  | _, _, .anyM _ _ p, h, h' => queriesIn_and p h h'
  | _, _, .mapM _ _ f, h, h' => queriesIn_and f h h'
  | _, _, .consumeFirstM _ _ p _, h, h' => queriesIn_and p h h'
  | _, _, .foldM _ _ _ f, h, h' => queriesIn_and f h h'

/-- `mapQueryComp fQ c` simulates `c` with `L` leaves when every query tag of `c` is in `U` and
the query leaf holds on `U` (generic version of `CanonSigDdhGsupp.compSim_mapQueryComp_in`). -/
theorem compSim_mapQueryComp_inL {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (U : I.Tag → Prop)
    {L : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
      Comp pqAtomicOps I Γ t → Comp pqAtomicOps I Γ t → Prop}
    (hs : ∀ {Γ : List (Ty pqAtomicSig)} (s : I.smp.Samp) (e : Expr pqAtomicOps Γ (I.smp.sDom s)),
      L (.sample s e) (.sample s e))
    (hq : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), U g → ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
      L (.query g e) (fQ g e)) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn U c → CompSim L c (mapQueryComp @fQ c)
  | _, _, .ret e, _ => .ret e
  | _, _, .bind c k, h =>
      .bind (compSim_mapQueryComp_inL fQ U hs hq c h.1) (compSim_mapQueryComp_inL fQ U hs hq k h.2)
  | _, _, .ite b c d, h =>
      .ite b (compSim_mapQueryComp_inL fQ U hs hq c h.1) (compSim_mapQueryComp_inL fQ U hs hq d h.2)
  | _, _, .caseOpt e n s, h =>
      .caseOpt e (compSim_mapQueryComp_inL fQ U hs hq n h.1)
        (compSim_mapQueryComp_inL fQ U hs hq s h.2)
  | _, _, .caseSum e l r, h =>
      .caseSum e (compSim_mapQueryComp_inL fQ U hs hq l h.1)
        (compSim_mapQueryComp_inL fQ U hs hq r h.2)
  | _, _, .sample s e, _ => .leaf (hs s e)
  | _, _, .query g e, h => .leaf (hq g h e)
  | _, _, .iter n e body, h => .iter n e (compSim_mapQueryComp_inL fQ U hs hq body h)
  | _, _, .findM K l p, h => .findM K l (compSim_mapQueryComp_inL fQ U hs hq p h)
  | _, _, .anyM K l p, h => .anyM K l (compSim_mapQueryComp_inL fQ U hs hq p h)
  | _, _, .mapM K l g, h => .mapM K l (compSim_mapQueryComp_inL fQ U hs hq g h)
  | _, _, .consumeFirstM K l p mk, h =>
      .consumeFirstM K l mk (compSim_mapQueryComp_inL fQ U hs hq p h)
  | _, _, .foldM K l z g, h => .foldM K l z (compSim_mapQueryComp_inL fQ U hs hq g h)

end MapIn

/-! ## The canonical `KeyInd` sig/gdh per-query leaf at `keyIndNativeSigDdhAns cap` -/

section Leaf

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (pqAtomicSig pqAtomicOps pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthSigDdhQuery
  canonAuthSigDdhC AuthSigDdhTagInRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (NonRootSigDdhTag
  pqSigDdhToAuthC_queriesIn_nonRoot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)

/-- **Canonical-widening invariance of a guard** on non-root `pqAuthSigAndDdhIface` tags: the only
tags `canonAuthSigDdhQuery W` changes are `sigSign`/`sigVerify`/`hkdfDerive96` (prim) and the
`sign` oracle, and each keeps its codomain; the guard at the widened tag (any argument) must imply
the guard at the original tag (any argument). Holds for any codomain-only guard (e.g.
`keyIndNativeSigDdhAns cap`, `keyIndNativeSigDdhAns_canonGuardInv`). -/
structure CanonGuardInv (W : CanonWidths) (A : AnsPred pqAuthSigAndDdhIface) : Prop where
  sigSign : ∀ (m : ℕ+) x x' y, A (.inl (.inl (.sigSign W.sig))) x' y → A (.inl (.inl (.sigSign m))) x y
  sigVerify : ∀ (m : ℕ+) x x' y,
    A (.inl (.inl (.sigVerify W.sig))) x' y → A (.inl (.inl (.sigVerify m))) x y
  hkdf : ∀ (m : ℕ+) x x' y,
    A (.inl (.inl (.hkdfDerive96 W.hkdf))) x' y → A (.inl (.inl (.hkdfDerive96 m))) x y
  sign : ∀ (m : ℕ+) x x' y, A (.inr (.inl W.sig)) x' y → A (.inr (.inl m)) x y

theorem keyIndNativeSigDdhAns_canonGuardInv (W : CanonWidths) (cap : ℕ) :
    CanonGuardInv W (keyIndNativeSigDdhAns cap) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

end Leaf

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
