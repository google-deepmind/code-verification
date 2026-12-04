/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA -- proof-setup: allow-public-import SuppCA appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimSuppC -- proof-setup: allow-public-import liftSessReC / withOpQ appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap -- proof-setup: allow-public-import fig8ChalAnsA_opCap appears in exported signatures
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

/-!
# Answer-aware support bridge for `F8ChalNatInv` (`#51/#52`, `#22`)

**Not trusted.** Answer-aware analogue of `OuterDFSimSuppC`:

* `gsupp_liftC_sub_suppCA`: `gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftC … c) ρ) ⊆
  SuppCA tbl (fun g x y => A₀ (.inr (.inr g)) x y) c ρ`.
* `gsupp_liftSessReC_sub_suppCA`: the same through `liftSessReC`, for any session answer
  predicate `A`.
* `F8Qa` / `gsupp_liftSessReC_sub_suppCA_f8`: the instance at `fig8ChalAnsA_opCap` (`#51`).
* `DFQa` / `gsupp_liftSessReC_sub_suppCA_df`: the instance at `dfChalAnsA_opCap` (`#52`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicSessionOps atomicSig liftRen
  fig8SmIface fig8SmIfaceDF SMTag SMTagDF)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind gsupp_query_inr_subset)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Session.Fig8Compile (ptStbl sessBaseIface sessPtIface
  sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (wireEval_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCCore (SuppE suppE_eval_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppC (gsupp_liftE_sub_suppE
  wireEval_dropSamplePtC gsupp_withBaseSmp sessReSampFn_support_sub')
open Computational.Proofs.WordRAM.Session.OuterDFSimSuppCA (SuppCA)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap fig8ChalAnsA_opCap)

namespace Computational.Proofs.WordRAM.Session.F8ChalNatInvChal

section Engine

private theorem wireEval_wk1_eq' {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I₀ Γ t) (x : a.denote)
    (ρ : Env Γ) :
    wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c _ ρ (.cons x ρ) (fun _ _ => rfl)

private theorem wireEval_rn1_eq' {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I₀ (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) =
      wireEval c (.cons x ρ) :=
  wireEval_renameM c _ (.cons x ρ) (.cons x (.cons y ρ)) (fun ⦃_⦄ w => by cases w <;> rfl)

/-- **Answer-aware computation engine**: the guarded support of a lifted computation lies in
`SuppCA`, with each target query answer constrained by the guard `A₀` at its `.inr (.inr g)` tag. -/
theorem gsupp_liftC_sub_suppCA {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') (A₀ : AnsPred (withOpQ I E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftC I E tbl stbl c) ρ) →
      SuppCA tbl (fun g x y => A₀ (.inr (.inr g)) x y) c ρ v
  | _, _, .ret e, ρ, _, hv =>
      gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hv
  | _, _, .bind c k, ρ, _, hv => by
      dsimp only [liftC, wireEval] at hv
      obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
      exact ⟨vc, gsupp_liftC_sub_suppCA I E tbl stbl A₀ c ρ hvc,
        gsupp_liftC_sub_suppCA I E tbl stbl A₀ k (.cons vc ρ) hv⟩
  | _, _, .ite b c d, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl b = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨b.eval ρ, suppE_eval_of_qFree tbl b ρ hqf, ?_⟩
        split_ifs at hv ⊢ <;>
          [exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ c ρ hv;
           exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ d ρ hv]
      · have hqf' : qFree tbl b = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        refine ⟨vb, gsupp_liftE_sub_suppE I E tbl stbl A₀ b ρ hvb, ?_⟩
        cases vb
        · simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq'] at hv
          exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ d ρ hv
        · simp only [Expr.eval, Env.get, ↓reduceIte] at hv ⊢
          rw [wireEval_wk1_eq'] at hv
          exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ c ρ hv
  | _, _, .caseOpt e n s, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hOpt : e.eval ρ with
        | none =>
            rw [hOpt] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ n ρ hv
        | some x =>
            rw [hOpt] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ s (.cons x ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | none =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_wk1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ n ρ hv
        | some x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ s (.cons x ρ) hv
  | _, _, .caseSum e l r, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hSum : e.eval ρ with
        | inl x =>
            rw [hSum] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            rw [hSum] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ r (.cons y ρ) hv
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve with
        | inl x =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ l (.cons x ρ) hv
        | inr y =>
            simp only [Expr.eval, Env.get] at hv
            rw [wireEval_rn1_eq'] at hv
            exact gsupp_liftC_sub_suppCA I E tbl stbl A₀ r (.cons y ρ) hv
  | _, _, .query g e, ρ, _, hv => by
      dsimp only [liftC] at hv
      by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv
        simp only [↓reduceIte, wireEval] at hv
        exact ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf,
          gsupp_query_inr_subset A₀ (.inr (.inr g)) (e.eval ρ) hv⟩
      · have hqf' : qFree tbl e = false := Bool.eq_false_iff.mpr hqf
        rw [hqf'] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        exact ⟨ve, gsupp_liftE_sub_suppE I E tbl stbl A₀ e ρ hve,
          gsupp_query_inr_subset A₀ (.inr (.inr g)) ve hv⟩
  | _, _, .sample _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .findM _ _ _, _, _, _ | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

end Engine

section LiftSessBridge

/-- **Bridge**: the guarded support of `liftSessReC … c` lies in `SuppCA sessTblL`, with target
query answers constrained by `A` at `.inr (.inr g)`. -/
theorem gsupp_liftSessReC_sub_suppCA {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp _ A (wireEval (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ)) :
    SuppCA (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (fun g x y => A (.inr (.inr g)) x y)
      c ρ v := by
  have h1 := gsupp_reSampC_subset (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (fun s x => sessReSampFn_support_sub' hw0 s x) A _ ρ hv
  erw [wireEval_dropSamplePtC] at h1
  exact gsupp_liftC_sub_suppCA (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) A c ρ
    (Eq.mp (congrArg (v ∈ ·) (gsupp_withBaseSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      A _)) h1)

end LiftSessBridge

section F8

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Challenger-answer constraint for `fig8SmIface`: the per-tag `fig8ChalAnsA_at` guard at the
challenger tag `.inr (.inr g)`. -/
@[expose] def F8Qa (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTag → ℕ) (capNat : ℕ) :
    (g : (withAtomicSmp (fig8SmIface ℓ Pt)).Tag) →
      ((withAtomicSmp (fig8SmIface ℓ Pt)).dom g).denote →
      ((withAtomicSmp (fig8SmIface ℓ Pt)).cod g).denote → Prop :=
  fun g x y => Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.fig8ChalAnsA_at (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w 0 capTag
    capNat (.inr (.inr g)) x y

/-- **Bridge at `fig8ChalAnsA_opCap`**: guarded supports of lifted `fig8SmIface` session comps lie
in `SuppCA sessTblL (F8Qa …)`. -/
theorem gsupp_liftSessReC_sub_suppCA_f8 (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (capOp : SessionPrim.SessOp → ℕ)
    (capTag : SMTag → ℕ) (capNat : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (fig8SmIface ℓ Pt))
      Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0))
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w capOp capTag capNat)
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 c) ρ)) :
    SuppCA (sessTblL ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam)
      (F8Qa C K Dh encPt encT decT lam w capTag capNat) c ρ v :=
  gsupp_liftSessReC_sub_suppCA C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
    (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat) c ρ hv

end F8

section DF

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

/-- Challenger-answer constraint for `fig8SmIfaceDF`: the per-tag `dfChalAnsA_at` guard at the
challenger tag `.inr (.inr g)`. -/
@[expose] def DFQa (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (capTag : SMTagDF → ℕ) (capNat : ℕ) :
    (g : (withAtomicSmp (fig8SmIfaceDF ℓ Pt)).Tag) →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).dom g).denote →
      ((withAtomicSmp (fig8SmIfaceDF ℓ Pt)).cod g).denote → Prop :=
  fun g x y => Computational.Proofs.WordRAM.Session.OuterDFChalAt.dfChalAnsA_at (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w 0 capTag
    capNat (.inr (.inr g)) x y

/-- **Bridge at `dfChalAnsA_opCap`**: guarded supports of lifted `fig8SmIfaceDF` session comps lie
in `SuppCA sessTblL (DFQa …)`. -/
theorem gsupp_liftSessReC_sub_suppCA_df (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (capOp : SessionPrim.SessOp → ℕ)
    (capTag : SMTagDF → ℕ) (capNat : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIfaceDF ℓ Pt))
        (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0))
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w capOp capTag capNat)
      (wireEval (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 c) ρ)) :
    SuppCA (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
      (DFQa C K Dh encPt encT decT lam w capTag capNat) c ρ v :=
  gsupp_liftSessReC_sub_suppCA C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
    (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w capOp capTag capNat) c ρ hv

end DF

end Computational.Proofs.WordRAM.Session.F8ChalNatInvChal
