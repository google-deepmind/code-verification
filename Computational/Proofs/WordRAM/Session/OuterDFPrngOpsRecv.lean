/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaOpMacro appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFPrngOps  -- proof-setup: allow-public-import PrimQueryBnd, FitsBytesHead, and optBytesLen appear in exported signatures

/-!
# Lifted `SessOK` Certificate for `fsRecvExpr` (`OuterDFPrngOpsRecv`)

**Not trusted.** Completes the 16th `CKAOp` macro certificate (`fsRecvExpr_ok` for `.fsReceive B`),
game-parametric in `{ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}`,
answer predicate `A`, and site cost model `Wd`, for shared reuse across `#54` (`B_cka`),
`#55` (`B_prng`), `#56` (`B_fs`), `#57` (`B_cka_u`), `#58` (`B_prng_u`), and `#59` (`B_fs_u`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.CBC (Plain)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (B BV256 Env Expr IdKey Iface PlainT Ty Var atomicFig8Ops atomicSessionOps
  atomicSig fig8HdrT fsRecvStT lctT lpubT wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (aeadDecExpr appAux chainGenExpr fsRecvExpr
  lPubOfExpr unitsPowExpr)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeOfChal_cap)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReE_caseOpt liftReE_ite_notQFree
  liftReE_letE liftReE_none liftReE_of_qFree liftReE_take)
open Computational.Proofs.WordRAM.Session.OuterDFPrngOps (FitsBytesHead PrimQueryBnd aeadDecExpr_ok chainGenExpr_ok fits_const_le fits_mono fsRecv_n_slope_exact lPubOfExpr_ok liftReE_appAux liftReE_foldrB_notQFree_len liftReE_proj optBytesLen unitsPowExpr_ok)

local notation:25 h:25 " <~ " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 => (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)


section FsRecvMacro

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "lRE" => liftReE C K Dh encPt encT decT lam

private theorem filtSk_foldr_ok {t : Type} (l : List (ℕ × t)) (idx : ℕ) :
    let out := l.foldr (fun p acc => if p.1 == idx then acc else p :: acc) []
    out.length ≤ l.length ∧ ∀ p ∈ out, p ∈ l := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons]
    split_ifs with h
    · exact ⟨ih.1.trans (Nat.le_succ _), fun p hp => List.mem_cons_of_mem a (ih.2 p hp)⟩
    · refine ⟨by simp only [List.length_cons]; omega, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih.2 p hp)

set_option maxHeartbeats 600000 in
/-- **`fsRecvExpr B0 B` (CKAOp `.fsReceive B`)**:
- Zero double counting via `lPubOfExpr_ok` + `aeadDecExpr_ok` (`signalMsgParse_eval_sum_le`).
- `skipFold1` uses **25,000 + 1 = 25,001** `chainGenExpr` calls (**50,002** `.hmacSha256Op 1`
  queries at sharp `149 * cap`, NOT `3002 * cap`!).
- Exact output invariants for every `some (rs', (idx', (pub, m)))`:
  `rs'.2.1 < 2 ^ 60`, `∀ p ∈ rs'.2.2, p.1 < 2 ^ 60`,
  `rs'.2.2.length ≤ min B0 rs.2.2.length + maxForwardJumps`, `idx' ≤ B`, `idx' < 2 ^ 60`, and
  `pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8`. -/
theorem fsRecvExpr_ok (hw : 64 ≤ w) (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (B0 B serB : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B)
    {P : Env [.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] → Prop}
    (hser : ∀ ρ, P ρ → (envHd ρ).2.2.2.1.1.length ≤ serB) (hidx : ∀ ρ, P ρ → (envHd ρ).2.2.1 < 2 ^ 60)
    (hlast : ∀ ρ, P ρ → (envHd ρ).1.2.1 < 2 ^ 60) (hsk : ∀ ρ, P ρ → ∀ p ∈ (envHd ρ).1.2.2, p.1 < 2 ^ 60)
    (hHead : FitsBytesHead w ℓ (2 * serB + 80)) : SessOK w (aEnc ℓ Pt) A Wd P
      (lRE I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B))
      (fun ρ y => match y with
        | none => True
        | some (rs', (idx', (pub, _))) =>
            rs'.2.1 < 2 ^ 60 ∧
            (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
            rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
            idx' ≤ B ∧
            idx' < 2 ^ 60 ∧
            pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8)
      (2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
        (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
        25001 * (2 * qb.qHmac1 + 20000) +
        qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000) := by
  have hHeadSer : FitsBytesHead w ℓ serB := by
    unfold FitsBytesHead at hHead ⊢
    exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  have hHeadDec : FitsBytesHead w ℓ (2 * max serB (serB + 8) + 64) := by
    unfold FitsBytesHead at hHead ⊢
    exact fits_mono (Nat.mul_le_mul_left (16 * w) (by omega)) hHead
  have hlpub := lPubOfExpr_ok hw qb
    (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P (.snd (.snd (.snd (.var .zero)))) rfl
      (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork]))
    (serB := serB)
    (fun ρ c hp hc => by
      have heq : c = (envHd ρ).2.2.2 := by rcases ρ with _ | ⟨_, _⟩; exact hc
      rw [heq]; exact hser ρ hp) hHeadSer
  let inT : Ty (atomicSig ℓ Pt) := .prod fsRecvStT (.prod fig8HdrT lctT)
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [lpubT, inT, .prod IdKey IdKey]
  let P₁ : Env Γ₁ → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (envHd ρ₁).2.1.length + optBytesLen (envHd ρ₁).2.2.2 ≤ serB + 8
  have hfound : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
          (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))))
      (fun _ _ => True) 0 :=
    liftReE_of_qFree (hw0 := hw0)
      (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
        (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero)))))))) rfl
      (fun _ _ _ => ⟨fits_mono (Nat.le_add_right _ _) hB0, trivial, fun _ _ => ⟨trivial, trivial⟩⟩)
      (fun _ _ _ => trivial)
      (fun _ _ _ => by
        dsimp only [exprWork, Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
        simp [List.map_const'])
  let Qrs : Env Γ₁ → Option (BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) → Prop :=
    fun ρ₁ o => match o with
      | none => True
      | some (_, rs') =>
          rs'.2.1 < 2 ^ 60 ∧ (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
          rs'.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps
  let someFoundE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (.prod .nat BV256 :: Γ₁) (.opt (.prod BV256 fsRecvStT)) :=
    .some (.pair (.snd (.var .zero)) (.pair (.fst (.fst (.var (.succ (.succ .zero)))))
        (.pair (.fst (.snd (.fst (.var (.succ (.succ .zero))))))
          (.foldrB B0 (.snd (.snd (.fst (.var (.succ (.succ .zero)))))) .nil (.ite (.eqN (.fst (.var .zero))
                (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
              (.var (.succ .zero))
              (.cons (.var .zero) (.var (.succ .zero))))))))
  have hsomeF : SessOK w (aEnc ℓ Pt) A Wd (fun ρs : Env (.prod .nat BV256 :: Γ₁) => P₁ (envTl ρs) ∧ True)
      (lRE I hw0 someFoundE)
      (fun ρs y => Qrs (envTl ρs) y) 0 := by
    refine liftReE_of_qFree (hw0 := hw0) someFoundE rfl
      (fun ρs _ _ => by
        dsimp only [Γ₁, inT] at ρs
        rcases ρs with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨ck, last, sk⟩, hdr, idx, wsc⟩, aux⟩⟩⟩
        refine ⟨trivial, trivial, trivial, fits_mono (Nat.le_add_right _ _) hB0,
          trivial, trivial, ?_⟩
        intro j x hget
        have hget' : (sk.take B0)[j]? = some x := hget
        have hjlt : j < (sk.take B0).length := by
          by_contra h
          have : (sk.take B0)[j]? = none := List.getElem?_eq_none (by omega)
          rw [this] at hget'; cases hget'
        set rest := (sk.take B0).drop (j + 1)
        have hfl := filtSk_foldr_ok rest idx
        have hflLen : (List.foldr (fun (p : ℕ × BitVec 256) acc =>
            if decide (p.1 = idx) then acc else p :: acc) [] rest).length ≤ rest.length := by
          simpa [beq_iff_eq] using hfl.1
        have hrestLen : rest.length + 1 ≤ B0 := by
          have : (sk.take B0).length ≤ B0 := List.length_take_le _ _
          simp only [rest, List.length_drop]; omega
        dsimp only [someFoundE, exprFitsW, ReductionDsl.Expr.eval, Env.get]
        refine ⟨⟨trivial, trivial⟩, ?_⟩
        have hItePos : ∀ {p : Prop} [Decidable p] {a b : Prop}, p → a → (if p then a else b) := fun h ha => by
          rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ha
        have hIteNeg : ∀ {p : Prop} [Decidable p] {a b : Prop}, ¬ p → b → (if p then a else b) := fun h hb => by
          rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact hb
        by_cases hcmp : x.1 = idx
        · exact hItePos (decide_eq_true hcmp) trivial
        · have hcf : ¬ (decide (x.1 = idx) = true) := by simp [hcmp]
          exact hIteNeg hcf ⟨trivial, trivial, fits_mono
            ((Nat.add_le_add_right hflLen 1).trans (hrestLen.trans (Nat.le_add_right _ _))) hB0⟩)
      (fun ρs h _ => by
        dsimp only [Γ₁, inT] at ρs
        rcases ρs with _ | ⟨_, _ | ⟨pub, _ | ⟨⟨⟨ck, last, sk⟩, hdr, idx, wsc⟩, aux⟩⟩⟩
        have hfl := filtSk_foldr_ok (sk.take B0) idx
        have hfl' : (List.foldr (fun (p : ℕ × BitVec 256) acc =>
            if decide (p.1 = idx) then acc else p :: acc) [] (sk.take B0)).length ≤
            (sk.take B0).length ∧
          ∀ p ∈ List.foldr (fun (p : ℕ × BitVec 256) acc =>
            if decide (p.1 = idx) then acc else p :: acc) [] (sk.take B0),
            p ∈ sk.take B0 := by
          simpa [beq_iff_eq] using hfl
        have htl : (sk.take B0).length = min B0 sk.length := by rw [List.length_take]
        dsimp only [Qrs, someFoundE, ReductionDsl.Expr.eval]
        refine ⟨hlast _ h.1.1, fun p hp => hsk _ h.1.1 p (List.mem_of_mem_take (hfl'.2 p hp)), ?_⟩
        change (List.foldr (fun (p : ℕ × BitVec 256) acc =>
          if decide (p.1 = idx) then acc else p :: acc) [] (sk.take B0)).length ≤ _
        exact hfl'.1.trans (by rw [htl]; exact Nat.le_add_right _ _))
      (fun ρs _ _ => by
        have hfz : ∀ (f : (ℕ × BitVec 256) → List (ℕ × BitVec 256) → List (ℕ × BitVec 256))
            (g : (ℕ × BitVec 256) → List (ℕ × BitVec 256) → ℕ)
            (hg : ∀ a b, g a b = 0)
            (l : List (ℕ × BitVec 256)) (z : List (ℕ × BitVec 256)),
            Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX f g l z = 0 := by
          intro f g hg l z; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX, hg, Nat.zero_add, ih]
        dsimp only [Γ₁, inT] at ρs
        rcases ρs with _ | ⟨_, _ | ⟨_, _ | ⟨⟨⟨ck, last, sk⟩, hdr, idx, wsc⟩, aux⟩⟩⟩
        dsimp only [someFoundE, exprWork, ReductionDsl.Expr.eval, Env.get]
        rw [hfz _ _ (fun a _ => by by_cases h : a.1 = idx <;> simp)])
  let cond1E : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ .bool :=
    .and (.lt (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.var (.succ .zero))))))
      (.not (.lt (.nat maxForwardJumps) (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero)))))
          (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))))
  have hcond1 : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 cond1E) (fun ρ₁ b => b = true ↔
        (envHd (envTl ρ₁)).1.2.1 < (envHd (envTl ρ₁)).2.2.1 ∧
          (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1 ≤ maxForwardJumps) 0 := by
    refine liftReE_of_qFree (hw0 := hw0) cond1E rfl
      (fun _ _ _ => ⟨⟨trivial, trivial⟩, fits_mono (Nat.le_add_left _ _) hB0,
        ⟨⟨trivial, trivial⟩, fits_const_le hw (by norm_num)⟩⟩)
      (fun ρ₁ _ _ => by
        dsimp only [Γ₁, inT] at ρ₁; rcases ρ₁ with _ | ⟨_, _ | ⟨⟨⟨_, last, _⟩, _, idx, _⟩, _⟩⟩
        simp only [cond1E, ReductionDsl.Expr.eval, Env.get, envHd, envTl, Bool.and_eq_true,
          Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt])
      (fun _ _ _ => le_rfl)
  let P₁c : Env Γ₁ → Prop := fun ρ₁ =>
    P₁ ρ₁ ∧ (envHd (envTl ρ₁)).1.2.1 < (envHd (envTl ρ₁)).2.2.1 ∧
      (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1 ≤ maxForwardJumps
  let skipStep : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (.unit :: fsRecvStT :: Γ₁) fsRecvStT :=
    .letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var (.succ .zero))))
      (.pair (.fst (.var .zero)) (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
          (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
            (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero))))))))
  let skipFoldE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ fsRecvStT :=
    .foldrB maxForwardJumps
      (.take (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero)))))
        (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1))
        (unitsPowExpr ℓ Pt C Dh encPt encT lam 15))
      (.pair (.fst (.fst (.var (.succ .zero)))) (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
          (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero))))))))
      skipStep
  have hnqSkip : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam skipFoldE) = false := by
    have hstepQ : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam skipStep) = false := rfl
    change (_ && _ && qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam skipStep)) = false
    rw [hstepQ, Bool.and_false]
  let SkipInv : Env Γ₁ → ℕ → (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote → Prop :=
    fun ρ₁ j st =>
      st.2.1 = (envHd (envTl ρ₁)).1.2.1 + j ∧
      st.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + j ∧
      ∀ p ∈ st.2.2, p ∈ (envHd (envTl ρ₁)).1.2.2 ∨ p.1 ≤ (envHd (envTl ρ₁)).1.2.1 + j
  have hskip : SessOK w (aEnc ℓ Pt) A Wd P₁c (lRE I hw0 skipFoldE)
      (fun ρ₁ st =>
        st.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps ∧
        ∀ p ∈ st.2.2, p.1 < 2 ^ 60)
      (maxForwardJumps * (2 * qb.qHmac1 + 20000)) := by
    refine (liftReE_foldrB_notQFree_len maxForwardJumps
      (lenCap := fun (ρ₁ : Env Γ₁) => (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1)
      (ElemOK := fun _ _ => True)
      (Inv := SkipInv)
      hnqSkip
      (fits_mono (Nat.le_add_left _ _) hB0)
      (fun j hj => fits_mono (hj.trans (Nat.le_add_left _ _)) hB0)
      ((liftReE_take (hw0 := hw0) (liftReE_of_qFree (hw0 := hw0) (P := P₁c)
          (Q := fun ρ₁ n => n = (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1)
          (.sub (.sub (.fst (.snd (.snd (.var (.succ .zero)))))
            (.fst (.snd (.fst (.var (.succ .zero)))))) (.nat 1)) rfl
          (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨⟨trivial, trivial⟩, fits_const_le hw (by norm_num)⟩)
          (fun ρ₁ _ _ => by
            dsimp only [Γ₁, inT] at ρ₁; rcases ρ₁ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
          (fun _ _ _ => le_rfl))
        (unitsPowExpr_ok hw 15 (by omega) P₁c)).conseq
        (fun _ h => h)
        (fun ρ₁ v _ hv => by
          rcases hv with ⟨n, l, hn, hl, rfl⟩
          rw [hn]
          exact ⟨by rw [List.length_take]; exact Nat.min_le_left _ _, fun _ _ => trivial⟩)
        le_rfl)
      (liftReE_of_qFree (hw0 := hw0) (.pair (.fst (.fst (.var (.succ .zero))))
          (.pair (.fst (.snd (.fst (.var (.succ .zero)))))
            (.take (.nat B0) (.snd (.snd (.fst (.var (.succ .zero)))))))) rfl
        (fun _ _ _ => ⟨trivial, trivial, fits_mono (Nat.le_add_right _ _) hB0, trivial⟩)
        (fun ρ₁ _ _ => by
          rcases ρ₁ with _ | ⟨_, _ | ⟨⟨⟨ck, last, sk⟩, hdr, idx, wsc⟩, aux⟩⟩
          refine ⟨rfl, ?_, fun p hp => Or.inl (List.mem_of_mem_take hp)⟩
          change (sk.take B0).length ≤ min B0 sk.length + 0
          rw [List.length_take, Nat.add_zero])
        (fun _ _ _ => le_rfl))
      (fun j hj => by
        let Ps : Env (.unit :: fsRecvStT :: Γ₁) → Prop := fun ρ' =>
          P₁c (envTl (envTl ρ')) ∧ True ∧ SkipInv (envTl (envTl ρ')) j (envHd (envTl ρ'))
        have hcg := chainGenExpr_ok hw qb
          (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) Ps (.fst (.var (.succ .zero))) rfl
            (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])
            |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
        let bodyE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
            (.prod BV256 BV256 :: .unit :: fsRecvStT :: Γ₁) fsRecvStT :=
          .pair (.fst (.var .zero))
            (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
              (.cons (.pair (.add (.fst (.snd (.var (.succ (.succ .zero))))) (.nat 1))
                (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero)))))))
        refine (liftReE_letE (hw0 := hw0) (Qb := fun ρ' y => SkipInv (envTl (envTl ρ')) (j + 1) y) hcg
          (liftReE_of_qFree (hw0 := hw0) bodyE rfl
            (fun ρ'' hp _ => by
              rcases ρ'' with _ | ⟨pair, _ | ⟨_, _ | ⟨st, ρ₁⟩⟩⟩
              have hst := hp.1.2.2
              have hlt : (envHd (envTl ρ₁)).1.2.1 < 2 ^ 60 := hlast _ hp.1.1.1.1
              have hjle : j < 25000 := hj
              have hst1 : st.2.1 = (envHd (envTl ρ₁)).1.2.1 + j := hst.1
              have hst2 : st.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + j := hst.2.1
              have hmle : min B0 (envHd (envTl ρ₁)).1.2.2.length ≤ B0 := Nat.min_le_left _ _
              have hmf : maxForwardJumps = 25000 := rfl
              have hpFit : Fits w (st.2.1 + 1) := by
                have hle : st.2.1 + 1 ≤ 2 ^ 60 + 25001 := by
                  rw [hst1]
                  exact Nat.add_le_add_right (Nat.add_le_add (le_of_lt hlt) (le_of_lt hjle)) 1
                exact fits_mono hle (fits_const_le hw (by norm_num))
              have hlenFit : Fits w (st.2.2.length + 1) :=
                fits_mono ((Nat.add_le_add_right hst2 1).trans (by
                    have : min B0 (envHd (envTl ρ₁)).1.2.2.length + j + 1 ≤ B0 + 25000 := by omega
                    rwa [hmf])) hB0
              dsimp only [bodyE, exprFitsW, ReductionDsl.Expr.eval, Env.get]
              exact ⟨trivial, ⟨trivial, fits_const_le hw (by norm_num), hpFit⟩,
                ⟨⟨trivial, fits_const_le hw (by norm_num), hpFit⟩, trivial⟩, trivial, hlenFit⟩)
            (fun ρ'' hp _ => by
              rcases ρ'' with _ | ⟨⟨ck', mk'⟩, _ | ⟨_, _ | ⟨st, ρ₁⟩⟩⟩
              have hst := hp.1.2.2
              have hst1 : st.2.1 = (envHd (envTl ρ₁)).1.2.1 + j := hst.1
              have hst2 : st.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + j := hst.2.1
              refine ⟨by change st.2.1 + 1 = (envHd (envTl ρ₁)).1.2.1 + (j + 1)
                         rw [hst1, Nat.add_assoc],
                by
                  change (List.cons (st.2.1 + 1, mk') st.2.2).length ≤
                    min B0 (envHd (envTl ρ₁)).1.2.2.length + (j + 1)
                  rw [List.length_cons, ← Nat.add_assoc]
                  exact Nat.add_le_add_right hst2 1,
                fun p hp' => ?_⟩
              rcases List.mem_cons.mp hp' with rfl | hp'
              · exact Or.inr (by
                  change st.2.1 + 1 ≤ (envHd (envTl ρ₁)).1.2.1 + (j + 1)
                  rw [hst1, Nat.add_assoc])
              · rcases hst.2.2 p hp' with hm | hb
                · exact Or.inl hm
                · exact Or.inr (hb.trans (Nat.add_le_add_left (Nat.le_succ j) _)))
            (fun _ _ _ => le_rfl))).conseq (fun _ hp => hp) (fun _ _ _ hq => hq) (by
            rw [Nat.zero_add, Nat.add_zero]))).conseq
      (fun _ h => h)
      (fun ρ₁ y hp hy => by
        rcases hy with ⟨n, hnKc, hncap, hinv⟩
        refine ⟨hinv.2.1.trans (Nat.add_le_add_left hnKc _), fun p hpm => ?_⟩
        rcases hinv.2.2 p hpm with hmem | hle
        · exact hsk _ hp.1.1 p hmem
        · have hidxLt : (envHd (envTl ρ₁)).2.2.1 < 2 ^ 60 := hidx _ hp.1.1
          have hlt : (envHd (envTl ρ₁)).1.2.1 < (envHd (envTl ρ₁)).2.2.1 := hp.2.1
          have hnc : n ≤ (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1 := hncap
          have hstep : (envHd (envTl ρ₁)).1.2.1 + n < (envHd (envTl ρ₁)).2.2.1 := by
            have h1 := Nat.add_le_add_left hnc (envHd (envTl ρ₁)).1.2.1
            have h2 : (envHd (envTl ρ₁)).1.2.1 + ((envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1) <
                (envHd (envTl ρ₁)).2.2.1 := by
              have hsub : (envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 ≥ 1 := Nat.sub_pos_of_lt hlt
              have hadd := Nat.add_sub_cancel' (le_of_lt hlt)
              calc (envHd (envTl ρ₁)).1.2.1 + ((envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1 - 1)
                  < (envHd (envTl ρ₁)).1.2.1 +
                    ((envHd (envTl ρ₁)).2.2.1 - (envHd (envTl ρ₁)).1.2.1) :=
                      Nat.add_lt_add_left (Nat.sub_lt hsub Nat.zero_lt_one) _
                _ = (envHd (envTl ρ₁)).2.2.1 := hadd
            exact lt_of_le_of_lt h1 h2
          exact lt_of_le_of_lt hle (hstep.trans hidxLt))
      (by simp only [Nat.zero_add, Nat.add_zero, le_rfl])
  let noneFoundTrueE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₁ (.opt (.prod BV256 fsRecvStT)) :=
    .letE skipFoldE
      (.letE (chainGenExpr ℓ Pt C Dh encPt encT lam (.fst (.var .zero))) (.some (.pair (.snd (.var .zero))
          (.pair (.fst (.var .zero)) (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
              (.snd (.snd (.var (.succ .zero)))))))))
  have hnqIte : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.ite cond1E noneFoundTrueE .none)) = false := by
    have hnf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam noneFoundTrueE) = false := by
      change (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam skipFoldE) && _) = false
      rw [hnqSkip, Bool.false_and]
    change (_ && qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam noneFoundTrueE) && _) = false
    rw [hnf, Bool.and_false, Bool.false_and]
  have hnoneF : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (.ite cond1E noneFoundTrueE .none))
      Qrs (25001 * (2 * qb.qHmac1 + 20000)) :=
    (liftReE_ite_notQFree (hw0 := hw0) (Bbody := 25001 * (2 * qb.qHmac1 + 20000)) hnqIte hcond1
      ((liftReE_letE (hw0 := hw0) (Qb := Qrs) hskip (liftReE_letE (hw0 := hw0) (chainGenExpr_ok hw qb
            (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) _ (.fst (.var .zero)) rfl
              (fun _ _ _ => by simp [exprFitsW]) (fun _ _ => by simp [exprWork])
              |>.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
          (liftReE_of_qFree (hw0 := hw0) (.some (.pair (.snd (.var .zero)) (.pair (.fst (.var .zero))
                (.pair (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))
                  (.snd (.snd (.var (.succ .zero)))))))) rfl
            (fun _ _ _ => by simp only [exprFitsW, and_self])
            (fun ρ2 hp _ => by
              rcases ρ2 with _ | ⟨pair, _ | ⟨st, _ | ⟨pub, _ | ⟨inV, aux⟩⟩⟩⟩
              dsimp only [Qrs, ReductionDsl.Expr.eval, Env.get, envHd, envTl]
              exact ⟨hidx (.cons inV aux) hp.1.1.1.1, hp.1.2.2, hp.1.2.1⟩)
            (fun _ _ _ => by simp [exprWork]))))
        |>.conseq (fun _ h => ⟨h.1, h.2.mp rfl⟩) (fun _ _ _ h => h)
        (Nat.le_of_eq (by
          change maxForwardJumps * (2 * qb.qHmac1 + 20000) + (0 + (2 * qb.qHmac1 + 20000) + 0) =
            25001 * (2 * qb.qHmac1 + 20000)
          dsimp only [maxForwardJumps]; ring)))
      ((liftReE_none (hw0 := hw0) (fun ρ₁ => P₁ ρ₁ ∧ _)).conseq
        (fun _ h => h) (fun ρ₁ _ _ hy => by rw [hy]; trivial)
        (Nat.zero_le _))) <~ (by omega)
  let Bdec := 1377 * (ℓ / 32) + 1377 * (6 * (serB / 32)) + 1377 * ((serB + 8) / w) +
    (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
    qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 400000
  let PfDec : Env ([.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT),
      .prod IdKey IdKey] : List (Ty (atomicSig ℓ Pt))) → Prop :=
    fun ρ => (envHd ρ).2.1.1.1 < 2 ^ 60 ∧ (envHd ρ).2.2.1.1.length ≤ serB ∧
      (envHd ρ).2.1.2.2.1.length ≤ serB + 8 ∧ optBytesLen (envHd ρ).2.1.2.2.2.2 ≤ serB + 8
  have hdec := aeadDecExpr_ok (A := A) hw qb (P := PfDec) (serB := serB) (pubB := serB + 8)
    (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2) hHeadDec
  let Γ₂ := (.prod BV256 fsRecvStT) :: Γ₁
  let P₂ : Env Γ₂ → Prop := fun ρ₂ => P₁ (envTl ρ₂) ∧
    (envHd ρ₂).2.2.1 < 2 ^ 60 ∧ (∀ p ∈ (envHd ρ₂).2.2.2, p.1 < 2 ^ 60) ∧
    (envHd ρ₂).2.2.2.length ≤ min B0 (envHd (envTl (envTl ρ₂))).1.2.2.length + maxForwardJumps
  let Qout : Env ([.prod fsRecvStT (.prod fig8HdrT lctT), .prod IdKey IdKey] : List (Ty (atomicSig ℓ Pt))) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ ×
        ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ))) → Prop :=
    fun ρ y => match y with
      | none => True
      | some (rs', (idx', (pub, _))) =>
          rs'.2.1 < 2 ^ 60 ∧ (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) ∧
          rs'.2.2.length ≤ min B0 (envHd ρ).1.2.2.length + maxForwardJumps ∧
          idx' ≤ B ∧ idx' < 2 ^ 60 ∧ pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8
  let decArgE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ₂
      (.prod BV256 (.prod (.prod (.prod .nat fig8HdrT) lpubT) wireSaltCtT)) :=
    .pair (.fst (.var .zero))
      (.pair (.pair (.pair (.fst (.snd (.snd (.var (.succ (.succ .zero))))))
          (.fst (.snd (.var (.succ (.succ .zero))))))
        (.var (.succ .zero)))
        (.snd (.snd (.snd (.var (.succ (.succ .zero)))))))
  let harg := liftReE_appAux (hw0 := hw0) (Pf := PfDec) (.succ (.succ (.succ .zero)))
    (liftReE_proj (A := A) (Wd := Wd) (hw0 := hw0) P₂ decArgE rfl
      (fun _ _ _ => by dsimp only [decArgE, exprFitsW]; exact ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩)
      (fun _ _ => by dsimp only [decArgE, exprWork]))
    (fun ρ₂ x hp hx => by
      subst hx
      dsimp only [Γ₂, Γ₁, inT] at ρ₂
      rcases ρ₂ with _ | ⟨_, _ | ⟨pub, _ | ⟨inV, aux⟩⟩⟩
      have hpubL : pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8 := hp.1.2
      exact ⟨hidx (.cons inV aux) hp.1.1, hser (.cons inV aux) hp.1.1, by change pub.2.1.length ≤ serB + 8; omega,
        by change optBytesLen pub.2.2.2 ≤ serB + 8; omega⟩)
    hdec
  let outSomeE : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (PlainT :: Γ₂)
      (.opt (.prod fsRecvStT (.prod .nat (.prod lpubT PlainT)))) :=
    .some (.pair (.snd (.var (.succ .zero)))
      (.pair (.ite (.lt (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
          (.fst (.snd (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat B))
        (.pair (.var (.succ (.succ .zero))) (.var .zero))))
  have hstep2 : SessOK w (aEnc ℓ Pt) A Wd P₂ (lRE I hw0 (.caseOpt
          (appAux ℓ Pt C Dh encPt encT lam (aeadDecExpr ℓ Pt C Dh encPt encT lam)
            decArgE (.succ (.succ (.succ .zero))))
          .none outSomeE))
      (fun ρ₂ y => Qout (envTl (envTl ρ₂)) y) Bdec :=
    (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ _ => True) (Q := fun ρ₂ y => Qout (envTl (envTl ρ₂)) y) (Bbody := 0)
      harg (fun _ _ _ _ => trivial)
      ((liftReE_none (hw0 := hw0) _).conseq (fun _ h => h) (fun _ y _ hy => by rw [hy]; trivial) le_rfl)
      (liftReE_of_qFree (hw0 := hw0) outSomeE rfl
        (fun ρ3 _ _ => by
          dsimp only [Γ₂, Γ₁, inT] at ρ3
          rcases ρ3 with _ | ⟨m, _ | ⟨⟨mk, rs'⟩, _ | ⟨pub, _ | ⟨inV, aux⟩⟩⟩⟩
          dsimp only [outSomeE, exprFitsW, ReductionDsl.Expr.eval, Env.get]
          refine ⟨trivial, ⟨⟨trivial, hB⟩, ?_⟩, trivial, trivial⟩
          by_cases hlt : inV.2.2.1 < B
          · simp [hlt]
          · simp [hlt, hB])
        (fun ρ3 hp _ => by
          dsimp only [Γ₂, Γ₁, inT] at ρ3
          rcases ρ3 with _ | ⟨m, _ | ⟨⟨mk, rs'⟩, _ | ⟨pub, _ | ⟨inV, aux⟩⟩⟩⟩
          have hidx0 : inV.2.2.1 < 2 ^ 60 := hidx (.cons inV aux) hp.1.1.1
          dsimp only [Qout, outSomeE, ReductionDsl.Expr.eval, Env.get, envHd, envTl]
          refine ⟨hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2, ?_, ?_, hp.1.1.2⟩
          · change (if decide (inV.2.2.1 < B) then inV.2.2.1 else B) ≤ B
            by_cases hlt : inV.2.2.1 < B <;> simp [hlt, Nat.le_of_lt]
          · change (if decide (inV.2.2.1 < B) then inV.2.2.1 else B) < 2 ^ 60
            by_cases hlt : inV.2.2.1 < B
            · simp only [hlt, decide_true, ↓reduceIte]
              exact hidx0
            · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact lt_of_le_of_lt (Nat.le_of_not_lt hlt) hidx0)
        (fun _ _ _ => by
          dsimp only [outSomeE, exprWork]
          omega))) <~ (by rw [Nat.zero_add, Nat.add_zero])
  have hstep1 : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (.caseOpt
          (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
            (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
          (.ite cond1E noneFoundTrueE .none)
          someFoundE))
      Qrs (25001 * (2 * qb.qHmac1 + 20000)) :=
    (liftReE_caseOpt (hw0 := hw0) (Qa := fun _ _ => True) (Q := Qrs) (Bbody := 25001 * (2 * qb.qHmac1 + 20000))
      hfound (fun _ _ _ _ => trivial)
      (hnoneF.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hsomeF <~ (Nat.zero_le _))) <~ (by rw [Nat.zero_add])
  have hmid : SessOK w (aEnc ℓ Pt) A Wd P₁ (lRE I hw0 (.caseOpt (.caseOpt
            (.findB B0 (.snd (.snd (.fst (.var (.succ .zero)))))
              (.eqN (.fst (.var .zero)) (.fst (.snd (.snd (.var (.succ (.succ .zero))))))))
            (.ite cond1E noneFoundTrueE .none)
            someFoundE)
          .none
          (.caseOpt (appAux ℓ Pt C Dh encPt encT lam (aeadDecExpr ℓ Pt C Dh encPt encT lam)
              decArgE (.succ (.succ (.succ .zero))))
            .none outSomeE)))
      (fun ρ₁ y => Qout (envTl ρ₁) y)
      (25001 * (2 * qb.qHmac1 + 20000) + Bdec) :=
    liftReE_caseOpt (hw0 := hw0)
      (Qa := fun (ρ₁ : Env Γ₁) (p : BitVec 256 × (fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote) =>
        p.2.2.1 < 2 ^ 60 ∧ (∀ q ∈ p.2.2.2, q.1 < 2 ^ 60) ∧
        p.2.2.2.length ≤ min B0 (envHd (envTl ρ₁)).1.2.2.length + maxForwardJumps)
      (Q := fun ρ₁ y => Qout (envTl ρ₁) y)
      (Bbody := Bdec)
      hstep1 (fun _ _ _ h => h)
      ((liftReE_none (hw0 := hw0) (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
        (fun _ h => h) (fun _ y _ hy => by rw [hy]; trivial) (Nat.zero_le _))
      hstep2
  unfold fsRecvExpr
  refine (liftReE_caseOpt (hw0 := hw0)
    (Qa := fun _ (pub : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) =>
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8)
    (Q := Qout)
    (Bbody := 25001 * (2 * qb.qHmac1 + 20000) + Bdec)
    hlpub (fun _ _ _ h => h)
    ((liftReE_none (hw0 := hw0) (t := .prod fsRecvStT (.prod .nat (.prod lpubT PlainT))) _).conseq
      (fun _ h => h) (fun _ y _ hy => by rw [hy]; trivial) (Nat.zero_le _))
    hmid).conseq (fun _ h => h) (fun _ _ _ h => h) (by
      have hsub : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) = 1377 * (ℓ / 32) + 1377 * (4 * (serB / 32)) +
            (1377 * (ℓ / 32) + 1377 * (6 * (serB / 32))) := by ring
      dsimp only [Bdec]
      set a1 := 1377 * ((serB + 8) / w)
      set a2 := (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8)
      set a3 := 25001 * (2 * qb.qHmac1 + 20000)
      set a4 := max 160000 qb.qPtEnc
      omega)

/-- Direct `CkaOpCerts.fsReceive` (`FsRecvPre`/`FsRecvPost` at `.fsReceive B`) wrapper over
`fsRecvExpr_ok`, game-parametric in `{ιW} {W} {I}` (specialize `I := ckaTargetIface ℓ Pt` or
`prngTargetIface ℓ Pt` or `fsTargetIface ℓ Pt`). -/
theorem ckaOpMacro_fsReceive_ok (hw : 64 ≤ w) (idOf : Party → IdentityKey)
    (qb : PrimQueryBnd C K Dh encPt encT decT lam I hw0 Wd) (B0 B serB BfsRecv : ℕ)
    (hB0 : Fits w (B0 + maxForwardJumps)) (hB : Fits w B) (hHead : FitsBytesHead w ℓ (2 * serB + 80))
    {FsRecvPre : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote ×
      (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) → Prop}
    {FsRecvPost : ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × (ℕ × Option Pt) × (lctT (ℓ := ℓ) (Pt := Pt)).denote) →
      Option ((fsRecvStT (ℓ := ℓ) (Pt := Pt)).denote × ℕ × ((lpubT (ℓ := ℓ) (Pt := Pt)).denote × Plain ℓ)) → Prop}
    (hPre : ∀ x, FsRecvPre x → x.2.2.2.1.1.length ≤ serB ∧ x.2.2.1 < 2 ^ 60 ∧ x.1.2.1 < 2 ^ 60 ∧
        ∀ p ∈ x.1.2.2, p.1 < 2 ^ 60)
    (hPost : ∀ x rs' idx' pub m, FsRecvPre x → rs'.2.1 < 2 ^ 60 → (∀ p ∈ rs'.2.2, p.1 < 2 ^ 60) →
      rs'.2.2.length ≤ min B0 x.1.2.2.length + maxForwardJumps →
      idx' ≤ B → idx' < 2 ^ 60 →
      pub.2.1.length + optBytesLen pub.2.2.2 ≤ serB + 8 →
      FsRecvPost x (some (rs', (idx', (pub, m)))))
    (hNone : ∀ x, FsRecvPre x → FsRecvPost x none)
    (hBnd : 2 * (1377 * (ℓ / 32)) + 1377 * (10 * (serB / 32)) + 1377 * ((serB + 8) / w) +
      (qb.qMacSlope + max qb.qMacSlope qb.qAesDecSlope) * (serB + 8) +
      25001 * (2 * qb.qHmac1 + 20000) +
      qb.qDerive + max 160000 qb.qPtEnc + qb.qMacBase + qb.qAesDecBase + 510000 ≤ BfsRecv) :
    SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
      (lRE I hw0 (ckaOpMacro ℓ Pt C Dh encPt encT idOf lam B0 (.fsReceive B)))
      (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv := by
  change SessOK w (aEnc ℓ Pt) A Wd (fun ρ => FsRecvPre (envHd ρ) ∧ envHd (envTl ρ) = (idOf .A, idOf .B))
    (lRE I hw0 (fsRecvExpr ℓ Pt C Dh encPt encT lam B0 B)) (fun ρ y => FsRecvPost (envHd ρ) y) BfsRecv
  refine (fsRecvExpr_ok hw qb B0 B serB hB0 hB (fun ρ h => (hPre (envHd ρ) h.1).1)
    (fun ρ h => (hPre (envHd ρ) h.1).2.1) (fun ρ h => (hPre (envHd ρ) h.1).2.2.1)
    (fun ρ h => (hPre (envHd ρ) h.1).2.2.2) hHead).conseq (fun _ h => h) ?_ hBnd
  intro ρ y hp hy
  cases y with
  | none => exact hNone (envHd ρ) hp.1
  | some val =>
    rcases val with ⟨rs', idx', pub, m⟩
    exact hPost (envHd ρ) rs' idx' pub m hp.1 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1 hy.2.2.2.2.2

end FsRecvMacro

/-! ## Regime A (`w = 64, n = 2 ^ 20`) and Regime B (`w = 192, n = 2 ^ 130`) instantiations -/

section RegimeWitnesses

variable {ℓ cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

end RegimeWitnesses

end Computational.Proofs.WordRAM.Session.OuterDFPrngOpsRecv
