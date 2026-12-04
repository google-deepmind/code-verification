/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.QueriesInTac

/-!
# Tight `×58` per-input cost bound for `canonAuTruncC` on the gdh handle (`AuthGdhTrunc58`)

Untrusted, proofs only. `CanonAuFuelsT.canonAuKiTruncC_costAtS_le` bounds `canonAuTruncC` by
`×310`; the `310` comes only from `FirstMsgPTag` queries issued at widths far below the canonical
ones (tiny `spqrInitRecv`/`aeadDec`/`deriveMsgKeys` widths). The gdh handle `a1g2KindHandleH`
issues its `FirstMsgPTag` queries only at (near-)canonical widths, so every query it issues is
`≤ 58 ×` its nominal cost after `canonAuTruncQuery tightWidths`. Hence

  `costAtS (canonAuTruncC tightWidths a1g2KindHandleH) ρ ≤ 58 * costAtS a1g2KindHandleH ρ`

uniformly across all kinds (`35 * 58 = 2030`). Proof-side only: no Spec / TCB / fuel-RHS change.
-/

public section

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58

open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Ty atomicPureOps bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag pqAuthSigAndDdhIface sigAndDdhOracle)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange PBT
  canonAuthPTagQuery tightWidths widenAeadDom widenDmkDom widenSpqrRecvDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (TightAuthSigDdhTag a1g2H_tight)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (cost_canonKiTruncQuery_ki)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (cost_widenPBE_le_succ
  mapQueryComp_costAtS_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery pureEval?_canonAuTruncQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy)

/-! ## 1. Extra width restriction on gdh `FirstMsgPTag`s -/

/-- Extra (beyond `TightAuthSigDdhTag`) width restriction: `spqrInitRecv _ c` has `c = 8192`, and
`aeadDec a c _` has `a = 8318 ∧ c = 8192`. All other tags are unrestricted. -/
@[expose] def gdh58ExtraB : pqAuthSigAndDdhIface.Tag → Bool
  | .inl (.inr (.spqrInitRecv _ c)) => decide (c.val = 8192)
  | .inl (.inr (.aeadDec a c _)) => decide (a.val = 8318 ∧ c.val = 8192)
  | _ => true

/-- `Gdh58Tag g`: `g` tight **and** satisfies `gdh58ExtraB`. -/
@[expose] def Gdh58Tag (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  TightAuthSigDdhTag g ∧ gdh58ExtraB g = true

theorem queriesIn_and {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {P Q : I.Tag → Prop}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (hp : QueriesIn P c) (hq : QueriesIn Q c) : QueriesIn (fun g => P g ∧ Q g) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact ⟨hp, hq⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 hp.1 hq.1, ih2 hp.2 hq.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hp hq

private theorem a1g2H_handle_extra (S : Setup) (b : QueryBudget) :
    QueriesIn (fun g => gdh58ExtraB g = true) (a1g2KindHandleH S b) := by
  qin_tight

theorem a1g2H_handle_gdh58 (S : Setup) (b : QueryBudget) :
    QueriesIn Gdh58Tag (a1g2KindHandleH S b) :=
  queriesIn_and (a1g2H_tight S b).handle (a1g2H_handle_extra S b)

/-! ## 2. Per-query `×58` bound -/

private theorem cost_canonAuthPTagQuery_fm58 {ι : Type} {T : _root_.OracleSpec ι}
    {I : _root_.ReductionDsl.Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : FirstMsgPTag) (ht : AuthPTagInRange tightWidths (.inr t))
    (hx : gdh58ExtraB (.inl (.inr t)) = true) (e : Expr pqAtomicOps Γ (AuthPTag.dom (.inr t))) :
    (canonAuthPTagQuery tightWidths inj (.inr t) e).cost ≤ 58 * (e.cost + AuthPTag.qCost (.inr t)) := by
  have hTW :
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  cases t with
  | rootCreateChain | chainKdfSeed | chainKdfNext =>
      simp only [canonAuthPTagQuery, hinj]
      exact Nat.le_mul_of_pos_left _ (by decide)
  | deriveMsgKeys s =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      dsimp only [canonAuthPTagQuery]; rw [hinj]
      by_cases h : s = tightWidths.dmk
      · subst h; simp only [widenDmkDom, ↓reduceDIte]; omega
      · have hw := cost_widenPBE_le_succ ht (.var .zero :
          Expr pqAtomicOps (PBT s :: (.prod (PBT 32) (.opt (PBT s))) :: Γ) (PBT s))
        have hs1 : 1 ≤ s.val := s.pos
        simp only [widenDmkDom, h, ↓reduceDIte, Expr.cost, AuthPTag.qCost,
          FirstMsgPTag.qCost] at hw ⊢
        omega
  | spqrInitSend p c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      by_cases h : p = tightWidths.spqrP ∧ c = tightWidths.spqrC
      · obtain ⟨rfl, rfl⟩ := h
        simp only [canonAuthPTagQuery, and_self, ↓reduceDIte, hinj]; omega
      · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
             (.opt (.prod (PBT tightWidths.spqrP)
               (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
            (PBT tightWidths.spqrP))
        have h2 := cost_widenPBE_le_succ ht.2 (.snd (.snd (.var .zero)) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC))) ::
             (.opt (.prod (PBT tightWidths.spqrP)
               (.prod (.opt (PBT 32)) (PBT tightWidths.spqrC)))) :: Γ)
            (PBT tightWidths.spqrC))
        simp only [canonAuthPTagQuery, h, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 h2 ⊢
        omega
  | spqrInitRecv p c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hc8 : c.val = 8192 := by simpa [gdh58ExtraB] using hx
      have hd : (widenSpqrRecvDom c tightWidths.spqrRecvC e).cost ≤ e.cost + 8210 := by
        by_cases h : c = tightWidths.spqrRecvC
        · subst h; simp only [widenSpqrRecvDom, ↓reduceDIte]; omega
        · have hw := cost_widenPBE_le_succ ht.2 (.snd (.var .zero) :
            Expr pqAtomicOps ((.prod (PBT 32) (PBT c)) :: Γ) (PBT c))
          simp only [widenSpqrRecvDom, h, ↓reduceDIte, Expr.cost] at hw ⊢; omega
      by_cases hp : p = tightWidths.spqrP
      · subst hp
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.var .zero) :
          Expr pqAtomicOps
            ((.prod (PBT tightWidths.spqrP) (.opt (PBT 32))) ::
             (.opt (.prod (PBT tightWidths.spqrP) (.opt (PBT 32)))) :: Γ)
            (PBT tightWidths.spqrP))
        simp only [canonAuthPTagQuery, hp, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega
  | aeadEnc a m c =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have ha1 : 1 ≤ a.val := a.pos
      have hm1 : 1 ≤ m.val := m.pos
      have hd : (widenAeadDom a m tightWidths.encA tightWidths.encM e).cost ≤
          e.cost + 12440 := by
        by_cases h : a = tightWidths.encA ∧ m = tightWidths.encM
        · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT a))
          have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT m))) :: Γ) (PBT m))
          simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
      by_cases hc : c = tightWidths.encC
      · subst hc
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
          Expr pqAtomicOps (PBT tightWidths.encC :: Γ) (PBT tightWidths.encC))
        simp only [canonAuthPTagQuery, hc, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega
  | aeadDec a c m =>
      dsimp only [AuthPTagInRange] at ht
      dsimp only [AuthPTag.dom, FirstMsgPTag.dom] at e
      have hac : a.val = 8318 ∧ c.val = 8192 := by simpa [gdh58ExtraB] using hx
      have hd : (widenAeadDom a c tightWidths.decA tightWidths.decC e).cost ≤
          e.cost + 16540 := by
        by_cases h : a = tightWidths.decA ∧ c = tightWidths.decC
        · obtain ⟨rfl, rfl⟩ := h; simp only [widenAeadDom, and_self, ↓reduceDIte]; omega
        · have h1 := cost_widenPBE_le_succ ht.1 (.fst (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT a))
          have h2 := cost_widenPBE_le_succ ht.2.1 (.snd (.snd (.var .zero)) :
            Expr pqAtomicOps
              ((.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT c))) :: Γ) (PBT c))
          simp only [widenAeadDom, h, ↓reduceDIte, Expr.cost] at h1 h2 ⊢; omega
      by_cases hm : m = tightWidths.decM
      · subst hm
        simp only [canonAuthPTagQuery, ↓reduceDIte, hinj, AuthPTag.qCost, FirstMsgPTag.qCost]
        omega
      · have h1 := cost_widenPBE_le_succ ht.2.2 (.var .zero :
          Expr pqAtomicOps (PBT tightWidths.decM :: (.opt (PBT tightWidths.decM)) :: Γ)
            (PBT tightWidths.decM))
        simp only [canonAuthPTagQuery, hm, ↓reduceDIte, Comp.cost, hinj, Expr.cost,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h1 ⊢
        omega

/-- **Per-query `×58`** for `canonAuTruncQuery tightWidths` on every `Gdh58Tag`. -/
theorem cost_canonAuTruncQuery_gdh58 {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : Gdh58Tag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 58 * (Comp.query g e).cost := by
  have hR : AuthSigDdhTagInRange tightWidths g := TightAuthSigDdhTag.inRange hg.1
  have hb32 : bits 32 = 6 := by decide
  have hcLen : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  rcases g with (t | t) | (m | u)
  · have hki := cost_canonKiTruncQuery_ki (Sum.inl (Sum.inl t)) hR e
    cases t with
    | isCanonical =>
      have hq1 : AuthPTag.qCost (Sum.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, atomicPureOps]
      rw [hq1, hb32]
      omega
    | _ => exact hki
  · exact cost_canonAuthPTagQuery_fm58
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ => rfl) t hR hg.2 e
  · exact cost_canonKiTruncQuery_ki (Sum.inr (Sum.inl m)) hR e
  · cases u
    have hq2 : sigAndDdhOracle.qCost (Sum.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      pqAtomicOps, atomicPureOps]
    rw [hq2, hb32]
    omega

/-! ## 3. Per-input `costAtS` `×58` for `canonAuTruncC` on the gdh handle -/

theorem canonAuTruncC_costAtS_le58 {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) (hc : QueriesIn Gdh58Tag c) (ρ : Env Γ) :
    costAtS (canonAuTruncC tightWidths c) ρ ≤ 58 * costAtS c ρ :=
  mapQueryComp_costAtS_le_mul (K := 58) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonAuTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonAuTruncQuery_gdh58 g hg e) c hc ρ

/-- **gdh handle `×58`** (all kinds): `costAtS (canonAuTruncC tightWidths a1g2KindHandleH) ρ ≤
58 * costAtS a1g2KindHandleH ρ`. -/
theorem canonAuTruncC_a1g2H_costAtS_le58 (S : Setup) (b : QueryBudget)
    (ρ : Env [a1g2ShadowStTy, authQueryAtomicTy]) :
    costAtS (canonAuTruncC tightWidths (a1g2KindHandleH S b)) ρ ≤
      58 * costAtS (a1g2KindHandleH S b) ρ :=
  canonAuTruncC_costAtS_le58 _ (a1g2H_handle_gdh58 S b) ρ

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhTrunc58
