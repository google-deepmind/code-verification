/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`liftDrC`, `drOO`, `drIe`, `drHooks` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem
-- proof-setup: allow-public-import (`spqrSendComp` in exported signatures)
public import Computational.Proofs.E2E.Dsl.SpqrSimSend
-- proof-setup: allow-public-import (`drSendC` in exported signatures)
public import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
-- proof-setup: allow-public-import (`compKindAnsPred`, `hwPos` via `KESuppNF.tabledOp_ans` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-! # Semantic (support) facts for the DR send (`HaltedKindDrSendSem`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.E2E.Costed (e2eSig BV256 BV512 IdKey PlainT GhostStT U32 E2ECryptoOp)
open _root_.ReductionDsl (Env Expr Comp Ty atomicE2EOps atomicSig B drSenderChainT ghostJoinEval
  ghostPartsT ghostSplitEval)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrSendComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO drIe drHooks liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KSuppNF.caseOpt
  KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp
  liftPureAtomicExpr liftPureAtomicOp mkPureOp isPure_liftE2E pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr_eval)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostSnapWFW_sat_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC drSendPreE drSendPostE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpMk gpIsB gpVer gpLocId gpRemId gpRk
  gpPrevCtr gpPend gpEp gpCEps gpRcs gpSc sessionVersionEffE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open _root_.CryptoGames.SM (sendsInE)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (ghostSnapWFW_join_send
  bytes_len_le_of_sat wire_len_le_of_msgEncodeCap)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

omit [BitCodec Pt] in
private theorem eval_liftE2EExpr_inl {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (drOO ℓ MP) Γ t) (hp : ExprOps IsInlE2EOp e) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) e).eval ρ = (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ := by
  rw [← pureifyExpr_eval _ (isPure_liftE2E e hp), pureifyExpr_liftE2EExpr e hp]

private theorem kT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem spqrSend_pq {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32) BV512)) :
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (spqrSendComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → v.1.length ≤ 352000) := by
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ _ hv => nomatch hv)) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => ?_)
    cases hv
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ _ hv => nomatch hv)) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ _ hv => nomatch hv)) ?_
  refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ _ hv => ?_)
  cases hv
  rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0, Expr.v2, Expr.v5])]
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
  exact List.length_take_le (32 * 11000) _

private theorem drSendPost_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ GhostStT) (mE : Expr (drOO ℓ MP) Γ PlainT)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (drOO ℓ MP) Γ IdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt)
        (.pair (.pair gE mE) (.pair partsE (.pair scE (.pair remIdE pqOutE))))) = true)
    (h : ∀ ρ, P ρ →
      GhostSnapWFW k ((liftE2EExpr (Pt := Pt) gE).eval ρ) ∧
      ghostSplitEval (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) gE).eval ρ) =
        (liftE2EExpr (Pt := Pt) partsE).eval ρ ∧
      ((liftE2EExpr (Pt := Pt) pqOutE).eval ρ).1.length ≤ 352000) :
    KESuppNF S ℓ MP w hw A P
      (liftE2EExpr (Pt := Pt) (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (.prod GhostStT PlainT)
      (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT
          (.prod IdKey (.prod (CryptoVerification.E2E.Costed.B 32)
            (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32)))))))).denote) =>
      GhostSnapWFW k x.1.1 ∧ ghostSplitEval (ℓ := ℓ) (Pt := Pt) x.1.1 = x.2.1 ∧
      x.2.2.2.2.1.length ≤ 352000)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun ρ hP => h ρ hP) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ _, ⟨⟨_, hg, _, _⟩, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg) ?_
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ g => GhostSnapWFW (k + 1) g) ?_ (kET _) fun _ _ _ _ hx _ => hx
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hg, hs, hpq⟩, _⟩, _⟩ => ?_
  rw [eval_liftE2EExpr_inl _ (by
    simp [ExprOps, IsInlE2EOp, e2ePureOp, gpMk, gpIsB, gpVer, gpLocId, gpRemId, gpRk,
      gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs, sendsInE, Expr.v0, Expr.v1, Expr.v2])]
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp, gpMk, gpIsB,
    gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend, gpEp, gpCEps, gpRcs, sendsInE, Expr.v0,
    Expr.v1, Expr.v2, liftVar, Env.get]
  simp only [envHd, envTl] at hg hs hpq
  have hsp := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hg
  rw [hs] at hsp
  exact ghostSnapWFW_join_send hk hg hs _
    (Nat.le_trans (by split_ifs <;> omega) (Nat.succ_le_succ hsp.2.2.2.2.2.2.2.1)) _ _ hpq

theorem drSend_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod GhostStT (.prod PlainT BV512)))
    (he : KESuppNF S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => GhostSnapWFW k x.1)) :
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine HaltedKindKSupp.KSuppNF.bind (KSuppNF.ret he) ?_
  refine KSuppNF.caseOpt
    (Re := fun (ρ : Env (liftTy (Pt := Pt) (.prod GhostStT (.prod PlainT BV512)) ::
        liftCtx (Pt := Pt) Γ))
      (o : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT IdKey))).denote) =>
      ∀ v, o = some v → ghostSplitEval (ℓ := ℓ) (Pt := Pt) (envHd ρ).1 = v.1) ?_
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ _, ⟨⟨_, hg⟩, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg)) ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun ρ _ _ hv => ?_
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, e2ePureOp, gpSc, gpVer, gpRemId, sessionVersionEffE, drSendPreE,
        Expr.v0, Expr.v1, Expr.v2])] at hv
    rcases ρ with _ | ⟨x, ρ⟩
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp, gpSc, gpVer,
      gpRemId, sessionVersionEffE, drSendPreE, Expr.v0, Expr.v1, Expr.v2, liftVar, Env.get,
      envHd] at hv ⊢
    split at hv <;> (try split_ifs at hv) <;> (try split at hv) <;> (try cases hv) <;> rfl
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : Option (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32)))).denote) =>
      ∀ v, y = some v → v.1.length ≤ 352000)
    (by simp only [drHooks, Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks]
        exact spqrSend_pq (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (A := A)
          (Γ := (.prod CryptoVerification.E2E.Costed.ghostPartsT
            (.prod CryptoVerification.E2E.Costed.drSenderChainT IdKey) ::
            .prod GhostStT (.prod PlainT BV512) :: Γ)) _) ?_
  refine KSuppNF.caseOpt (Re := fun _ (o : Option (liftTy (Pt := Pt)
      (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256)
        (CryptoVerification.E2E.Costed.B 32)))).denote) =>
      ∀ v, o = some v → v.1.length ≤ 352000)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hR⟩ => hR)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨_, hg⟩, _⟩, _⟩, _⟩ => ghostSnapWFW_mono (Nat.le_succ k) hg)) ?_
  exact KSuppNF.ret (drSendPost_ghost (Γ :=
      (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256)
        (CryptoVerification.E2E.Costed.B 32))) ::
      .opt (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256)
        (CryptoVerification.E2E.Costed.B 32))) ::
      .prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT IdKey) ::
      .prod GhostStT (.prod PlainT BV512) :: Γ) hk _ _ _ _ _ _ rfl fun
    | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, hg⟩, hs⟩, _⟩, hpq⟩ => ⟨hg, hs _ rfl, hpq _ rfl⟩)

private theorem drSendPost_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ GhostStT) (mE : Expr (drOO ℓ MP) Γ PlainT)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (drOO ℓ MP) Γ IdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32)))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftE2EExpr (Pt := Pt) (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => ?_
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Rb := fun _ (y : (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.B 32)).denote) =>
      y.length ≤ 2 * ℓ + 130000) (kET _) ?_ fun _ _ _ _ _ hy => hy
  exact HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin
    (Sum.inr (Sum.inr (Sum.inl .signalMsgEncode))) rfl _ (by trivial) (kET _)
    fun _ _ _ _ y hy => wire_len_le_of_msgEncodeCap (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2)

theorem drSend_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod GhostStT (.prod PlainT BV512))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (KSuppNF.ret (kET _)) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => ?_)
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v0])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl fun _ _ => ?_)
    rw [eval_liftE2EExpr_inl _ (by simp [ExprOps, IsInlE2EOp, e2ePureOp, Expr.v2])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval, e2ePureOp]
    exact Nat.zero_le _
  exact KSuppNF.ret (drSendPost_wire (Γ :=
      (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256)
        (CryptoVerification.E2E.Costed.B 32))) ::
      .opt (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256)
        (CryptoVerification.E2E.Costed.B 32))) ::
      .prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT IdKey) ::
      .prod GhostStT (.prod PlainT BV512) :: Γ) hWin _ _ _ _ _ _)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
