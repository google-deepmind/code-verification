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

/-!
# Semantic (support) facts for the DR send (`HaltedKindDrSendSem`, P3b-2, `#66` Track B)

Untrusted, proofs only.

NF support facts (`KSuppNF`, generic in the answer predicate `A`) for the lifted DR send
`liftDrC (drSendC drHooks drIe e)` used by the transmit arm `haltedDrTrStepC`:
* `spqrSend_pq`: every `some` result of the SPQR send has a pq state of `≤ 352000` bytes
  (the `spqrStateJoin` clamp, or the empty blob).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem

open _root_.MainSecurity (BitCodec)
open _root_.SignalPqxdh (Setup)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (Env Expr Comp Ty atomicE2EOps atomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (KSuppNF KESuppNF)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (liftE2EExpr liftE2ECoinComp)
open Computational.Proofs.E2E.Dsl.SpqrSimSend (spqrSendComp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drOO drIe liftDrC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KSuppNF.caseOpt
  KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp
  liftPureAtomicExpr liftPureAtomicOp mkPureOp isPure_liftE2E pureifyExpr_liftE2EExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (pureifyExpr_eval)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes)
open _root_.ReductionDsl (B drSenderChainT ghostJoinEval ghostPartsT ghostSplitEval)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostSnapWFW_sat_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendPostE)
open _root_.SignalPqxdh (keyIndSpec)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (ghostSnapWFW_join_send)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrRecvSem (drHooks)
open CryptoVerification.E2E.Costed (BV256 BV512 IdKey PlainT GhostStT)
open _root_.MainSecurity (RAMWordWindow)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  wire_len_le_of_msgEncodeCap)

variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

omit [BitCodec Pt] in
/-- Cast-free evaluation of a lifted pure (`.inl`-op only) e2e expression. -/
private theorem eval_liftE2EExpr_inl {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} (e : Expr (drOO ℓ MP) Γ t)
    (hp : ExprOps IsInlE2EOp e) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt) e).eval ρ = (liftPureAtomicExpr (Pt := Pt) e hp).eval ρ := by
  rw [← pureifyExpr_eval _ (isPure_liftE2E e hp), pureifyExpr_liftE2EExpr e hp]

/-- Trivial post for any computation. -/
private theorem kT {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) Γ t) :
    KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

/-- Trivial post for any expression. -/
private theorem kET {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) :
    KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

/-- **SPQR send pq clamp.** Every `some` result of the lifted SPQR send has a pq state of at
most `352000` bytes. -/
theorem spqrSend_pq {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ
      (.prod (CryptoVerification.E2E.Costed.B 32) CryptoVerification.E2E.Costed.BV512)) :
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (spqrSendComp (drIe ℓ) e))
      (fun _ y => ∀ v, y = some v → v.1.length ≤ 352000) := by
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv)) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
    intro ρ _ v hv
    cases hv
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv)) ?_
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.none fun _ _ v hv => nomatch hv)) ?_
  refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
  intro ρ _ v hv
  cases hv
  rw [eval_liftE2EExpr_inl _ (by
    simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
      Expr.v0, Expr.v2, Expr.v5])]
  simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
  exact List.length_take_le (32 * 11000) _

/-- **Send re-join, parts form.** For `p = ghostSplitEval g` with `GhostSnapWFW k g`, replacing
the epoch by any `ep' ≤ ep + 1`, the sender chain by any `sc'` and the pq state by any
`|pq| ≤ 352000` gives `GhostSnapWFW (k + 1)` after `ghostJoinEval`. -/
theorem ghostSnapWFW_join_send_parts {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) {g : GhostState Bytes}
    (hg : GhostSnapWFW k g) (p : (ghostPartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hp : ghostSplitEval (ℓ := ℓ) (Pt := Pt) g = p) (ep' : ℕ)
    (hep' : ep' ≤ p.2.2.2.2.2.2.2.1 + 1)
    (sc' : Option (drSenderChainT (ℓ := ℓ) (Pt := Pt)).denote)
    (pq : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (hpq : pq.length ≤ 352000) :
    GhostSnapWFW (k + 1) (ghostJoinEval (ℓ := ℓ) (Pt := Pt)
      (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, ep',
        p.2.2.2.2.2.2.2.2.1, sc', p.2.2.2.2.2.2.2.2.2.2.1, pq)) := by
  have hs := ghostSnapWFW_sat_parts (ℓ := ℓ) (Pt := Pt) hg
  rw [hp] at hs
  have hep : p.2.2.2.2.2.2.2.1 ≤ k := hs.2.2.2.2.2.2.2.1
  obtain ⟨isB, ver, locId, remId?, rk, prevCtr, pend, ep, cEps, sc?, rcs, pqSt⟩ := p
  exact ghostSnapWFW_join_send hk hg hp ep' (hep'.trans (Nat.succ_le_succ hep)) sc' pq hpq

/-- **DR send post-stage ghost.** If the (`qFree`) argument tuple of `drSendPostE` carries a
`GhostSnapWFW k` ghost, its split parts, and a pq output with `|pq| ≤ 352000`, the ghost of the
result has `GhostSnapWFW (k + 1)`. -/
theorem drSendPost_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (mE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (partsE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.ghostPartsT)
    (scE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.drSenderChainT)
    (remIdE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.IdKey)
    (pqOutE : Expr (drOO ℓ MP) Γ (.prod (CryptoVerification.E2E.Costed.B 32)
      (.prod (.opt CryptoVerification.E2E.Costed.BV256) (CryptoVerification.E2E.Costed.B 32))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt)
        (.pair (.pair gE mE) (.pair partsE (.pair scE (.pair remIdE pqOutE)))))
        = true)
    (h : ∀ ρ, P ρ →
      GhostSnapWFW k ((liftE2EExpr (Pt := Pt) gE).eval ρ) ∧
      ghostSplitEval (ℓ := ℓ) (Pt := Pt) ((liftE2EExpr (Pt := Pt) gE).eval ρ) =
        (liftE2EExpr (Pt := Pt) partsE).eval ρ ∧
      ((liftE2EExpr (Pt := Pt) pqOutE).eval ρ).1.length ≤ 352000) :
    KESuppNF S ℓ MP w hw A P
      (liftE2EExpr (Pt := Pt) (drSendPostE gE mE partsE scE remIdE pqOutE))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine HaltedKindKSuppExpr.KESuppNF.letE
    (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (.prod CryptoVerification.E2E.Costed.GhostStT
        CryptoVerification.E2E.Costed.PlainT) (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT
          (.prod CryptoVerification.E2E.Costed.IdKey (.prod (CryptoVerification.E2E.Costed.B 32)
            (.prod (.opt CryptoVerification.E2E.Costed.BV256)
              (CryptoVerification.E2E.Costed.B 32)))))))).denote) =>
      GhostSnapWFW k x.1.1 ∧ ghostSplitEval (ℓ := ℓ) (Pt := Pt) x.1.1 = x.2.1 ∧
      x.2.2.2.2.1.length ≤ 352000)
    (HaltedKindKSuppExpr.KESuppNF.of_qFree hq fun ρ hP => h ρ hP) ?_
  refine HaltedKindKSuppCong.KESuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons x ρ, ⟨⟨_, hg, _, _⟩, _⟩ =>
      exact ghostSnapWFW_mono (Nat.le_succ k) hg
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine HaltedKindKSuppCong.KESuppNF.pair
    (Ra := fun _ g => GhostSnapWFW (k + 1) g) ?_ (kET _) fun _ _ _ _ hx _ => hx
  refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
  intro ρ hP
  match ρ, hP with
  | .cons mks (.cons step (.cons top ρ)), hP =>
    obtain ⟨⟨⟨_, hg, hs, hpq⟩, _⟩, _⟩ := hP
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPend,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
        CryptoGames.SM.sendsInE, Expr.v0, Expr.v1, Expr.v2])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpMk,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpIsB,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpLocId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRk,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPrevCtr,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpPend,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpEp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpCEps,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRcs,
        CryptoGames.SM.sendsInE, Expr.v0, Expr.v1, Expr.v2,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get]
    simp only [envHd, envTl] at hg hs hpq
    exact ghostSnapWFW_join_send_parts hk hg _ hs _ (by split_ifs <;> omega) _ _ hpq

/-- **DR send ghost.** With `GhostSnapWFW k` on the input ghost (`k + 1 ≤ 2^144`), every result
of the lifted DR send has `GhostSnapWFW (k + 1)` on its ghost. -/
theorem drSend_ghost {k : ℕ} (hk : k + 1 ≤ 2 ^ 144)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
    (he : KESuppNF S ℓ MP w hw A P (liftE2EExpr e) (fun _ x => GhostSnapWFW k x.1)) :
    KSuppNF S ℓ MP w hw A P (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => GhostSnapWFW (k + 1) y.1) := by
  refine HaltedKindKSupp.KSuppNF.bind (KSuppNF.ret he) ?_
  refine KSuppNF.caseOpt
    (Re := fun (ρ : Env (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)) ::
          liftCtx (Pt := Pt) Γ))
      (o : Option (liftTy (Pt := Pt) (.prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT
          CryptoVerification.E2E.Costed.IdKey))).denote) => ∀ v, o = some v →
      ghostSplitEval (ℓ := ℓ) (Pt := Pt) (envHd ρ).1 = v.1) ?_ ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ _ v hv
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
        Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPreE,
        Expr.v0, Expr.v1, Expr.v2])] at hv
    match ρ with
    | .cons x ρ =>
      simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
        Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpSc,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpVer,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.gpRemId,
        Computational.Proofs.E2E.Dsl.DrSessionSimHooks.sessionVersionEffE,
        Computational.Proofs.E2E.Dsl.DrSessionSimSend.drSendPreE,
        Expr.v0, Expr.v1, Expr.v2,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar, Env.get,
        envHd] at hv ⊢
      split at hv <;> (try split_ifs at hv) <;> (try split at hv) <;> (try cases hv) <;> rfl
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
    intro ρ hP
    match ρ, hP with
    | .cons x ρ, ⟨⟨_, hg⟩, _⟩ =>
      exact ghostSnapWFW_mono (Nat.le_succ k) hg
  refine HaltedKindKSupp.KSuppNF.bind
    (Ra := fun _ (y : Option (liftTy (Pt := Pt)
      (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256)
        (CryptoVerification.E2E.Costed.B 32)))).denote) =>
      ∀ v, y = some v → v.1.length ≤ 352000) ?_ ?_
  · simp only [drHooks, Computational.Proofs.E2E.Dsl.SpqrSim.spqrDslHooks]
    exact spqrSend_pq (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw) (A := A)
      (Γ := (.prod CryptoVerification.E2E.Costed.ghostPartsT
          (.prod CryptoVerification.E2E.Costed.drSenderChainT IdKey) ::
          .prod CryptoVerification.E2E.Costed.GhostStT
            (.prod PlainT BV512) :: Γ)) _
  refine KSuppNF.caseOpt (Re := fun _ (o : Option (liftTy (Pt := Pt)
      (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt CryptoVerification.E2E.Costed.BV256)
        (CryptoVerification.E2E.Costed.B 32)))).denote) =>
      ∀ v, o = some v → v.1.length ≤ 352000) ?_ ?_ ?_
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ hP
    match ρ, hP with
    | .cons o ρ, ⟨_, hR⟩ => exact hR
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
    intro ρ hP
    match ρ, hP with
    | .cons o (.cons pre (.cons x ρ)), ⟨⟨⟨⟨_, hg⟩, _⟩, _⟩, _⟩ =>
      exact ghostSnapWFW_mono (Nat.le_succ k) hg
  refine KSuppNF.ret (drSendPost_ghost (Γ :=
      (.prod (CryptoVerification.E2E.Costed.B 32)
          (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32))) ::
      .opt (.prod (CryptoVerification.E2E.Costed.B 32)
          (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32))) ::
      .prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey) ::
        .prod CryptoVerification.E2E.Costed.GhostStT
          (.prod PlainT BV512) :: Γ) hk _ _ _ _ _ _ rfl ?_)
  intro ρ hP
  match ρ, hP with
  | .cons pq (.cons o (.cons pre (.cons x ρ))), ⟨⟨⟨⟨_, hg⟩, hs⟩, _⟩, hpq⟩ =>
    exact ⟨hg, hs _ rfl, hpq _ rfl⟩

/-! ## Wire bound (at `A := compKindAnsPred … cap`) -/

/-- **`.signalMsgEncode` wire bound.** Under `compKindAnsPred … cap`, every result of the lifted
`.signalMsgEncode` op has `|wire| ≤ 2ℓ + 130000` (from the `18ℓ + 8192` guard cap). -/
theorem msgEncode_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (a : Expr (drOO ℓ MP) Γ
      (CryptoVerification.E2E.Costed.E2ECryptoOp.dom ℓ .signalMsgEncode)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftE2EExpr (Pt := Pt) (e2eCryptoOp .signalMsgEncode a))
      (fun _ y => y.length ≤ 2 * ℓ + 130000) := by
  refine HaltedKindKSuppAns.KESuppNF.tabledOp_ans hWin
    (Sum.inr (Sum.inr (Sum.inl .signalMsgEncode))) rfl _ (by trivial)
    (kET _) ?_
  intro ρ x _ _ y hy
  exact wire_len_le_of_msgEncodeCap (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) y (hy rfl).2)

/-- **DR send post-stage wire bound.** Every result of the lifted `drSendPostE` has
`|wire| ≤ 2ℓ + 130000`. -/
theorem drSendPost_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (gE : Expr (drOO ℓ MP) Γ GhostStT)
    (mE : Expr (drOO ℓ MP) Γ PlainT)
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
  · refine HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_
    intro ρ _
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, Expr.v0])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSuppExpr.KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  exact HaltedKindKSuppCong.KESuppNF.pair (Rb := fun _ (y : (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.B 32)).denote) =>
      y.length ≤ 2 * ℓ + 130000) (kET _)
    (msgEncode_wire (Γ := CryptoVerification.E2E.Costed.E2ECryptoOp.cod ℓ .deriveMsgKeys ::
        .prod (.prod BV256 CryptoVerification.E2E.Costed.U32) BV256 ::
        .prod (.prod GhostStT PlainT) (.prod CryptoVerification.E2E.Costed.ghostPartsT (.prod CryptoVerification.E2E.Costed.drSenderChainT
          (.prod IdKey (.prod (CryptoVerification.E2E.Costed.B 32) (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32)))))) :: Γ)
      hWin _) fun _ _ _ _ _ hy => hy

/-- **DR send wire bound.** Under `compKindAnsPred … cap`, every result of the lifted DR send
has `|wire| ≤ 2ℓ + 130000` (the empty blob on the failure branches). -/
theorem drSend_wire [Inhabited Pt] [Zero Pt] (hWin : RAMWordWindow w) {cap : ℕ}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr (drOO ℓ MP) Γ (.prod GhostStT (.prod PlainT BV512))) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftDrC S ℓ MP (drSendC (drHooks ℓ MP) (drIe ℓ) e))
      (fun _ y => y.2.length ≤ 2 * ℓ + 130000) := by
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (KSuppNF.ret (kET _)) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
    intro ρ _
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, Expr.v0])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
    exact Nat.zero_le _
  refine HaltedKindKSupp.KSuppNF.bind (Ra := fun _ _ => True) (kT _) ?_
  refine KSuppNF.caseOpt (Re := fun _ _ => True) (kET _) ?_ ?_
  · refine KSuppNF.ret (HaltedKindKSuppExpr.KESuppNF.of_qFree rfl ?_)
    intro ρ _
    rw [eval_liftE2EExpr_inl _ (by
      simp [ExprOps, IsInlE2EOp, Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, Expr.v2])]
    simp only [liftPureAtomicExpr, liftPureAtomicOp, mkPureOp, Expr.eval,
      Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp]
    exact Nat.zero_le _
  exact KSuppNF.ret (drSendPost_wire (Γ :=
      (.prod (CryptoVerification.E2E.Costed.B 32)
          (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32))) ::
      .opt (.prod (CryptoVerification.E2E.Costed.B 32)
          (.prod (.opt BV256) (CryptoVerification.E2E.Costed.B 32))) ::
      .prod CryptoVerification.E2E.Costed.ghostPartsT
        (.prod CryptoVerification.E2E.Costed.drSenderChainT CryptoVerification.E2E.Costed.IdKey) ::
        .prod CryptoVerification.E2E.Costed.GhostStT
          (.prod PlainT BV512) :: Γ) hWin _ _ _ _ _ _)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSendSem
