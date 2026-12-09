/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KESuppNF`, `compKindAnsPred`, `hwPos`, `RAMWordWindow` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns
-- proof-setup: allow-public-import (`FinishSpkBodySemNF`, `FinishSpkBodyPost` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
-- proof-setup: allow-public-import (`KindReachSem`, `drvTy`, `sessHTy` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem
-- proof-setup: allow-public-import (`fsCtx` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBody
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-! # `finishStart_sem`: outer `KESuppNF` walk of `finishStartSpkHaltedClampedE` (`HaltedKindFinishStartSemNF`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF

open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (B BV256 Comp Env Expr Ty atomicE2EOps atomicSig e2eKeyIndTargetIface
  keyIndRdec)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE drvTy finishStartSpkHaltedClampedE
  finishSpkWithPqrClampedBodyE honestWireEntryT initKemFailSessionTrackE2EE initKemTrackE2EE
  initV1BraidStE2EE kemTrackT liftE2EExpr sessHTy snocAtomicE spkBodyArgTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compOps_isPure_liftE_kind
  inlR_renameM lowerKindE pureifyComp pureifyComp_eq_of_eq pureifyComp_wk1 pureifyExpr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSupp (CSuppNF.bind CSuppNF.ret
  CSuppNF.wk1 KESuppNF kESuppNF_iff_cSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppCong (KESuppNF.caseOpt
  KESuppNF.pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppExpr (KESuppNF.letE
  KESuppNF.of_qFree KESuppNF.snd eval_mem_supp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKSuppAns (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachSplit (KindReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartBodyStmt
  (FinishSpkBodyPost FinishSpkBodySemNF)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSem (drvSem_mono
  kindReachSem_iff_M mem_take_snoc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (ghostSnapWFW_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindV2Base (KESuppNF.wkTop1 fsCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrTrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)

section Clamp
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

/-- `finishStart` state-level post at clamp `n' ≤ nInst`. -/
theorem finishStart_kindReachSem_le {b : QueryBudget} {qStart qTot m n' : ℕ}
    (hn : n' ≤ min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hm : m < qTot)
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (h : KindReachSem S ℓ b qStart qTot (m + 1) s)
    {d' : (drvTy S ℓ Pt).denote} (hd : FinishSpkBodyPost S ℓ Pt (qTot - m) n' s.1 d')
    (ss' : List (sessHTy ℓ Pt).denote)
    (hs : ss' = s.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
      ss' = List.take (n' + 1) (s.2 ++ [sh]) ∧
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) :
    KindReachSem S ℓ b qStart qTot m (d', ss') := by
  rw [kindReachSem_iff_M] at h ⊢
  obtain ⟨-, hD, hS⟩ := h
  have hk : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine ⟨hm.le, ?_, ?_⟩
  · rcases hd with rfl | ⟨x, mt, rfl, hx⟩
    · exact drvSem_mono hk hD
    · refine ⟨(List.length_take_le _ _).trans (by omega), (List.length_take_le _ _).trans (by omega),
        fun y hy gs hgs => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact ⟨ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).1, ghostSnapWFW_mono hk (hD.2.2 y hy gs hgs).2⟩
      · exact hx gs hgs
  · rcases hs with rfl | ⟨sh, rfl, hv1, hw⟩
    · exact hS
    · refine ⟨(List.length_take_le _ _).trans (by omega), fun y hy => ?_⟩
      rcases mem_take_snoc hy with hy | rfl
      · exact hS.2 y hy
      · exact ⟨hv1, fun e he => by rw [hw] at he; cases he⟩

end Clamp

section Walk
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [Inhabited Pt] [Zero Pt] in
private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

omit [Inhabited Pt] [Zero Pt] in
private theorem kESuppNF_bin_nq {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b c : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ea : Expr KO Γ a} {eb : Expr KO Γ b} {ec : Expr KO Γ c}
    {Ra : Env Γ → a.denote → Prop} {Rb : Env Γ → b.denote → Prop}
    {mk : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (b :: a :: Γ) c}
    (hp : ExprOps PureifyOps.IsPureE2EOp mk)
    (hmk : lowerKindE S ℓ MP w hw ec =
      .bind (lowerKindE S ℓ MP w hw ea) (.bind (lowerKindE S ℓ MP w hw eb).wk1
        (.ret (pureifyExpr mk hp))))
    (ha : KESuppNF S ℓ MP w hw A P ea Ra) (hb : KESuppNF S ℓ MP w hw A P eb Rb)
    {R : Env Γ → c.denote → Prop}
    (hR : ∀ (ρ : Env Γ) x y, P ρ → Ra ρ x → Rb ρ y → R ρ (mk.eval (.cons y (.cons x ρ)))) :
    KESuppNF S ℓ MP w hw A P ec R := by
  refine kESuppNF_iff_cSuppNF.2 ?_
  rw [hmk]
  refine CSuppNF.bind (kESuppNF_iff_cSuppNF.1 ha)
    (CSuppNF.bind ((CSuppNF.wk1 (kESuppNF_iff_cSuppNF.1 hb)).conseq (fun _ h => h.1) fun _ _ _ h => h)
      (CSuppNF.ret _ fun | .cons y (.cons x ρ), hp => ?_))
  rw [HaltedKindSimBase.pureifyExpr_eval]
  exact hR ρ x y hp.1.1 hp.1.2 hp.2

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_bin_of_inlR {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a b c : Ty (atomicSig ℓ Pt)} {ea : Expr KO Γ a} {eb : Expr KO Γ b} {ec : Expr KO Γ c}
    {mk : Expr KO (b :: a :: Γ) c} (hp : ExprOps PureifyOps.IsPureE2EOp mk)
    (heq : Comp.inlR
        (withOpQ (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)))
        (e2eRest ℓ Pt (keyIndSpec S))
        (liftE (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (modelE ℓ Pt (keyIndSpec S))
          (modelRawTbl ℓ Pt (keyIndSpec S) MP) (noStbl (e2eKeyIndTargetIfaceR S ℓ Pt w hw)) ec) =
      .bind (Comp.inlR _ _ (liftE _ _ _ _ ea))
        (.bind (Comp.wk1 (Comp.inlR _ _ (liftE _ _ _ _ eb))) (.ret mk))) :
    lowerKindE S ℓ MP w hw ec =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (pureifyExpr mk hp))) := by
  dsimp only [lowerKindE]
  refine (pureifyComp_eq_of_eq heq _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea,
     (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb), hp⟩).trans ?_
  dsimp only [pureifyComp, compUnInl]
  exact congrArg (Comp.bind _) (congrArg (Comp.bind · (.ret (pureifyExpr mk hp)))
    (pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
      ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb))))

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_cons_nq {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : Ty (atomicSig ℓ Pt)} (ea : Expr KO Γ a) (eb : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons ea eb) = false) :
    lowerKindE S ℓ MP w hw (.cons ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (.cons (.var (.succ .zero)) (.var .zero)))) := by
  refine lowerKindE_bin_of_inlR (Pt := Pt) (mk := .cons (.var (.succ .zero)) (.var .zero)) (by simp [ExprOps]) ?_
  dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]

omit [Inhabited Pt] [Zero Pt] in
private theorem lowerKindE_appendL_nq {hw : 0 < w} {Γ : List (Ty (atomicSig ℓ Pt))}
    {a : Ty (atomicSig ℓ Pt)} (K : ℕ) (ea eb : Expr KO Γ (.list a))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL K ea eb) = false) :
    lowerKindE S ℓ MP w hw (.appendL K ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))) := by
  refine lowerKindE_bin_of_inlR (Pt := Pt) (mk := .appendL K (.var (.succ .zero)) (.var .zero)) (by simp [ExprOps]) ?_
  dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]; rw [inlR_renameM]

omit [Inhabited Pt] [Zero Pt] in
/-- Generic clamped `snocAtomicE` support rule (shared by `snocTrack_sem` and `snocTrack_shp`). -/
theorem snocAtomicE_kESuppNF {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (n : ℕ) {xsE : Expr KO Γ (.list a)} {xE : Expr KO Γ a}
    (hxs : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) xsE = true)
    {Rx : Env Γ → a.denote → Prop} (hx : KESuppNF S ℓ MP w hw A P xE Rx) :
    KESuppNF S ℓ MP w hw A P (snocAtomicE n xsE xE)
      (fun ρ l => ∃ x, l = List.take (n + 1) (xsE.eval ρ ++ [x]) ∧ Rx ρ x) := by
  unfold snocAtomicE
  have hNil : KESuppNF S ℓ MP w hw A P (.nil : Expr KO Γ (.list a)) (fun _ y => y = []) :=
    KESuppNF.of_qFree rfl fun _ _ => rfl
  have hSing : KESuppNF S ℓ MP w hw A P (.cons xE .nil) (fun ρ l => ∃ x, l = [x] ∧ Rx ρ x) := by
    by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.cons xE .nil) = true
    · obtain ⟨hqx, -⟩ := Bool.and_eq_true_iff.1 hq
      exact KESuppNF.of_qFree hq fun ρ hp => ⟨_, rfl, hx ρ hp _ (eval_mem_supp_of_qFree hqx ρ)⟩
    · refine kESuppNF_bin_nq (mk := .cons (.var (.succ .zero)) (.var .zero)) (by trivial)
        (lowerKindE_cons_nq xE .nil (Bool.eq_false_iff.2 hq)) hx hNil fun _ x l _ hrx hl => ?_
      change ∃ x', x :: l = [x'] ∧ Rx _ x'; subst hl; exact ⟨x, rfl, hrx⟩
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.appendL (n + 1) xsE (.cons xE .nil)) = true
  · obtain ⟨-, hqc⟩ := Bool.and_eq_true_iff.1 hq
    exact KESuppNF.of_qFree hq fun ρ hp => by
      obtain ⟨x, hx1, hx2⟩ := hSing ρ hp _ (eval_mem_supp_of_qFree hqc ρ)
      exact ⟨x, by change List.take (n + 1) (xsE.eval ρ ++ (Expr.cons xE .nil).eval ρ) = _; rw [hx1], hx2⟩
  · refine kESuppNF_bin_nq (mk := .appendL (n + 1) (.var (.succ .zero)) (.var .zero)) (by trivial)
      (lowerKindE_appendL_nq (n + 1) xsE (.cons xE .nil) (Bool.eq_false_iff.2 hq))
      (KESuppNF.of_qFree hxs fun _ _ => rfl) hSing fun _ l₁ l₂ _ hl₁ ⟨x, hl₂, hrx⟩ => ?_
    change ∃ x', List.take (n + 1) (l₁ ++ l₂) = List.take (n + 1) (xsE.eval _ ++ [x']) ∧ Rx _ x'
    subst hl₁; subst hl₂; exact ⟨x, rfl, hrx⟩

/-- Every support point of `initV1BraidStE2EE` has `≤ 2 ^ 17` bytes. -/
theorem initV1_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (isAlice : Bool) (pqrKeyE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) isAlice pqrKeyE) (fun _ y => y.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE2EE
  refine KESuppNF.caseOpt
    (Re := fun _ (o : (Ty.opt (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_
    (KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (KESuppNF.of_qFree rfl fun | .cons none _, _ => Nat.zero_le _ | .cons (some bs) _, h => h.2 bs rfl)
  refine KESuppNF.snd (R := fun _ (o : (Ty.opt (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17)
    (KESuppNF.tabledOp_ans hWin (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrNegotiateInit))))
      rfl _ (by trivial) (kET _) fun _ _ _ _ ⟨_, y₂⟩ hy bs hbs => by
        change y₂ = some (some bs) at hbs; subst hbs
        exact v1_len_le_of_cap20 (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) bs (hy rfl).2.2))

/-- Every support point of `initKemTrackE2EE` has both V1 states `≤ 2 ^ 17` bytes. -/
theorem initKemTrack_v1 (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (pqrKeyE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initKemTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) pqrKeyE)
      (fun _ t => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17) := by
  unfold initKemTrackE2EE
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET _)
    (KESuppNF.pair (Ra := fun _ _ => True)
      (Rb := fun _ (t : (Ty.prod _ (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)) _)).denote) =>
        t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17) (kET _)
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun _ (t : (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)) _).denote) =>
          t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17) (kET _)
        (KESuppNF.pair (Ra := fun _ (t : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B 32)).denote) =>
            t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17) (Rb := fun _ _ => True)
          (KESuppNF.pair (initV1_len hWin true _) (initV1_len hWin false _) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
          (kET _) fun _ _ _ _ h _ => h)
        fun _ _ _ _ _ h => h)
      fun _ _ _ _ _ h => h)

/-- Clamped `snocAtomicE` of `initKemFailSessionTrackE2EE` appends a wire-free tracker with V1 `≤ 2 ^ 17`. -/
theorem snocTrack_sem (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (n : ℕ) (xsE : Expr KO Γ (.list (sessHTy ℓ Pt)))
    (hxs : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) xsE = true)
    (kE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (snocAtomicE n xsE (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) kE))
      (fun ρ l => ∃ sh : (sessHTy ℓ Pt).denote, l = List.take (n + 1) (xsE.eval ρ ++ [sh]) ∧
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []) := by
  unfold initKemFailSessionTrackE2EE
  exact snocAtomicE_kESuppNF n hxs (KESuppNF.pair
    (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17)
    (Rb := fun _ (l : (Ty.list (honestWireEntryT ℓ Pt)).denote) => l = [])
    (R := fun _ (sh : (sessHTy ℓ Pt).denote) =>
      (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
    (initKemTrack_v1 (S := S) (cap := cap) (P := P) hWin kE) (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => ⟨ha, hb⟩)

omit [Inhabited Pt] [Zero Pt] in
/-- Shared outer walk of `finishStartSpkHaltedClampedE` (used by `finishStart_sem_of_body` and `finishStart_shp_le`). -/
theorem finishStart_walk (hWin : RAMWordWindow w) (bOn : QueryBudget) (qStart : ℕ)
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    {StatePre : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop}
    {BodyPost : (drvTy S ℓ Pt).denote → (drvTy S ℓ Pt).denote → Prop}
    {ShPost : (sessHTy ℓ Pt).denote → Prop}
    {OutPost : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop}
    {m qTot : ℕ}
    (hBody : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := [liftTy (Pt := Pt) (spkBodyArgTy S ℓ)]) (fun _ => True)
      (liftE2EExpr (Pt := Pt)
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart))
      (fun ρ y => BodyPost (envHd ρ).2.1 y.1.2))
    (hTrack : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
      (kE : Expr KO Γ (BV256 (ℓ := ℓ) (Pt := Pt))),
      KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
        (initKemFailSessionTrackE2EE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) kE) (fun _ sh => ShPost sh))
    (hKey : ∀ s d', m < qTot → StatePre s → BodyPost s.1 d' →
      ∀ ss', (ss' = s.2 ∨ ∃ sh, ss' = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1) (s.2 ++ [sh]) ∧
        ShPost sh) → OutPost (d', ss')) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        StatePre (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => OutPost y.2) := by
  unfold finishStartSpkHaltedClampedE
  refine KESuppNF.letE
    (Ra := fun (ρ : Env (fsCtx S ℓ Pt Γ')) x => x = (ρ.get (.succ (.succ (.succ (.succ .zero))))).1)
    (KESuppNF.of_qFree rfl fun _ _ => rfl) ?_
  have hBodyLift : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := liftTy (Pt := Pt) (spkBodyArgTy S ℓ) :: Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: fsCtx S ℓ Pt Γ')
      (fun ρ => (envHd ρ).2.1 = (ρ.get (.succ .zero)).1)
      (Expr.wkTop1 (liftE2EExpr (Pt := Pt)
        (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart)))
      (fun ρ y => BodyPost (ρ.get (.succ .zero)).1 y.1.2) :=
    (KESuppNF.wkTop1 (Γ := Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: fsCtx S ℓ Pt Γ')
      hBody).conseq (fun _ _ => trivial) fun _ _ hp hy => hp ▸ hy
  refine KESuppNF.letE
    (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (r : (Ty.prod (Ty.prod _ _) _).denote) => BodyPost (envHd ρ').1 r.1.2)
    (KESuppNF.letE (Ra := fun (ρ' : Env (Ty.prod _ _ :: _)) (x : (Ty.prod _ (Ty.prod _ _)).denote) =>
        x.2.1 = (envHd ρ').1)
      (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
      (hBodyLift.conseq (fun | .cons _ (.cons _ _), hp => hp.2) fun | .cons _ (.cons _ _), _, _, hy => hy)) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (kET _)
    (KESuppNF.of_qFree rfl fun ρ'' h => by
      cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
        obtain ⟨⟨⟨h0, hs⟩, hr⟩, -⟩ := h
        exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl))
    (KESuppNF.caseOpt (Re := fun _ _ => True) (kET _)
      (KESuppNF.of_qFree rfl fun ρ3 h => by
        cases ρ3 with | cons _ ρ'' => cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
          obtain ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ := h
          exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inl rfl))
      (KESuppNF.pair (Ra := fun _ _ => True)
        (Rb := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _))
          (y : (Ty.prod _ _).denote) => y.1 = (ρ4.get (.succ (.succ .zero))).1.2 ∧
          ∃ sh : (sessHTy ℓ Pt).denote,
            y.2 = List.take (min qStart (min bOn.q_total S.N_send_tot) + 1)
              ((ρ4.get (.succ (.succ (.succ .zero)))).2 ++ [sh]) ∧ ShPost sh)
        (kET _)
        (KESuppNF.pair (KESuppNF.of_qFree
            (R := fun (ρ4 : Env (_ :: _ :: Ty.prod (Ty.prod _ _) _ :: Ty.prod _ _ :: _)) d =>
              d = (ρ4.get (.succ (.succ .zero))).1.2) rfl fun _ _ => rfl)
          (snocAtomicE_kESuppNF _ rfl (hTrack _)) fun _ _ _ _ h₁ h₂ => ⟨h₁, h₂⟩)
        (fun ρ4 => by
          cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ'' => cases ρ'' with | cons r ρ' => cases ρ' with | cons s _ =>
            rintro _ ⟨y₁, y₂⟩ ⟨⟨⟨⟨h0, hs⟩, hr⟩, -⟩, -⟩ - ⟨hy₁, sh, hy₂, hsh⟩
            change y₁ = r.1.2 at hy₁; change y₂ = List.take _ (s.2 ++ [sh]) at hy₂; subst hy₁ hy₂
            exact hKey s r.1.2 h0.1 (by rw [show s = _ from hs]; exact h0.2.1) hr _ (Or.inr ⟨sh, rfl, hsh⟩))))

/-- `finishStart_sem` from the lifted body's `FinishSpkBodySemNF` at `epMax := qTot - m`. -/
theorem finishStart_sem_of_body (hWin : RAMWordWindow w) (b bOn : QueryBudget) (qStart qTot m : ℕ)
    (hBody : FinishSpkBodySemNF S ℓ Pt MP w (hwPos hWin) cap (qTot - m) bOn qStart)
    (hbOn : bOn.q_total ≤ min b.q_on b.q_total) (Γ' : List (Ty (atomicSig ℓ Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) :=
  finishStart_walk hWin bOn qStart (m := m) (qTot := qTot) hBody
    (fun kE => KESuppNF.pair
      (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17)
      (Rb := fun _ (l : (Ty.list (honestWireEntryT ℓ Pt)).denote) => l = [])
      (R := fun _ (sh : (sessHTy ℓ Pt).denote) =>
        (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])
      (initKemTrack_v1 (S := S) (cap := cap) hWin kE) (KESuppNF.of_qFree rfl fun _ _ => rfl)
      fun _ _ _ _ ha hb => ⟨ha, hb⟩)
    (fun _ _ hm hK hd ss' hs => finishStart_kindReachSem_le (by omega) hm hK hd ss' hs)

/-- `finishStart_sem`: semantic walk of `finishStartSpkHaltedClampedE` under `qTot ≤ 2 ^ 144`. -/
theorem finishStart_sem (hWin : RAMWordWindow w) {b bOn : QueryBudget} {qStart qTot m : ℕ}
    (hq144 : qTot ≤ 2 ^ 144) :
    bOn.q_total ≤ min b.q_on b.q_total → ∀ Γ' : List (Ty (atomicSig ℓ Pt)),
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (Γ := fsCtx S ℓ Pt Γ')
      (fun ρ => m < qTot ∧
        KindReachSem S ℓ b qStart qTot (m + 1) (ρ.get (.succ (.succ (.succ (.succ .zero))))).1 ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ .zero)))).length ≤ cap ∧
        (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (ρ.get (.succ (.succ .zero))))).length ≤ cap)
      (finishStartSpkHaltedClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) bOn qStart
        (.some (drvBitE (.fst (.fst .v4)))) (.fst .v4) (.snd .v4) .v2 .v1 .v0)
      (fun _ y => KindReachSem S ℓ b qStart qTot m y.2) := fun hbOn Γ' =>
  finishStart_sem_of_body hWin b bOn qStart qTot m
    (HaltedKindFinishStartBody.finishSpkBody_sem hWin (epMax := qTot - m)
      ((Nat.sub_le qTot m).trans hq144) bOn qStart) hbOn Γ'

end Walk

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindFinishStartSemNF
