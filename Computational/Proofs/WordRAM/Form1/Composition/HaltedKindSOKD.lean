/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMWordWindow`, `BitCodec` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`compKindIface`, `compKindBij`, `hwPos` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseCount
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD

open OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.ReductionDsl (Comp CostedReduction Expr Iface Ops Sig Ty atomicE2EOps atomicSig
  e2eKeyIndTargetIface)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open E2E.Dsl.CompositionHaltedReds (redsHalted)
open E2E.Dsl.FreshnessSim (boolEqE drvWonE finishKindE gsB gsWin)
open E2E.Dsl.HaltedStartSessionSim (emptyDrvStateAtomicE finishKindClampedE finishKindE
  initKindC liftE2EExpr liftLet1E)
open E2E.Dsl.KindRedHalted (kindRedHalted)
open E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped)
open E2E.Dsl.PqxdhSimTypes (eAny eCaseOpt eLet orE v)
open E2E.Dsl.E2EStateRepr (drvB drvInsts miGs)
open ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries OpQTbl SampQTbl TEmbed TEmbed.inr guardQ
  liftC liftE qFree withOpQ)
open WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC)
open WordRAM.Form1.ReSampModelLink (atomicSampFn)
open HaltedInst (haltedPureKindRedSat withCodecSat)
open HaltedKindPhaseCount (rOrig)
open Inst1 (compKindBij compKindIface hwPos pureKindRedOf)
open PureifyOps (compUnInl_queries)

/-- Approved wide `B_orig` multiplier on `R_orig.handle.cost` (`40,000`, `44,520 ≤ 65,536`). -/
@[expose] def rkBOrig : ℕ := 40000

/-- `MainSecurity.RAMWordWindow w` directly entails `64 ≤ w ∧ w ≤ 192`. -/
theorem ramWordWindow_ge64 {w : ℕ} (hWin : RAMWordWindow w) : 64 ≤ w ∧ w ≤ 192 :=
  ⟨hWin.1, hWin.2⟩

/-- The `6` `atomicE2EOps` operations whose encoded query argument can scale with `nIO`. -/
@[expose] def isIOOp {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inl (.inr .checkRatchetKeyOnCurve) => true
  | .inr (.inr (.inl .signalMsgVerifyMac)) => true
  | .inr (.inr (.inl .aes256CbcDec)) => true
  | .inr (.inr (.inl .aes256CbcEnc)) => true
  | .inr (.inr (.inl .signalMsgEncode)) => true
  | .inr (.inr (.inr (.inl .spqrBraidRecv))) => true
  | _ => false

/-- The `2` SPQR state-carrying `MPrimG` operations whose encoded query argument is `≤ 2 ^ 22` bits. -/
@[expose] def isSpqrStateOp {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (atomicE2EOps ℓ P C K decT encT).Op → Bool
  | .inr (.inr (.inr (.inl .spqrChainAddEpoch))) => true
  | .inr (.inr (.inr (.inl .spqrBraidSend))) => true
  | _ => false

/-- `0/1` tag weight on `compKindIface` selecting the `6` `isIOOp` `MPrimG` operations. -/
@[expose] def wtIO {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => if isIOOp o then 1 else 0
  | _ => 0

/-- 3-bucket encoded-query bit-length cap on `compKindIface`. -/
@[expose] def rkArgCap {S : Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w} :
    (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) =>
      if isIOOp o then nIO + 2 ^ 22
      else if isSpqrStateOp o then 2 ^ 22
      else 65536
  | .inl (.inr (.inr _)) => nIO + 2 ^ 22
  | _ => 65536

/-- Encoded challenger-side query bit-length predicate on `compKindIface`. -/
@[expose] def rkQueryArgOK {S : Setup} (ℓ nIO : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote) : Prop :=
  (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)).length ≤ rkArgCap ℓ nIO g

section WtIOQueries

private theorem liftE_queries_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) {P : O.Op → Prop}
    (hwt : ∀ o (h : (tbl o).isSome = true), P o → wt (.inl ⟨o, h⟩) = 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (he : ExprOps P e) :
    (liftE I Emb tbl stbl e).queries wt (fun _ => 0) = 0 := by
  induction e with
  | op o _ ih =>
    simp only [liftE, guardQ]
    split_ifs with h
    · simp only [Comp.queries, hwt o h he.1, ih he.2]
    · simp only [Comp.queries]
    · simp only [Comp.queries, ih he.2]
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, Nat.add_zero,
      Nat.zero_add, Nat.mul_zero] at *
    all_goals first | omega | (simp only [ExprOps] at he; grind)

private theorem liftC_queries_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I Emb tbl stbl).Tag → ℕ) {P : O.Op → Prop}
    (hwt : ∀ o (h : (tbl o).isSome = true), P o → wt (.inl ⟨o, h⟩) = 0)
    (hinr : ∀ g, wt (.inr g) = 0)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : CompOps P c) :
    (liftC I Emb tbl stbl c).queries wt (fun _ => 0) = 0 := by
  induction c with
  | ret e => exact liftE_queries_zero I Emb tbl stbl wt hwt e hc
  | sample s e =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc
    simp only [liftC]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, hinr, he, Nat.add_zero]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, he, Nat.add_zero]
  | query g e =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc
    simp only [liftC]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, hinr, he, Nat.add_zero]
  | bind _ _ ih1 ih2 => simp only [liftC, Comp.queries, ih1 hc.1, ih2 hc.2]
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    have hb := liftE_queries_zero I Emb tbl stbl wt hwt b hc.1
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, hb, ih1 hc.2.1,
      ih2 hc.2.2, max_self, Nat.add_zero]
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have he := liftE_queries_zero I Emb tbl stbl wt hwt e hc.1
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, he, ih hc.2, Nat.mul_zero,
      Nat.add_zero]
  | consumeFirstM _ l _ mk ih =>
    have hl := liftE_queries_zero I Emb tbl stbl wt hwt l hc.1
    have hmk := liftE_queries_zero I Emb tbl stbl wt hwt mk hc.2.2
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.renameM_queries, hl, hmk, ih hc.2.1, Nat.mul_zero,
      Nat.add_zero]
  | foldM _ l z _ ih =>
    have hl := liftE_queries_zero I Emb tbl stbl wt hwt l hc.1
    have hz := liftE_queries_zero I Emb tbl stbl wt hwt z hc.2.1
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.wk1, Comp.renameM_queries, hl, hz, ih hc.2.2,
      Nat.mul_zero, Nat.add_zero]

private theorem compOps_reSampC {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (fn : SampFn I) {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (hc : CompOps P c) :
    CompOps P (reSampC fn c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hc.1, ih hc.2.1, hc.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, ih hc.2.2⟩

private theorem exprOps_liftE2EExpr_noOps {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Q : (atomicE2EOps ℓ P C K decT encT).Op → Prop}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (he : ExprOps (fun _ => False) e) :
    ExprOps Q (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | op _ _ => exact nomatch he.1
  | _ =>
    simp only [Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr, ExprOps] at he ⊢
    try grind

private theorem inlR_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hc : CompOps (fun o => isIOOp o = false) c) :
    (Comp.inlR _ _ (liftC _ _ _ _ (reSampC (I := e2eKeyIndTargetIface S ℓ Pt)
      (atomicSampFn ℓ Pt w (hwPos hWin)) c))).queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  (Comp.inlR_queries _ _ _).trans
    (liftC_queries_zero _ _ _ _ _ (fun o _ ho => by simp [wtIO, ho])
      (fun _ => by simp [wtIO]) _ (compOps_reSampC _ c hc))

private theorem pureKindRedOf_init_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hc : CompOps (fun o => isIOOp o = false) R.init) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans
    (inlR_queries_wtIO_zero S ℓ MP w hWin R.init hc)

private theorem pureKindRedOf_finish_queries_wtIO_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (R : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hc : CompOps (fun o => isIOOp o = false) R.finish) :
    (withCodecSat w (pureKindRedOf S ℓ Pt MP w (hwPos hWin) R)).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 :=
  ((compUnInl_queries _ _ _ _).trans (compUnInl_queries _ _ _ _)).trans
    (inlR_queries_wtIO_zero S ℓ MP w hWin R.finish hc)

/-- `rOrig.init` uses `0` `wtIO` queries. -/
theorem rk_init_queries_wtIO_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  refine pureKindRedOf_init_queries_wtIO_zero S ℓ MP w hWin (rOrig S ℓ MP qep b qStart qDR qInst) ?_
  simp [rOrig, redsHalted, kindRedHalted, mkKindSubprogramsHaltedClamped, initKindC,
    emptyDrvStateAtomicE, Expr.v0, CompOps, ExprOps]

/-- `rOrig.finish` uses `0` `wtIO` queries. -/
theorem rk_finish_queries_wtIO_zero
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).finish.queries
      (wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hwPos hWin))
      (fun _ => 0) = 0 := by
  refine pureKindRedOf_finish_queries_wtIO_zero S ℓ MP w hWin (rOrig S ℓ MP qep b qStart qDR qInst) ?_
  dsimp only [rOrig, redsHalted, kindRedHalted, mkKindSubprogramsHaltedClamped, finishKindClampedE,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.finishKindE, liftLet1E, CompOps, ExprOps,
    Expr.v0, Expr.v1]
  refine ⟨⟨trivial, trivial⟩, (exprOps_renameM _ _).2 (exprOps_liftE2EExpr_noOps _ ?_)⟩
  simp [Computational.Proofs.E2E.Dsl.FreshnessSim.finishKindE, drvWonE, boolEqE, gsB, gsWin,
    drvB, drvInsts, miGs, eLet, orE, eAny, eCaseOpt, v, ExprOps]

end WtIOQueries

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSOKD
