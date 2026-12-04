/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
-- proof-setup: allow-public-import (`psBody`, `pureifyExpr`, `compPureCw`, `SetupFits32` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Native.PqLay
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Form1.BlobLenLe
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindAExprDep
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps

/-!
# Consolidated PrepStartSpk & KEOKRename Certificates (`AutoCompHaltedKindPrepStart`)

Untrusted, proofs only (`std3`). Consolidated internal support module.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart

open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy e2eMirrorSendEntryTy e2eModelInstTy
  e2eSidEqE guardCheckPrinOpkE guardCorrOkE guardFindBundleE guardOpkAvailableE)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (castExprTy drvTy liftE2EExpr liftPureOp
  prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables (E2EPureOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (fitB)
open Computational.Proofs.WordRAM.Form1.BlobLenLe (opCapL)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindCore (exprOps_mono
  kindOK_ret_unpack)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw
  compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (codecShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK lowerKindE_pure
  pureifyExpr rkPureOpW rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KEOK KEOK.ite_nq KindReach
  isPureE2EOp_of_qFree kindDrvShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp
  exprOps_exprUnInl exprUnInl)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (sessLeafCap)
open CryptoVerification.E2E.Costed (e2eOps)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Env Expr Ops Sig Ty Var atomicE2EOps
  atomicPureOps atomicSig bits bits_mono liftRen)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)

section S_PrepStartSpkCw

/-! ## Generic `ExprOps` transport lemmas -/

private theorem exprOps_castExprTy {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    ExprOps P (castExprTy h e) ↔ ExprOps P e := by
  cases h; exact Iff.rfl

section Lift

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → CryptoGames.LibsignalSession.PublicKey}

/-- If every operator of an `e2eOps` expression is pure and satisfies `Q ∘ liftPureOp`, then every
operator of its `liftE2EExpr` is an `atomicPureOps` operator satisfying `Q`. -/
theorem exprOps_liftE2EExpr_pure (Q : AtomicPureOp → Prop)
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (h : ExprOps (fun o => Sum.elim (fun p => Q (liftPureOp p)) (fun _ => False) o) e) :
    ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False))
      (liftE2EExpr (Pt := Pt) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih =>
    rcases o with p | c
    · exact (exprOps_castExprTy _ _).2 ⟨h.1, (exprOps_castExprTy _ _).2 (ih h.2)⟩
    · exact h.1.elim
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩

/-- `ExprOps` transport through `pureifyExpr`. -/
theorem exprOps_pureifyExpr_of (Q : AtomicPureOp → Prop)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t) (hp : ExprOps IsPureE2EOp e)
    (h : ExprOps (Sum.elim (Sum.elim Q (fun _ => False)) (fun _ => False)) e) :
    ExprOps Q (pureifyExpr e hp) :=
  exprOps_exprUnInl _ _ (exprOps_exprUnInl (P := Sum.elim Q (fun _ => False)) e _ h)

end Lift

/-! ## `psBody` -/

variable {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}

/-- The lifted `prepStartSpkE` body of `prepStartSpkClampedE`. -/
@[expose] def psBody (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ) :
    Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftCtx (Pt := Pt)
        [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          (CryptoVerification.E2E.Costed.sidT S)])
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
        (.opt (.prod (CryptoVerification.E2E.Costed.FinT S.N_id)
          (CryptoVerification.E2E.Costed.FinT S.N_recv)))) :=
  liftE2EExpr (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE (S := S) (ℓ := ℓ)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
      (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot) (.fst (.var .zero))
      (.snd (.var .zero)))

/-- `prepStartSpkClampedE` is `psBody` under one `letE`. -/
theorem prepStartSpkClampedE_eq_psBody [DecidableEq Pt] (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget)
    (qStart : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (sidE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)) :
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE (S := S) (ℓ := ℓ)
        (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) b qStart σE sidE =
      .letE (.pair σE sidE) (Expr.wkTop1 (psBody (S := S) MP b qStart)) := rfl

/-- Every operator of the (unlifted) `prepStartSpkE` body is pure, and among the finitely many pure
operator shapes it uses. -/
private theorem prepStartSpkE_ops (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ)
    (Q : AtomicPureOp → Prop) (R : ℕ → Prop)
    (hR : R S.N_id ∧ R S.N_recv ∧ R S.N_opk ∧ R S.N_no_opk ∧ R S.N_send_opk ∧ R S.N_send_no_opk)
    (hfe : ∀ n, R n → Q (.finEq n)) (hfv : ∀ n, R n → Q (.finVal n))
    (hpb : Q (.pbytesEq 32 32)) (hpb' : Q (.pbytesEq 1568 1568))
    (hpe : Q .pu32Eq) (hpo : Q .pu32OfNat) (hpt : Q .pu32ToNat) :
    ExprOps (fun o => Sum.elim (fun p => Q (liftPureOp p)) (fun _ => False) o)
      (Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE (S := S) (ℓ := ℓ)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := [.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          (CryptoVerification.E2E.Costed.sidT S)])
        (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
        (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot) (.fst (.var .zero))
        (.snd (.var .zero))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  simp [Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndIkB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    liftPureOp, ExprOps, hfe, hfv, hpb, hpb', hpe, hpo, hpt, h1, h2, h3, h4, h5, h6]

theorem psBody_pure (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ) :
    ExprOps IsPureE2EOp (psBody (S := S) MP b qStart) := by
  refine exprOps_mono ?_ _ (exprOps_liftE2EExpr_pure (fun _ => True) _
    (prepStartSpkE_ops MP b qStart (fun _ => True) (fun _ => True)
      ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ (fun _ _ => trivial) (fun _ _ => trivial)
      trivial trivial trivial trivial trivial))
  intro o ho
  rcases o with (o | o) | o
  · trivial
  · exact ho.elim
  · exact ho.elim

/-! ## Per-operator charge bounds -/

private theorem bits_div_256_eq_zero {n : ℕ} (h : n ≤ 2 ^ 32) : bits n / 256 = 0 := by
  have h1 : bits n ≤ bits (2 ^ 32) := bits_mono h
  have h2 : bits (2 ^ 32) = 33 := by
    simp only [bits, Nat.log_pow (by norm_num : 1 < 2)]
  omega

/-- The per-operator charge predicate of `psBody_cw`. -/
private abbrev CwOk (ℓ : ℕ) (Pt : Type) (G Nb K : ℕ) (o : AtomicPureOp) : Prop :=
  compPureCw ℓ Pt 16000 G Nb K o ≤ 27200 * (atomicPureOps ℓ Pt).cost o

private theorem cw_finEq (G Nb K : ℕ) {n : ℕ} (hn : n ≤ 2 ^ 32) :
    CwOk ℓ Pt G Nb K (.finEq n) := by
  have hb := bits_div_256_eq_zero hn
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost, hb]
  omega

private theorem cw_finVal (G : ℕ) {Nb : ℕ} (K : ℕ) (hNb : Nb ≤ 3839) {n : ℕ} (hn : n ≤ 2 ^ 32) :
    CwOk ℓ Pt G Nb K (.finVal n) := by
  have hb := bits_div_256_eq_zero hn
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost, hb]
  omega

private theorem cw_pbytesEq (G Nb K : ℕ) (m n : ℕ+) (hmn : 63 ≤ (m : ℕ) + n) :
    CwOk ℓ Pt G Nb K (.pbytesEq m n) := by
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost]
  omega

private theorem cw_pu32Eq (G Nb K : ℕ) : CwOk ℓ Pt G Nb K .pu32Eq := by
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost]
  omega

private theorem cw_pu32OfNat (G : ℕ) {Nb : ℕ} (K : ℕ) (hNb : Nb ≤ 3839) :
    CwOk ℓ Pt G Nb K .pu32OfNat := by
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost]
  omega

private theorem cw_pu32ToNat (G : ℕ) {Nb : ℕ} (K : ℕ) (hNb : Nb ≤ 3839) :
    CwOk ℓ Pt G Nb K .pu32ToNat := by
  simp only [CwOk, compPureCw, opCapL, Computational.Proofs.WordRAM.Form1.BlobLenLe.Ty.ioCapL,
    sessLeafCap, AtomicPureOp.cost]
  omega

theorem psBody_cw (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ) (G Nb K : ℕ)
    (hS : SignalPqxdh.SetupFits32 S) (hNb : Nb ≤ 3839)
    (hp : ExprOps IsPureE2EOp (psBody (S := S) MP b qStart)) :
    ExprOps (fun o => compPureCw ℓ Pt 16000 G Nb K o ≤ 27200 * (atomicPureOps ℓ Pt).cost o)
      (pureifyExpr (psBody (S := S) MP b qStart) hp) :=
  exprOps_pureifyExpr_of (CwOk ℓ Pt G Nb K) _ hp
    (exprOps_liftE2EExpr_pure (CwOk ℓ Pt G Nb K) _
      (prepStartSpkE_ops MP b qStart (CwOk ℓ Pt G Nb K) (fun n => n ≤ 2 ^ 32) hS
        (fun _ hn => cw_finEq G Nb K hn) (fun _ hn => cw_finVal G K hNb hn)
        (cw_pbytesEq G Nb K 32 32 (by decide)) (cw_pbytesEq G Nb K 1568 1568 (by decide))
        (cw_pu32Eq G Nb K) (cw_pu32OfNat G K hNb) (cw_pu32ToNat G K hNb)))

end S_PrepStartSpkCw

/-! ### KEOKRename -/

private theorem congrArg3 {α β γ δ : Type} (f : α → β → γ → δ)
    {a₁ a₂ : α} {b₁ b₂ : β} {c₁ c₂ : γ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    f a₁ b₁ c₁ = f a₂ b₂ c₂ := by
  subst ha hb hc; rfl

/-- `exprUnInl` commutes with renaming (copy of the private `HaltedKindSimBase` lemma). -/
theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t)
      (h : ExprOps PureifyOps.IsInlOp e)
      (h' : ExprOps PureifyOps.IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      intro h h'
      rcases o with o₁ | _
      · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
      · exact nomatch h.1
  | mulK k a iha => intro h h'; exact congrArg (Expr.mulK k) (iha ξ h h')
  | divK k a iha => intro h h'; exact congrArg (Expr.divK k) (iha ξ h h')
  | modK k a iha => intro h h'; exact congrArg (Expr.modK k) (iha ξ h h')
  | not a iha => intro h h'; exact congrArg Expr.not (iha ξ h h')
  | fst a iha => intro h h'; exact congrArg Expr.fst (iha ξ h h')
  | snd a iha => intro h h'; exact congrArg Expr.snd (iha ξ h h')
  | inl a iha => intro h h'; exact congrArg Expr.inl (iha ξ h h')
  | inr a iha => intro h h'; exact congrArg Expr.inr (iha ξ h h')
  | some a iha => intro h h'; exact congrArg Expr.some (iha ξ h h')
  | len a iha => intro h h'; exact congrArg Expr.len (iha ξ h h')
  | tconst a iha => intro h h'; exact congrArg Expr.tconst (iha ξ h h')
  | add a b iha ihb => intro h h'; exact congrArg₂ Expr.add (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | sub a b iha ihb => intro h h'; exact congrArg₂ Expr.sub (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | lt a b iha ihb => intro h h'; exact congrArg₂ Expr.lt (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | eqN a b iha ihb => intro h h'; exact congrArg₂ Expr.eqN (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | and a b iha ihb => intro h h'; exact congrArg₂ Expr.and (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | pair a b iha ihb => intro h h'; exact congrArg₂ Expr.pair (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | cons a b iha ihb => intro h h'; exact congrArg₂ Expr.cons (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | take a b iha ihb => intro h h'; exact congrArg₂ Expr.take (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | appendL K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.appendL K) (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | tget a b iha ihb => intro h h'; exact congrArg₂ Expr.tget (iha ξ h.1 h'.1) (ihb ξ h.2 h'.2)
  | letE a b iha ihb =>
      intro h h'; exact congrArg₂ Expr.letE (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | findB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.findB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | anyB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.anyB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | mapB K a b iha ihb =>
      intro h h'; exact congrArg₂ (Expr.mapB K) (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2 h'.2)
  | ite a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.ite (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | tset a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.tset (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1) (ihc ξ h.2.2 h'.2.2)
  | caseOpt a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseOpt (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | caseSum a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 Expr.caseSum (iha ξ h.1 h'.1) (ihb (liftRen ξ) h.2.1 h'.2.1)
        (ihc (liftRen ξ) h.2.2 h'.2.2)
  | foldrB K a b c iha ihb ihc =>
      intro h h'
      exact congrArg3 (Expr.foldrB K) (iha ξ h.1 h'.1) (ihb ξ h.2.1 h'.2.1)
        (ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2)

/-- Generalized form: `exprUnInl` of anything equal to a renaming is the renamed `exprUnInl`. -/
private theorem exprUnInl_of_eq_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀}
    {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps PureifyOps.IsInlOp e)
    (x : Expr (Ops.sum O₁ O₂) Δ t) (hx : x = e.renameM ξ)
    (h' : ExprOps PureifyOps.IsInlOp x) :
    exprUnInl x h' = (exprUnInl e h).renameM ξ := by
  subst hx
  exact exprUnInl_renameM ξ e h h'

/-- `pureifyExpr` commutes with renaming. -/
theorem pureifyExpr_renameM {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : ExprOps IsPureE2EOp e) (h' : ExprOps IsPureE2EOp (e.renameM ξ)) :
    pureifyExpr (e.renameM ξ) h' = (pureifyExpr e h).renameM ξ := by
  unfold pureifyExpr
  exact exprUnInl_of_eq_renameM ξ _ _ _
    (exprUnInl_renameM ξ e _ _) _

/-- Transport a pure `KEOK` certificate along a variable renaming `ξ`. -/
theorem KEOK.renameM_pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (hpure : ExprOps IsPureE2EOp e)
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (e.renameM ξ) Q' B := by
  have hpure' : ExprOps IsPureE2EOp (e.renameM ξ) := (exprOps_renameM e ξ).2 hpure
  unfold KEOK at h ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpure] at h
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (e.renameM ξ) hpure',
    pureifyExpr_renameM ξ e hpure hpure']
  exact h.renameM ξ hpull

/-- `Expr.wkTop1` corollary of `KEOK.renameM_pure`. -/
theorem KEOK.wkTop1_pure {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P₁ : Env [a] → Prop} {P : Env (a :: Γ) → Prop}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] t}
    (hpure : ExprOps IsPureE2EOp e)
    {Q₁ : Env [a] → t.denote → Prop} {Q : Env (a :: Γ) → t.denote → Prop} {B : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P₁ e Q₁ B)
    (hP : ∀ ρ, P ρ → P₁ (.cons (envHd ρ) .nil))
    (hQ : ∀ ρ y, Q₁ (.cons (envHd ρ) .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (Expr.wkTop1 e) Q B :=
  KEOK.renameM_pure _ hpure h (fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    refine ⟨.cons x .nil, hP _ hp', ⟨hρ'.1, trivial⟩, ?_, fun y hy => hQ _ y hy⟩
    intro u v
    cases v with
    | zero => rfl
    | succ v => nomatch v)

/-- Branch-sensitive `ite` rule for `KEOK` (handles both `qFree = true` and `qFree = false`). -/
theorem KEOK.ite {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {ec : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool}
    {ea eb : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    {Qc : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec Qc Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qc ρ true) ea Q Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ => P ρ ∧ Qc ρ false) eb Q Bbody)
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      ∀ (hpa : ExprOps IsPureE2EOp ea) (hpb : ExprOps IsPureE2EOp eb),
        exprWork (rkPureOpW ℓ Pt w) (pureifyExpr ea hpa) ρ ≤ Bbody ∧
        exprWork (rkPureOpW ℓ Pt w) (pureifyExpr eb hpb) ρ ≤ Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP) (.ite ec ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.ite ec ea eb) hq
    have hpc : ExprOps IsPureE2EOp ec := hp.1
    have hpa : ExprOps IsPureE2EOp ea := hp.2.1
    have hpb : ExprOps IsPureE2EOp eb := hp.2.2
    unfold KEOK at hc ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ec hpc] at hc
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hpb] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.ite ec ea eb) hp]
    refine KindOK.ret _ _ _
      (fun ρ hPρ hρ => by
        obtain ⟨hfc, hqc, _⟩ := kindOK_ret_unpack hc ρ hPρ hρ
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqc
        dsimp only [pureifyExpr, PureifyOps.exprUnInl, exprFitsW]
        have hev : (PureifyOps.exprUnInl (PureifyOps.exprUnInl ec _) _).eval ρ = ec.eval ρ :=
          HaltedKindSimBase.pureifyExpr_eval ec hpc ρ
        refine ⟨hfc, ?_⟩
        rw [hev]
        cases hx : ec.eval ρ with
        | true =>
            rw [hx] at hqc
            exact (kindOK_ret_unpack ha ρ ⟨hPρ, hqc⟩ hρ).1
        | false =>
            rw [hx] at hqc
            exact (kindOK_ret_unpack hb ρ ⟨hPρ, hqc⟩ hρ).1)
      (fun ρ hPρ hρ => by
        obtain ⟨_, hqc, _⟩ := kindOK_ret_unpack hc ρ hPρ hρ
        rw [HaltedKindSimBase.pureifyExpr_eval] at hqc
        rw [HaltedKindSimBase.pureifyExpr_eval (.ite ec ea eb) hp ρ]
        dsimp only [Expr.eval]
        cases hx : ec.eval ρ with
        | true =>
            rw [hx] at hqc
            have hqa := (kindOK_ret_unpack ha ρ ⟨hPρ, hqc⟩ hρ).2.1
            simpa [HaltedKindSimBase.pureifyExpr_eval] using hqa
        | false =>
            rw [hx] at hqc
            have hqb := (kindOK_ret_unpack hb ρ ⟨hPρ, hqc⟩ hρ).2.1
            simpa [HaltedKindSimBase.pureifyExpr_eval] using hqb)
      (fun ρ hPρ hρ => by
        obtain ⟨_, _, hwc⟩ := kindOK_ret_unpack hc ρ hPρ hρ
        dsimp only [rkSiteD] at hwc ⊢
        dsimp only [pureifyExpr, PureifyOps.exprUnInl, exprWork]
        obtain ⟨hwa, hwb⟩ := hwork ρ hPρ hρ hpa hpb
        exact Nat.add_le_add hwc (max_le hwa hwb))
  · exact KEOK.ite_nq (Bool.eq_false_iff.2 hq) hc ha hb

/-! ### PrepStartSpkGlue -/

theorem prepStartSpk_keok_of_body {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ' : List (Ty (atomicSig ℓ Pt))} {m qTot nIO qStart : ℕ} {b : QueryBudget} {B : ℕ}
    (hbody : ∀ B', 27200 * (psBody (S := S) MP (onlineClampedBudget b) qStart).cost ≤ B' →
      KEOK S ℓ w cap MP hWin qc Q_dom
        (Γ := [.prod (drvTy S ℓ Pt) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)])
        (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt)
          (kindDrvShp S ℓ nIO (min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1)
            (qTot - (m + 1))) (envHd ρ₁).1)
        (psBody (S := S) MP (onlineClampedBudget b) qStart) (fun _ _ => True) B')
    (hB : 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
        (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (envHd ρ).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) B := by
  rw [prepStartSpkClampedE_eq_psBody] at hB ⊢
  have hcost : 27200 * (psBody (S := S) MP (onlineClampedBudget b) qStart).cost ≤ B := by
    simp only [Expr.cost, Expr.wkTop1, _root_.ReductionDsl.Expr.renameM_cost] at hB
    omega
  have hpa : ExprOps IsPureE2EOp
      (Expr.pair (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))) := by
    simp [ExprOps]
  have h0 : ExprOps (fun _ => False)
      (Expr.pair (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))) := by
    simp [ExprOps]
  rw [← Nat.zero_add B]
  refine KEOK.letE
    (Qa := fun (ρ : Env (.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))
        (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ'))
      (y : (Ty.prod (drvTy S ℓ Pt) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)).denote) =>
        y = ((envHd ρ).1.1, (envHd ρ).2))
    (KEOK.pure _ hpa (fun ρ _ _ => ?_) (fun ρ _ _ => ?_) (fun ρ _ _ => ?_))
    (KEOK.wkTop1_pure (psBody_pure MP (onlineClampedBudget b) qStart)
      (hbody B hcost) (fun ρ hp => ?_) (fun _ _ _ => trivial))
  · rw [exprFitsW_pureifyExpr]
    simp [exprFitsW]
  · cases ρ
    rfl
  · rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpa h0)]
  · obtain ⟨⟨_, hR⟩, hQa⟩ := hp
    obtain ⟨_, hdrv, _⟩ := hR
    rcases ρ with _ | ⟨x, ρ⟩
    simp only [envHd, envTl] at hQa hdrv ⊢
    rw [hQa]
    exact hdrv

section S_PrepStartSpkSOKD

variable {S : Setup} {ℓ : ℕ} {Pt : Type}

theorem fits_of_le40 {w v : ℕ} (hw : 64 ≤ w) (h : v ≤ 2 ^ 40) : Fits w v := by
  unfold Fits
  calc v ≤ 2 ^ 40 := h
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem fits_op {w nIO A E : ℕ} (hFio : Fits w (w * (nIO + 2 ^ 20))) (hE : E = 0)
    (hA : 16 * (A + 1) ≤ nIO + 2 ^ 20) : Fits w (16 * w * (A + 2 ^ w * E + 1)) := by
  subst hE
  unfold Fits at *
  refine lt_of_le_of_lt ?_ hFio
  calc 16 * w * (A + 2 ^ w * 0 + 1) = w * (16 * (A + 1)) := by ring
    _ ≤ w * (nIO + 2 ^ 20) := Nat.mul_le_mul_left w hA

theorem bits_le32 {N : ℕ} (h : N ≤ 2 ^ 32) : _root_.ReductionDsl.bits (N - 1) ≤ 32 :=
  bits_le_of_lt_two_pow (by norm_num) (by omega)

section LiftOps
variable {P : SignalPqxdh.Primitives} {C : _root_.CryptoGames.LibsignalSession.Crypto}
  {K : CryptoVerification.LibsignalSpqrV1.MlKem}
  {decT : _root_.CryptoGames.LibsignalSession.PublicKey → Option Pt}
  {encT : Pt → _root_.CryptoGames.LibsignalSession.PublicKey}

theorem lift_finVal (n : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.finVal n).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.finVal n) a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.finVal n))) (liftE2EExpr a) := rfl
theorem lift_finEq (n : ℕ) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.finEq n).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.finEq n) a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.finEq n))) (liftE2EExpr a) := rfl
theorem lift_pbytesEq (m n : ℕ+) {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.pbytesEq m n).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp (.pbytesEq m n) a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.pbytesEq m n))) (liftE2EExpr a) := rfl
theorem lift_pu32Eq {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.pu32Eq).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pu32Eq a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.pu32Eq))) (liftE2EExpr a) := rfl
theorem lift_pu32OfNat {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.pu32OfNat).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pu32OfNat a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.pu32OfNat))) (liftE2EExpr a) := rfl
theorem lift_pu32ToNat {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a : Expr (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eOps ℓ P C K decT encT) Γ ((E2EPureOp.pu32ToNat).dom ℓ)) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .pu32ToNat a) =
      Expr.op (O := atomicE2EOps ℓ P C K decT encT) (.inl (.inl (_root_.ReductionDsl.AtomicPureOp.pu32ToNat))) (liftE2EExpr a) := rfl
end LiftOps

section Tight

/-- Tighten `pbytes w` block counts from the bit cap. -/
@[expose] def tightB : AtomicSort → ℕ × ℕ → ℕ × ℕ
  | .pbytes w, s => (s.2 / (9 * (w : ℕ)) + 1, s.2)
  | _, s => s

@[expose] def tightShp : (t : Ty (atomicSig ℓ Pt)) → Shp t → Shp t
  | .base b, s => tightB b s
  | .unit, s => s
  | .bool, s => s
  | .nat, s => s
  | .opt t, s => tightShp t s
  | .prod t u, s => (tightShp t s.1, tightShp u s.2)
  | .sum t u, s => (tightShp t s.1, tightShp u s.2)
  | .list t, s => (s.1, tightShp t s.2)
  | .tbl t, s => tightShp t s

theorem sat_tightB [BitCodec Pt] (b : AtomicSort) (s : ℕ × ℕ) (v : (atomicSig ℓ Pt).den b)
    (h : Sat (aEnc ℓ Pt) (.base b) s v) : Sat (aEnc ℓ Pt) (.base b) (tightB b s) v := by
  cases b with
  | pbytes w =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, h2⟩
    have hl := Computational.Proofs.WordRAM.Session.SessLiftSOK.aEnc_pbytes_length ℓ Pt w v
    have hw : 0 < (w : ℕ) := w.pos
    change (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤ s.2 / (9 * (w : ℕ)) + 1
    change (aEnc ℓ Pt (.pbytes w) v).length ≤ s.2 at h2
    rw [hl] at h2
    have e1 : (List.length (α := UInt8) v + (w : ℕ) - 1) / (w : ℕ) ≤
        (List.length (α := UInt8) v + (w : ℕ)) / (w : ℕ) := Nat.div_le_div_right (by omega)
    rw [Nat.add_div_right _ hw] at e1
    have e2 : List.length (α := UInt8) v / (w : ℕ) ≤ (s.2 / 9) / (w : ℕ) :=
      Nat.div_le_div_right (by omega)
    rw [Nat.div_div_eq_div_mul] at e2
    omega
  | _ => exact h

theorem sat_tightShp [BitCodec Pt] : ∀ (t : Ty (atomicSig ℓ Pt)) (s : Shp t) (v : t.denote),
    Sat (aEnc ℓ Pt) t s v → Sat (aEnc ℓ Pt) t (tightShp t s) v
  | .base b, s, v, h => sat_tightB b s v h
  | .unit, _, _, h => h
  | .bool, _, _, h => h
  | .nat, _, _, h => h
  | .opt _, _, none, _ => trivial
  | .opt t, s, some a, h => sat_tightShp t s a h
  | .prod t u, s, v, h => ⟨sat_tightShp t s.1 v.1 h.1, sat_tightShp u s.2 v.2 h.2⟩
  | .sum t _, s, .inl a, h => sat_tightShp t s.1 a h
  | .sum _ u, s, .inr a, h => sat_tightShp u s.2 a h
  | .list t, s, l, h => ⟨h.1, fun x hx => sat_tightShp t s.2 x (h.2 x hx)⟩
  | .tbl t, s, m, h => fun i => by simp only [tightShp]; exact sat_tightShp t s (m i) (h i)

end Tight

set_option hygiene false in
local macro "ps_unfold" : tactic => `(tactic| (
  dsimp only [psBody,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardFindBundleE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCheckPrinOpkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardOpkAvailableE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.guardCorrOkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eSidEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid, Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr, Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin, Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx, Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndIkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum]))

set_option hygiene false in
local macro "ps_skel" : tactic => `(tactic| (
  dsimp only [psBody,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.prepStartSpkE,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.bhE2EGuardE,
      
      
      
      
      
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidEqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat4EqE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInsts, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvInstMeta, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvConsumedOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.miSid, Computational.Proofs.E2E.Dsl.E2EStateRepr.miHdr, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbSends, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbBundles, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvBase, Computational.Proofs.E2E.Dsl.E2EStateRepr.drvCorrPrins, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.sidKeyE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.mkStepAPqxdhHooks, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndSpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndPqB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndIkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat3EqE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.nat2EqE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.finValE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum]))

set_option hygiene false in
local macro "hk_unfold" : tactic => `(tactic| (
  dsimp only [compPureGateHooks, Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExc,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExcB,
    Computational.Proofs.WordRAM.Compile.Interface.opFitsK, Caps]
  simp only [↓reduceIte, Bool.false_eq_true]))

set_option hygiene false in
local macro "hk_arith" : tactic => `(tactic| (
  dsimp only [_root_.ReductionDsl.Ty.ioCap, _root_.ReductionDsl.AtomicSort.ioCap, fitB,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, atomicPureOps,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.ofB,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessCap,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.lenCap] at *))

theorem finVal_ok [DecidableEq Pt] [Zero Pt] {w nIO G K n : ℕ} (hw64 : 64 ≤ w)
    (hFio : Fits w (w * (nIO + 2 ^ 20))) (hn : n ≤ 2 ^ 32)
    (s : Shp ((atomicPureOps ℓ Pt).dom (AtomicPureOp.finVal n))) (hs : fitB _ s ≤ 2 ^ 12) :
    Caps w _ ((compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp
        (AtomicPureOp.finVal n) s) ∧
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo
        (AtomicPureOp.finVal n) s + 1)) := by
  dsimp only [compPureGateHooks, Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.overrideHooks,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.isSessPureOverride,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureShp,
    Computational.Proofs.WordRAM.Compile.NatRangeHooks.genOpHooks,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compPureCallExc,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExc,
    Computational.Proofs.WordRAM.Session.SessLiftSOK.sessExcB,
    Computational.Proofs.WordRAM.Compile.Interface.opFitsK, Caps]
  simp only [↓reduceIte]
  have hb := bits_le32 hn
  refine ⟨fits_of_le40 hw64 (by omega), fits_op hFio (by omega) ?_⟩
  dsimp only [_root_.ReductionDsl.Ty.ioCap, _root_.ReductionDsl.AtomicSort.ioCap, fitB,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, atomicPureOps] at hs ⊢
  omega

/-- Operator-leaf obligation of `aExpr` at hooks `H`, operator `o`, operand shape `s`. -/
abbrev OpOk (w : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (o : AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o)) : Prop :=
  Caps w _ (H.opShp o s) ∧
    Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * (H.opIo o s + 1))

/-- The concrete gated hooks of `psBody`. -/
abbrev psH (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (w G K : ℕ) :
    OpHooks (atomicPureOps ℓ Pt) :=
  compPureGateHooks w 16000 G 3839 K
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)

theorem finEq_ok [DecidableEq Pt] [Zero Pt] {w nIO G K n : ℕ} (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (s : Shp ((atomicPureOps ℓ Pt).dom (AtomicPureOp.finEq n))) (hs : fitB _ s ≤ 2 ^ 20) :
    OpOk w (psH ℓ Pt w G K) (AtomicPureOp.finEq n) s := by
  dsimp only [OpOk, psH]
  hk_unfold
  refine ⟨trivial, fits_op hFio (by omega) ?_⟩
  hk_arith
  omega

theorem pu32Eq_ok [DecidableEq Pt] [Zero Pt] {w nIO G K : ℕ} (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (s : Shp ((atomicPureOps ℓ Pt).dom AtomicPureOp.pu32Eq)) :
    OpOk w (psH ℓ Pt w G K) AtomicPureOp.pu32Eq s := by
  dsimp only [OpOk, psH]
  hk_unfold
  refine ⟨trivial, fits_op hFio (by omega) ?_⟩
  hk_arith
  omega

theorem pu32ToNat_ok [DecidableEq Pt] [Zero Pt] {w nIO G K : ℕ} (hw64 : 64 ≤ w)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (s : Shp ((atomicPureOps ℓ Pt).dom AtomicPureOp.pu32ToNat)) (hs : fitB _ s ≤ nIO + 2 ^ 20) :
    OpOk w (psH ℓ Pt w G K) AtomicPureOp.pu32ToNat s := by
  dsimp only [OpOk, psH]
  hk_unfold
  have hb7 := bits_le32 (N := 2 ^ 32) le_rfl
  have hb8 : _root_.ReductionDsl.bits 4294967295 ≤ 32 := hb7
  refine ⟨fits_of_le40 hw64 (by omega), fits_op hFio (by omega) ?_⟩
  hk_arith
  omega

theorem pu32OfNat_ok [DecidableEq Pt] [Zero Pt] {w nIO G K : ℕ} (hw64 : 64 ≤ w)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (s : Shp ((atomicPureOps ℓ Pt).dom AtomicPureOp.pu32OfNat))
    (hb : _root_.ReductionDsl.bits s ≤ 32) :
    OpOk w (psH ℓ Pt w G K) AtomicPureOp.pu32OfNat s := by
  dsimp only [OpOk, psH]
  hk_unfold
  hk_arith
  refine ⟨fits_of_le40 hw64 (by omega), fits_op hFio (by omega) (by omega)⟩

theorem pbytesEq_ok [DecidableEq Pt] [Zero Pt] {w nIO G K : ℕ} {a : ℕ+}
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (s : Shp ((atomicPureOps ℓ Pt).dom (AtomicPureOp.pbytesEq a a)))
    (hs1 : (a : ℕ) * s.1.1 ≤ (nIO + 2 ^ 17) / 9 + 2 ^ 14)
    (hs2 : (a : ℕ) * s.2.1 ≤ (nIO + 2 ^ 17) / 9 + 2 ^ 14)
    (hx : (a : ℕ) * s.1.1 ≤ 16000 ∨ s.1.2 ≤ 144001 ∨ (a : ℕ) * s.2.1 ≤ 16000 ∨ s.2.2 ≤ 144001) :
    OpOk w (psH ℓ Pt w G K) (AtomicPureOp.pbytesEq a a) s := by
  dsimp only [OpOk, psH]
  hk_unfold
  refine ⟨trivial, fits_op hFio (by omega) ?_⟩
  hk_arith
  have hm : (a : ℕ) * max s.1.1 s.2.1 ≤ (nIO + 2 ^ 17) / 9 + 2 ^ 14 := by
    rcases Nat.le_total s.1.1 s.2.1 with h | h
    · rw [Nat.max_eq_right h]; exact hs2
    · rw [Nat.max_eq_left h]; exact hs1
  omega

theorem finVal_shp [DecidableEq Pt] [Zero Pt] {w G K n : ℕ}
    (s : Shp ((atomicPureOps ℓ Pt).dom (AtomicPureOp.finVal n))) :
    (psH ℓ Pt w G K).opShp (AtomicPureOp.finVal n) s = n - 1 := by
  dsimp only [psH]
  hk_unfold
  try rfl

attribute [local irreducible] compPureGateHooks

/-- The tightened `(drv, sid)` shape of the `psBody` context. -/
@[expose] def psShp (S : Setup) (ℓ : ℕ) (Pt : Type) (nIO nInst k : ℕ) :
    Shp (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
      (.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S))) :=
  tightShp _ (kindDrvShp S ℓ nIO nInst k, codecShp 0 _)

/-- Context of `psBody` after the guard's `eLet`. -/
abbrev psΓ (S : Setup) (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S),
   .prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)]

theorem psS_bSpk [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.1.2.1.2.2.1 = (2 ^ 17 / (9 * 32) + 1, 2 ^ 17) := rfl
theorem psS_bPq [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.1.2.1.2.2.2 = (2 ^ 17 / (9 * 1568) + 1, 2 ^ 17) := rfl
theorem psS_sSpk [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.1.2.2.1 = ((nIO + 2 ^ 17) / (9 * 32) + 1, nIO + 2 ^ 17) := rfl
theorem psS_sPq [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.1.2.2.2.2.2.2.1 = ((nIO + 2 ^ 17) / (9 * 1568) + 1, nIO + 2 ^ 17) := rfl

theorem psS_hA [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.2.2.2.1.2.2.1.2.1 = (2 ^ 17 / (9 * 32) + 1, 2 ^ 17) := rfl
theorem psS_hB [BitCodec Pt] {nIO nInst k : ℕ} :
    (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.2.2.1 = (2 ^ 17 / (9 * 32) + 1, 2 ^ 17) := rfl

/-- Segment: the inline `pbytesEq 32 32` (header ek) leaf under the `drvInsts` `eAny`. -/
theorem psSeg_hdrEk [BitCodec Pt] [DecidableEq Pt] [Zero Pt] {w G K nIO nInst k : ℕ}
    (hFio : Fits w (w * (nIO + 2 ^ 20))) :
    OpOk w (psH ℓ Pt w G K) (AtomicPureOp.pbytesEq 32 32)
      ((psShp S ℓ Pt nIO nInst k).1.2.2.2.1.2.2.1.2.1, (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.2.2.1) :=
  pbytesEq_ok hFio _ (by simp only [psS_hA, PNat.val_ofNat]; omega)
    (by simp only [psS_hB, PNat.val_ofNat]; omega) (by simp only [psS_hA, PNat.val_ofNat]; omega)

/-- The `pbytesEq 32 32` leaf inside `guardCheckPrinOpkE` (bundle opk vs. principal opk). -/
theorem psCP_bEq [DecidableEq Pt] [Zero Pt] {w G K nIO : ℕ}
    (hFio : Fits w (w * (nIO + 2 ^ 20))) :
    OpOk w (psH ℓ Pt w G K) (AtomicPureOp.pbytesEq 32 32)
      ((2 ^ 17 / (9 * 32) + 1, 2 ^ 17), (nIO + 2 ^ 17) / (9 * 32) + 1, nIO + 2 ^ 17) :=
  pbytesEq_ok hFio _ (by simp only [PNat.val_ofNat]; omega)
    (by simp only [PNat.val_ofNat]; omega) (by simp only [PNat.val_ofNat]; omega)

set_option hygiene false in
local macro "ps_side" : tactic => `(tactic| first
  | omega
  | exact Nat.le_of_ble_eq_true rfl
  | exact Or.inl (Nat.le_of_ble_eq_true rfl)
  | exact Or.inr (Or.inl (Nat.le_of_ble_eq_true rfl))
  | exact Or.inr (Or.inr (Or.inl (Nat.le_of_ble_eq_true rfl)))
  | exact Or.inr (Or.inr (Or.inr (Nat.le_of_ble_eq_true rfl)))
  | (rw [finVal_shp]; exact bits_le32 (by omega))
  | (dsimp only [AEnv.get, AEnv.get_zero, AEnv.get_succ, psShp, tightShp, tightB, kindDrvShp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, codecShp,
          Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, fitB,
          _root_.ReductionDsl.AtomicPureOp.dom, atomicPureOps, PNat.val_ofNat] <;> omega))

set_option hygiene false in
local macro "ps_sideF" : tactic => `(tactic| first
  | omega
  | (guard_target = _root_.ReductionDsl.bits _ ≤ 32; rw [finVal_shp]; exact bits_le32 (by omega))
  | (simp only [psS_bSpk, psS_bPq, psS_sSpk, psS_sPq, PNat.val_ofNat]; omega)
  | exact Nat.le_of_ble_eq_true rfl)

set_option hygiene false in
local macro "ps_leaf" : tactic => `(tactic| first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target =ₛ Fits w 0; exact fits_of_le40 hw64 (Nat.zero_le _))
    | (guard_target =ₛ Fits w 1; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 2; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 3; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 4; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w b.q_total; exact hqF)
    | (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.finVal _) _)
       refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.finVal _) _ + 1))
       refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> ps_side)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.finEq _) _)
       refine (finEq_ok hFio _ ?_).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.finEq _) _ + 1))
       refine (finEq_ok hFio _ ?_).2 <;> ps_side)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32Eq) _)
       refine (pu32Eq_ok hFio _).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32Eq) _ + 1))
       refine (pu32Eq_ok hFio _).2 <;> ps_side)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32OfNat) _)
       refine (pu32OfNat_ok hw64 hFio _ ?_).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32OfNat) _ + 1))
       refine (pu32OfNat_ok hw64 hFio _ ?_).2 <;> ps_side)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32ToNat) _)
       refine (pu32ToNat_ok hw64 hFio _ ?_).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32ToNat) _ + 1))
       refine (pu32ToNat_ok hw64 hFio _ ?_).2 <;> ps_side)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pbytesEq _ _) _)
       refine (pbytesEq_ok hFio _ ?_ ?_ ?_).1 <;> ps_side)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pbytesEq _ _) _ + 1))
       refine (pbytesEq_ok hFio _ ?_ ?_ ?_).2 <;> ps_side)
)

set_option hygiene false in
local macro "ps_leafF" : tactic => `(tactic| first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target =ₛ Fits w 0; exact fits_of_le40 hw64 (Nat.zero_le _))
    | (guard_target =ₛ Fits w 1; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 2; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 3; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 4; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w b.q_total; exact hqF)
    | (guard_target = Fits w (min _ _); exact lt_of_le_of_lt (by omega) hqF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.finVal _) _)
       refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.finVal _) _ + 1))
       refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> ps_sideF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.finEq _) _)
       refine (finEq_ok hFio _ ?_).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.finEq _) _ + 1))
       refine (finEq_ok hFio _ ?_).2 <;> ps_sideF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32Eq) _)
       refine (pu32Eq_ok hFio _).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32Eq) _ + 1))
       refine (pu32Eq_ok hFio _).2 <;> ps_sideF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32OfNat) _)
       refine (pu32OfNat_ok hw64 hFio _ ?_).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32OfNat) _ + 1))
       refine (pu32OfNat_ok hw64 hFio _ ?_).2 <;> ps_sideF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pu32ToNat) _)
       refine (pu32ToNat_ok hw64 hFio _ ?_).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pu32ToNat) _ + 1))
       refine (pu32ToNat_ok hw64 hFio _ ?_).2 <;> ps_sideF)
    | (guard_target = Caps w _ ((psH ℓ Pt w G K).opShp (AtomicPureOp.pbytesEq _ _) _)
       refine (pbytesEq_ok hFio _ ?_ ?_ ?_).1 <;> ps_sideF)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((psH ℓ Pt w G K).opIo (AtomicPureOp.pbytesEq _ _) _ + 1))
       refine (pbytesEq_ok hFio _ ?_ ?_ ?_).2 <;> ps_sideF)
)

set_option hygiene false in
local macro "hs_tac" : tactic => `(tactic| exact Nat.le_of_ble_eq_true rfl)

/-- Segment: `e2eSidEqE (miSid d) (sid ps)` under the first `eAny` over `drvInsts`. -/
theorem psSeg_sidInst [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (w G K nIO nInst k : ℕ) (hw : RAMWordWindow w) (hS : SignalPqxdh.SetupFits32 S)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (e2eSidEqE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := e2eModelInstTy S ℓ :: psΓ S ℓ)
        (.fst (.var .zero)) (.snd (.var (.succ .zero))))))
    (q : ExprOps IsInlOp (exprUnInl _ p)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (psShp S ℓ Pt nIO nInst k).1.2.2.2.1.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil)))
      (exprUnInl (exprUnInl _ p) q)).2 := by
  ps_unfold
  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
  dsimp only [aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hw.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target =ₛ Fits w 0; exact fits_of_le40 hw64 (Nat.zero_le _))
    | (guard_target =ₛ Fits w 1; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 2; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target =ₛ Fits w 3; exact fits_of_le40 hw64 (by norm_num))
    | (guard_target = Caps w _ _
       refine (finVal_ok hw64 hFio ?_ _ ?_).1
       · omega
       · hs_tac)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * _)
       refine (finVal_ok hw64 hFio ?_ _ ?_).2
       · omega
       · hs_tac)

abbrev psΓs (S : Setup) (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  e2eMirrorSendEntryTy S ℓ :: psΓ S ℓ

/-- Segment: `e2eSidEqE (.fst sbh) (sid ps)` under the sends-`eFind`. -/
theorem psSeg_sidSend [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (w G K nIO nInst k : ℕ) (hw : RAMWordWindow w) (hS : SignalPqxdh.SetupFits32 S)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (e2eSidEqE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ)
        (.fst (.var .zero)) (.snd (.var (.succ .zero))))))
    (q : ExprOps IsInlOp (exprUnInl _ p)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil)))
      (exprUnInl _ q)).2 := by
  ps_unfold
  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
  dsimp only [aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hw.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals ps_leaf

/-- Segment: `guardFindBundleE` validity. -/
theorem psSeg_findBundle [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (w G K nIO nInst k : ℕ) (hw : RAMWordWindow w)
    (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total) (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p0 : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ) (min b.q_total S.N_spk_tot)
        (.fst (.snd (.fst (.fst (.var (.succ .zero)))))) (.fst (.snd (.var .zero)))
        (.snd (.snd (.var .zero))))))
    (q0 : ExprOps IsInlOp (exprUnInl _ p0)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).2 := by
  ps_unfold

  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
  dsimp only [aExpr, AEnv.get, AEnv.get_zero, AEnv.get_succ,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hw.1
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  and_intros
  all_goals ps_leafF

/-- Context inside the bundle-`eCaseOpt` (binder `uj`). -/
abbrev psΓu (S : Setup) (ℓ : ℕ) : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
  .prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
    (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)
    :: psΓs S ℓ

set_option hygiene false in
local macro "psshp_unfold" : tactic => `(tactic| dsimp only [psShp, tightShp, tightB, kindDrvShp,
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, codecShp,
  Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, Shp.max, Shp.zero])

theorem psP_bik {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.1.2.1 = ((500, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold
theorem psP_bopk {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.1.2.2 = ((2 ^ 17 / (9 * 32) + 1, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold; rfl
theorem psP_c1 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.1.2.1.1 = ((500, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold
theorem psP_c2 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.1.2.1.2.1 = ((500, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold
theorem psP_c3 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.1.2.1.2.2 = ((500, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold
theorem psP_c4 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.1.2.2 = ((2 ^ 17 / (9 * 32) + 1, 2 ^ 17) : ℕ × ℕ) := by psshp_unfold; rfl
theorem psP_d1 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.1.1 = (((nIO + 2 ^ 17) / (9 * 32) + 1, nIO + 2 ^ 17) : ℕ × ℕ) := by psshp_unfold; rfl
theorem psP_d2 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.1.2.2.2.2.1.1 = ((nIO + 500, nIO + 2 ^ 17) : ℕ × ℕ) := by psshp_unfold
theorem psP_d3 {nIO nInst k : ℕ} : (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2.2.1.2.2.2.2.1.2 = (((nIO + 2 ^ 17) / (9 * 32) + 1, nIO + 2 ^ 17) : ℕ × ℕ) := by psshp_unfold; rfl

theorem psU_fit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (w G K nIO nInst k : ℕ)
    (p0 : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ) (min b.q_total S.N_spk_tot)
        (.fst (.snd (.fst (.fst (.var (.succ .zero)))))) (.fst (.snd (.var .zero)))
        (.snd (.snd (.var .zero))))))
    (q0 : ExprOps IsInlOp (exprUnInl _ p0)) :
    fitB _ (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1 ≤ 2 ^ 12 := by
  dsimp only [guardFindBundleE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eFind,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step]
  dsimp only [liftE2EExpr]
  dsimp only [exprUnInl]
  dsimp only [aExpr, AEnv.get, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  simp only [AEnv.get, psΓs, psΓ]
  dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB]
  omega

set_option hygiene false in
local macro "ps_side2" : tactic => `(tactic| first
  | omega
  | (simp only [PNat.val_ofNat]; omega)
  | (guard_target = _root_.ReductionDsl.bits _ ≤ 32; rw [finVal_shp]; exact bits_le32 (by omega))
  | (dsimp only [fitB, _root_.ReductionDsl.AtomicPureOp.dom, atomicPureOps, PNat.val_ofNat,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT]; omega)
  | (dsimp only [fitB, _root_.ReductionDsl.AtomicPureOp.dom, atomicPureOps, PNat.val_ofNat,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT] at hU ⊢; omega))

set_option hygiene false in
local macro "ps_leaf2" : tactic => `(tactic| first
    | (guard_target =ₛ True; exact True.intro)
    | (guard_target =ₛ Fits w b.q_total; exact hqF)
    | (guard_target =ₛ Fits w (min b.q_total S.N_opk_tot); exact lt_of_le_of_lt (Nat.min_le_left _ _) hqF)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp (AtomicPureOp.finEq S.N_id) _)
       refine (finEq_ok hFio _ ?_).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo (AtomicPureOp.finEq S.N_id) _ + 1))
       refine (finEq_ok hFio _ ?_).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp (AtomicPureOp.finEq S.N_recv) _)
       refine (finEq_ok hFio _ ?_).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo (AtomicPureOp.finEq S.N_recv) _ + 1))
       refine (finEq_ok hFio _ ?_).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp (AtomicPureOp.finVal S.N_opk) _)
       refine (finVal_ok hw64 hFio ?_ _ ?_).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo (AtomicPureOp.finVal S.N_opk) _ + 1))
       refine (finVal_ok hw64 hFio ?_ _ ?_).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp AtomicPureOp.pu32Eq _)
       refine (pu32Eq_ok hFio _).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo AtomicPureOp.pu32Eq _ + 1))
       refine (pu32Eq_ok hFio _).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp AtomicPureOp.pu32OfNat _)
       refine (pu32OfNat_ok hw64 hFio _ ?_).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo AtomicPureOp.pu32OfNat _ + 1))
       refine (pu32OfNat_ok hw64 hFio _ ?_).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp AtomicPureOp.pu32ToNat _)
       refine (pu32ToNat_ok hw64 hFio _ ?_).1 <;> try ps_side2)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo AtomicPureOp.pu32ToNat _ + 1))
       refine (pu32ToNat_ok hw64 hFio _ ?_).2 <;> try ps_side2)
    | (guard_target = Caps w _ ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opShp (AtomicPureOp.pbytesEq 32 32) _)
       exact (psCP_bEq hFio).1)
    | (guard_target = Fits w (Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w * ((compPureGateHooks w 16000 G 3839 K (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)).opIo (AtomicPureOp.pbytesEq 32 32) _ + 1))
       exact (psCP_bEq hFio).2))

/-- Segment (H6): `guardCheckPrinOpkE` validity. -/
theorem psSeg_checkPrinOpk [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (w G K nIO nInst k : ℕ) (hw : RAMWordWindow w)
    (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p0 : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ) (min b.q_total S.N_spk_tot)
        (.fst (.snd (.fst (.fst (.var (.succ .zero)))))) (.fst (.snd (.var .zero)))
        (.snd (.snd (.var .zero))))))
    (q0 : ExprOps IsInlOp (exprUnInl _ p0))
    (p : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardCheckPrinOpkE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓu S ℓ) b.q_total (min b.q_total S.N_opk_tot)
        (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero) (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps IsInlOp (exprUnInl _ p)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (t := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
          (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
        (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))))
      (exprUnInl _ q)).2 := by
  have hU := psU_fit MP b w G K nIO nInst k p0 q0
  generalize (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1 = U at hU ⊢
  dsimp only [guardCheckPrinOpkE, Computational.Proofs.E2E.Dsl.E2EStateRepr.bhBaseOpkOkE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndIkB,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.mbPrins, Computational.Proofs.E2E.Dsl.E2EStateRepr.mbOpks]
  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [exprUnInl]
  dsimp only [aExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  simp only [AEnv.get, psΓu, psΓs, psΓ]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hw64 : 64 ≤ w := hw.1
  simp only [psP_bik, psP_bopk, psP_c1, psP_c2, psP_c3, psP_c4, psP_d1, psP_d2, psP_d3]
  and_intros
  all_goals ps_leaf2

/-- Segment (H6): `guardOpkAvailableE` validity. -/
theorem psSeg_opkAvailable [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart w G K nIO nInst k : ℕ) (hw : RAMWordWindow w)
    (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p0 : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ) (min b.q_total S.N_spk_tot)
        (.fst (.snd (.fst (.fst (.var (.succ .zero)))))) (.fst (.snd (.var .zero)))
        (.snd (.snd (.var .zero))))))
    (q0 : ExprOps IsInlOp (exprUnInl _ p0))
    (p : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardOpkAvailableE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓu S ℓ)
        (min qStart (min b.q_total S.N_send_tot)) b.q_total
        (.fst (.snd (.snd (.snd (.snd (.fst (.var (.succ (.succ .zero)))))))))
        (.snd (.fst (.snd (.snd (.fst (.var (.succ (.succ .zero))))))))
        (.var .zero) (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps IsInlOp (exprUnInl _ p)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (t := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
          (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
        (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))))
      (exprUnInl _ q)).2 := by
  have hU := psU_fit MP b w G K nIO nInst k p0 q0
  generalize (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1 = U at hU ⊢
  dsimp only [guardOpkAvailableE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespPrin,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imRespSpkIdx,
    Computational.Proofs.E2E.Dsl.E2EStateRepr.imOpkId]
  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pu32Eq, lift_pu32ToNat]
  dsimp only [exprUnInl]
  dsimp only [aExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  simp only [AEnv.get, psΓu, psΓs, psΓ]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hw64 : 64 ≤ w := hw.1
  and_intros
  all_goals first
    | (guard_target =ₛ Fits w (min qStart (min b.q_total S.N_send_tot))
       exact lt_of_le_of_lt (le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) hqF)
    | ps_leaf2
  all_goals (dsimp only [psShp, kindDrvShp, codecShp,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap,
      tightShp, tightB, Shp.max, Shp.zero, fitB, PNat.val_ofNat,
      _root_.ReductionDsl.AtomicPureOp.dom, atomicPureOps,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftSort,
      Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eInstMetaTy,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT] at hU ⊢; omega)

/-- Segment (H6): `guardCorrOkE` validity. -/
theorem psSeg_corrOk [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (w G K nIO nInst k : ℕ) (_hw : RAMWordWindow w)
    (_hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (p0 : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardFindBundleE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓs S ℓ) (min b.q_total S.N_spk_tot)
        (.fst (.snd (.fst (.fst (.var (.succ .zero)))))) (.fst (.snd (.var .zero)))
        (.snd (.snd (.var .zero))))))
    (q0 : ExprOps IsInlOp (exprUnInl _ p0))
    (p : ExprOps IsInlOp (liftE2EExpr (Pt := Pt)
      (guardCorrOkE (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := psΓu S ℓ) b.q_total
        (.fst (.snd (.fst (.var (.succ (.succ .zero)))))) (.fst (.var .zero))
        (.fst (.snd (.var (.succ .zero)))))))
    (q : ExprOps IsInlOp (exprUnInl _ p)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (t := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy (Pt := Pt)
          (.prod (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_id)
            (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT S.N_recv)))
        (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))) (exprUnInl _ q0)).1
        (.cons (psShp S ℓ Pt nIO nInst k).1.1.2.2.2.2
        (.cons (psShp S ℓ Pt nIO nInst k) (.cons (psShp S ℓ Pt nIO nInst k) .nil))))
      (exprUnInl _ q)).2 := by
  dsimp only [guardCorrOkE, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eAny, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.refl, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.step,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bndOpkB]
  dsimp only [liftE2EExpr, lift_finEq]
  dsimp only [exprUnInl]
  dsimp only [aExpr, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  simp only [AEnv.get, psΓu, psΓs, psΓ]
  have hU := psU_fit MP b w G K nIO nInst k p0 q0
  and_intros
  all_goals try (guard_target =ₛ True; exact True.intro)
  all_goals try (guard_target =ₛ Fits w b.q_total; exact hqF)
  all_goals try refine (finEq_ok hFio _ ?_).1
  all_goals try refine (finEq_ok hFio _ ?_).2
  all_goals (dsimp only [psShp, kindDrvShp, codecShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr.kindUniformShp, Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.baseCap, tightShp, tightB, Shp.max, Shp.zero, fitB,
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftTy,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT] at hU ⊢; omega)

theorem psBody_aExpr_ok [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart w G K nIO nInst k : ℕ)
    (hw : RAMWordWindow w) (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hp : ExprOps IsPureE2EOp (psBody (S := S) MP b qStart)) :
    (aExpr w (compPureGateHooks w 16000 G 3839 K
        (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt))
      (.cons (tightShp _ (kindDrvShp S ℓ nIO nInst k, codecShp 0 _)) .nil)
      (pureifyExpr (psBody (S := S) MP b qStart) hp)).2 := by
  ps_skel
  dsimp only [liftE2EExpr, lift_finVal, lift_finEq, lift_pbytesEq, lift_pu32Eq, lift_pu32OfNat,
    lift_pu32ToNat]
  dsimp only [pureifyExpr, Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.exprUnInl]
  dsimp only [aExpr, AEnv.get,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  have hw64 : 64 ≤ w := hw.1
  repeat' (with_reducible apply And.intro)
  all_goals try (guard_target =ₛ True; exact True.intro)
  all_goals try (guard_target =ₛ Fits w (min b.q_total S.N_send_tot)
                 exact lt_of_le_of_lt (Nat.min_le_left _ _) hqF)
  all_goals try (guard_target =ₛ Fits w (min qStart (min b.q_total S.N_send_tot))
                 exact lt_of_le_of_lt (le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)) hqF)
  dsimp only [AEnv.get_zero, AEnv.get_succ] at *
  · exact psSeg_sidInst MP w G K nIO nInst k hw hS hFio _ _
  · exact psSeg_sidSend MP w G K nIO nInst k hw hS hFio _ _
  · exact (psSeg_hdrEk hFio).1
  · exact (psSeg_hdrEk hFio).2
  · exact psSeg_findBundle MP b w G K nIO nInst k hw hS hqF hFio _ _
  · exact psSeg_checkPrinOpk MP b w G K nIO nInst k hw hS hqF hFio _ _ _ _
  · exact psSeg_opkAvailable MP b qStart w G K nIO nInst k hw hS hqF hFio _ _ _ _
  · exact psSeg_corrOk MP b w G K nIO nInst k hw hS hqF hFio _ _ _ _

theorem psBody_keok {w cap : ℕ} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin))}
    {Q_dom : ∀ g : (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin)).Tag,
      ((Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin)).dom g).denote → Prop}
    {b : QueryBudget} {qStart nIO nInst k B' : ℕ}
    (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w b.q_total)
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hB : 27200 * (psBody (S := S) MP b qStart).cost ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := [.prod (drvTy S ℓ Pt) (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)])
      (fun ρ₁ => Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShp S ℓ nIO nInst k)
        (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd ρ₁).1)
      (psBody (S := S) MP b qStart) (fun _ _ => True) B' :=
  KEOK.pure_aExpr_cost hWin 16000 0 3839 0 27200
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks ℓ Pt)
    (Computational.Proofs.WordRAM.Session.SessLiftSOK.sessPureHooks_sound ℓ Pt hPt)
    (.cons (tightShp _ (kindDrvShp S ℓ nIO nInst k, codecShp 0 _)) .nil)
    (psBody (S := S) MP b qStart) (psBody_pure MP b qStart)
    (fun ρ hp _ => by
      rcases ρ with _ | ⟨x, ρ⟩
      exact ⟨sat_tightShp _ _ x ⟨hp,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat.sat_sid hS 0 x.2⟩,
        by cases ρ; exact True.intro⟩)
    (psBody_aExpr_ok MP b qStart w 0 0 nIO nInst k hWin hS hqF hFio _)
    (psBody_cw MP b qStart 0 3839 0 hS le_rfl _) hB (fun _ _ _ _ => trivial)

/-- **`prepStartSpk_kindOK`**: the `prepStartSpkClampedE` arm of `kindHandleHalted` (state context
`(drv × sessions) × sid :: Γ'`), under `m < qTot ∧ KindReach … (m+1)`, for any `B ≥ 27200 * cost`. -/
theorem prepStartSpk_kindOK {w cap : ℕ} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin))}
    {Q_dom : ∀ g : (Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin)).Tag,
      ((Computational.Proofs.WordRAM.Form1.Composition.Inst1.compKindIface S ℓ Pt MP w
        (Computational.Proofs.WordRAM.Form1.Composition.Inst1.hwPos hWin)).dom g).denote → Prop}
    {Γ' : List (Ty (atomicSig ℓ Pt))} {m qTot nIO qStart : ℕ} {b : QueryBudget} {B : ℕ}
    (hS : SignalPqxdh.SetupFits32 S) (hqF : Fits w (min b.q_on b.q_total))
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hB : 27200 * (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget b) qStart
        (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.sessHTy ℓ Pt)))
          (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
        (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom
      (Γ := .prod (.prod (drvTy S ℓ Pt) (.list (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.sessHTy ℓ Pt)))
        (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ')
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1)
        (Computational.Proofs.WordRAM.Session.Fig8LiftSOK.envHd ρ).1)
      (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.prepStartSpkClampedE (S := S) (ℓ := ℓ)
        (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) B := by
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, h⟩ := hPtW
    intro p
    rw [h p]
    omega
  exact prepStartSpk_keok_of_body
    (fun B' hB' => psBody_keok hWin hS hqF hFio hPt hB') hB

end S_PrepStartSpkSOKD

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
