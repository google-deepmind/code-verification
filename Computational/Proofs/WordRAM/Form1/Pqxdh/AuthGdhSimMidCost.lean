/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuHeadlineT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthChalLeaf  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Compile.CompXBExactV
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSharedArmsReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.PqTagCapLeavesClosed
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindSigGdhBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostOn
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKCostRo

/-!
# Canonical `Auth.gdh` (`canonAuTGdhR`) `RedGenOK1HT`, Tight `costAtS`, & `hp ≤ hm` (`AuthGdhSimMidCost`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost

open OracleComp OracleSpec
open _root_.MainSecurity (Fits RAMMacros)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec PB Ty Var pqAtomicOps
  pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec pqAuthSigAndDdhIface
  sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2ShadowStTy
  a1gArm_roQuery)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_roRootQueryH)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthSigDdhTag CanonWidths
  ansBridgeReSamp mapQueryComp pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (canonAuthNatFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthSplitNums canonAuthSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG auAuthSigDdhCapG_le
  nativeAnsAG pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC canonAuTruncQuery canonAuTruncR canonAuTruncR_queriesIn redOpsB_canonAuTruncR_pqAuthMFOpB pureEval?_canonAuTruncQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (cost_canonKiTruncQuery_ki)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp mapQueryRed querySerReSamp
  pqAuthSigDdhW_ofQ_toQ)

/-- Exposed local alias for `CanonAuFuelsT.canonAuTGdhR`. -/
noncomputable abbrev localCanonAuTGdhR (S : Setup) (b : QueryBudget)
    (w : ℕ) (hw : 0 < w) :=
  CanonAuFuelsT.canonAuTGdhR S b w hw

/-- Generic `pqAuthEMF` 1-stage `RedGenOK1HT` on `canonKiTruncR` with per-tag
`pqECNatAuthSigDdhCapG`. -/
theorem canonKiTrunc_pqAuthEMFG_redGenOK1HT {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w cap : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqAuthMFOpB R = true) :
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.RedGenOK1HT
      (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w
      RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthSigDdhCapG cap)) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) cap)
      (reSampR (pqBaseSampFn w (by omega)) (canonAuTruncR W R)) := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthSigAndDdhIface f).smp =
      Computational.Proofs.WordRAM.Compile.PqSampR.pqSampR w (by omega) := rfl
  let _ := ((pqAuthSigDdhWireSecW W).reSamp f).domCodec
  let _ := ((pqAuthSigDdhWireSecW W).reSamp f).pairCodec
  have hO' : redOpsB pqAuthMFOpB (reSampR f (canonAuTruncR W R)) = true := by
    rw [KeyIndKernelSim.redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB]
    exact hO
  have hQ0 := canonAuTruncR_queriesIn W R
  have hQ : CanonComp.RedQueriesArgIn (I := reSampI pqAuthSigAndDdhIface f)
      (fun g _ => CanonAuthSigDdhTag W g) (reSampR f (canonAuTruncR W R)) := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [reSampR]
      exact (CanonComp.queriesArgIn_reSampC f (U := fun g _ => CanonAuthSigDdhTag W g)
        (canonAuTruncR W R).init).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.init)
    · dsimp only [reSampR]
      exact (CanonComp.queriesArgIn_reSampC f (U := fun g _ => CanonAuthSigDdhTag W g)
        (canonAuTruncR W R).handle).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.handle)
    · dsimp only [reSampR]
      exact (CanonComp.queriesArgIn_reSampC f (U := fun g _ => CanonAuthSigDdhTag W g)
        (canonAuTruncR W R).finish).mpr (CanonComp.QueriesArgIn.of_queriesIn _ hQ0.finish)
  have hqc := PqCanonTouchedAt.pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35)
    (M := RAMMacros.none)
    Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_primSigDdh_domain
    (querySerReSamp (pqAuthSigDdhQuerySer (w := w) (by omega)) f)
    (PqCanonTouchedAt.querySerReSamp_t _ f
      (Computational.Proofs.WordRAM.Compile.Touched.Queries.pqAuthSigDdhQuerySer_t (by omega)))
    ((pqAuthSigDdhWireSecW W).reSamp f)
    (fun g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) (by omega)
    (fun g => fits_mono (auAuthSigDdhCapG_le h18 g) hcap)
    (fun g _ => CanonAuthSigDdhTag W g)
    (fun g x hg => pqAuthSigDdhW_ofQ_toQ W g hg x)
  exact PqCanonTouchedAt.gen_of_asmOps_argOnHT (pqAuthEMF w)
    (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR w (by omega) hI) _
    Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteCompMapCfmCode
    (fun g _ => CanonAuthSigDdhTag W g) (reSampR f (canonAuTruncR W R))
    (Computational.Proofs.WordRAM.Compile.Touched.ExprComp.pqAuthEMF_extOKOnT_opB_closed w 35 hw64
      (by decide) RAMMacros.none)
    (Computational.Proofs.WordRAM.Compile.Touched.Samplers.atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc
    (Computational.Proofs.WordRAM.Compile.Touched.CompLoops.concreteCompMapCfmCode_okHT _ le_rfl)
    hQ (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ hO') (by decide) (by omega)

/-- Closed parametric-`cap` `RedGenOK1HT` for `localCanonAuTGdhR`. -/
theorem localCanonAuTGdh_redGenOK1HT_cap (S : Setup) (b : QueryBudget) {w cap : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (h18 : 2 ^ 18 ≤ cap) (hcap : Fits w cap) :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt.RedGenOK1HT
      (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w
      RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthSigDdhCapG cap)) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) cap)
      (localCanonAuTGdhR S b w (by omega)) :=
  canonKiTrunc_pqAuthEMFG_redGenOK1HT tightWidths w cap hw64 hw192 h18 hcap
    (clampIn1 (a1g2KindProgH S b))
    (by rw [PqCanonClampIn.redOpsB_pqAuthMFOpB_clampIn1]; exact PqCanonMFOps.a1g2H_pqAuthMFOpB S b)

/-- Tag range for offline RO arms (`roQuery`, `roRootQuery`): only `PTag`/`sign` (`58 ×`),
`rootCreateChain` (`1 ×`), or `ddh` (`1 ×`), so `canonKiTruncQuery` costs at most `58 ×`! -/
@[expose] def TightRoAuthSigDdhTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl pt) => CanonComp.AuthPTagInRange tightWidths (.inl pt)
  | .inl (.inr .rootCreateChain) => True
  | .inl (.inr _) => False
  | .inr (.inl m) => m.val ≤ tightWidths.sig.val
  | .inr (.inr ()) => True

private theorem cost_canonKiTruncQuery_ro {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : TightRoAuthSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 58 * (Comp.query g e).cost := by
  have hb32 : _root_.ReductionDsl.bits 32 = 6 := by decide
  have hcLen : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  rcases g with (pt | fm) | (m | ⟨⟩)
  · cases pt with
    | isCanonical =>
      have hq1 : AuthPTag.qCost (.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, _root_.ReductionDsl.atomicPureOps]
      rw [hq1, hb32]
      omega
    | x25519 => exact cost_canonKiTruncQuery_ki (.inl (.inl .x25519)) trivial e
    | x25519Base => exact cost_canonKiTruncQuery_ki (.inl (.inl .x25519Base)) trivial e
    | pow8 => exact cost_canonKiTruncQuery_ki (.inl (.inl .pow8)) trivial e
    | sigPkGen => exact cost_canonKiTruncQuery_ki (.inl (.inl .sigPkGen)) trivial e
    | sigSign m => exact cost_canonKiTruncQuery_ki (.inl (.inl (.sigSign m))) hg e
    | sigVerify m => exact cost_canonKiTruncQuery_ki (.inl (.inl (.sigVerify m))) hg e
    | kemKeyGen => exact cost_canonKiTruncQuery_ki (.inl (.inl .kemKeyGen)) trivial e
    | kemEncaps => exact cost_canonKiTruncQuery_ki (.inl (.inl .kemEncaps)) trivial e
    | kemDecaps => exact cost_canonKiTruncQuery_ki (.inl (.inl .kemDecaps)) trivial e
    | hkdfDerive96 m => exact cost_canonKiTruncQuery_ki (.inl (.inl (.hkdfDerive96 m))) hg e
  · cases fm
    case rootCreateChain =>
      change (Comp.query (I := pqAuthSigAndDdhIface)
        (Sum.inl (Sum.inr FirstMsgPTag.rootCreateChain)) e).cost ≤ _
      exact Nat.le_mul_of_pos_left _ (by decide)
    all_goals exact hg.elim
  · exact cost_canonKiTruncQuery_ki (Sum.inr (Sum.inl m)) hg e
  · have hq2 : sigAndDdhOracle.qCost (.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      pqAtomicOps, _root_.ReductionDsl.atomicPureOps]
    rw [hq2, hb32]
    omega

theorem canonKiTruncC_ro_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn TightRoAuthSigDdhTag c)
    (ρ : Env Γ) :
    costAtS (canonAuTruncC tightWidths c) ρ ≤ 58 * costAtS c ρ :=
  PqCanonFuels.mapQueryComp_costAtS_le_mul (K := 58) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g e ρ' => pureEval?_canonAuTruncQuery tightWidths g e ρ')
    (fun g hg e => cost_canonKiTruncQuery_ro g hg e) c hc ρ

@[expose] def tightRoTagB : pqAuthSigAndDdhIface.Tag → Bool
  | .inl (.inl (.sigSign m)) | .inl (.inl (.sigVerify m)) => decide (m.val ≤ tightWidths.sig.val)
  | .inl (.inl (.hkdfDerive96 m)) => decide (m.val ≤ tightWidths.hkdf.val)
  | .inl (.inl _) => true
  | .inl (.inr .rootCreateChain) => true
  | .inl (.inr _) => false
  | .inr (.inl m) => decide (m.val ≤ tightWidths.sig.val)
  | .inr (.inr ()) => true

@[expose] def compRoTagB : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Comp pqAtomicOps pqAuthSigAndDdhIface Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => tightRoTagB g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compRoTagB c && compRoTagB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compRoTagB b

private theorem queriesIn_of_compRoTagB :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      compRoTagB c = true →
      Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn TightRoAuthSigDdhTag c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _; trivial
  | query g _ =>
      intro h
      rcases g with (pt | fm) | (m | ⟨⟩)
      · cases pt with
        | sigSign m | sigVerify m =>
            change m.val ≤ tightWidths.sig.val
            exact of_decide_eq_true h
        | hkdfDerive96 m =>
            change m.val ≤ tightWidths.hkdf.val
            exact of_decide_eq_true h
        | _ => trivial
      · cases fm
        case rootCreateChain => trivial
        all_goals exact absurd h Bool.false_ne_true
      · change m.val ≤ tightWidths.sig.val
        exact of_decide_eq_true h
      · trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; simp only [compRoTagB, Bool.and_eq_true] at h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro h; exact ih h

private theorem compRoTagB_compRename :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {a}, Var Γ a → Var Δ a)
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      compRoTagB (compRename ξ c) = compRoTagB c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, compRoTagB]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [compRename, compRoTagB]; exact ih _

private theorem compRoTagB_a1gArm_roQuery (F : AuthKindFuels) :
    compRoTagB (a1gArm_roQuery F) = true :=
  rfl

private theorem compRoTagB_a1gArm_roRootQuery (F : AuthKindFuels) :
    compRoTagB (a1gArm_roRootQueryH F) = true :=
  rfl

private theorem costAtS_canonKiTruncC_caseSum_inl {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) t)
    (ρ : Env Γ) (x : a.denote) (hx : e.eval ρ = .inl x)
    (hl : costAtS (canonAuTruncC tightWidths l) (.cons x ρ) ≤ 58 * costAtS l (.cons x ρ)) :
    costAtS (canonAuTruncC tightWidths (.caseSum e l r)) ρ ≤
      58 * costAtS (.caseSum e l r) ρ := by
  dsimp only [canonAuTruncC, mapQueryComp, costAtS] at hl ⊢
  rw [hx]; dsimp only; omega

private theorem costAtS_canonKiTruncC_caseSum_inr {Γ : List (Ty pqAtomicSig)}
    {a b t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum a b))
    (l : Comp pqAtomicOps pqAuthSigAndDdhIface (a :: Γ) t)
    (r : Comp pqAtomicOps pqAuthSigAndDdhIface (b :: Γ) t)
    (ρ : Env Γ) (y : b.denote) (hy : e.eval ρ = .inr y)
    (hr : costAtS (canonAuTruncC tightWidths r) (.cons y ρ) ≤ 58 * costAtS r (.cons y ρ)) :
    costAtS (canonAuTruncC tightWidths (.caseSum e l r)) ρ ≤
      58 * costAtS (.caseSum e l r) ρ := by
  dsimp only [canonAuTruncC, mapQueryComp, costAtS] at hr ⊢
  rw [hy]; dsimp only; omega

/-- Tight per-kind `35 * costAtS` bounds for `localCanonAuTGdhR`:
* Kind 0 (online): `≤ 10850 * cOn` (`35 * 310`).
* Kind 1 (offline RO): **`≤ 2030 * cOff`** (`35 * 58`, leaving `8820 * cOff` of extra `stepFuel`
  headroom for `exactX` of `avlSearchB192C` and `fgSessScanC` / `rootSessScanC`!). -/
theorem localCanonAuTGdhR_costAtS_le_tight (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : a1g2ShadowStTy.denote) (t : AuthQuery S) :
    (authQueryKind t = 0 →
      35 * costAtS (localCanonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      10850 * (canonAuthSplitNums S b).gdh.cOn) ∧
    (authQueryKind t = 1 →
      35 * costAtS (localCanonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      2030 * (canonAuthSplitNums S b).gdh.cOff) := by
  let cert := PqCanonSplitCosts.a1g2KindProgH_splitCert S b
  have hT := (a1g2H_inRange S b).handle
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hmul : costAtS (localCanonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        310 * costAtS (a1g2KindProgH S b).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
      dsimp only [localCanonAuTGdhR, CanonAuFuelsT.canonAuTGdhR, reSampR]
      rw [PqCanonFuels.costAtS_reSampC]
      exact Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuKiTruncC_costAtS_le _ hT _
    have hc := cert.on_le st t h0
    dsimp only [canonAuthSplitNums, PqCanonHeadline.armSplitNumsOf1, cert] at *; omega
  · have hmul : costAtS (localCanonAuTGdhR S b w hw).handle
        (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
        58 * costAtS (a1g2KindProgH S b).handle
          (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
      dsimp only [localCanonAuTGdhR, CanonAuFuelsT.canonAuTGdhR, reSampR, canonAuTruncR,
        mapQueryRed, clampIn1]
      rw [PqCanonFuels.costAtS_reSampC]
      dsimp only [a1g2KindProgH, a1g2KindHandleH, dispatchAuthQ, authCodec]
      cases t with
      | roQuery sec =>
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inl _ _ _ _ _ rfl ?_
          exact canonKiTruncC_ro_costAtS_le _
            (queriesIn_of_compRoTagB _
              (by rw [compRoTagB_compRename]; exact compRoTagB_a1gArm_roQuery _)) _
      | roRootQuery rk dh =>
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inr _ _ _ _ _ rfl ?_
          refine costAtS_canonKiTruncC_caseSum_inl _ _ _ _ _ rfl ?_
          exact canonKiTruncC_ro_costAtS_le _
            (queriesIn_of_compRoTagB _
              (by rw [compRoTagB_compRename]; exact compRoTagB_a1gArm_roRootQuery _)) _
      | _ => simp [authQueryKind] at h1
    have hc := cert.off_le st t h1
    dsimp only [canonAuthSplitNums, PqCanonHeadline.armSplitNumsOf1, cert] at *; omega

/-- Closed `pqCanon1HpOffOn ≤ pqCanonHm` for `localCanonAuTGdhR` at `gdhXF` (`pqCanonKindListOffOn`). -/
theorem localCanonAuTGdh_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    PqCanonTouchedAt.pqCanon1HpOffOn w (authNIO n) (localCanonAuTGdhR S b w hw0).init.cost
      (localCanonAuTGdhR S b w hw0).finish.cost
      (canonAuthNatFuels b n (canonAuthSplitNums S b)).gdhXF
      10850 (authKindCounts b 0) n 280 100 6800050000
      (canonAuthSplitNums S b).gdh c0 c1 ≤
      PqCanonTouchedAt.pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := a1g2H_inRange S b
  have hSp := (canonAuthSplitOK S b).gdh
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1g2KindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by
    dsimp only [PqCanonClampIn.clampTypeCost, PqCanonClampIn.clampExprCost,
      _root_.ReductionDsl.PB]
    decide
  refine PqCanonTouchedAt.canon1_hp_le_hm_offOn S b hw0 (PqCanonFuels.authNIO_ge_n n) hq192
    (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide)
    (by dsimp only [canonAuthNatFuels]; omega)
    (canonAuthSplitNums S b).gdh ?_ hSp.split_le
  dsimp only [localCanonAuTGdhR, CanonAuFuelsT.canonAuTGdhR, reSampR]
  rw [Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC,
    Computational.Proofs.WordRAM.Compile.ReSamp.cost_reSampC]
  have hi := Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuKiTruncC_cost_le
    _ hTc.init
  have hf := Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuKiTruncC_cost_le
    _ hT.finish
  have hf0 := hSp.fix_le
  dsimp only [canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1] at hi hf ⊢
  omega

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost
