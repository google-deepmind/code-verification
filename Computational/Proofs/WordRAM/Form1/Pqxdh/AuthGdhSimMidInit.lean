/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp  -- proof-setup: allow-public-import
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
# Canonical `Auth.gdh` (`canonAuTGdhR`) `init` Lifting & `PhaseOKG` Core (`AuthGdhSimMidInit`)

Untrusted, proofs only (`Computational/Proofs/`). Sub-module of the `AuthGdhSimMid`
`Auth.gdh` (`canonAuTGdhR`) simulation and resource bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMCfg RAMMacros RAMSnapshot ramRunPhase ramWireMax)
open _root_.ReductionDsl (Comp Env Expr Iface Ops PB Sig Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin gdhWire)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthSigDdh compRename embedTy mapComp
  tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit
  a1g2ShadowStTy)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG compileRedB)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pbPairLay unitSer)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_pbPair)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest UnboundedAuthSide
  authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimCore (AuthGdhSideNoWireMax
  unboundedAuthSide_toNoWireMax)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (exprWork_le_opCharge opCharge)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB compOps_of_compOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX exprExtra_eq_exprWork)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF_opTableOKSize_opB
  pqAuthMFOpB_of_pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_pure_subset)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (unitSer_t)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (pbPair_layEnc pbPair_layOK
  valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (unitSer_tS_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInv2Kind hp2Kind_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (exprFitsW_truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_ret exactX_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (WidenRoom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedVal
  clampFixedVal_eq_self clampPhase1 reSampC_compRename renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (compOpsB_reSampC compSum_reSampC_eq
  exactX_le_compSum_noQ kiCw kiLitOpB kiLitOpB_pqMFOpB mapQueryComp_eq_self_of_noQB noQB
  noQB_reSampC pqSz_le_kiLitSz queriesIn_false_of_noQB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhNatRCG canonAuTGdhR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (natInit_phaseOKG_and_touched_at
  pqCanonFB pqCanonHB pqCanonHm_add_ts_le pqCanonHm_natWidthAt_of_ramWidthOK pqCanonTSMax
  wireAnsPred)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhHonestReach (hw0_of_side)

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidCost (localCanonAuTGdh_redGenOK1HT_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidGsupp (AuTGdhDynReachG auTGdhDelta0
  auTGdhDelta1 auTGdhDeltaInit auTGdhHm auTGdh_compXB_exactX auTGdh_hp2Kind_add_fin_le_hm
  auTGdh_layoutOK gsupp_mem_pure inOK_pqCanonHB_of_len_le pbPairLay_ndesSlopeTD_le
  phaseOKG_mono_rel)

/-! ### `clampPhase1` Lifting Helpers for `(canonAuTGdhR S b w hw0).init` -/

private def localAuW (w : ℕ) (hw : 0 < w) : SiteW pqAtomicOps (kiSdJ w hw) :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private def localAuW0 : SiteW pqAtomicOps pqAuthSigAndDdhIface :=
  ⟨fun e => opCharge kiCw e, fun _ => 6, fun _ => 0⟩

private theorem localAuW_hec (w : ℕ) (hw : 64 ≤ w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) (he : ExprOps (fun o => kiLitOpB o = true) e) :
    exprExtra (pqAuthEMF w) e ρ ≤ (localAuW w (by omega)).e e := by
  rw [exprExtra_eq_exprWork]
  refine exprWork_le_opCharge e ρ ?_
  refine Computational.Proofs.ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun o x ho => ?_) e ρ
    (exprCalls_of_exprOps e he ρ)
  have h1 := pqAuthEMF_opTableOKSize_opB w hw o
    (pqAuthMFOpB_of_pqMFOpB (kiLitOpB_pqMFOpB o ho)) x
  have h2 := pqSz_le_kiLitSz w o ho x
  simp only [kiCw]
  exact h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _)

private theorem localAuExactX_le_of_sampX (w : ℕ) (hw : 64 ≤ w) (hw0 : 0 < w)
    (A : AnsPred (kiSdJ w hw0)) (EC : ExtCodeC pqAtomicOps (kiSdJ w hw0))
    (hEC : ∀ s x, EC.sampX s x ≤ 6)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t)
    (hq : noQB cm = true) (hO : compOpsB kiLitOpB cm = true) (ρ : Env Γ) :
    exactX A (pqAuthEMF w) EC cm ρ ≤ compSum (localAuW w hw0) cm := by
  cases Subsingleton.elim hw0 (by omega)
  exact exactX_le_compSum_noQ _ _ _ _ (fun e _ => ExprOps (fun o => kiLitOpB o = true) e)
    (fun e ρ he => localAuW_hec w hw e ρ he)
    (fun s _ _ _ _ => hEC s _)
    cm (queriesIn_false_of_noQB cm hq) ρ (sitesOK_of_compOps _ cm (compOps_of_compOpsB _ cm hO) ρ)

private theorem noQB_compRename {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ Δ : List (Ty S₀)} (ξ : ∀ {u}, Var Γ u → Var Δ u)
    {t : Ty S₀} (c : Comp O₀ I Γ t) :
    noQB (compRename ξ c) = noQB c := by
  induction c generalizing Δ <;> simp [compRename, noQB, *]

section InitCerts

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible]
  _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  Computational.Proofs.SignalPqxdh.AtomicLift.aiAuthSigDdh
  Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx
  Computational.Proofs.SignalPqxdh.AtomicLift.embedTy

private theorem sampleRole2C_certs (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C S
          (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum localAuW0 c ≤ 100 := by
  dsimp only
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem sampleSpkPair2C_certs (S : Setup) :
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C S
          (Δ := [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum localAuW0 c ≤ 30 := by
  dsimp only
  simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  split <;> refine ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
    Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem auxRet_certs :
    let c : Comp pqAtomicOps pqAuthSigAndDdhIface
      [.prod .unit (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2StTy),
       .prod (PB 32) (PB 32)]
      (.prod .unit a1g2ShadowStTy) :=
      .ret (.pair (.fst .v0) (.pair (.snd .v0)
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK.emptyFgAuthShadowAuxE))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum localAuW0 c ≤ 1900000 := by
  refine ⟨rfl, by as_aux_lemma => kernel_rfl, Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem fgInitTail_certs :
    let roleV : Var [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
        .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty := .vz
    let spkV : Var [.opt (.prod .nat .nat),
        _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
        .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]
      (.opt (.prod .nat .nat)) := .vz
    let c := mapComp tlAuthSigDdh
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV
          (_root_.ReductionDsl.Comp.sampleBoolC (Γ := [
            .opt (.prod .nat .nat),
            _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]))
          fun secb =>
            .ret (.pair .litUnit (.pair
              (.pair (.fst (.var (.vs (.vs (.vs .vz)))))
                (.pair (.snd (.var (.vs (.vs (.vs .vz)))))
                  (.pair (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v roleV)
                    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v spkV))))
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE
                (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v secb))))))
    noQB c = true ∧ compOpsB kiLitOpB c = true ∧ compSum localAuW0 c ≤ 50000 := by
  refine ⟨rfl, by as_aux_lemma => kernel_rfl, Nat.le_of_ble_eq_true (by as_aux_lemma => kernel_rfl)⟩

private theorem liftGdhComp_bind {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {τ₁ τ₂ : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (a : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ τ₁)
    (b : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (τ₁ :: Γ) τ₂) :
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp (.bind a b) =
      .bind (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp a)
        (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp b) := rfl

private theorem mapComp_bind {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {τ₁ τ₂ : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (a : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ τ₁)
    (b : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (τ₁ :: Γ) τ₂) :
    mapComp tlAuthSigDdh (.bind a b) =
      .bind (mapComp tlAuthSigDdh a) (mapComp tlAuthSigDdh b) := rfl

private theorem a1g2KindInit_certs (S : Setup) (b : QueryBudget) :
    noQB (a1g2KindInit S b) = true ∧
    compOpsB kiLitOpB (a1g2KindInit S b) = true ∧
    compSum localAuW0 (a1g2KindInit S b) ≤ 2000000 := by
  have ⟨hr1, hr2, hr3⟩ := sampleRole2C_certs S
  have ⟨hs1, hs2, hs3⟩ := sampleSpkPair2C_certs S
  have ⟨ha1, ha2, ha3⟩ := auxRet_certs
  have ⟨ht1, ht2, ht3⟩ := fgInitTail_certs
  unfold a1g2KindInit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  rw [liftGdhComp_bind, liftGdhComp_bind, mapComp_bind, mapComp_bind, mapComp_bind]
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV] at ht1 ht2 ht3
  have hMid : ∀ K : Nat,
      let mid := mapComp tlAuthSigDdh
        (.ret (.pair .unit (.pair (.snd (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.v
          (.vz : Var [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)))
          (.litNat K))) :
          Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
            _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
            [.prod .unit _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.gs2Ty,
              .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] _)
      noQB mid = true ∧ compOpsB kiLitOpB mid = true ∧ compSum localAuW0 mid = 0 :=
    fun _ => ⟨by as_aux_lemma => kernel_rfl, by as_aux_lemma => kernel_rfl,
      by as_aux_lemma => kernel_rfl⟩
  have ⟨hm1, hm2, hm3⟩ := hMid (min b.q_total (min S.N_spk_tot S.N_recv))
  have hNB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      noQB (.bind c k) = (noQB c && noQB k) := fun _ _ => rfl
  have hOB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      compOpsB kiLitOpB (.bind c k) = (compOpsB kiLitOpB c && compOpsB kiLitOpB k) := fun _ _ => rfl
  have hSB : ∀ {Γ : List (Ty pqAtomicSig)} {τ₁ τ₂ : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ τ₁)
      (k : Comp pqAtomicOps pqAuthSigAndDdhIface (τ₁ :: Γ) τ₂),
      compSum localAuW0 (.bind c k) = compSum localAuW0 c + compSum localAuW0 k :=
    fun _ _ => by as_aux_lemma => kernel_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hNB, hNB, hNB, hNB, hr1, hs1, ht1, hm1, ha1]; rfl
  · rw [hOB, hOB, hOB, hOB, hr2, hs2, ht2, hm2, ha2]; rfl
  · rw [hSB, hSB, hSB, hSB]; omega

end InitCerts

private theorem local_a1g2KindInit_noQB (S : Setup) (b : QueryBudget) :
    noQB (a1g2KindInit S b) = true := (a1g2KindInit_certs S b).1

private theorem local_a1g2KindInit_kiLitOpB (S : Setup) (b : QueryBudget) :
    compOpsB kiLitOpB (a1g2KindInit S b) = true := (a1g2KindInit_certs S b).2.1

private theorem local_a1g2KindInit_compSum_le (S : Setup) (b : QueryBudget) :
    compSum localAuW0 (a1g2KindInit S b) ≤ 2000000 := (a1g2KindInit_certs S b).2.2

private theorem canonAuTGdhR_init_body_eq_clamp (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))) =
      .bind (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)))
        (compRename renClamp1 (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b))) := by
  have hc : PqCanonClampIn.needsClamp (.prod (PB 32) (PB 32)) = true := rfl
  dsimp only [clampPhase1, canonAuTruncC]
  rw [hc]
  simp only [↓reduceIte, mapQueryComp, reSampC]
  rw [mapQueryComp_eq_self_of_noQB _ _
    ((noQB_compRename renClamp1 (a1g2KindInit S b)).trans (local_a1g2KindInit_noQB S b)),
    reSampC_compRename]

private theorem local_opX_pbytesTakeK {w : ℕ} (hw64 : 64 ≤ w) (m k : ℕ+) (bs : Bytes) :
    (pqAuthEMF w).opX (.pbytesTakeK m k) bs = 38 * bs.length + 66 := by
  have hc : Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFTbl w (.pbytesTakeK m k) ≠ none :=
    Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFOpB_covers w hw64 (.pbytesTakeK m k) rfl
  cases hm : Computational.Proofs.WordRAM.Compile.PqMFTable.pqMFTbl w (.pbytesTakeK m k) with
  | none => exact absurd hm hc
  | some io =>
      have hAuth : Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFTbl w
          (.pbytesTakeK m k) = some io := by
        simp [Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFTbl,
          Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse, hm]
      have hEq : (pqAuthEMF w).opX (.pbytesTakeK m k) bs =
          (Computational.Proofs.WordRAM.Compile.PqMFTable.pqEMF w).opX (.pbytesTakeK m k) bs := by
        dsimp only [pqAuthEMF, Computational.Proofs.WordRAM.Compile.PqMFTable.pqEMF,
          Computational.Proofs.WordRAM.Compile.InlineOps.withInlineE,
          Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE]
        rw [hAuth, hm]
      exact hEq.trans (PqSigDdhQueryXTight.pqEMF_opX_pbytesTakeK w m k bs)

private theorem auTGdh_wireEval_init_eq_clamped (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (x : Bytes × Bytes) :
    wireEval (canonAuTGdhR S b w hw0).init (.cons x .nil) =
      wireEval (canonAuTGdhR S b w hw0).init (.cons (x.1.take 32, x.2.take 32) .nil) := by
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have huv' : PqCanonClampIn.clampFixedBounded (.prod (PB 32) (PB 32)) uv' :=
    ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩
  change wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b)))) (.cons x .nil) =
    wireEval (reSampC (pqBaseSampFn w hw0)
      (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b)))) (.cons uv' .nil)
  rw [canonAuTGdhR_init_body_eq_clamp S b w hw0]
  simp only [wireEval, PqCanonClampIn.clampFixedE_eval, Expr.eval, Env.get, pure_bind]
  have hcx : clampFixedVal (.prod (PB 32) (PB 32)) x = uv' := rfl
  have hcuv : clampFixedVal (.prod (PB 32) (PB 32)) uv' = uv' := clampFixedVal_eq_self huv'
  rw [hcx, hcuv]
  have hr1 := wireEval_rename (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b)) renClamp1
    (.cons uv' .nil) (.cons uv' (.cons x .nil))
    (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')
  have hr2 := wireEval_rename (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b)) renClamp1
    (.cons uv' .nil) (.cons uv' (.cons uv' .nil))
    (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')
  exact hr1.trans hr2.symm

/-- Lifts `D.reachInit` from `GdhInHonest` to arbitrary `x : Bytes × Bytes` via `clampPhase1`. -/
theorem auTGdh_reachInit_any {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hSide : AuthGdhSideNoWireMax S b w n) (D : AuTGdhDynReachG S b Q_bare Q_short q_cap hSide)
    (x : Bytes × Bytes) :
    let hw0 : 0 < w := hw0_of_side hSide
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
      (wireEval (canonAuTGdhR S b w hw0).init (.cons x .nil)),
      D.Reach2 0 0 v.2 := by
  dsimp only
  have hw0 : 0 < w := hw0_of_side hSide
  intro v hv
  rw [auTGdh_wireEval_init_eq_clamped S b w hw0 x] at hv
  exact D.reachInit (x.1.take 32, x.2.take 32)
    ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩ v hv

private theorem gdhWire_cIn_bytes_le {S : Setup} {n : ℕ} (hn_max : n ≤ MainSecurity.ramWireMax)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    x.1.length ≤ 2 ^ 18 ∧ x.2.length ≤ 2 ^ 18 ∧ x.1.length + x.2.length ≤ 2 ^ 18 := by
  change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ authNIO n at hx
  rw [List.length_append,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len] at hx
  unfold authNIO MainSecurity.ramWireMax at *
  omega

/-- Lifts `D.fitsInit` from `GdhInHonest` to arbitrary `nIO`-bounded `x` under `UnboundedAuthSide`. -/
theorem auTGdh_fitsInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hs : UnboundedAuthSide S b w n)
    (D : AuTGdhDynReachG S b Q_bare Q_short n (unboundedAuthSide_toNoWireMax hs))
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).init (.cons x .nil) := by
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have huv' : GdhInHonest uv' := ⟨List.length_take_le 32 x.1, List.length_take_le 32 x.2⟩
  have hDF : compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0)
      (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))))
      (.cons uv' .nil) := D.fitsInit uv' huv'
  change compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    w sEnc (auTGdhAns w hw0)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))))
    (.cons x .nil)
  rw [canonAuTGdhR_init_body_eq_clamp S b w hw0] at hDF ⊢
  obtain ⟨hx1, hx2, _⟩ := gdhWire_cIn_bytes_le hs.2.2.1 x hx
  have hRoom : WidenRoom w (2 ^ 18) := by
    have h64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
    refine ⟨lt_of_le_of_lt ?_ (lt_of_lt_of_le (by decide : 16 * 192 * (2 * ((2 ^ 18 + 31) / 32 + 1) + 1) < 2 ^ 64) h64),
      lt_of_lt_of_le (by decide) h64⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw192)
  have hHead : exprFitsW w sEnc (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) :=
    exprFitsW_truncE hRoom (.prod (PB 32) (PB 32)) (.var .zero) (.cons x .nil) trivial ⟨hx1, hx2⟩
  have huv_eq : (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv' .nil) = uv' := by
    rw [PqCanonClampIn.clampFixedE_eval, Expr.eval, Env.get]
    exact clampFixedVal_eq_self huv'
  have hMem : uv' ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (auTGdhAns w hw0)
      (wireEval (.ret (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero))) (.cons uv' .nil)) := by
    dsimp only [wireEval]
    rw [huv_eq]
    exact gsupp_mem_pure (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) _ _
  obtain ⟨hValUv, hBodyUv⟩ := hDF.2 uv' hMem
  let cBody := reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b)
  have hBodyX : compFitsW (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) (compRename renClamp1 cBody)
      (.cons uv' (.cons x .nil)) := by
    have h0 := (compFitsW_rename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) cBody renClamp1 (.cons uv' .nil)
      (.cons uv' (.cons uv' .nil))
      (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')).mp hBodyUv
    exact (compFitsW_rename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      w sEnc (auTGdhAns w hw0) cBody renClamp1 (.cons uv' .nil)
      (.cons uv' (.cons x .nil))
      (fun {a} v => by cases v with | zero => rfl | succ v' => cases v')).mpr h0
  refine ⟨hHead, fun z hz => ?_⟩
  have hz_eq : z = uv' := by
    have hp := gsupp_pure_subset (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (auTGdhAns w hw0) _ hz
    rw [PqCanonClampIn.clampFixedE_eval, Expr.eval, Env.get] at hp
    exact hp
  subst hz_eq
  exact ⟨hValUv, hBodyX⟩

/-- Bounds `exactX` on `(canonAuTGdhR S b w hw0).init` by `1,000,000,000` for arbitrary `nIO`-bounded
`x` under `UnboundedAuthSide` (`n ≤ ramWireMax = 2 ^ 20`). -/
theorem auTGdh_xInit_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (canonAuTGdhR S b w hw0).init (.cons x .nil) ≤ 1000000000 := by
  let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
  have hw64 : 64 ≤ w := hs.1.1
  change exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))))
    (.cons x .nil) ≤ 1000000000
  rw [canonAuTGdhR_init_body_eq_clamp S b w hw0, exactX_bind_ret]
  have hcl : exprExtra (pqAuthEMF w)
      (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)) (.cons x .nil) =
      (38 * x.1.length + 66) + (38 * x.2.length + 66) := by
    simp only [clampFixedE, PB, exprExtra, Expr.eval, Env.get]
    rw [local_opX_pbytesTakeK hw64, local_opX_pbytesTakeK hw64]
    omega
  let uv' : Bytes × Bytes := (x.1.take 32, x.2.take 32)
  have hr := exactX_compRename (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
    (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
    (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b)) renClamp1
    (.cons uv' .nil)
    (.cons ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons x .nil)) (.cons x .nil))
    (fun {u} v => by cases v with | zero => rfl | succ v' => cases v')
  have hInitBody : exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b)) (.cons uv' .nil) ≤ 2000000 := by
    refine (localAuExactX_le_of_sampX w hw64 hw0 (auTGdhAns w hw0)
      (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
      (fun s z => (pqECNatReSampG_sampX (I := pqAuthSigAndDdhIface) w hw0 (pqBaseSampFn w hw0) rfl
        (Computational.Proofs.WordRAM.Native.PqQuerySer.pqAuthSigDdhQuerySer (w := w) hw0)
        (auAuthSigDdhCapG authAnsCap) s z).le)
      (reSampC (pqBaseSampFn w hw0) (a1g2KindInit S b))
      (by rw [noQB_reSampC]; exact local_a1g2KindInit_noQB S b)
      (by rw [compOpsB_reSampC]; exact local_a1g2KindInit_kiLitOpB S b)
      (.cons uv' .nil)).trans ?_
    rw [compSum_reSampC_eq (pqBaseSampFn w hw0) localAuW0 (localAuW w hw0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    exact local_a1g2KindInit_compSum_le S b
  dsimp only [kiSdJ] at hInitBody
  obtain ⟨_, _, hsum⟩ := gdhWire_cIn_bytes_le hs.2.2.1 x hx
  rw [hcl, hr]
  omega

theorem gdhInHonest_cIn_len_le {S : Setup} {n : ℕ} (hn_min : authWireMin ≤ n)
    {x : Bytes × Bytes} (huv : GdhInHonest x) :
    ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n := by
  change (BitCodec.encode x.1 ++ BitCodec.encode x.2).length ≤ authNIO n
  rw [List.length_append,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len,
    Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.encode_bytes_len]
  have h1 : x.1.length ≤ 32 := huv.1
  have h2 : x.2.length ≤ 32 := huv.2
  have hmin : 1024 ≤ authNIO n := by
    have := authNIO_ge_n n
    unfold authWireMin at hn_min
    omega
  omega

set_option linter.style.haveILetI false in
/-- **Core `init` `PhaseOKG ∧ (touched < canonSpace) ∧ (cAIn.decode = some)`** for `canonAuTGdhR`
given explicit `compFitsW` and `exactX ≤ 1,000,000,000` hypotheses on `x`. -/
theorem auTGdh_init_core {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hSide : AuthGdhSideNoWireMax S b w n)
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n)
    (hFitsI :
      let hw0 : 0 < w := hw0_of_side hSide
      compFitsW w sEnc (auTGdhAns w hw0) (canonAuTGdhR S b w hw0).init (.cons x .nil))
    (hxI :
      let hw0 : 0 < w := hw0_of_side hSide
      exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).init (.cons x .nil) ≤ 1000000000) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := hw0_of_side hSide
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) 0 0 (auTGdhHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
        ∃ a tail, (gdhWire (authGame S)).cAIn.decode out = some (a, tail)) := by
  have hw64 : 64 ≤ w := hSide.1.1
  have hw192 : w ≤ 192 := hSide.1.2
  let hw0 : 0 < w := hw0_of_side hSide
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  let nIO := authNIO n
  let R := canonAuTGdhR S b w hw0
  let E := pqAuthEMF w
  let EC := pqECNatAuthSigDdhCapG w hw0 authAnsCap
  have hcap : Fits w authAnsCap :=
    lt_of_lt_of_le (by unfold authAnsCap; decide : authAnsCap < 2 ^ 64)
      (Nat.pow_le_pow_right (by decide) hw64)
  have hGen := localCanonAuTGdh_redGenOK1HT_cap S b hw64 hw192 (by unfold authAnsCap; decide) hcap
  have hgI := hGen.init (auTGdh_compXB_exactX w hw0 R.init)
  obtain ⟨hLayI, _, _⟩ := auTGdh_layoutOK S b hw64 nIO
  have htSI_max : 10000 ≤ pqCanonTSMax nIO := by unfold pqCanonTSMax; omega
  have hWI := pqCanonHm_natWidthAt_of_ramWidthOK (n := n) hw0 htSI_max hSide.2.2.2
  have hB := pqCanonHm_add_ts_le S b (q_off := b.q_ro + b.q_roRoot) (n := n) htSI_max
  have hHm0 : pqCanonHB w nIO + auTGdhDeltaInit S b w hw0 n ≤ auTGdhHm S b n := by
    have h0 := auTGdh_hp2Kind_add_fin_le_hm hSide (Nat.zero_le _) (Nat.zero_le _)
    dsimp only at h0
    rw [hp2Kind_zero] at h0
    exact Nat.le_of_add_right_le h0
  have hinI : InOK w (pqCanonHB w nIO) ((gdhWire (authGame S)).cIn.encode x) :=
    inOK_pqCanonHB_of_len_le hw0 hSide.2.2.2 hx
  have hxFit : ValFitsW w sEnc (.prod (PB 32) (PB 32)) x :=
    valFitsW_of_noNatList sEnc (pbPairLay 32 32) rfl x (by
      rw [pbPair_layEnc]; exact hinI.1)
  have htDI : ndesSlopeTD (pbPairLay 32 32) w ((gdhWire (authGame S)).cIn.encode x).length ≤
      70 * (nIO + 1) + 30000 := pbPairLay_ndesSlopeTD_le hw192 hx
  have htBI : (35 * R.init.cost + exactX (auTGdhAns w hw0) E EC R.init (.cons x .nil)) ≤
      35 * R.init.cost + 1000000000 := Nat.add_le_add_left hxI _
  have hBoth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0)
    (B := canonSpace S b (b.q_ro + b.q_roRoot) nIO) hw0 RAMMacros.none sEnc (auTGdhAns w hw0) E EC
    (pqCanonFB w nIO) (pqCanonHB w nIO) 3 (compReq E EC R.init)
    (pqCanonHB w nIO + auTGdhDeltaInit S b w hw0 n) (auTGdhHm S b n) 1000000000
    (35 * R.init.cost + 1000000000) (70 * (nIO + 1) + 30000) 10000
    (phaseFuel 35 (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n)).init R.init)
    hB (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) rfl (unitSer w []) (unitSer_t w [])
    R.init hgI le_rfl
    ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut
    hWI hLayI le_rfl hHm0
    ((gdhWire (authGame S)).cIn.encode x) hinI
    (pbPair_layEnc 32 32 x).symm (pbPair_layOK 32 32 x) hxFit htDI
    (unitSer_tS_le w) (fun _ => rfl) htBI le_rfl hFitsI
  refine ⟨phaseOKG_mono_rel hBoth.1 fun _ _ ⟨hd, hinv⟩ =>
      ⟨hd, by dsimp only [NatInv2Kind]; rw [hp2Kind_zero]; exact hinv⟩,
    fun {out c_end} ho => ⟨hBoth.2 ho, ⟨(), out, rfl⟩⟩⟩

set_option linter.style.haveILetI false in
/-- `auTGdh_init_core` under `AuthGdhSideNoWireMax` + `GdhInHonest x` (used at BOTH Regime A and
Regime B `w = 192, n = 2 ^ 130` for `#16` `KernelSim1`). -/
theorem auTGdh_init_core_honest {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hSide : AuthGdhSideNoWireMax S b w n) (D : AuTGdhDynReachG S b Q_bare Q_short q_cap hSide)
    (x : Bytes × Bytes) (huv : GdhInHonest x) :
    let hw64 : 64 ≤ w := hSide.1.1
    let hw0 : 0 < w := hw0_of_side hSide
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) 0 0 (auTGdhHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
        ∃ a tail, (gdhWire (authGame S)).cAIn.decode out = some (a, tail)) :=
  auTGdh_init_core hSide x (gdhInHonest_cIn_len_le hSide.2.1 huv)
    (D.fitsInit x huv) (D.xInit hSide.1.1 x huv)

set_option linter.style.haveILetI false in
/-- `auTGdh_init_core` under `UnboundedAuthSide` on arbitrary `nIO`-bounded `x` (used for `#5`
`Arm1PhaseLeaves.init`). -/
theorem auTGdh_init_core_unbounded {S : Setup} {b : QueryBudget} {w n : ℕ}
    {Q_bare Q_short : (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop}
    (hs : UnboundedAuthSide S b w n)
    (D : AuTGdhDynReachG S b Q_bare Q_short n (unboundedAuthSide_toNoWireMax hs))
    (x : Bytes × Bytes) (hx : ((gdhWire (authGame S)).cIn.encode x).length ≤ authNIO n) :
    let hw64 : 64 ≤ w := hs.1.1
    let hw0 : 0 < w := hw0_of_side (unboundedAuthSide_toNoWireMax hs)
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    let nIO := authNIO n
    let R := canonAuTGdhR S b w hw0
    let R0 := compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap) R
      (canonAuTGdhNatRCG S b hw64 n (canonAuthHeadlineFuels S b n))
    PhaseOKG w RAMMacros.none sEnc (auTGdhAns w hw0) R0.initP R0.tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (z : Unit × R.σ.denote) =>
        ((gdhWire (authGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = z.1 ∧
          NatInv2Kind w sEnc (pqCanonHB w nIO) (auTGdhDeltaInit S b w hw0 n)
            (auTGdhDelta0 S b n) (auTGdhDelta1 S b n) 0 0 (auTGdhHm S b n) R.σ p.2 z.2) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred (auTGdhAns w hw0))
        (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none R0.initP R0.tInit
          (RAMSnapshot.empty numRegs) ((gdhWire (authGame S)).cIn.encode x)) →
      (∀ a ∈ c_end.touched, a < canonSpace S b (b.q_ro + b.q_roRoot) nIO) ∧
        ∃ a tail, (gdhWire (authGame S)).cAIn.decode out = some (a, tail)) :=
  auTGdh_init_core (unboundedAuthSide_toNoWireMax hs) x hx
    (auTGdh_fitsInit_unbounded hs D x hx) (auTGdh_xInit_unbounded hs x hx)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhSimMidInit
