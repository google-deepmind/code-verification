/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.SigHKindHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Shared `KeyInd` `kiEX`/`kiLX`/`kiGX`/`kiPX` Engine, Invariants, & Helper Bounds (`CanonKiStepXCommon`)

Untrusted, proof-side only. Shared §1–§3 core factored out of `CanonKiSigStepXCore` (`#11`,
`canonKiTSigR`) and `CanonKiGdhStepX` (`#12`, `canonKiTGdhR`):

1. **Legacy-to-atomic `kiEX` / `kiLX` / `kiGX` / `kiPX` engine (`§1`):** homomorphic `exprExtra`,
   `exactX`, and `gsupp` combinators across `AtomicLift.mapExpr` / `mapComp tlSigDdhKeyInd`,
   `liftGdhToSigDdh = liftGdhComp`, `s1Prim = liftGdhComp ∘ gPrim`, `dispatchKeyIndQ`,
   `liftSigDdhNoFgArm`, `liftSigDdhSessArm`, and `KeyInd` wire-length extraction.
2. **Shared `KeyInd` state, query, & response invariants (`§2`):** `KiBaseShort`, `KiSimShort`,
   `KiLogShort`, `KiShadowShort`, `RoPosPackShort`, `KeyIndQueryBundleFullShort`, `KeyIndRespShort`,
   `NoDhSecretsKeyInd`, and `keyIndRSer` bit/time bounds (`≤ 1,200,000`).
3. **Shared primitive, GapDH, & AVL RO helper bounds (`§3`):** `kiPX` / `kiGX` / `kiTX` +
   postcondition preservation for all hoisted `KeyIndHoist` helpers, `fgPatchShadowC`,
   `roParsedShadowAtomicC`, `wrapBase2`, `wrapSim2`, and delegated non-FG arms (`corruptB`,
   `testB`, `revealB`, `revealSpkB`, `registerGdhB`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ramWireMax runnerIOK stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops PTag Sig Ty
  UniformSamplerTag Var bits bundleT drKeyT hdrT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec
  pqSigAndDdhIface sidT)
open _root_.SignalPqxdh (Bytes F_X25519 HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget
  SessionId Setup TAG_EC_DJB TAG_KYBER_1024)
open _root_.SignalPqxdh.Costed (PB pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)
open Computational.Proofs.SignalPqxdh.AtomicLift (TagLift aiSigDdh aop compRename embedCtx
  embedEnv embedEnv_get embedTy embedVal embedVal_projVal embedVar exprRename exprRename_eval
  finSidToNatExpr liftRen mapComp mapExpr mapExpr_eval mapOpExpr mapSamp mapSampCast mapSampH
  projVal projVal_embedVal tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (S1ARS activeSigBudget
  optNatMatchesE saInner saTP sig1KeyActiveInitPrinB sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (liftSigDdhNoFgArm
  liftSigDdhSessArm sig1KeyActiveKindStTy sig1KeyKindBaseInit sig1KeyKindFinishC sig1KeyKindInitC
  sigGetFgAtomicE sigHasForgeryAtomicE sigKindInitPrinLeg sigKindRoArm
  sigSetFgAtomicE sigWrapGdh2NoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (extract1KeyActiveHC
  genSpkGdh2BH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH sigKindAcceptNoOpkSessLegH
  sigKindAcceptOpkSessLegH sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  atomicRNoneE dispatchKeyIndQ emptyVarRen finPairToNatE finTripleToNatE initPayToNatE
  keyIndSentinel ren1 ren2 ren3 ren4 runAt2 runAt3 runAt4 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  dfltFgRoValE emptyFgShadowE fgListAndShadowTy fgPatchShadowC fgRoValAtomicTy fgSessCtrTy
  fgSessScanC fgSessScanPackC fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget liftGdhAtomic
  parsedMissRespSimE rawMissRespSimE rawRoValAtomicTy roHitRespSimE roLenEqE roNotPrefixE
  roParsedPostPosShadowAtomicC roParsedPrePos160C roParsedPrePos192C roParsedShadowAtomicC
  roPosPackTy roRawFallbackShadowAtomicC runAt1 sampleDrKey96LiftC seqFgEntryDkE seqFgEntryTy
  sessScanMinPredC simShadowAtomicTy wkSndVar)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
  (acceptNoOpkGdhShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH initiateGdh2ShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  avlHeightCap avlInsertAtPathC avlPathItemTy avlSearchB192C avlShapeTy avlTy dfltB192E
  dfltDrKeyE sampleDrKey96AtomicC samplePbytes32C)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (phaseFuel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (le_stepFuel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncC_costAtS_le
  canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exprExtra_eq_zero_of_noOp exprExtra_exprRename kiTComp kiTSupp kiTSupp_compRename kiTX kiTX_anyM_le kiTX_avlInsertAtPathC_le kiTX_avlSearchB192C_le kiTX_bind_le kiTX_bind_ret kiTX_caseOpt kiTX_caseSum kiTX_compRename kiTX_findM_le kiTX_foldM_le kiTX_ite kiTX_iter_le kiTX_mapM_le kiTX_query_ddh_32 kiTX_query_ddh_lin kiTX_query_isCanonical_32 kiTX_query_kemDecaps_lin kiTX_query_kemEncaps_lin kiTX_query_kemKeyGen_lin kiTX_query_pow8_32 kiTX_query_pow8_lin kiTX_query_sigPkGen_32 kiTX_query_sigSign_lin kiTX_query_sigVerify_lin kiTX_query_sign_lin kiTX_query_x25519Base_32 kiTX_query_x25519_32 kiTX_ret kiTX_runAt1 kiTX_runAt2 kiTX_runAt3 kiTX_runAt4 kiTX_samplePbytes32C_le kiTX_sample_le loopX_congr_eq loopX_le_mul mem_kiTSupp_bind mem_kiTSupp_query_ptag_declLe mem_kiTSupp_query_sign_len mem_kiTSupp_ret mem_kiTSupp_runAt1 mem_kiTSupp_runAt2 mem_kiTSupp_samplePbytes32C_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTSigR_compXB_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
  (sigKeyInd1KeyKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length keyIndGame_roQuery_len_le_wireMax pqEMF_opX_bv256ToPbytes32 pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le pqEMF_opX_pu32OfNat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_time_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

/-! ## 1. Legacy-to-Atomic `kiEX` / `kiLX` / `kiGX` / `kiPX` & `dispatchKeyIndQ` Combinators -/

public section Engine

/-- Exact legacy interface identities: `liftGdhToSigDdh = liftGdhComp` and
`s1Prim = liftGdhComp ∘ gPrim`. -/
theorem liftGdhToSigDdh_eq_liftGdhComp :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t),
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c = liftGdhComp c
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query (Sum.inl _) _ | _, _, .query (Sum.inr ()) _ => rfl
  | _, _, .bind c k => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh, liftGdhComp,
      liftGdhToSigDdh_eq_liftGdhComp c, liftGdhToSigDdh_eq_liftGdhComp k]
  | _, _, .ite _ c d => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh, liftGdhComp,
      liftGdhToSigDdh_eq_liftGdhComp c, liftGdhToSigDdh_eq_liftGdhComp d]
  | _, _, .caseOpt _ n s => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh, liftGdhComp,
      liftGdhToSigDdh_eq_liftGdhComp n, liftGdhToSigDdh_eq_liftGdhComp s]
  | _, _, .caseSum _ l r => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh, liftGdhComp,
      liftGdhToSigDdh_eq_liftGdhComp l, liftGdhToSigDdh_eq_liftGdhComp r]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh, liftGdhComp, liftGdhToSigDdh_eq_liftGdhComp b]

theorem s1Prim_eq_liftGdh_gPrim :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t),
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c = liftGdhComp (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp,
      s1Prim_eq_liftGdh_gPrim c, s1Prim_eq_liftGdh_gPrim k]
  | _, _, .ite _ c d => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp,
      s1Prim_eq_liftGdh_gPrim c, s1Prim_eq_liftGdh_gPrim d]
  | _, _, .caseOpt _ n s => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp,
      s1Prim_eq_liftGdh_gPrim n, s1Prim_eq_liftGdh_gPrim s]
  | _, _, .caseSum _ l r => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp,
      s1Prim_eq_liftGdh_gPrim l, s1Prim_eq_liftGdh_gPrim r]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, liftGdhComp, s1Prim_eq_liftGdh_gPrim b]

/-- `exprExtra` of a lifted legacy `pqxdhOps` expression at `embedEnv ρ`. -/
@[expose] def kiEX (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) : ℕ :=
  exprExtra (pqEMF w) (mapExpr e) (embedEnv ρ)

/-- `exactX` of a lifted legacy `pqSigAndDdhIface` computation at `embedEnv ρ`. -/
@[expose] noncomputable def kiLX (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) (ρ : Env Γ) : ℕ :=
  kiTX w hw (mapComp tlSigDdhKeyInd c) (embedEnv ρ)

/-- `gsupp` preimage in `t.denote` of a lifted legacy `pqSigAndDdhIface` computation. -/
@[expose] def kiLSupp (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) (ρ : Env Γ) : Set t.denote :=
  { y | embedVal t y ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd c) (embedEnv ρ) }

/-- `exactX` of a lifted legacy `pqGapDhIface` computation (`liftGdhAtomic gdhLift1Key c`). -/
@[expose] noncomputable def kiGX (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) : ℕ :=
  kiLX w hw (liftGdhComp c) ρ

@[expose] def kiGSupp (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) : Set t.denote :=
  kiLSupp w hw (liftGdhComp c) ρ

/-- `exactX` of a lifted legacy `pqPrimIface` computation (`s1Prim c` / `liftGdhComp (gPrim c)`). -/
@[expose] noncomputable def kiPX (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) : ℕ :=
  kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) ρ

@[expose] def kiPSupp (w : ℕ) (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) : Set t.denote :=
  kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) ρ

theorem kiLX_liftGdhToSigDdh {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c) ρ = kiGX w hw c ρ := by
  unfold kiGX; rw [liftGdhToSigDdh_eq_liftGdhComp]

theorem kiLSupp_liftGdhToSigDdh {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) :
    kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftGdhToSigDdh c) ρ = kiGSupp w hw c ρ := by
  unfold kiGSupp; rw [liftGdhToSigDdh_eq_liftGdhComp]

theorem kiGX_gPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c) ρ = kiPX w hw c ρ := by
  unfold kiPX kiGX; rw [s1Prim_eq_liftGdh_gPrim]

theorem kiGSupp_gPrim {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) :
    kiGSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim c) ρ = kiPSupp w hw c ρ := by
  unfold kiPSupp kiGSupp; rw [s1Prim_eq_liftGdh_gPrim]

/-! ### `Ext.wk` & `kiEX` structural lemmas -/

@[simp] theorem eval_v_zero {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {τ : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (a : τ.denote) (ρ : Env Δ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v (Γ := τ :: Δ) (Δ := τ :: Δ) .zero).eval (.cons a ρ) = a := rfl

@[simp] theorem eval_v_step {Γ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {σ τ : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} [h : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (x : Var Γ τ) (a : σ.denote) (ρ : Env Δ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v (Γ := Γ) (Δ := σ :: Δ) x).eval (.cons a ρ) = (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v (Γ := Γ) (Δ := Δ) x).eval ρ := rfl

@[simp] theorem eval_v_refl {Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {τ : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (x : Var Δ τ) (ρ : Env Δ) :
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v (Γ := Δ) (Δ := Δ) x).eval ρ = ρ.get x := rfl

@[simp] theorem kiEX_var (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (x : Var Γ t) (ρ : Env Γ) :
    kiEX w (.var x) ρ = 0 := rfl

@[simp] theorem kiEX_v (w : ℕ) {Γ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.Ext Γ Δ]
    (x : Var Γ t) (ρ : Env Δ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v (Δ := Δ) x) ρ = 0 := rfl

@[simp] theorem kiEX_unit (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) : kiEX w .unit ρ = 0 := rfl
@[simp] theorem kiEX_bool (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (b : Bool) (ρ : Env Γ) :
    kiEX w (.bool b) ρ = 0 := rfl
@[simp] theorem kiEX_nat (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (n : ℕ) (ρ : Env Γ) :
    kiEX w (.nat n) ρ = 0 := rfl
@[simp] theorem kiEX_none (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiEX w (.none (t := t)) ρ = 0 := rfl
@[simp] theorem kiEX_nil (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiEX w (.nil (t := t)) ρ = 0 := rfl

@[simp] theorem kiEX_fst (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod a b)) (ρ : Env Γ) :
    kiEX w (.fst e) ρ = kiEX w e ρ := rfl

@[simp] theorem kiEX_snd (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod a b)) (ρ : Env Γ) :
    kiEX w (.snd e) ρ = kiEX w e ρ := rfl

@[simp] theorem kiEX_pair (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a) (y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ b) (ρ : Env Γ) :
    kiEX w (.pair x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_some (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a) (ρ : Env Γ) :
    kiEX w (.some x) ρ = kiEX w x ρ := rfl

@[simp] theorem kiEX_inl (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a) (ρ : Env Γ) :
    kiEX w (.inl (u := b) x) ρ = kiEX w x ρ := rfl

@[simp] theorem kiEX_inr (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ b) (ρ : Env Γ) :
    kiEX w (.inr (t := a) x) ρ = kiEX w x ρ := rfl

@[simp] theorem kiEX_cons (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a) (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list a)) (ρ : Env Γ) :
    kiEX w (.cons x xs) ρ = kiEX w x ρ + kiEX w xs ρ := rfl

@[simp] theorem kiEX_len (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list a)) (ρ : Env Γ) :
    kiEX w (.len xs) ρ = kiEX w xs ρ := rfl

@[simp] theorem kiEX_not (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (x : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool) (ρ : Env Γ) :
    kiEX w (.not x) ρ = kiEX w x ρ := rfl

@[simp] theorem kiEX_and (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool) (ρ : Env Γ) :
    kiEX w (.and x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_add (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (.add x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_sub (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (.sub x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_lt (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (.lt x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_eqN (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (.eqN x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_natEq (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.natEq x y) ρ = kiEX w x ρ + kiEX w y ρ := rfl

@[simp] theorem kiEX_ite (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool) (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    kiEX w (.ite c a b) ρ = kiEX w c ρ + max (kiEX w a ρ) (kiEX w b ρ) := rfl

@[simp] theorem kiEX_orE (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.orE a b) ρ = kiEX w a ρ + kiEX w b ρ := by
  simp [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.orE]

@[simp] theorem kiEX_isSomeE (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt t)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isSomeE e) ρ = kiEX w e ρ := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.isSomeE kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval]
  cases e.eval ρ <;> rfl

theorem kiEX_letE (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) u) (ρ : Env Γ) :
    kiEX w (.letE e b) ρ = kiEX w e ρ + kiEX w b (.cons (e.eval ρ) ρ) := by
  unfold kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval]

theorem kiEX_eLet (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) u) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet e k) ρ = kiEX w e ρ + kiEX w (k .zero) (.cons (e.eval ρ) ρ) :=
  kiEX_letE w e (k .zero) ρ

theorem kiEX_eLet2 (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (ea : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a) (eb : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ b)
    (k : Var (a :: .prod a b :: Γ) a → Var (b :: a :: .prod a b :: Γ) b →
      Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (b :: a :: .prod a b :: Γ) u) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet2 ea eb k) ρ =
      kiEX w ea ρ + kiEX w eb ρ +
        kiEX w (k .zero .zero)
          (.cons (eb.eval ρ) (.cons (ea.eval ρ) (.cons (ea.eval ρ, eb.eval ρ) ρ))) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eLet2
  rw [kiEX_eLet, kiEX_eLet, kiEX_eLet, kiEX_pair]
  change kiEX w ea ρ + kiEX w eb ρ +
    (0 + (0 + kiEX w (k .zero .zero)
      (.cons (eb.eval ρ) (.cons (ea.eval ρ) (.cons (ea.eval ρ, eb.eval ρ) ρ))))) = _
  omega

theorem kiEX_caseOpt (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt t)) (kn : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ u)
    (ks : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) u) (ρ : Env Γ) :
    kiEX w (.caseOpt e kn ks) ρ =
      kiEX w e ρ + Option.elim (e.eval ρ) (kiEX w kn ρ) (fun x => kiEX w ks (.cons x ρ)) := by
  unfold kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval]
  cases e.eval ρ <;> rfl

theorem kiEX_eCaseOpt (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt t)) (kn : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ u)
    (ks : Var (t :: Γ) t → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) u) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseOpt e kn ks) ρ =
      kiEX w e ρ + Option.elim (e.eval ρ) (kiEX w kn ρ) (fun x => kiEX w (ks .zero) (.cons x ρ)) :=
  kiEX_caseOpt w e kn (ks .zero) ρ

theorem kiEX_eCaseSum (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {a b u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum a b))
    (kl : Var (a :: Γ) a → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (a :: Γ) u)
    (kr : Var (b :: Γ) b → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (b :: Γ) u) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseSum e kl kr) ρ =
      kiEX w e ρ + Sum.elim (fun x => kiEX w (kl .zero) (.cons x ρ))
        (fun y => kiEX w (kr .zero) (.cons y ρ)) (e.eval ρ) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eCaseSum kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval]
  cases e.eval ρ <;> rfl

private theorem loopX_map_embedVal (K : ℕ) (t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig))
    (xs : List t.denote) (g : (embedTy t).denote → ℕ) :
    loopX K (xs.map (embedVal t)) g =
      loopX K xs (fun x => g (embedVal t x)) := by
  change (((xs.map (embedVal t)).take K).map g).sum =
    ((xs.take K).map (fun x => g (embedVal t x))).sum
  rw [← List.map_take, List.map_map]
  rfl

theorem kiEX_eFind_le (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list t))
    (p : Var (t :: Γ) t → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (xs.eval ρ).take K, kiEX w (p .zero) (.cons x ρ) ≤ B) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eFind K xs p) ρ ≤ kiEX w xs ρ + K * B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eFind kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval, embedVal]
  rw [loopX_map_embedVal]
  exact Nat.add_le_add_left (loopX_le_mul K B (xs.eval ρ) _ hp) _

theorem kiEX_eAny_le (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list t))
    (p : Var (t :: Γ) t → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) .bool) (ρ : Env Γ) {B : ℕ}
    (hp : ∀ x ∈ (xs.eval ρ).take K, kiEX w (p .zero) (.cons x ρ) ≤ B) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eAny K xs p) ρ ≤ kiEX w xs ρ + K * B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eAny kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval, embedVal]
  rw [loopX_map_embedVal]
  exact Nat.add_le_add_left (loopX_le_mul K B (xs.eval ρ) _ hp) _

theorem kiEX_eMap_le (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (xs : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list t))
    (f : Var (t :: Γ) t → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps (t :: Γ) u) (ρ : Env Γ) {B : ℕ}
    (hf : ∀ x ∈ (xs.eval ρ).take K, kiEX w (f .zero) (.cons x ρ) ≤ B) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eMap K xs f) ρ ≤ kiEX w xs ρ + K * B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eMap kiEX
  simp only [mapExpr, exprExtra, mapExpr_eval, embedVal]
  rw [loopX_map_embedVal]
  exact Nat.add_le_add_left (loopX_le_mul K B (xs.eval ρ) _ hf) _

/-- Boolean check that a legacy `pqxdhOps` expression contains **zero `.op` nodes**. -/
@[expose] def legacyNoOpB : {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} → {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} → Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => legacyNoOpB a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => legacyNoOpB a && legacyNoOpB b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .tset a b c
  | _, _, .foldrB _ a b c => legacyNoOpB a && legacyNoOpB b && legacyNoOpB c

theorem exprOpsB_mapExpr_of_legacyNoOpB :
    ∀ {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t),
      legacyNoOpB e = true → exprOpsB (fun _ => false) (mapExpr e) = true
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _ | _, _, .none, _
  | _, _, .nil, _ => rfl
  | _, _, .op _ _, h => by simp [legacyNoOpB] at h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h | _, _, .not a, h
  | _, _, .fst a, h | _, _, .snd a, h | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOpsB_mapExpr_of_legacyNoOpB a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h | _, _, .take a b, h
  | _, _, .appendL _ a b, h | _, _, .tget a b, h | _, _, .letE a b, h
  | _, _, .findB _ a b, h | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h => by
    simp only [legacyNoOpB, Bool.and_eq_true] at h
    have ha := exprOpsB_mapExpr_of_legacyNoOpB a h.1
    have hb := exprOpsB_mapExpr_of_legacyNoOpB b h.2
    simp [mapExpr, exprOpsB, ha, hb]
  | _, _, .ite a b c, h | _, _, .caseOpt a b c, h | _, _, .caseSum a b c, h
  | _, _, .tset a b c, h | _, _, .foldrB _ a b c, h => by
    simp only [legacyNoOpB, Bool.and_eq_true] at h
    have ha := exprOpsB_mapExpr_of_legacyNoOpB a h.1.1
    have hb := exprOpsB_mapExpr_of_legacyNoOpB b h.1.2
    have hc := exprOpsB_mapExpr_of_legacyNoOpB c h.2
    simp [mapExpr, exprOpsB, ha, hb, hc]

theorem kiEX_eq_zero_of_noOp (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (h : legacyNoOpB e = true) (ρ : Env Γ) :
    kiEX w e ρ = 0 :=
  exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr e) (exprOpsB_mapExpr_of_legacyNoOpB e h) (embedEnv ρ)

/-! ### `kiEX` bounds for individual `pqxdhOps` operators -/

theorem kiEX_litB_eq (w : ℕ) (m : ℕ+) (bs : Bytes)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB m bs) ρ =
      (pqEMF w).opX (.pbytesLit m bs) () := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB kiEX
  simp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval, Nat.zero_add]

theorem kiEX_litB_32_nil {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB 32 []) ρ ≤ 46818 := by
  have h := pqEMF_opX_pbytesLit_le hw 32 [] (by decide)
  have h32 : (32 : ℕ+).val = 32 := rfl
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval, List.length_nil] at h ⊢
  omega

theorem opX_litB_32_nil_le {w : ℕ} (hw : 64 ≤ w) :
    (pqEMF w).opX (.pbytesLit 32 []) () ≤ 46818 := by
  simpa only [← kiEX_litB_eq w 32 [] Env.nil] using kiEX_litB_32_nil hw Env.nil

theorem kiEX_litB_32_32 {w : ℕ} (hw : 64 ≤ w) (bs : Bytes) (hbs : bs.length ≤ 32)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB 32 bs) ρ ≤ 92300 := by
  have h := pqEMF_opX_pbytesLit_le hw 32 bs (by omega)
  have h32 : (32 : ℕ+).val = 32 := rfl
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval] at h ⊢
  omega

theorem opX_litB_32_32_le {w : ℕ} (hw : 64 ≤ w) (bs : Bytes) (hbs : bs.length ≤ 32) :
    (pqEMF w).opX (.pbytesLit 32 bs) () ≤ 92300 := by
  simpa only [← kiEX_litB_eq w 32 bs Env.nil] using kiEX_litB_32_32 hw bs hbs Env.nil

@[simp] theorem kiEX_lenB (w : ℕ) {m : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.lenB e) ρ = kiEX w e ρ + 13 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.lenB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra]
  rw [pqEMF_opX_pbytesLen]
  rfl

@[simp] theorem kiEX_u32OfNat (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.u32OfNat e) ρ = kiEX w e ρ + 16 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.u32OfNat kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra]
  rw [pqEMF_opX_pu32OfNat]
  rfl

theorem kiEX_eqU32_le {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ _root_.SignalPqxdh.LegacyCosted.U32) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqU32 a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 10000 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqU32 kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval]
  have h := pqEMF_opX_pu32Eq_le hw ((mapExpr a).eval (embedEnv ρ))
    ((mapExpr b).eval (embedEnv ρ))
  omega

theorem kiEX_optU32Eq_le {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt _root_.SignalPqxdh.LegacyCosted.U32)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.optU32Eq a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 10000 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.optU32Eq
  rw [kiEX_eLet2, kiEX_eCaseOpt]
  simp only [eval_v_step, eval_v_zero]
  cases ha : a.eval ρ with
  | none =>
    rw [Option.elim, kiEX_eCaseOpt]
    cases hb : b.eval ρ <;> (
      change kiEX w a ρ + kiEX w b ρ + 0 ≤ kiEX w a ρ + kiEX w b ρ + 10000
      omega)
  | some x =>
    rw [Option.elim, kiEX_eCaseOpt]
    cases hb : b.eval ρ with
    | none =>
      change kiEX w a ρ + kiEX w b ρ + 0 ≤ kiEX w a ρ + kiEX w b ρ + 10000
      omega
    | some y =>
      let ρ' : Env (_root_.SignalPqxdh.LegacyCosted.U32 :: _root_.SignalPqxdh.LegacyCosted.U32 ::
          .opt _root_.SignalPqxdh.LegacyCosted.U32 :: .opt _root_.SignalPqxdh.LegacyCosted.U32 ::
          .prod (.opt _root_.SignalPqxdh.LegacyCosted.U32) (.opt _root_.SignalPqxdh.LegacyCosted.U32) :: Γ) :=
        .cons y (.cons x (.cons (some y) (.cons (some x) (.cons (some x, some y) ρ))))
      have h := kiEX_eqU32_le hw (.var (.succ .zero)) (.var .zero) ρ'
      have hv1 : kiEX w (Expr.var (.succ .zero)) ρ' = 0 := rfl
      have hv0 : kiEX w (Expr.var .zero) ρ' = 0 := rfl
      change kiEX w a ρ + kiEX w b ρ +
        (0 + (0 + kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqU32
          (.var (.succ .zero)) (.var .zero)) ρ')) ≤ kiEX w a ρ + kiEX w b ρ + 10000
      omega

@[simp] theorem kiEX_widenB (w : ℕ) (m d : ℕ+) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.widenB m d e) ρ = kiEX w e ρ + 6 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.widenB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra]
  rw [pqEMF_opX_pbytesWiden]
  rfl

theorem kiEX_consB (w : ℕ) {m : ℕ+} (b : UInt8) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.consB b e) ρ = kiEX w e ρ + (38 * (e.eval ρ).length + 66) := by
  have h1 : kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.consB b e) ρ =
      kiEX w e ρ + (pqEMF w).opX (.pbytesCons b m) ((mapExpr e).eval (embedEnv ρ)) := rfl
  rw [h1, pqEMF_opX_pbytesCons, mapExpr_eval]
  rfl

theorem kiEX_encEC (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encEC e) ρ = kiEX w e ρ + (38 * (e.eval ρ).length + 66) :=
  kiEX_consB w TAG_EC_DJB e ρ

theorem kiEX_encKEM (w : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 1568)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.encKEM e) ρ = kiEX w e ρ + (38 * (e.eval ρ).length + 66) :=
  kiEX_consB w TAG_KYBER_1024 e ρ

theorem kiEX_takeKB (w : ℕ) (m k : ℕ+) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.takeKB m k e) ρ = kiEX w e ρ + (38 * (e.eval ρ).length + 66) := by
  have h1 : kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.takeKB m k e) ρ =
      kiEX w e ρ + (pqEMF w).opX (.pbytesTakeK m k) ((mapExpr e).eval (embedEnv ρ)) := rfl
  rw [h1, pqEMF_opX_pbytesTakeK, mapExpr_eval]
  rfl

theorem kiEX_dropB (w : ℕ) {m : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (n : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .nat) (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.dropB n e) ρ = kiEX w n ρ + kiEX w e ρ + (38 * (e.eval ρ).length + 66) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.dropB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval]
  rw [mapExpr_eval, mapExpr_eval, pqEMF_opX_pbytesDrop]
  rfl

theorem kiEX_slice32_le (w : ℕ) (off : ℕ) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 192)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.slice32 off e) ρ ≤ kiEX w e ρ + 76 * (e.eval ρ).length + 132 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.slice32
  rw [kiEX_takeKB, kiEX_dropB, kiEX_nat]
  have hd : ((_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.dropB (.nat off) e).eval ρ).length ≤ (e.eval ρ).length := by
    change ((e.eval ρ).drop off).length ≤ (e.eval ρ).length
    simp [List.length_drop]
  omega

theorem kiEX_eqB_le (w : ℕ) {m n : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B n)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB a b) ρ ≤
      kiEX w a ρ + kiEX w b ρ + 139 * (min (a.eval ρ).length (b.eval ρ).length / w + 1) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB kiEX
  dsimp only [mapExpr, mapOpExpr, aop, exprExtra, Expr.eval]
  rw [mapExpr_eval, mapExpr_eval]
  have h := pqEMF_opX_pbytesEq_le w m n (a.eval ρ) (b.eval ρ)
  dsimp only [embedVal, _root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedBase] at h ⊢
  omega

theorem kiEX_eqB_le_of_left32 {w : ℕ} (hw : 64 ≤ w) {m n : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B n)) (ρ : Env Γ)
    (ha : (a.eval ρ).length ≤ 32) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 139 := by
  refine (kiEX_eqB_le w a b ρ).trans ?_
  have hm : min (a.eval ρ).length (b.eval ρ).length < w :=
    Nat.lt_of_le_of_lt ((Nat.min_le_left _ _).trans ha) (by omega)
  rw [Nat.div_eq_of_lt hm]

theorem kiEX_eqB_le_of_right32 {w : ℕ} (hw : 64 ≤ w) {m n : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B n)) (ρ : Env Γ)
    (hb : (b.eval ρ).length ≤ 32) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 139 := by
  refine (kiEX_eqB_le w a b ρ).trans ?_
  have hm : min (a.eval ρ).length (b.eval ρ).length < w :=
    Nat.lt_of_le_of_lt ((Nat.min_le_right _ _).trans hb) (by omega)
  rw [Nat.div_eq_of_lt hm]

theorem kiEX_eqB_le_of_left1568 {w : ℕ} (hw : 64 ≤ w) {m n : ℕ+} {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (a : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B n)) (ρ : Env Γ)
    (ha : (a.eval ρ).length ≤ 1568) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.eqB a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 3475 := by
  refine (kiEX_eqB_le w a b ρ).trans ?_
  have hm : min (a.eval ρ).length (b.eval ρ).length ≤ 1568 :=
    (Nat.min_le_left _ _).trans ha
  have hd : min (a.eval ρ).length (b.eval ρ).length / w ≤ 1568 / 64 :=
    (Nat.div_le_div_right hm).trans (Nat.div_le_div_left hw (by decide))
  omega

theorem kiEX_nonZero32_le {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) :
    kiEX w (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.nonZero32 e) ρ ≤ kiEX w e ρ + 92500 := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.nonZero32
  rw [kiEX_not]
  refine (kiEX_eqB_le_of_right32 hw e (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.litB 32 (List.replicate 32 0)) ρ
    (by change (List.replicate 32 (0 : UInt8)).length ≤ 32; simp)).trans ?_
  have hl := kiEX_litB_32_32 hw (List.replicate 32 0) (by simp) ρ
  omega

/-! ### `kiLX` / `kiGX` / `kiPX` & `kiLSupp` / `kiGSupp` / `kiPSupp` monadic combinators -/

@[simp] theorem kiLX_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    kiLX w hw (.ret e) ρ = kiEX w e ρ := rfl

@[simp] theorem kiGX_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    kiGX w hw (.ret e) ρ = kiEX w e ρ := rfl

@[simp] theorem kiPX_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    kiPX w hw (.ret e) ρ = kiEX w e ρ := rfl

theorem mem_kiLSupp_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiLSupp w hw (.ret e) ρ) : y = e.eval ρ := by
  unfold kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq, mapComp] at hy
  have h := mem_kiTSupp_ret hw (mapExpr e) (embedEnv ρ) hy
  rw [mapExpr_eval] at h
  have hp := congrArg (projVal t) h
  simpa [projVal_embedVal] using hp

theorem mem_kiGSupp_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiGSupp w hw (.ret e) ρ) : y = e.eval ρ :=
  mem_kiLSupp_ret hw e ρ hy

theorem mem_kiPSupp_ret {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiPSupp w hw (.ret e) ρ) : y = e.eval ρ :=
  mem_kiLSupp_ret hw e ρ hy

theorem kiLX_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ = kiEX w e ρ + kiLX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV kiLX kiEX
  dsimp only [mapComp, embedEnv]
  rw [kiTX_bind_ret, mapExpr_eval]

theorem kiGX_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (t :: Γ) u) (ρ : Env Γ) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ = kiEX w e ρ + kiGX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  have h := kiLX_letV hw e (fun x => liftGdhComp (k x)) ρ
  dsimp only [kiGX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV, liftGdhComp] at h ⊢
  exact h

theorem kiPX_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (t :: Γ) u) (ρ : Env Γ) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ = kiEX w e ρ + kiPX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  have h := kiLX_letV hw e (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (k x)) ρ
  dsimp only [kiPX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at h ⊢
  exact h

theorem mem_kiLSupp_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ) :
    y ∈ kiLSupp w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  unfold kiLSupp _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV at hy
  unfold kiLSupp
  dsimp only [Set.mem_ofPred_eq, mapComp, embedEnv] at hy ⊢
  obtain ⟨x, hx, hk⟩ := mem_kiTSupp_bind hw (.ret (mapExpr e))
    (mapComp tlSigDdhKeyInd (k .zero)) (embedEnv ρ) hy
  have hxe := mem_kiTSupp_ret hw (mapExpr e) (embedEnv ρ) hx
  rw [mapExpr_eval] at hxe; subst hxe
  exact hk

theorem mem_kiGSupp_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiGSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ) :
    y ∈ kiGSupp w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  dsimp only [kiGSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV, liftGdhComp] at hy ⊢
  exact mem_kiLSupp_letV hw e (fun x => liftGdhComp (k x)) ρ hy

theorem mem_kiPSupp_letV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV e k) ρ) :
    y ∈ kiPSupp w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  dsimp only [kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.letV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hy ⊢
  exact mem_kiLSupp_letV hw e (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (k x)) ρ hy

theorem kiLX_bindV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ)
    {B₁ B₂ : ℕ} (hc : kiLX w hw c ρ ≤ B₁)
    (hk : ∀ x ∈ kiLSupp w hw c ρ, kiLX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ ≤ B₁ + B₂ := by
  unfold kiLX _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV
  dsimp only [mapComp]
  unfold kiLX at hc
  refine kiTX_bind_le hw (mapComp tlSigDdhKeyInd c) (mapComp tlSigDdhKeyInd (k .zero))
    (embedEnv ρ) hc fun z hz => ?_
  have hz' : projVal t z ∈ kiLSupp w hw c ρ := by
    unfold kiLSupp; dsimp only [Set.mem_ofPred_eq]
    rwa [embedVal_projVal]
  have h := hk (projVal t z) hz'
  unfold kiLX at h
  dsimp only [embedEnv] at h
  rwa [embedVal_projVal t z] at h

theorem kiGX_bindV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (t :: Γ) u) (ρ : Env Γ)
    {B₁ B₂ : ℕ} (hc : kiGX w hw c ρ ≤ B₁)
    (hk : ∀ x ∈ kiGSupp w hw c ρ, kiGX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ ≤ B₁ + B₂ := by
  dsimp only [kiGX, kiGSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp] at hc hk ⊢
  exact kiLX_bindV_le hw (liftGdhComp c) (fun x => liftGdhComp (k x)) ρ hc hk

theorem kiPX_bindV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (t :: Γ) u) (ρ : Env Γ)
    {B₁ B₂ : ℕ} (hc : kiPX w hw c ρ ≤ B₁)
    (hk : ∀ x ∈ kiPSupp w hw c ρ, kiPX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ ≤ B₁ + B₂ := by
  dsimp only [kiPX, kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hc hk ⊢
  exact kiLX_bindV_le hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c)
    (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (k x)) ρ hc hk

theorem mem_kiLSupp_bindV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ) :
    ∃ x ∈ kiLSupp w hw c ρ, y ∈ kiLSupp w hw (k .zero) (.cons x ρ) := by
  unfold kiLSupp _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV at hy
  dsimp only [Set.mem_ofPred_eq, mapComp] at hy
  obtain ⟨z, hz, hk⟩ := mem_kiTSupp_bind hw (mapComp tlSigDdhKeyInd c)
    (mapComp tlSigDdhKeyInd (k .zero)) (embedEnv ρ) hy
  refine ⟨projVal t z, ?_, ?_⟩
  · unfold kiLSupp; dsimp only [Set.mem_ofPred_eq]
    rwa [embedVal_projVal]
  · unfold kiLSupp; dsimp only [Set.mem_ofPred_eq, embedEnv]
    rwa [embedVal_projVal]

theorem mem_kiGSupp_bindV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiGSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ) :
    ∃ x ∈ kiGSupp w hw c ρ, y ∈ kiGSupp w hw (k .zero) (.cons x ρ) := by
  dsimp only [kiGSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV, liftGdhComp] at hy ⊢
  exact mem_kiLSupp_bindV hw (liftGdhComp c) (fun x => liftGdhComp (k x)) ρ hy

theorem mem_kiPSupp_bindV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t u : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (k : Var (t :: Γ) t → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (t :: Γ) u) (ρ : Env Γ)
    {y : u.denote} (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV c k) ρ) :
    ∃ x ∈ kiPSupp w hw c ρ, y ∈ kiPSupp w hw (k .zero) (.cons x ρ) := by
  dsimp only [kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hy ⊢
  exact mem_kiLSupp_bindV hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (k x)) ρ hy

theorem kiLX_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    kiLX w hw (.ite b c d) ρ =
      kiEX w b ρ + (if b.eval ρ then kiLX w hw c ρ else kiLX w hw d ρ) := by
  unfold kiLX kiEX
  dsimp only [mapComp]
  rw [kiTX_ite, mapExpr_eval]
  cases b.eval ρ <;> rfl

theorem kiGX_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) :
    kiGX w hw (.ite b c d) ρ =
      kiEX w b ρ + (if b.eval ρ then kiGX w hw c ρ else kiGX w hw d ρ) := by
  have h := kiLX_ite hw b (liftGdhComp c) (liftGdhComp d) ρ
  dsimp only [kiGX, liftGdhComp] at h ⊢
  exact h

theorem kiPX_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) :
    kiPX w hw (.ite b c d) ρ =
      kiEX w b ρ + (if b.eval ρ then kiPX w hw c ρ else kiPX w hw d ρ) := by
  have h := kiLX_ite hw b (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c)
    (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim d) ρ
  dsimp only [kiPX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at h ⊢
  exact h

theorem mem_kiLSupp_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiLSupp w hw (.ite b c d) ρ) :
    (b.eval ρ = true ∧ y ∈ kiLSupp w hw c ρ) ∨ (b.eval ρ = false ∧ y ∈ kiLSupp w hw d ρ) := by
  unfold kiLSupp at hy ⊢
  dsimp only [Set.mem_ofPred_eq, mapComp] at hy ⊢
  have heq : kiTSupp w hw (.ite (mapExpr b) (mapComp tlSigDdhKeyInd c) (mapComp tlSigDdhKeyInd d))
      (embedEnv ρ) =
      if b.eval ρ then kiTSupp w hw (mapComp tlSigDdhKeyInd c) (embedEnv ρ)
      else kiTSupp w hw (mapComp tlSigDdhKeyInd d) (embedEnv ρ) := by
    unfold kiTSupp
    have hm : (mapExpr b).eval (embedEnv ρ) = b.eval ρ := mapExpr_eval b ρ
    cases hb : b.eval ρ <;>
      simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC,
        wireEval, hm, hb, ↓reduceIte, Bool.false_eq_true]
  rw [heq] at hy
  cases hb : b.eval ρ
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy; exact Or.inr ⟨rfl, hy⟩
  · simp only [hb, ↓reduceIte] at hy; exact Or.inl ⟨rfl, hy⟩

theorem mem_kiGSupp_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiGSupp w hw (.ite b c d) ρ) :
    (b.eval ρ = true ∧ y ∈ kiGSupp w hw c ρ) ∨ (b.eval ρ = false ∧ y ∈ kiGSupp w hw d ρ) := by
  dsimp only [kiGSupp, liftGdhComp] at hy ⊢
  exact mem_kiLSupp_ite hw b (liftGdhComp c) (liftGdhComp d) ρ hy

theorem mem_kiPSupp_ite {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (b : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ kiPSupp w hw (.ite b c d) ρ) :
    (b.eval ρ = true ∧ y ∈ kiPSupp w hw c ρ) ∨ (b.eval ρ = false ∧ y ∈ kiPSupp w hw d ρ) := by
  dsimp only [kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hy ⊢
  exact mem_kiLSupp_ite hw b (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim d) ρ hy

theorem kiLX_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (α :: Γ) t) (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ =
      kiEX w e ρ + Option.elim (e.eval ρ) (kiLX w hw kn ρ)
        (fun x => kiLX w hw (ks .zero) (.cons x ρ)) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV kiLX kiEX
  dsimp only [mapComp, embedEnv]
  rw [kiTX_caseOpt, mapExpr_eval]
  cases e.eval ρ <;> rfl

theorem kiGX_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (α :: Γ) t) (ρ : Env Γ) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ =
      kiEX w e ρ + Option.elim (e.eval ρ) (kiGX w hw kn ρ)
        (fun x => kiGX w hw (ks .zero) (.cons x ρ)) := by
  have h := kiLX_caseOptV hw e (liftGdhComp kn) (fun x => liftGdhComp (ks x)) ρ
  dsimp only [kiGX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV, liftGdhComp] at h ⊢
  exact h

theorem kiPX_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (α :: Γ) t) (ρ : Env Γ) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ =
      kiEX w e ρ + Option.elim (e.eval ρ) (kiPX w hw kn ρ)
        (fun x => kiPX w hw (ks .zero) (.cons x ρ)) := by
  have h := kiLX_caseOptV hw e (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim kn)
    (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (ks x)) ρ
  dsimp only [kiPX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at h ⊢
  exact h

theorem mem_kiLSupp_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (α :: Γ) t) (ρ : Env Γ)
    {y : t.denote} (hy : y ∈ kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ) :
    (e.eval ρ = none ∧ y ∈ kiLSupp w hw kn ρ) ∨
      ∃ x, e.eval ρ = some x ∧ y ∈ kiLSupp w hw (ks .zero) (.cons x ρ) := by
  unfold kiLSupp _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV at hy
  unfold kiLSupp
  dsimp only [Set.mem_ofPred_eq, mapComp, embedEnv] at hy ⊢
  have heq : kiTSupp w hw (.caseOpt (mapExpr e) (mapComp tlSigDdhKeyInd kn)
      (mapComp tlSigDdhKeyInd (ks .zero))) (embedEnv ρ) =
      Option.elim (e.eval ρ) (kiTSupp w hw (mapComp tlSigDdhKeyInd kn) (embedEnv ρ))
        (fun x => kiTSupp w hw (mapComp tlSigDdhKeyInd (ks .zero))
          (.cons (embedVal α x) (embedEnv ρ))) := by
    unfold kiTSupp
    have hm := mapExpr_eval e ρ
    cases h : e.eval ρ <;>
      simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC,
        wireEval, hm, h, embedVal, Option.elim]
  rw [heq] at hy
  cases h : e.eval ρ with
  | none => rw [h] at hy; exact Or.inl ⟨rfl, hy⟩
  | some x => rw [h] at hy; exact Or.inr ⟨x, rfl, hy⟩

theorem mem_kiGSupp_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (α :: Γ) t) (ρ : Env Γ)
    {y : t.denote} (hy : y ∈ kiGSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ) :
    (e.eval ρ = none ∧ y ∈ kiGSupp w hw kn ρ) ∨
      ∃ x, e.eval ρ = some x ∧ y ∈ kiGSupp w hw (ks .zero) (.cons x ρ) := by
  dsimp only [kiGSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV, liftGdhComp] at hy ⊢
  exact mem_kiLSupp_caseOptV hw e (liftGdhComp kn) (fun x => liftGdhComp (ks x)) ρ hy

theorem mem_kiPSupp_caseOptV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt α))
    (kn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ks : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (α :: Γ) t) (ρ : Env Γ)
    {y : t.denote} (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV e kn ks) ρ) :
    (e.eval ρ = none ∧ y ∈ kiPSupp w hw kn ρ) ∨
      ∃ x, e.eval ρ = some x ∧ y ∈ kiPSupp w hw (ks .zero) (.cons x ρ) := by
  dsimp only [kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hy ⊢
  exact mem_kiLSupp_caseOptV hw e (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim kn) (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (ks x)) ρ hy

theorem kiLX_caseSumV {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {α β t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum α β))
    (kl : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (α :: Γ) t)
    (kr : Var (β :: Γ) β → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (β :: Γ) t) (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseSumV e kl kr) ρ =
      kiEX w e ρ + Sum.elim (fun a => kiLX w hw (kl .zero) (.cons a ρ))
        (fun b => kiLX w hw (kr .zero) (.cons b ρ)) (e.eval ρ) := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseSumV kiLX kiEX
  dsimp only [mapComp, embedEnv]
  rw [kiTX_caseSum, mapExpr_eval]
  cases e.eval ρ <;> rfl

theorem kiGX_caseSumV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α β t : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.sum α β))
    (kl : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (α :: Γ) t)
    (kr : Var (β :: Γ) β → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (β :: Γ) t) (ρ : Env Γ) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseSumV e kl kr) ρ =
      kiEX w e ρ + Sum.elim (fun a => kiGX w hw (kl .zero) (.cons a ρ))
        (fun b => kiGX w hw (kr .zero) (.cons b ρ)) (e.eval ρ) := by
  have h := kiLX_caseSumV hw e (fun x => liftGdhComp (kl x)) (fun x => liftGdhComp (kr x)) ρ
  dsimp only [kiGX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.caseSumV, liftGdhComp] at h ⊢
  exact h

theorem kiLX_findMV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (α :: Γ) .bool) (ρ : Env Γ)
    {B : ℕ} (hp : ∀ x ∈ (l.eval ρ).take K, kiLX w hw (p .zero) (.cons x ρ) ≤ B) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ ≤ kiEX w l ρ + K * B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV kiLX kiEX
  dsimp only [mapComp]
  refine kiTX_findM_le hw K (mapExpr l) (mapComp tlSigDdhKeyInd (p .zero)) (embedEnv ρ) fun z hz => ?_
  rw [mapExpr_eval, embedVal, ← List.map_take, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have h := hp x hx
  unfold kiLX at h; dsimp only [embedEnv] at h
  exact h

theorem kiGX_findMV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (α :: Γ) .bool) (ρ : Env Γ)
    {B : ℕ} (hp : ∀ x ∈ (l.eval ρ).take K, kiGX w hw (p .zero) (.cons x ρ) ≤ B) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ ≤ kiEX w l ρ + K * B := by
  dsimp only [kiGX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV, liftGdhComp] at hp ⊢
  exact kiLX_findMV_le hw K l (fun x => liftGdhComp (p x)) ρ hp

theorem kiPX_findMV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (α :: Γ) .bool) (ρ : Env Γ)
    {B : ℕ} (hp : ∀ x ∈ (l.eval ρ).take K, kiPX w hw (p .zero) (.cons x ρ) ≤ B) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ ≤ kiEX w l ρ + K * B := by
  dsimp only [kiPX, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hp ⊢
  exact kiLX_findMV_le hw K l (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (p x)) ρ hp

private theorem mem_gsupp_findML {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I) {α : Type}
    (p : α → OracleComp (unifSpec + (Computational.Proofs.WordRAM.Compile.Interface.wireSpec I)) Bool) :
    ∀ (xs : List α) {y : Option α},
      y ∈ gsupp I A (_root_.ReductionDsl.findML p xs) →
        y = none ∨ ∃ x ∈ xs, y = some x
  | [], y, hy => by
    have h := mem_gsupp_pure hy
    exact Or.inl h
  | x :: xs, y, hy => by
    simp only [_root_.ReductionDsl.findML] at hy
    obtain ⟨b, _, hb⟩ := mem_gsupp_bind hy
    cases b with
    | true =>
      have h := mem_gsupp_pure hb
      exact Or.inr ⟨x, by simp, h⟩
    | false =>
      rcases mem_gsupp_findML A p xs hb with rfl | ⟨z, hz, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, by simp [hz], rfl⟩

theorem mem_kiLSupp_findMV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface (α :: Γ) .bool) (ρ : Env Γ)
    {y : Option α.denote} (hy : y ∈ kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ) :
    y = none ∨ ∃ x ∈ l.eval ρ, y = some x := by
  unfold kiLSupp _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV at hy
  dsimp only [Set.mem_ofPred_eq, mapComp] at hy
  have heq : kiTSupp w hw (.findM K (mapExpr l) (mapComp tlSigDdhKeyInd (p .zero))) (embedEnv ρ) =
      gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) (kiNRAns keyIndAnsCap)
        (_root_.ReductionDsl.findML
          (fun z => wireEval (kiTComp w hw (mapComp tlSigDdhKeyInd (p .zero))) (.cons z (embedEnv ρ)))
          (((mapExpr l).eval (embedEnv ρ)).take K)) := rfl
  rw [heq] at hy
  have hm := mem_gsupp_findML (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (kiNRAns keyIndAnsCap)
    (fun z => wireEval (kiTComp w hw (mapComp tlSigDdhKeyInd (p .zero))) (.cons z (embedEnv ρ)))
    (((mapExpr l).eval (embedEnv ρ)).take K) hy
  rcases hm with hnone | ⟨z, hz, hsome⟩
  · cases y with
    | none => exact Or.inl rfl
    | some _ => nomatch hnone
  · rw [mapExpr_eval, embedVal, ← List.map_take, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    cases y with
    | none => nomatch hsome
    | some y0 =>
      injection hsome with heq
      have hp := congrArg (projVal α) heq
      simp only [projVal_embedVal] at hp
      subst hp
      exact Or.inr ⟨y0, List.mem_of_mem_take hx, rfl⟩

theorem mem_kiGSupp_findMV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface (α :: Γ) .bool) (ρ : Env Γ)
    {y : Option α.denote} (hy : y ∈ kiGSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ) :
    y = none ∨ ∃ x ∈ l.eval ρ, y = some x := by
  dsimp only [kiGSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV, liftGdhComp] at hy
  exact mem_kiLSupp_findMV hw K l (fun x => liftGdhComp (p x)) ρ hy

theorem mem_kiPSupp_findMV {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (α :: Γ) .bool) (ρ : Env Γ)
    {y : Option α.denote} (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV K l p) ρ) :
    y = none ∨ ∃ x ∈ l.eval ρ, y = some x := by
  dsimp only [kiPSupp, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.findMV,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase] at hy
  exact mem_kiLSupp_findMV hw K l (fun x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (p x)) ρ hy

theorem kiPX_anyMV_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {α : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (K : ℕ)
    (l : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.list α))
    (p : Var (α :: Γ) α → Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (α :: Γ) .bool) (ρ : Env Γ)
    {B : ℕ} (hp : ∀ x ∈ (l.eval ρ).take K, kiPX w hw (p .zero) (.cons x ρ) ≤ B) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.anyMV K l p) ρ ≤ kiEX w l ρ + K * B := by
  unfold _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.anyMV kiPX kiLX kiEX
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase
  dsimp only [mapComp]
  refine kiTX_anyM_le hw K (mapExpr l) (mapComp tlSigDdhKeyInd (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (p .zero)))
    (embedEnv ρ) fun z hz => ?_
  rw [mapExpr_eval, embedVal, ← List.map_take, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have h := hp x hx
  unfold kiPX kiLX at h; dsimp only [embedEnv] at h
  exact h

/-! ### Legacy sampler & query `kiPX` / `kiGX` / `kiLX` bounds + `DeclLe` outputs -/

theorem kiPX_sBytes32_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiPX w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 ρ ≤ 1442 :=
  kiTX_samplePbytes32C_le hw (embedEnv ρ)

theorem mem_kiPSupp_sBytes32_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ)
    {y : Bytes} (hy : y ∈ kiPSupp w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sBytes32 ρ) :
    y.length = 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_samplePbytes32C_len hw (embedEnv ρ) hy

theorem kiPX_sDrKey96_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiPX w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96 ρ ≤ 4326 := by
  have heq : mapComp tlSigDdhKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (Γ := Γ)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96) =
      (Comp.bind (Γ := embedCtx Γ) (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
          (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair (aop .bv256ToPbytes32 .v2)
              (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0))))))) := rfl
  unfold kiPX kiLX; rw [heq]
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 4320)
    ((kiTX_sample_le hw _ _ _).trans (by simp [exprExtra])) fun b1 _ => ?_).trans (by decide)
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 4314)
    ((kiTX_sample_le hw _ _ _).trans (by simp [exprExtra])) fun b2 _ => ?_).trans (by decide)
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 4308)
    ((kiTX_sample_le hw _ _ _).trans (by simp [exprExtra])) fun b3 _ => ?_).trans (by decide)
  change exprExtra (pqEMF w) (.pair (aop .bv256ToPbytes32 .v2)
      (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0)))
    (.cons b3 (.cons b2 (.cons b1 (embedEnv ρ)))) ≤ 4308
  dsimp only [aop, exprExtra, Expr.v0, Expr.v1, Expr.v2]
  simp only [pqEMF_opX_bv256ToPbytes32]
  decide

theorem mem_kiPSupp_sDrKey96_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ)
    {dk : Bytes × Bytes × Bytes} (hy : dk ∈ kiPSupp w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96 ρ) :
    dk.1.length = 32 ∧ dk.2.1.length = 32 ∧ dk.2.2.length = 32 := by
  have hl : ∀ b : BitVec 256, (_root_.SignalPqxdh.word256ToBytes b).length = 32 := fun _ => by
    simp [_root_.SignalPqxdh.word256ToBytes]
  have heq : mapComp tlSigDdhKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (Γ := Γ)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96) =
      (Comp.bind (Γ := embedCtx Γ) (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
          (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair (aop .bv256ToPbytes32 .v2)
              (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0))))))) := rfl
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  rw [heq] at hy
  obtain ⟨b1, _, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  obtain ⟨b2, _, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  obtain ⟨b3, _, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
  have hr := mem_kiTSupp_ret hw _ _ h3
  rcases dk with ⟨k1, k2, k3⟩
  have he1 : k1 = _root_.SignalPqxdh.word256ToBytes b1 := congrArg Prod.fst hr
  have he2 : k2 = _root_.SignalPqxdh.word256ToBytes b2 := congrArg (fun p => p.2.1) hr
  have he3 : k3 = _root_.SignalPqxdh.word256ToBytes b3 := congrArg (fun p => p.2.2) hr
  rw [he1, he2, he3]
  exact ⟨hl b1, hl b2, hl b3⟩

theorem kiPX_sRandom64_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ) :
    kiPX w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sRandom64 ρ ≤ 5500 := by
  have hl : ∀ b : BitVec 256, (_root_.SignalPqxdh.word256ToBytes b).length = 32 := fun _ => by
    simp [_root_.SignalPqxdh.word256ToBytes]
  have heq : mapComp tlSigDdhKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (Γ := Γ)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sRandom64) =
      (Comp.bind (Γ := embedCtx Γ) (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
          (.ret (aop (.pbytesCat 32 32)
            (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0)))))) := rfl
  unfold kiPX kiLX; rw [heq]
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 5390)
    ((kiTX_sample_le hw _ _ _).trans (by simp [exprExtra])) fun b1 _ => ?_).trans (by decide)
  refine (kiTX_bind_le hw _ _ _ (B₁ := 6) (B₂ := 5380)
    ((kiTX_sample_le hw _ _ _).trans (by simp [exprExtra])) fun b2 _ => ?_).trans (by decide)
  change exprExtra (pqEMF w) (aop (.pbytesCat 32 32)
      (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0)))
    (.cons b2 (.cons b1 (embedEnv ρ))) ≤ 5380
  dsimp only [aop, exprExtra, Expr.eval, Expr.v0, Expr.v1, Env.get, AtomicPureOp.eval]
  rw [pqEMF_opX_bv256ToPbytes32, pqEMF_opX_bv256ToPbytes32, pqEMF_opX_pbytesCat, hl, hl]
  decide

theorem mem_kiPSupp_sRandom64_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} (ρ : Env Γ)
    {y : Bytes} (hy : y ∈ kiPSupp w hw _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sRandom64 ρ) :
    y.length = 64 := by
  have hl : ∀ b : BitVec 256, (_root_.SignalPqxdh.word256ToBytes b).length = 32 := fun _ => by
    simp [_root_.SignalPqxdh.word256ToBytes]
  have heq : mapComp tlSigDdhKeyInd
      (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim (Γ := Γ)
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sRandom64) =
      (Comp.bind (Γ := embedCtx Γ) (.sample (UniformSamplerTag.base .bv256) .unit)
        (.bind (.sample (UniformSamplerTag.base .bv256) .unit)
          (.ret (aop (.pbytesCat 32 32)
            (.pair (aop .bv256ToPbytes32 .v1) (aop .bv256ToPbytes32 .v0)))))) := rfl
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  rw [heq] at hy
  obtain ⟨b1, _, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  obtain ⟨b2, _, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have hr : y = _root_.SignalPqxdh.word256ToBytes b1 ++ _root_.SignalPqxdh.word256ToBytes b2 :=
    mem_kiTSupp_ret hw _ _ h2
  have hb1 := hl b1
  have hb2 := hl b2
  rw [hr, List.length_append]; omega

theorem kiTX_sampleDrKey96LiftC_le {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    kiTX w hw (sampleDrKey96LiftC gdhLift1Key) ρ ≤ 4326 := by
  unfold sampleDrKey96LiftC
  rw [kiTX_compRename hw _ emptyVarRen .nil ρ (fun v => nomatch v)]
  show kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gPrim
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sDrKey96) (.nil : Env []) ≤ 4326
  rw [kiGX_gPrim]
  exact kiPX_sDrKey96_le hw (.nil : Env [])

theorem mem_kiTSupp_sampleDrKey96LiftC_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    (ρ : Env Γ) {dk : Bytes × Bytes × Bytes}
    (hy : dk ∈ kiTSupp w hw (sampleDrKey96LiftC gdhLift1Key) ρ) :
    dk.1.length = 32 ∧ dk.2.1.length = 32 ∧ dk.2.2.length = 32 := by
  unfold sampleDrKey96LiftC at hy
  rw [kiTSupp_compRename hw _ emptyVarRen .nil ρ (fun v => nomatch v)] at hy
  refine mem_kiPSupp_sDrKey96_len hw (.nil : Env []) ?_
  unfold kiPSupp kiLSupp
  dsimp only [Set.mem_ofPred_eq]
  rcases dk with ⟨k1, k2, k3⟩
  exact hy

theorem kiPX_qPow8_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) (he : (e.eval ρ).length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qPow8 e) ρ ≤ kiEX w e ρ + 20300000 :=
  kiTX_query_pow8_32 hw hw192 (mapExpr e) (embedEnv ρ) (by rw [mapExpr_eval]; exact he)

theorem mem_kiPSupp_qPow8_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qPow8 e) ρ) : y.length ≤ 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw .pow8 (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qX25519Base_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) (he : (e.eval ρ).length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base e) ρ ≤ kiEX w e ρ + 20300000 :=
  kiTX_query_x25519Base_32 hw hw192 (mapExpr e) (embedEnv ρ) (by rw [mapExpr_eval]; exact he)

theorem mem_kiPSupp_qX25519Base_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519Base e) ρ) : y.length ≤ 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw .x25519Base (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qSigPkGen_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) (he : (e.eval ρ).length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigPkGen e) ρ ≤ kiEX w e ρ + 20300000 :=
  kiTX_query_sigPkGen_32 hw hw192 (mapExpr e) (embedEnv ρ) (by rw [mapExpr_eval]; exact he)

theorem mem_kiPSupp_qSigPkGen_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigPkGen e) ρ) : y.length ≤ 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw .sigPkGen (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qX25519_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) (ρ : Env Γ)
    (h1 : (e.eval ρ).1.length ≤ 32) (h2 : (e.eval ρ).2.length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519 e) ρ ≤ kiEX w e ρ + 20400000 :=
  kiTX_query_x25519_32 hw hw192 (mapExpr e) (embedEnv ρ)
    (by rw [mapExpr_eval]; exact h1) (by rw [mapExpr_eval]; exact h2)

theorem mem_kiPSupp_qX25519_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qX25519 e) ρ) : y.length ≤ 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw .x25519 (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qIsCanonical_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ) (he : (e.eval ρ).length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qIsCanonical e) ρ ≤ kiEX w e ρ + 3700000 :=
  kiTX_query_isCanonical_32 hw hw192 (mapExpr e) (embedEnv ρ) (by rw [mapExpr_eval]; exact he)

theorem kiPX_qSigVerify_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (.prod (_root_.SignalPqxdh.LegacyCosted.B m) (_root_.SignalPqxdh.LegacyCosted.B 64)))) (ρ : Env Γ) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigVerify m e) ρ ≤
      kiEX w e ρ + 1107 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) +
        3665000 := by
  have h := kiTX_query_sigVerify_lin hw hw192 m hm (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  exact h

theorem kiPX_qSigSign_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (.prod (_root_.SignalPqxdh.LegacyCosted.B m) (_root_.SignalPqxdh.LegacyCosted.B 64)))) (ρ : Env Γ) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigSign m e) ρ ≤
      kiEX w e ρ + 2205 * ((e.eval ρ).1.length + (e.eval ρ).2.1.length + (e.eval ρ).2.2.length) +
        20212000 := by
  have h := kiTX_query_sigSign_lin hw hw192 m hm (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  exact h

theorem mem_kiPSupp_qSigSign_len {w : ℕ} (hw : 0 < w) (m : ℕ+) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (.prod (_root_.SignalPqxdh.LegacyCosted.B m) (_root_.SignalPqxdh.LegacyCosted.B 64)))) (ρ : Env Γ)
    {y : Bytes} (hy : y ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigSign m e) ρ) : y.length ≤ 64 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw (.sigSign m) (mapExpr e) (embedEnv ρ) hy

theorem kiLX_qSigDdhSign_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (m : ℕ+)
    (hm : m.val ≤ tightWidths.sig.val) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigDdhSign m e) ρ ≤
      kiEX w e ρ + 2205 * (e.eval ρ).length + 20137000 := by
  have h := kiTX_query_sign_lin hw hw192 m hm (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  exact h

theorem mem_kiLSupp_qSigDdhSign_len {w : ℕ} (hw : 0 < w) (m : ℕ+) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) (ρ : Env Γ) {y : Bytes}
    (hy : y ∈ kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qSigDdhSign m e) ρ) : y.length ≤ 64 := by
  unfold kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_sign_len hw m (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qKemKeyGen_64 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 64)) (ρ : Env Γ) (he : (e.eval ρ).length ≤ 64) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemKeyGen e) ρ ≤ kiEX w e ρ + 41300000 := by
  have h := kiTX_query_kemKeyGen_lin hw hw192 (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  dsimp only [embedVal, _root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedBase] at h
  have hq : kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemKeyGen e) ρ =
      kiTX w hw (.query (Sum.inl PTag.kemKeyGen) (mapExpr e)) (embedEnv ρ) := rfl
  rw [hq]
  exact h.trans (by unfold kiEX; omega)

theorem mem_kiPSupp_qKemKeyGen_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 64)) (ρ : Env Γ) {kp : Bytes × Bytes}
    (hy : kp ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemKeyGen e) ρ) :
    kp.1.length ≤ 1568 ∧ kp.2.length ≤ 3168 := by
  rcases kp with ⟨kp1, kp2⟩
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  exact mem_kiTSupp_query_ptag_declLe hw .kemKeyGen (mapExpr e) (embedEnv ρ) hy

theorem kiPX_qKemEncaps_1568 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 1568) (_root_.SignalPqxdh.LegacyCosted.B 32))) (ρ : Env Γ)
    (h1 : (e.eval ρ).1.length ≤ 1568) (h2 : (e.eval ρ).2.length ≤ 32) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemEncaps e) ρ ≤ kiEX w e ρ + 52000000 := by
  have h := kiTX_query_kemEncaps_lin hw hw192 (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  dsimp only [embedVal, _root_.Computational.Proofs.SignalPqxdh.AtomicLift.embedBase] at h
  have hq : kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemEncaps e) ρ =
      kiTX w hw (.query (Sum.inl PTag.kemEncaps) (mapExpr e)) (embedEnv ρ) := rfl
  rw [hq]
  exact h.trans (by unfold kiEX; omega)

theorem mem_kiPSupp_qKemEncaps_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 1568) (_root_.SignalPqxdh.LegacyCosted.B 32))) (ρ : Env Γ)
    {krOpt : Option (Bytes × Bytes)} (hy : krOpt ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemEncaps e) ρ) :
    ∀ kr ∈ krOpt, kr.1.length ≤ 32 ∧ kr.2.length ≤ 1568 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  cases krOpt with
  | none => intro _ hkr; nomatch hkr
  | some p =>
    rcases p with ⟨p1, p2⟩
    have h := mem_kiTSupp_query_ptag_declLe hw .kemEncaps (mapExpr e) (embedEnv ρ) hy
    intro kr hkr
    injection hkr with hp; subst hp
    exact h (p1, p2) rfl

theorem kiPX_qKemDecaps_lin {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 3168) (_root_.SignalPqxdh.LegacyCosted.B 1568))) (ρ : Env Γ) :
    kiPX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemDecaps e) ρ ≤
      kiEX w e ρ + 2520 * ((e.eval ρ).1.length + (e.eval ρ).2.length) + 24763000 := by
  have h := kiTX_query_kemDecaps_lin hw hw192 (mapExpr e) (embedEnv ρ)
  rw [mapExpr_eval] at h
  exact h

theorem mem_kiPSupp_qKemDecaps_len {w : ℕ} (hw : 0 < w) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.prod (_root_.SignalPqxdh.LegacyCosted.B 3168) (_root_.SignalPqxdh.LegacyCosted.B 1568))) (ρ : Env Γ)
    {ssOpt : Option Bytes} (hy : ssOpt ∈ kiPSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.qKemDecaps e) ρ) :
    ∀ ss ∈ ssOpt, ss.length ≤ 32 := by
  unfold kiPSupp kiLSupp at hy
  dsimp only [Set.mem_ofPred_eq] at hy
  cases ssOpt with
  | none => intro _ hss; nomatch hss
  | some s0 =>
    have h := mem_kiTSupp_query_ptag_declLe hw .kemDecaps (mapExpr e) (embedEnv ρ) hy
    intro ss hss
    injection hss with hs; subst hs
    exact h s0 rfl

theorem kiGX_ddhQ_32 {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (x y z : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B 32)) (ρ : Env Γ)
    (hx : (x.eval ρ).length ≤ 32) (hy : (y.eval ρ).length ≤ 32) (hz : (z.eval ρ).length ≤ 32) :
    kiGX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.ddhQ x y z) ρ ≤ kiEX w x ρ + kiEX w y ρ + kiEX w z ρ + 232000 := by
  have h := kiTX_query_ddh_32 hw hw192 (mapExpr (.pair x (.pair y z))) (embedEnv ρ)
    (by rw [mapExpr_eval]; exact hx)
    (by rw [mapExpr_eval]; exact hy)
    (by rw [mapExpr_eval]; exact hz)
  exact h.trans (by change kiEX w (.pair x (.pair y z)) ρ + 232000 ≤ _; simp only [kiEX_pair]; omega)

/-! ### `dispatchKeyIndQ`, payload wrappers, & `liftSigDdh*Arm` -/

theorem exprExtra_finPairToNatE_le {w n1 n2 : ℕ} (hw : 64 ≤ w)
    (hn1 : n1 ≤ 2 ^ 32) (hn2 : n2 ≤ 2 ^ 32)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.base (.fin n1)) (.base (.fin n2)))) (ρ : Env Γ) :
    exprExtra (pqEMF w) (finPairToNatE n1 n2 e) ρ ≤ 2 * exprExtra (pqEMF w) e ρ + 20000 := by
  unfold finPairToNatE
  dsimp only [aop, exprExtra, Expr.eval]
  have h1 := pqEMF_opX_finVal_le_10k hw hn1 (e.eval ρ).1
  have h2 := pqEMF_opX_finVal_le_10k hw hn2 (e.eval ρ).2
  omega

theorem exprExtra_finTripleToNatE_le {w n1 n2 n3 : ℕ} (hw : 64 ≤ w)
    (hn1 : n1 ≤ 2 ^ 32) (hn2 : n2 ≤ 2 ^ 32) (hn3 : n3 ≤ 2 ^ 32)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (.base (.fin n1)) (.prod (.base (.fin n2)) (.base (.fin n3)))))
    (ρ : Env Γ) :
    exprExtra (pqEMF w) (finTripleToNatE n1 n2 n3 e) ρ ≤ 3 * exprExtra (pqEMF w) e ρ + 30000 := by
  unfold finTripleToNatE
  dsimp only [aop, exprExtra, Expr.eval]
  have h1 := pqEMF_opX_finVal_le_10k hw hn1 (e.eval ρ).1
  have h2 := pqEMF_opX_finVal_le_10k hw hn2 (e.eval ρ).2.1
  have h3 := pqEMF_opX_finVal_le_10k hw hn3 (e.eval ρ).2.2
  omega

theorem exprExtra_initPayToNatE_le {S : Setup} {w N_s : ℕ} (hw : 64 ≤ w)
    (hId : S.N_id ≤ 2 ^ 32) (hNs : N_s ≤ 2 ^ 32)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))))
    (ρ : Env Γ) :
    exprExtra (pqEMF w) (initPayToNatE N_s S e) ρ ≤ 3 * exprExtra (pqEMF w) e ρ + 20000 := by
  unfold initPayToNatE
  dsimp only [aop, exprExtra, Expr.eval]
  have h1 := pqEMF_opX_finVal_le_10k hw hId (e.eval ρ).1
  have h2 := pqEMF_opX_finVal_le_10k hw hNs (e.eval ρ).2.1
  omega

theorem exprExtra_accPayToNatE_le {S : Setup} {w N_o : ℕ} (hw : 64 ≤ w)
    (hId : S.N_id ≤ 2 ^ 32) (hRecv : S.N_recv ≤ 2 ^ 32) (hNo : N_o ≤ 2 ^ 32)
    {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))))
    (ρ : Env Γ) :
    exprExtra (pqEMF w) (accPayToNatE N_o S e) ρ ≤ 4 * exprExtra (pqEMF w) e ρ + 30000 := by
  unfold accPayToNatE
  dsimp only [aop, exprExtra, Expr.eval]
  have h1 := pqEMF_opX_finVal_le_10k hw hId (e.eval ρ).1
  have h2 := pqEMF_opX_finVal_le_10k hw hRecv (e.eval ρ).2.1
  have h3 := pqEMF_opX_finVal_le_10k hw hNo (e.eval ρ).2.2.1
  omega

theorem exprExtra_finSidToNatExpr_le {S : Setup} {w : ℕ} (hw : 64 ≤ w)
    (hFit : SetupFits32 S) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (sidT (ℓ := 0) (Pt := Empty) S)) (ρ : Env Γ) :
    exprExtra (pqEMF w) (finSidToNatExpr S e) ρ ≤ exprExtra (pqEMF w) e ρ + 30000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hFit
  unfold finSidToNatExpr
  rcases he : e.eval ρ with s0 | s1
  · simp only [exprExtra, he, Sum.elim_inl, Expr.eval, Env.get, Expr.v0]
    have h1 := pqEMF_opX_finVal_le_10k hw hId s0.1
    have h2 := pqEMF_opX_finVal_le_10k hw hSendOpk s0.2
    omega
  · rcases s1 with s1 | s2
    · simp only [exprExtra, he, Sum.elim_inr, Sum.elim_inl, Expr.eval, Env.get, Expr.v0]
      have h1 := pqEMF_opX_finVal_le_10k hw hId s1.1
      have h2 := pqEMF_opX_finVal_le_10k hw hSendNoOpk s1.2
      omega
    · rcases s2 with s2 | s3
      · simp only [exprExtra, he, Sum.elim_inr, Sum.elim_inl, Expr.eval, Env.get, Expr.v0]
        have h1 := pqEMF_opX_finVal_le_10k hw hId s2.1
        have h2 := pqEMF_opX_finVal_le_10k hw hRecv s2.2.1
        have h3 := pqEMF_opX_finVal_le_10k hw hOpk s2.2.2
        omega
      · simp only [exprExtra, he, Sum.elim_inr, Expr.eval, Env.get, Expr.v0]
        have h1 := pqEMF_opX_finVal_le_10k hw hId s3.1
        have h2 := pqEMF_opX_finVal_le_10k hw hRecv s3.2.1
        have h3 := pqEMF_opX_finVal_le_10k hw hNoOpk s3.2.2
        omega

private theorem kiTX_compRename_wkRen1 {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface (A :: Γ') R) (x : A.denote) (y : B.denote)
    (ρ' : Env Γ') :
    kiTX w hw (compRename wkRen1 c) (.cons x (.cons y ρ')) = kiTX w hw c (.cons x ρ') :=
  kiTX_compRename hw c wkRen1 (.cons x ρ') (.cons x (.cons y ρ')) (fun v => by cases v <;> rfl)

private theorem kiTSupp_compRename_wkRen1 {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface (A :: Γ') R) (x : A.denote) (y : B.denote)
    (ρ' : Env Γ') :
    kiTSupp w hw (compRename wkRen1 c) (.cons x (.cons y ρ')) = kiTSupp w hw c (.cons x ρ') :=
  kiTSupp_compRename hw c wkRen1 (.cons x ρ') (.cons x (.cons y ρ')) (fun v => by cases v <;> rfl)

private theorem kiTSupp_caseSum_eq {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ' (.sum A B))
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: Γ') R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: Γ') R) (ρ' : Env Γ') :
    kiTSupp w hw (.caseSum e l r) ρ' =
      Sum.elim (fun a => kiTSupp w hw l (.cons a ρ'))
        (fun b => kiTSupp w hw r (.cons b ρ')) (e.eval ρ') := by
  unfold kiTSupp
  cases h : e.eval ρ' <;>
    simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC,
      wireEval, h, Sum.elim_inl, Sum.elim_inr]

private theorem kiTX_caseSum_v1_inl {w : ℕ} (hw : 0 < w)
    {A B σ : Ty pqAtomicSig} {R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: [σ, .sum A B]) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: [σ, .sum A B]) R)
    (st : σ.denote) (x : A.denote) :
    kiTX w hw (.caseSum .v1 l r) (.cons st (.cons (.inl x) .nil)) =
      kiTX w hw l (.cons x (.cons st (.cons (.inl x) .nil))) := by
  rw [kiTX_caseSum]; exact Nat.zero_add _

private theorem kiTX_caseSum_v1_inr {w : ℕ} (hw : 0 < w)
    {A B σ : Ty pqAtomicSig} {R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: [σ, .sum A B]) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: [σ, .sum A B]) R)
    (st : σ.denote) (y : B.denote) :
    kiTX w hw (.caseSum .v1 l r) (.cons st (.cons (.inr y) .nil)) =
      kiTX w hw r (.cons y (.cons st (.cons (.inr y) .nil))) := by
  rw [kiTX_caseSum]; exact Nat.zero_add _

private theorem kiTX_caseSum_v0_inl {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: .sum A B :: Γ') R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: .sum A B :: Γ') R)
    (x : A.denote) (ρ' : Env Γ') :
    kiTX w hw (.caseSum .v0 l r) (.cons (.inl x) ρ') =
      kiTX w hw l (.cons x (.cons (.inl x) ρ')) := by
  rw [kiTX_caseSum]; exact Nat.zero_add _

private theorem kiTX_caseSum_v0_inr {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: .sum A B :: Γ') R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: .sum A B :: Γ') R)
    (y : B.denote) (ρ' : Env Γ') :
    kiTX w hw (.caseSum .v0 l r) (.cons (.inr y) ρ') =
      kiTX w hw r (.cons y (.cons (.inr y) ρ')) := by
  rw [kiTX_caseSum]; exact Nat.zero_add _

private theorem kiTSupp_caseSum_v1_inl {w : ℕ} (hw : 0 < w)
    {A B σ R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: [σ, .sum A B]) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: [σ, .sum A B]) R)
    (st : σ.denote) (x : A.denote) :
    kiTSupp w hw (.caseSum .v1 l r) (.cons st (.cons (.inl x) .nil)) =
      kiTSupp w hw l (.cons x (.cons st (.cons (.inl x) .nil))) := by
  rw [kiTSupp_caseSum_eq]; rfl

private theorem kiTSupp_caseSum_v1_inr {w : ℕ} (hw : 0 < w)
    {A B σ R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: [σ, .sum A B]) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: [σ, .sum A B]) R)
    (st : σ.denote) (y : B.denote) :
    kiTSupp w hw (.caseSum .v1 l r) (.cons st (.cons (.inr y) .nil)) =
      kiTSupp w hw r (.cons y (.cons st (.cons (.inr y) .nil))) := by
  rw [kiTSupp_caseSum_eq]; rfl

private theorem kiTSupp_caseSum_v0_inl {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: .sum A B :: Γ') R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: .sum A B :: Γ') R)
    (x : A.denote) (ρ' : Env Γ') :
    kiTSupp w hw (.caseSum .v0 l r) (.cons (.inl x) ρ') =
      kiTSupp w hw l (.cons x (.cons (.inl x) ρ')) := by
  rw [kiTSupp_caseSum_eq]; rfl

private theorem kiTSupp_caseSum_v0_inr {w : ℕ} (hw : 0 < w)
    {Γ' : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: .sum A B :: Γ') R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: .sum A B :: Γ') R)
    (y : B.denote) (ρ' : Env Γ') :
    kiTSupp w hw (.caseSum .v0 l r) (.cons (.inr y) ρ') =
      kiTSupp w hw r (.cons y (.cons (.inr y) ρ')) := by
  rw [kiTSupp_caseSum_eq]; rfl

/-- Exact 14-way `kiTX` reduction for `dispatchKeyIndQ S .v1` at `(pqKeyIndCodec S).qenc t`. -/
theorem kiTX_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ R : Ty pqAtomicSig} (st : σ.denote) (t : KeyIndQuery S)
    (a1 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a2 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a3 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a4 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a5 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a6 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a7 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a8 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a9 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a10 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a11 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a12 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a13 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a14 : Comp pqAtomicOps pqSigAndDdhIface _ R) :
    kiTX w hw (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => kiTX w hw a1 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .corruptIK u => kiTX w hw a2 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genSPK u j => kiTX w hw a3 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genOPK u j o =>
        kiTX w hw a4 (.cons (u, (j, o)) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateOPK u i bu =>
        kiTX w hw a5 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateNoOPK u i bu =>
        kiTX w hw a6 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptOPK k j o h =>
        kiTX w hw a7 (.cons (k, (j, (o, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptNoOPK k j l h =>
        kiTX w hw a8 (.cons (k, (j, (l, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .testSession sid =>
        kiTX w hw a9 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .roQuery sec =>
        kiTX w hw a10 (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealDhSecrets =>
        kiTX w hw a11 (.cons () (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSessionKey sid =>
        kiTX w hw a12 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .registerKey sk =>
        kiTX w hw a13 (.cons sk (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSpkSk u j =>
        kiTX w hw a14 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  unfold dispatchKeyIndQ
  cases t <;> (
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc]
    try rw [kiTX_caseSum_v1_inl]
    try rw [kiTX_caseSum_v1_inr]
    repeat rw [kiTX_caseSum_v0_inr]
    try rw [kiTX_caseSum_v0_inl]
    repeat rw [kiTX_compRename_wkRen1])

/-- Exact 14-way `kiTSupp` reduction for `dispatchKeyIndQ S .v1` at `(pqKeyIndCodec S).qenc t`. -/
theorem kiTSupp_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ R : Ty pqAtomicSig} (st : σ.denote) (t : KeyIndQuery S)
    (a1 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a2 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a3 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a4 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a5 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a6 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a7 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a8 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a9 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a10 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a11 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a12 : Comp pqAtomicOps pqSigAndDdhIface _ R)
    (a13 : Comp pqAtomicOps pqSigAndDdhIface _ R) (a14 : Comp pqAtomicOps pqSigAndDdhIface _ R) :
    kiTSupp w hw (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) =
      match t with
      | .initPrin u => kiTSupp w hw a1 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .corruptIK u => kiTSupp w hw a2 (.cons u (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genSPK u j =>
        kiTSupp w hw a3 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .genOPK u j o =>
        kiTSupp w hw a4 (.cons (u, (j, o)) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateOPK u i bu =>
        kiTSupp w hw a5 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .initiateNoOPK u i bu =>
        kiTSupp w hw a6 (.cons (u, (i, _root_.ReductionDsl.bundleV bu))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptOPK k j o h =>
        kiTSupp w hw a7 (.cons (k, (j, (o, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .acceptNoOPK k j l h =>
        kiTSupp w hw a8 (.cons (k, (j, (l, _root_.ReductionDsl.hdrV h)))
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .testSession sid =>
        kiTSupp w hw a9 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .roQuery sec =>
        kiTSupp w hw a10 (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealDhSecrets =>
        kiTSupp w hw a11 (.cons () (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSessionKey sid =>
        kiTSupp w hw a12 (.cons (_root_.ReductionDsl.sidV sid)
          (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .registerKey sk =>
        kiTSupp w hw a13 (.cons sk (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))
      | .revealSpkSk u j =>
        kiTSupp w hw a14 (.cons (u, j) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  unfold dispatchKeyIndQ
  cases t <;> (
    dsimp only [pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec, _root_.ReductionDsl.keyIndQenc]
    try rw [kiTSupp_caseSum_v1_inl]
    try rw [kiTSupp_caseSum_v1_inr]
    repeat rw [kiTSupp_caseSum_v0_inr]
    try rw [kiTSupp_caseSum_v0_inl]
    repeat rw [kiTSupp_compRename_wkRen1])

/-- `kiTX` bridge for `liftSigDdhNoFgArm`. -/
theorem kiTX_liftSigDdhNoFgArm_le {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy] (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy))
    (pay : PayAtomic.denote) (st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote)
    (q : ((pqKeyIndCodec S).Q).denote) {Bp Ba : ℕ}
    (hp : exprExtra (pqEMF w) payE (.cons pay (.cons st (.cons q .nil))) ≤ Bp)
    (ha : kiLX w hw arm
      (.cons (projVal stTy st.1)
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) ≤ Ba) :
    kiTX w hw (liftSigDdhNoFgArm S payE arm) (.cons pay (.cons st (.cons q .nil))) ≤ Bp + Ba := by
  unfold liftSigDdhNoFgArm
  refine (kiTX_bind_le hw _ _ _ (B₁ := Bp + Ba) (B₂ := 0) ?_ fun _ _ => by
    simp [kiTX_ret, exprExtra, Expr.v0, Expr.v2]).trans (by omega)
  rw [kiTX_runAt2]
  have h1 : exprExtra (pqEMF w) (.fst .v1) (.cons pay (.cons st (.cons q .nil))) = 0 := rfl
  have hemb : (.cons st.1
      (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil) :
      Env [embedTy stTy, embedTy qPayTy]) =
      embedEnv (.cons (projVal stTy st.1)
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) := by
    simp only [embedEnv, embedVal_projVal]
  change exprExtra (pqEMF w) (.fst .v1) _ + exprExtra (pqEMF w) payE _ +
    kiTX w hw (mapComp tlSigDdhKeyInd arm)
      (.cons st.1 (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil)) ≤ Bp + Ba
  rw [h1, Nat.zero_add, hemb]
  exact Nat.add_le_add hp ha

theorem mem_kiTSupp_liftSigDdhNoFgArm {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy] (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy))
    (pay : PayAtomic.denote) (st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote)
    (q : ((pqKeyIndCodec S).Q).denote)
    {out : ((pqKeyIndCodec S).R).denote × (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    (hout : out ∈ kiTSupp w hw (liftSigDdhNoFgArm S payE arm)
      (.cons pay (.cons st (.cons q .nil)))) :
    ∃ r ∈ kiLSupp w hw arm
      (.cons (projVal stTy st.1)
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)),
      out = (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1, (embedVal stTy r.2, st.2)) := by
  unfold liftSigDdhNoFgArm at hout
  obtain ⟨z, hz, hret⟩ := mem_kiTSupp_bind hw _ _ _ hout
  have hz' := mem_kiTSupp_runAt2 hw _ _ _ _ hz
  have hre := mem_kiTSupp_ret hw _ _ hret
  have hemb : (.cons st.1
      (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil) :
      Env [embedTy stTy, embedTy qPayTy]) =
      embedEnv (.cons (projVal stTy st.1)
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) := by
    simp only [embedEnv, embedVal_projVal]
  change z ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd arm)
    (.cons st.1 (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil)) at hz'
  rw [hemb] at hz'
  refine ⟨projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy) z, ?_, ?_⟩
  · unfold kiLSupp; dsimp only [Set.mem_ofPred_eq]
    rwa [embedVal_projVal]
  · subst hre
    rcases z with ⟨z1, z2⟩
    dsimp only [Expr.eval, Expr.v0, Expr.v2, Env.get, projVal]
    rw [embedVal_projVal, embedVal_projVal]
    rfl

/-- `kiTX` bridge for `liftSigDdhSessArm`. -/
theorem kiTX_liftSigDdhSessArm_le {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy)))
    (pay : PayAtomic.denote) (st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote)
    (q : ((pqKeyIndCodec S).Q).denote) {Bp Ba : ℕ}
    (hp : exprExtra (pqEMF w) payE (.cons pay (.cons st (.cons q .nil))) ≤ Bp)
    (ha : kiLX w hw arm
      (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1))
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) ≤ Ba) :
    kiTX w hw (liftSigDdhSessArm S payE arm) (.cons pay (.cons st (.cons q .nil))) ≤ Bp + Ba := by
  unfold liftSigDdhSessArm
  dsimp only
  refine (kiTX_bind_le hw _ _ _ (B₁ := Bp + Ba) (B₂ := 0) ?_ fun _ _ => by
    simp [kiTX_ret, exprExtra, Expr.v0, Expr.v2]).trans (by omega)
  rw [kiTX_runAt2]
  have h1 : exprExtra (pqEMF w) (.pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))
      (.cons pay (.cons st (.cons q .nil))) = 0 := rfl
  have hemb : (.cons (st.1, (st.2.1, st.2.2.1))
      (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil) :
      Env [embedTy (.prod stTy fgSessCtrTy), embedTy qPayTy]) =
      embedEnv (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1))
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) := by
    dsimp only [embedEnv]
    rw [show embedVal (.prod stTy fgSessCtrTy)
        (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) =
        (embedVal stTy (projVal stTy st.1),
         embedVal fgSessCtrTy (projVal fgSessCtrTy (st.2.1, st.2.2.1))) from rfl,
      embedVal_projVal, embedVal_projVal, embedVal_projVal]
  change exprExtra (pqEMF w) _ _ + exprExtra (pqEMF w) payE _ +
    kiTX w hw (mapComp tlSigDdhKeyInd arm)
      (.cons (st.1, (st.2.1, st.2.2.1))
        (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil)) ≤ Bp + Ba
  rw [h1, Nat.zero_add, hemb]
  exact Nat.add_le_add hp ha

theorem mem_kiTSupp_liftSigDdhSessArm {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy)))
    (pay : PayAtomic.denote) (st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote)
    (q : ((pqKeyIndCodec S).Q).denote)
    {out : ((pqKeyIndCodec S).R).denote × (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    (hout : out ∈ kiTSupp w hw (liftSigDdhSessArm S payE arm)
      (.cons pay (.cons st (.cons q .nil)))) :
    ∃ r ∈ kiLSupp w hw arm
      (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1))
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)),
      out = (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1,
        (embedVal stTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, st.2.2.2)))) := by
  unfold liftSigDdhSessArm at hout
  dsimp only at hout
  obtain ⟨z, hz, hret⟩ := mem_kiTSupp_bind hw _ _ _ hout
  have hz' := mem_kiTSupp_runAt2 hw _ _ _ _ hz
  have hre := mem_kiTSupp_ret hw _ _ hret
  have hemb : (.cons (st.1, (st.2.1, st.2.2.1))
      (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil) :
      Env [embedTy (.prod stTy fgSessCtrTy), embedTy qPayTy]) =
      embedEnv (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1))
        (.cons (projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil))))) .nil)) := by
    dsimp only [embedEnv]
    rw [show embedVal (.prod stTy fgSessCtrTy)
        (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) =
        (embedVal stTy (projVal stTy st.1),
         embedVal fgSessCtrTy (projVal fgSessCtrTy (st.2.1, st.2.2.1))) from rfl,
      embedVal_projVal, embedVal_projVal, embedVal_projVal]
  change z ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd arm)
    (.cons (st.1, (st.2.1, st.2.2.1))
      (.cons (payE.eval (.cons pay (.cons st (.cons q .nil)))) .nil)) at hz'
  rw [hemb] at hz'
  refine ⟨projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy)) z, ?_, ?_⟩
  · unfold kiLSupp; dsimp only [Set.mem_ofPred_eq]
    rwa [embedVal_projVal]
  · subst hre
    rcases z with ⟨z1, z21, z221, z222⟩
    have hp1 :
        (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy))
          (z1, z21, z221, z222)).1 =
        projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy z1 := rfl
    have hp2 :
        (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy))
          (z1, z21, z221, z222)).2.1 =
        projVal stTy z21 := rfl
    have hp3 :
        (projVal (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy))
          (z1, z21, z221, z222)).2.2 =
        projVal fgSessCtrTy (z221, z222) := rfl
    rw [hp1, hp2, hp3, embedVal_projVal, embedVal_projVal, embedVal_projVal]
    rfl

/-! ### Wire-length extraction for `.acceptOPK` / `.acceptNoOPK` (`kemCt.length ≤ 116508`) -/

theorem handshakeHdr_kemCt_encode_len_ge (h : HandshakeHdr) :
    9 * h.kemCt.length + 1 ≤ (BitCodec.encode h).length := by
  change 9 * h.kemCt.length + 1 ≤
    (BitCodec.encode h.ikAPk ++ BitCodec.encode h.ekAPk ++ BitCodec.encode h.spkId ++
      BitCodec.encode h.opkId? ++ BitCodec.encode h.pqspkId ++ BitCodec.encode h.kemCt).length
  simp only [List.length_append, bytes_encode_length]
  omega

theorem keyIndGame_acceptOPK_kemCt_len_le {S : Setup} {n : ℕ} (hn : n ≤ ramWireMax)
    {k : Fin S.N_id} {j : Fin S.N_recv} {o : Fin S.N_opk} {h : HandshakeHdr}
    (hq : ((keyIndGame S).encQ (.acceptOPK k j o h)).length ≤ n) :
    h.kemCt.length ≤ 116508 := by
  have hh : (BitCodec.encode h).length ≤ ((keyIndGame S).encQ (.acceptOPK k j o h)).length := by
    change (BitCodec.encode h).length ≤
      (BitCodec.encode (6 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode o ++ BitCodec.encode h).length
    simp only [List.length_append]; omega
  have hg := handshakeHdr_kemCt_encode_len_ge h
  change n ≤ 2 ^ 20 at hn
  omega

theorem keyIndGame_acceptNoOPK_kemCt_len_le {S : Setup} {n : ℕ} (hn : n ≤ ramWireMax)
    {k : Fin S.N_id} {j : Fin S.N_recv} {l : Fin S.N_no_opk} {h : HandshakeHdr}
    (hq : ((keyIndGame S).encQ (.acceptNoOPK k j l h)).length ≤ n) :
    h.kemCt.length ≤ 116508 := by
  have hh : (BitCodec.encode h).length ≤ ((keyIndGame S).encQ (.acceptNoOPK k j l h)).length := by
    change (BitCodec.encode h).length ≤
      (BitCodec.encode (7 : ℕ) ++ BitCodec.encode k ++ BitCodec.encode j ++
        BitCodec.encode l ++ BitCodec.encode h).length
    simp only [List.length_append]; omega
  have hg := handshakeHdr_kemCt_encode_len_ge h
  change n ≤ 2 ^ 20 at hn
  omega

theorem keyIndGame_roQuery_len_le {S : Setup} {n : ℕ} (hn : n ≤ ramWireMax)
    {sec : Bytes} (hq : ((keyIndGame S).encQ (.roQuery sec)).length ≤ n) :
    sec.length ≤ 116508 := by
  have hs : 9 * sec.length + 1 ≤ ((keyIndGame S).encQ (.roQuery sec)).length := by
    change 9 * sec.length + 1 ≤ (BitCodec.encode (9 : ℕ) ++ BitCodec.encode sec).length
    simp only [List.length_append, bytes_encode_length]; omega
  change n ≤ 2 ^ 20 at hn
  omega

theorem exprExtra_mapExpr_eq_kiEX (w : ℕ)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ t) (ρ : Env Γ) :
    exprExtra (pqEMF w) (mapExpr e) (embedEnv ρ) = kiEX w e ρ := rfl

theorem kiTX_liftGdh_eq_kiGX {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (ρ : Env Γ) :
    kiTX w hw (mapComp tlSigDdhKeyInd (liftGdhComp c)) (embedEnv ρ) = kiGX w hw c ρ := rfl

theorem projVal_mem_kiLSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface Γ t)
    (ρ : Env Γ) {z : (embedTy t).denote}
    (hz : z ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd c) (embedEnv ρ)) :
    projVal t z ∈ kiLSupp w hw c ρ := by
  unfold kiLSupp; dsimp only [Set.mem_ofPred_eq]; rwa [embedVal_projVal]

theorem projVal_mem_kiGSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t)
    (ρ : Env Γ) {z : (embedTy t).denote}
    (hz : z ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd (liftGdhComp c)) (embedEnv ρ)) :
    projVal t z ∈ kiGSupp w hw c ρ :=
  projVal_mem_kiLSupp hw (liftGdhComp c) ρ hz

theorem kiLX_s1Prim {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env Γ) :
    kiLX w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) ρ = kiPX w hw c ρ := rfl

theorem kiLSupp_s1Prim {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env Γ) :
    kiLSupp w hw (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim c) ρ = kiPSupp w hw c ρ := rfl

theorem mem_kiTSupp_ite' {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} {b : Expr pqAtomicOps Γ .bool}
    {c d : Comp pqAtomicOps pqSigAndDdhIface Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiTSupp w hw (.ite b c d) ρ) :
    (b.eval ρ = true ∧ y ∈ kiTSupp w hw c ρ) ∨ (b.eval ρ = false ∧ y ∈ kiTSupp w hw d ρ) := by
  unfold kiTSupp at hy
  simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC, wireEval]
    at hy
  by_cases hb : b.eval ρ = true
  · rw [hb] at hy; exact Or.inl ⟨hb, hy⟩
  · have hbf : b.eval ρ = false := Bool.eq_false_iff.mpr hb
    rw [hbf] at hy; exact Or.inr ⟨hbf, hy⟩

theorem mem_kiTSupp_ite_iff {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (b : Expr pqAtomicOps Γ .bool)
    (c d : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) {y : t.denote} :
    y ∈ kiTSupp w hw (.ite b c d) ρ ↔
      (if b.eval ρ then y ∈ kiTSupp w hw c ρ else y ∈ kiTSupp w hw d ρ) := by
  have heq : kiTSupp w hw (.ite b c d) ρ =
      if b.eval ρ then kiTSupp w hw c ρ else kiTSupp w hw d ρ := by
    unfold kiTSupp
    cases hb : b.eval ρ <;>
      simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC,
        wireEval, hb, ↓reduceIte, Bool.false_eq_true]
  rw [heq]
  cases b.eval ρ <;> simp

theorem mem_kiTSupp_caseOpt_iff {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt a))
    (n : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (s : Comp pqAtomicOps pqSigAndDdhIface (a :: Γ) t) (ρ : Env Γ) {y : t.denote} :
    y ∈ kiTSupp w hw (.caseOpt e n s) ρ ↔
      (e.eval ρ).elim (y ∈ kiTSupp w hw n ρ) (fun x => y ∈ kiTSupp w hw s (.cons x ρ)) := by
  have heq : kiTSupp w hw (.caseOpt e n s) ρ =
      (e.eval ρ).elim (kiTSupp w hw n ρ) (fun x => kiTSupp w hw s (.cons x ρ)) := by
    unfold kiTSupp
    cases he : e.eval ρ <;>
      simp only [kiTComp, pqSigDdhToAuthC, canonKiTruncC, CanonComp.mapQueryComp, reSampC,
        wireEval, he, Option.elim]
  rw [heq]
  cases e.eval ρ <;> simp

end Engine

attribute [local irreducible] kiLX kiLSupp kiGX kiGSupp kiPX kiPSupp
set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTSupp
set_option allowUnsafeReducibility true in
attribute [local irreducible] kiTX

/-! ## 2. Shared `KeyInd` State, Query, & Response Shortness Predicates -/

public section Invariants

/-- 96-byte derived triple `(rk, ck, pqk)` has each component `≤ 32` bytes. -/
@[expose] def DrKeyShort (dk : Bytes × Bytes × Bytes) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Principal entry `(secIKA0, ikAPk, secIKAsign, ikSignPk, corrupted)` has all 4 keys `≤ 32` bytes. -/
@[expose] def PrinEntryShort (pe : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.principalEntryTy.denote) : Prop :=
  pe.1.length ≤ 32 ∧ pe.2.1.length ≤ 32 ∧ pe.2.2.1.length ≤ 32 ∧ pe.2.2.2.1.length ≤ 32

/-- SPK bundle entry `(spkSk, spkPk, spkSig, pqspkSk, pqspkPk, pqspkSig, revealed)` lengths. -/
@[expose] def SpkEntryShort (sb : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.spkBundleEntryTy.denote) : Prop :=
  sb.1.length ≤ 32 ∧ sb.2.1.length ≤ 32 ∧ sb.2.2.1.length ≤ 64 ∧
    sb.2.2.2.1.length ≤ 3168 ∧ sb.2.2.2.2.1.length ≤ 1568 ∧ sb.2.2.2.2.2.1.length ≤ 64

/-- OPK entry `(opkSk, opkPk, consumed)` has both keys `≤ 32` bytes. -/
@[expose] def OpkEntryShort (oe : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.opkEntryTy.denote) : Prop :=
  oe.1.length ≤ 32 ∧ oe.2.1.length ≤ 32

/-- Handshake header `(ikAPk, ekAPk, spkId, opkId?, pqspkId, kemCt)` with `kemCt ≤ mCt`. -/
@[expose] def HdrValShort (mCt : ℕ) (hd : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.handshakeHdrTy.denote) : Prop :=
  hd.1.length ≤ 32 ∧ hd.2.1.length ≤ 32 ∧ hd.2.2.2.2.2.length ≤ mCt

/-- Pre-key bundle value `(ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig)` nominal
field bounds (`32, 32, 64, 32, 1568, 64`). -/
@[expose] def BundleValShort (bu : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy.denote) : Prop :=
  bu.1.length ≤ 32 ∧ bu.2.2.1.length ≤ 32 ∧ bu.2.2.2.1.length ≤ 64 ∧
    (∀ p ∈ bu.2.2.2.2.1, p.2.length ≤ 32) ∧
    bu.2.2.2.2.2.2.1.length ≤ 1568 ∧ bu.2.2.2.2.2.2.2.length ≤ 64

/-- Spec-level `PreKeyBundleInput` nominal field bounds (matches L5 `B5-part1` entry guard 1:1). -/
@[expose] def PreKeyBundleFullShort (bu : PreKeyBundleInput) : Prop :=
  bu.ikB.length ≤ 32 ∧ bu.spkB.length ≤ 32 ∧ bu.spkSig.length ≤ 64 ∧
    (∀ p ∈ bu.opkB?, p.2.length ≤ 32) ∧
    bu.pqspkB.length ≤ 1568 ∧ bu.pqspkSig.length ≤ 64

/-- Per-query bundle guard predicate on `KeyIndQuery S` (satisfied unconditionally once `B5-part1`
guards `initiateOPK`/`initiateNoOPK` at entry). -/
@[expose] def KeyIndQueryBundleFullShort {S : Setup} : KeyIndQuery S → Prop
  | .initiateOPK _ _ bu => PreKeyBundleFullShort bu
  | .initiateNoOPK _ _ bu => PreKeyBundleFullShort bu
  | _ => True

/-- Initiator session entry nominal byte-length invariant. -/
@[expose] def SessEntryShort (se : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy.denote) : Prop :=
  se.2.2.1.length ≤ 32 ∧
    se.2.2.2.1.length ≤ 32 ∧
    (∀ o ∈ se.2.2.2.2.1, o.length ≤ 32) ∧
    se.2.2.2.2.2.1.length ≤ 1568 ∧
    se.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
    DrKeyShort se.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    DrKeyShort se.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    HdrValShort 1568 se.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Responder session entry nominal byte-length invariant (`reHdr` `kemCt ≤ 116508`). -/
@[expose] def RespEntryShort (re : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy.denote) : Prop :=
  re.2.1.length ≤ 32 ∧
    re.2.2.1.length ≤ 32 ∧
    (∀ o ∈ re.2.2.2.1, o.length ≤ 32) ∧
    re.2.2.2.2.1.length ≤ 1568 ∧
    HdrValShort 116508 re.2.2.2.2.2.1 ∧
    DrKeyShort re.2.2.2.2.2.2.2.1 ∧
    DrKeyShort re.2.2.2.2.2.2.2.2.1

/-- Fiedler–Günther `fgPosTy` (`secret z c | pair pk1 pk2 w1 w2`) all-32-byte invariant. -/
@[expose] def FgPosShort : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPosTy.denote → Prop
  | .inl (z, _) => z.length ≤ 32
  | .inr (pk1, (pk2, (w1, w2))) =>
    pk1.length ≤ 32 ∧ pk2.length ≤ 32 ∧ w1.length ≤ 32 ∧ w2.length ≤ 32

/-- Fiedler–Günther `fgPatchEntryTy` (`pos1, pos2, pos3, pos4?, ss, dk`) invariant. -/
@[expose] def FgEntryShort (fe : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.fgPatchEntryTy.denote) : Prop :=
  FgPosShort fe.1 ∧ FgPosShort fe.2.1 ∧ FgPosShort fe.2.2.1 ∧
    (∀ p ∈ fe.2.2.2.1, FgPosShort p) ∧
    fe.2.2.2.2.1.length ≤ 32 ∧ DrKeyShort fe.2.2.2.2.2

/-- Base `keyIndStateTy` entry-length invariant (`principals`, `spks`, `opks`, `sess`, `resps`). -/
@[expose] def KiBaseShort (bSt : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy.denote) : Prop :=
  (∀ p ∈ bSt.2.1, PrinEntryShort p.2) ∧
    (∀ b ∈ bSt.2.2.1, SpkEntryShort b.2) ∧
    (∀ o ∈ bSt.2.2.2.1, OpkEntryShort o.2) ∧
    (∀ s ∈ bSt.2.2.2.2.1, SessEntryShort s) ∧
    (∀ r ∈ bSt.2.2.2.2.2.1, RespEntryShort r)

/-- Simulator `simTy` entry-length invariant (`base`, `fgL`, `advKeyPows`). -/
@[expose] def KiSimShort (sm : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy.denote) : Prop :=
  KiBaseShort sm.1 ∧
    (∀ e ∈ sm.2.1, FgEntryShort e) ∧
    (∀ p ∈ sm.2.2.2.2, p.1.length ≤ 32 ∧ p.2.length ≤ 32)

/-- Raw RO log entry byte-length invariant on `simTy`. -/
@[expose] def KiLogShort
    (sm : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy.denote) : Prop :=
  ∀ sec ∈ sm.2.2.2.1, sec.length ≤ 116508

/-- Shadow `fgShadowAtomicTy` invariant (`fgSess`, `fgRoAvl` values, `rawAvl` values). -/
@[expose] def KiShadowShort (sh : fgShadowAtomicTy.denote) : Prop :=
  (∀ se ∈ projVal (.list seqFgEntryTy) sh.1, FgEntryShort se.2) ∧
    (∀ i : ℕ, DrKeyShort (sh.2.2.1.2.2.1 i).2.1) ∧
    (∀ i : ℕ, DrKeyShort (sh.2.2.2.2.2.1 i).2)

/-- Tuple-keyed `params2Ty` (`pa2U, pa2V, pa2Up ≤ 32`) invariant. -/
@[expose] def Params2Short (pa : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty.denote) : Prop :=
  pa.1.length ≤ 32 ∧ pa.2.1.length ≤ 32 ∧ pa.2.2.1.length ≤ 32

/-- Stage-1 `paramsTy` (`paU, paV, paUp ≤ 32`) invariant (used in `CanonKiGdhStepX`). -/
@[expose] def ParamsShort (pa : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.paramsTy.denote) : Prop :=
  pa.1.length ≤ 32 ∧ pa.2.1.length ≤ 32 ∧ pa.2.2.1.length ≤ 32

/-- Legacy `keyIndRespTy` nominal output-size & `NoDhSecrets` invariant. -/
@[expose] def LegacyRespShort : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy.denote → Prop
  | .inl () => True
  | .inr (.inl (a, b)) => a.length ≤ 32 ∧ b.length ≤ 32
  | .inr (.inr (.inl pk)) => pk.length ≤ 32
  | .inr (.inr (.inr (.inl (a, b)))) => a.length ≤ 32 ∧ b.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl bu)))) => BundleValShort bu
  | .inr (.inr (.inr (.inr (.inr (.inl hd))))) => HdrValShort 1568 hd
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hd))))))) => DrKeyShort dk ∧ HdrValShort 1568 hd
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyShort dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

/-- Atomic `(pqKeyIndCodec S).R` nominal output-size & `NoDhSecretsKeyInd` invariant. -/
@[expose] def KeyIndRespShort (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) : Prop :=
  LegacyRespShort (projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy v)

theorem keyIndRespShort_embedVal {r : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy.denote} (hr : LegacyRespShort r) :
    KeyIndRespShort (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r) := by
  unfold KeyIndRespShort; rwa [projVal_embedVal]

theorem noDhSecretsKeyInd_of_respShort {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote}
    (hv : KeyIndRespShort v) : NoDhSecretsKeyInd v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> trivial

/-- Every `KeyIndRespShort` response encodes in **`≤ 18,000` bits**, so `keyIndRSer` runs in
**`≤ 1,200,000` steps** (`≪ 120,000,000 = tSS`, **`100×` slack**)! -/
theorem keyIndResp_encode_len_le_18000 {S : Setup} (q : KeyIndQuery S)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length ≤ 18000 := by
  have b_len : ∀ bs : Bytes, (BitCodec.encode bs).length = 9 * bs.length + 1 := bytes_encode_length
  have u32_len : ∀ x : UInt32, (BitCodec.encode x).length = 32 := fun _ => List.length_ofFn
  have optU32_len : ∀ o : Option UInt32, (BitCodec.encode o).length ≤ 33 := by
    rintro (_ | x); · simp [BitCodec.encode]
    · have := u32_len x; change (true :: BitCodec.encode x).length ≤ 33; simp only [List.length_cons]; omega
  have tag_len : ∀ k : ℕ, k ≤ 10 → (BitCodec.encode k).length ≤ 12 := fun k hk => by
    interval_cases k <;> simp [BitCodec.encode, _root_.MainSecurity.natToBits]
  rcases v with u0 | ⟨a, b⟩ | pk | ⟨a, b⟩ | bu | hd | ⟨dk, hd⟩ | u7 | dk | dh | sk
  · cases u0; exact (tag_len 0 (by decide)).trans (by decide)
  · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨ha, hb⟩ := hv; have := tag_len 1 (by decide); have := b_len a; have := b_len b
    change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 18000
    simp only [List.length_append]; omega
  · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    have := tag_len 2 (by decide); have := b_len pk
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ 18000
    simp only [List.length_append]; omega
  · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨ha, hb⟩ := hv; have := tag_len 3 (by decide); have := b_len a; have := b_len b
    change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b).length ≤ 18000
    simp only [List.length_append]; omega
  · rcases bu with ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩
    dsimp only [KeyIndRespShort, projVal, LegacyRespShort, BundleValShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨h1, h2, h3, hopk, h4, h5⟩ := hv
    have hopk_len : (BitCodec.encode opkB?).length ≤ 400 := by
      rcases opkB? with _ | ⟨oid, opk⟩
      · simp [BitCodec.encode]
      · dsimp only [Option.map, projVal, _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hopk
        have ho : opk.length ≤ 32 := hopk (oid, opk) rfl
        have := u32_len oid; have := b_len opk
        change (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length ≤ 400
        simp only [List.length_cons, List.length_append]; omega
    have := tag_len 4 (by decide); have := u32_len spkId; have := u32_len pqspkId
    have := b_len ikB; have := b_len spkB; have := b_len spkSig; have := b_len pqspkB; have := b_len pqspkSig
    change (BitCodec.encode (4 : ℕ) ++ (BitCodec.encode ikB ++ BitCodec.encode spkId ++
      BitCodec.encode spkB ++ BitCodec.encode spkSig ++ BitCodec.encode opkB? ++
      BitCodec.encode pqspkId ++ BitCodec.encode pqspkB ++ BitCodec.encode pqspkSig)).length ≤ 18000
    simp only [List.length_append]; omega
  · rcases hd with ⟨ik, ek, spkId, opkId?, pqspkId, ct⟩
    dsimp only [KeyIndRespShort, projVal, LegacyRespShort, HdrValShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    have := tag_len 5 (by decide); have := u32_len spkId; have := optU32_len opkId?; have := u32_len pqspkId
    have := b_len ik; have := b_len ek; have := b_len ct
    change (BitCodec.encode (5 : ℕ) ++ (BitCodec.encode ik ++ BitCodec.encode ek ++
      BitCodec.encode spkId ++ BitCodec.encode opkId? ++ BitCodec.encode pqspkId ++ BitCodec.encode ct)).length ≤ 18000
    simp only [List.length_append]; omega
  · rcases dk with ⟨rk, ck, pqk⟩; rcases hd with ⟨ik, ek, spkId, opkId?, pqspkId, ct⟩
    dsimp only [KeyIndRespShort, projVal, LegacyRespShort, DrKeyShort, HdrValShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨⟨d1, d2, d3⟩, ⟨h1, h2, h3⟩⟩ := hv
    have := tag_len 6 (by decide); have := u32_len spkId; have := optU32_len opkId?; have := u32_len pqspkId
    have := b_len rk; have := b_len ck; have := b_len pqk; have := b_len ik; have := b_len ek; have := b_len ct
    change (BitCodec.encode (6 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pqk) ++
      (BitCodec.encode ik ++ BitCodec.encode ek ++ BitCodec.encode spkId ++ BitCodec.encode opkId? ++
      BitCodec.encode pqspkId ++ BitCodec.encode ct)).length ≤ 18000
    simp only [List.length_append]; omega
  · cases u7; exact (tag_len 7 (by decide)).trans (by decide)
  · rcases dk with ⟨rk, ck, pqk⟩
    dsimp only [KeyIndRespShort, projVal, LegacyRespShort, DrKeyShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    obtain ⟨d1, d2, d3⟩ := hv
    have := tag_len 8 (by decide); have := b_len rk; have := b_len ck; have := b_len pqk
    change (BitCodec.encode (8 : ℕ) ++ (BitCodec.encode rk ++ BitCodec.encode ck ++ BitCodec.encode pqk)).length ≤ 18000
    simp only [List.length_append]; omega
  · exact hv.elim
  · dsimp only [KeyIndRespShort, projVal, LegacyRespShort,
      _root_.Computational.Proofs.SignalPqxdh.AtomicLift.projBase] at hv
    have := tag_len 10 (by decide); have := b_len sk
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ 18000
    simp only [List.length_append]; omega

theorem keyIndRSer_time_le_1200k (w : ℕ) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : KeyIndQuery S) {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v) :
    (keyIndRSer w π).time v ≤ 1200000 := by
  have ht := keyIndRSer_time_le w hπ q (noDhSecretsKeyInd_of_respShort hv)
  have hl := keyIndResp_encode_len_le_18000 q hv
  omega

/-- Empty shadow state `emptyFgShadowE` satisfies `KiShadowShort`. -/
theorem kiShadowShort_empty {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    KiShadowShort (emptyFgShadowE.eval ρ) := by
  refine ⟨?_, fun _ => ?_, fun _ => ?_⟩
  · intro se hse
    dsimp only [emptyFgShadowE, Expr.eval, projVal, List.map] at hse
    nomatch hse
  · dsimp only [emptyFgShadowE, avlEmptyE,
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
      dfltFgRoValE, dfltDrKeyE, aop, Expr.eval, AtomicPureOp.eval, DrKeyShort]
    exact ⟨by simp, by simp, by simp⟩
  · dsimp only [emptyFgShadowE, avlEmptyE,
      _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlMkE,
      dfltDrKeyE, aop, Expr.eval, AtomicPureOp.eval, DrKeyShort]
    exact ⟨by simp, by simp, by simp⟩

/-- Updating an AVL table via `avlInsertAtPathC` preserves any value-side invariant `P`! -/
theorem avlInsertAtPathC_preserves_val {w : ℕ} (hw : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    (P : V.denote → Prop)
    (tblE : Expr pqAtomicOps Γ (avlTy K V))
    (pathE : Expr pqAtomicOps Γ (.list avlPathItemTy))
    (keyE : Expr pqAtomicOps Γ K)
    (valE : Expr pqAtomicOps Γ V) (ρ : Env Γ)
    (htbl : ∀ i, P ((tblE.eval ρ).2.2.1 i).2)
    (hval : P (valE.eval ρ))
    {tbl' : (avlTy K V).denote}
    (hy : tbl' ∈ kiTSupp w hw (avlInsertAtPathC cap tblE pathE keyE valE) ρ) :
    ∀ i, P (tbl'.2.2.1 i).2 := by
  unfold avlInsertAtPathC at hy
  obtain ⟨p1, hp1, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have ep1 := mem_kiTSupp_ret hw _ _ hp1; subst ep1
  obtain ⟨p2, hp2, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have ep2 := mem_kiTSupp_ret hw _ _ hp2; subst ep2
  obtain ⟨p3, _, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
  have ep3 := mem_kiTSupp_ret hw _ _ h3
  intro i
  have hupd : tbl'.2.2.1 i =
      (if i = (tblE.eval ρ).2.1 + 1 then (keyE.eval ρ, valE.eval ρ) else (tblE.eval ρ).2.2.1 i) := by
    rw [ep3]; rfl
  rw [hupd]
  split_ifs with hi
  · exact hval
  · exact htbl i

/-- Searching an AVL table via `avlSearchB192C` returns values satisfying any table invariant `P`. -/
theorem avlSearchB192C_preserves_val {w : ℕ} (hw : 0 < w) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    (P : V.denote → Prop)
    (tblE : Expr pqAtomicOps Γ (avlTy (_root_.ReductionDsl.B 192) V))
    (keyE : Expr pqAtomicOps Γ (_root_.ReductionDsl.B 192)) (ρ : Env Γ)
    (htbl : ∀ i, P ((tblE.eval ρ).2.2.1 i).2)
    {res : (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy V).denote}
    (hy : res ∈ kiTSupp w hw (avlSearchB192C cap tblE keyE) ρ) :
    ∀ v ∈ res.1, P v := by
  unfold avlSearchB192C at hy
  obtain ⟨tk, htk, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have etk := mem_kiTSupp_ret hw _ _ htk; subst etk
  obtain ⟨acc, _, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have er := mem_kiTSupp_ret hw _ _ h2
  intro v hv
  rw [er] at hv
  change (if decide (acc.2.1 = 0) = true then (none, acc.2.2)
    else if AtomicPureOp.eval 0 Empty (.bytesEq 192 192)
        (keyE.eval ρ, ((tblE.eval ρ).2.2.1 acc.2.1).1) = true then
      (some ((tblE.eval ρ).2.2.1 acc.2.1).2, acc.2.2)
    else (none, acc.2.2)).1 = some v at hv
  cases h0 : decide (acc.2.1 = 0) <;> rw [h0] at hv
  · cases h1 : AtomicPureOp.eval 0 Empty (.bytesEq 192 192)
        (keyE.eval ρ, ((tblE.eval ρ).2.2.1 acc.2.1).1) <;> rw [h1] at hv
    · nomatch hv
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv; exact htbl acc.2.1
  · nomatch hv

theorem embedVal_prod_snd
    {a b : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.PT} (p : (Ty.prod a b).denote) :
    (embedVal (.prod a b) p).2 = embedVal b p.2 := rfl

/-- Shortness invariant on `roPosPackTy` (`pos1, pos2, pos3, pos4?, ss`). -/
@[expose] def RoPosPackShort (pk : roPosPackTy.denote) : Prop :=
  FgPosShort pk.1 ∧ FgPosShort pk.2.1 ∧ FgPosShort pk.2.2.1 ∧
    (∀ p ∈ pk.2.2.2.1, FgPosShort p) ∧ pk.2.2.2.2.length ≤ 32

end Invariants

/-! ## 3. Shared Primitive, GapDH, & AVL RO Helper Bounds -/

public section SharedHelpers

open _root_.SignalPqxdh (F_X25519)
open _root_.SignalPqxdh.LegacyCosted (B U32 pqSig pqxdhOps pqPrimIface pqGapDhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext v letV bindV caseOptV caseSumV findMV anyMV eFind eAny eMap eCaseOpt eLet eLet2
  sBytes32 sRandom64 sDrKey96 u32OfNat
  fgPosTy fgPatchEntryTy drKeyTy simTy params2Ty gdhState2Ty
  keyIndStateTy keyIndRespTy keyIndSessionEntryTy keyIndRespEntryTy
  principalEntryTy spkBundleEntryTy opkEntryTy preKeyBundleTy handshakeHdrTy
  initQTy accQTy wrapBase2 wrapSim2
  feDk feMk fePos1 fePos2 fePos3 fePos4 feSs gPrim eqB eqU32 optBytesEq optU32Eq
  optFst optSnd getDBytes natEq nat2Eq nat3Eq nonZero32 orE
  litB takeKB dropB lenB slice32 isSomeE encEC encKEM
  mkSecretPosC mkPairPosC computePosC computeOptPosInitC ddhEqC ddhEqOptC entryMatchesC
  isAdvPowsE kyberEq kyberCheckE freshE sidEq
  smBase smFgL smRaw smLog smPows smUpd
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stAdv stSecb stUpd
  peMk peUpd peIkAPk peIkSignPk peSecIKA0 peSecIKAsign peCorrupted
  sbMk sbUpd sbSpkSk sbSpkPk sbPqspkPk sbPqspkSk
  oeMk oeUpd oeOpkSk oeOpkPk oeConsumed
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seMk seUpd seSid sePeerIk sePeerSpk sePeerOpk sePeerPqspk seHdr seDrReal seDrRand seTested
  reMk reUpd reSid reRespIk reSpk reOpk rePqspk reHdr reDrReal reDrRand reTested
  qK qJ qO qKJO qHdr initSidE
  rNone rInitPrin rPk rCorr rBundle rHdr rInitUnfresh rAccFresh rDrKey rSpkSk rs
  pa2U pa2V pa2Up pa2DhFlag pa2EphTarget pa2SpkTarget pa2OpkMode pa2OpkTarget ephSidMatchesE
  qX25519 qX25519Base qIsCanonical qSigSign qSigVerify qKemKeyGen qKemEncaps qKemDecaps ddhQ qPow8
  corruptB testB revealB revealSpkB registerGdhB genOpkGdh2B
  findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC checkProvHC
  koskBundleOkPowsHC lookupSpkSkHC partnerHC chooseRespRandHC chooseInitRandHC
  finishAcceptGdhHC koskSenderOkPowsHC bundleP8C
)

/-! ### `eFind` / `eMap` membership & small expression bounds -/

theorem ite_bytes_len_le (c : Bool) {a b : Bytes} {k : ℕ}
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    (if c = true then a else b).length ≤ k := by
  cases c <;> simp [ha, hb]

theorem mem_of_eFind_eq_some {Γ : List (Ty pqSig)} {τ : Ty pqSig} (K : ℕ)
    (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Expr pqxdhOps (τ :: Γ) .bool) (ρ : Env Γ) {x : τ.denote}
    (h : (eFind K xs p).eval ρ = some x) : x ∈ xs.eval ρ := by
  change ((xs.eval ρ).take K).find? (fun z => (p .zero).eval (.cons z ρ)) = some x at h
  exact List.mem_of_mem_take (List.mem_of_find?_eq_some h)

theorem mem_eMap_eval {Γ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} (K : ℕ)
    (xs : Expr pqxdhOps Γ (.list τ₁))
    (f : Var (τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: Γ) τ₂) (ρ : Env Γ) {y : τ₂.denote}
    (h : y ∈ (eMap K xs f).eval ρ) :
    ∃ x ∈ xs.eval ρ, y = (f .zero).eval (.cons x ρ) := by
  change y ∈ ((xs.eval ρ).take K).map (fun z => (f .zero).eval (.cons z ρ)) at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  exact ⟨x, List.mem_of_mem_take hx, rfl⟩

theorem kiEX_getDBytes_le {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty pqSig)}
    (o : Expr pqxdhOps Γ (.opt (B 32))) (ρ : Env Γ) :
    kiEX w (getDBytes o) ρ ≤ kiEX w o ρ + 46818 := by
  unfold getDBytes
  rw [kiEX_eCaseOpt]
  cases o.eval ρ with
  | none => exact Nat.add_le_add_left (kiEX_litB_32_nil hw ρ) _
  | some x =>
    have hv : kiEX w (v (Γ := B 32 :: Γ) (Δ := B 32 :: Γ) .zero) (.cons x ρ) = 0 := rfl
    rw [Option.elim, hv]; omega

theorem eval_getDBytes_len {Γ : List (Ty pqSig)} (o : Expr pqxdhOps Γ (.opt (B 32))) (ρ : Env Γ)
    (ho : ∀ x ∈ o.eval ρ, x.length ≤ 32) : ((getDBytes o).eval ρ).length ≤ 32 := by
  unfold getDBytes
  dsimp only [eCaseOpt, Expr.eval]
  rcases h : o.eval ρ with _ | x
  · change ([] : Bytes).length ≤ 32; simp
  · rw [h] at ho; exact ho x (by simp)

theorem kiEX_optBytesEq_left32_le {w : ℕ} (hw : 64 ≤ w) {m : ℕ+} {Γ : List (Ty pqSig)}
    (a b : Expr pqxdhOps Γ (.opt (B m))) (ρ : Env Γ)
    (ha : ∀ x ∈ a.eval ρ, x.length ≤ 32) :
    kiEX w (optBytesEq a b) ρ ≤ kiEX w a ρ + kiEX w b ρ + 139 := by
  unfold optBytesEq
  rw [kiEX_eLet2, kiEX_eCaseOpt]
  simp only [eval_v_step, eval_v_zero]
  cases h1 : a.eval ρ with
  | none =>
    rw [Option.elim, kiEX_eCaseOpt]
    cases h2 : b.eval ρ <;> (
      change kiEX w a ρ + kiEX w b ρ + 0 ≤ kiEX w a ρ + kiEX w b ρ + 139
      omega)
  | some x =>
    rw [Option.elim, kiEX_eCaseOpt]
    cases h2 : b.eval ρ with
    | none =>
      change kiEX w a ρ + kiEX w b ρ + 0 ≤ kiEX w a ρ + kiEX w b ρ + 139
      omega
    | some y =>
      let ρ' : Env (B m :: B m :: .opt (B m) :: .opt (B m) :: .prod (.opt (B m)) (.opt (B m)) :: Γ) :=
        .cons y (.cons x (.cons (some y) (.cons (some x) (.cons (some x, some y) ρ))))
      have hx : x.length ≤ 32 := ha x h1
      have h := kiEX_eqB_le_of_left32 hw (.var (.succ .zero)) (.var .zero) ρ' hx
      have hv1 : kiEX w (Expr.var (.succ .zero)) ρ' = 0 := rfl
      have hv0 : kiEX w (Expr.var .zero) ρ' = 0 := rfl
      change kiEX w a ρ + kiEX w b ρ +
        (0 + (0 + kiEX w (eqB (.var (.succ .zero)) (.var .zero)) ρ')) ≤
        kiEX w a ρ + kiEX w b ρ + 139
      omega

theorem kiEX_isAdvPowsE_le {w : ℕ} (hw : 64 ≤ w) (K : ℕ) {Γ : List (Ty pqSig)}
    (pows : Expr pqxdhOps Γ (.list (.prod (B 32) (B 32))))
    (wPk : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) (hwPk : (wPk.eval ρ).length ≤ 32) :
    kiEX w (isAdvPowsE K pows wPk) ρ ≤ kiEX w pows ρ + kiEX w wPk ρ + 139 * K := by
  unfold isAdvPowsE
  rw [kiEX_eLet, kiEX_pair]
  refine Nat.add_le_add_left ((kiEX_eAny_le w K _ _ _ (B := 139) fun p _ => ?_).trans ?_) _
  · refine (kiEX_eqB_le_of_right32 hw _ _ _ (by exact hwPk)).trans ?_
    change 0 + 0 + 139 ≤ 139; omega
  · change 0 + K * 139 ≤ 139 * K; omega

theorem kiEX_kyberCheckE_le {w : ℕ} (hw : 64 ≤ w) (K : ℕ) {Γ : List (Ty pqSig)}
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) (ρ : Env Γ)
    (he : (entry.eval ρ).2.2.2.length ≤ 32) :
    kiEX w (kyberCheckE K used entry) ρ ≤ kiEX w used ρ + kiEX w entry ρ + 20139 * K := by
  unfold kyberCheckE
  rw [kiEX_eLet2, kiEX_ite]
  refine (Nat.add_le_add_left (Nat.add_le_add
    (kiEX_eAny_le w K _ _ _ (B := 20139) fun t _ => ?_)
    (by change max 0 0 ≤ 0; omega)) _).trans
    (by rw [kiEX_v]; omega)
  unfold kyberEq
  rw [kiEX_and, kiEX_and, kiEX_and]
  let ρt : Env (.prod .nat (.prod U32 (.prod U32 (B 32))) ::
      .prod .nat (.prod U32 (.prod U32 (B 32))) ::
      .list (.prod .nat (.prod U32 (.prod U32 (B 32)))) ::
      .prod (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))
        (.prod .nat (.prod U32 (.prod U32 (B 32)))) :: Γ) :=
    .cons t (.cons (entry.eval ρ) (.cons (used.eval ρ) (.cons (used.eval ρ, entry.eval ρ) ρ)))
  have hn : kiEX w (natEq (.fst (.var (.succ .zero))) (.fst (.var .zero))) ρt = 0 := rfl
  have hu1 := kiEX_eqU32_le hw (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.var .zero))) ρt
  have hu2 := kiEX_eqU32_le hw (.fst (.snd (.snd (.var (.succ .zero)))))
    (.fst (.snd (.snd (.var .zero)))) ρt
  have hb := kiEX_eqB_le_of_left32 hw (.snd (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.var .zero)))) ρt he
  have z1 : kiEX w (.fst (.snd (.var (.succ .zero)))) ρt = 0 := rfl
  have z2 : kiEX w (.fst (.snd (.var .zero))) ρt = 0 := rfl
  have z3 : kiEX w (.fst (.snd (.snd (.var (.succ .zero))))) ρt = 0 := rfl
  have z4 : kiEX w (.fst (.snd (.snd (.var .zero)))) ρt = 0 := rfl
  have z5 : kiEX w (.snd (.snd (.snd (.var (.succ .zero))))) ρt = 0 := rfl
  have z6 : kiEX w (.snd (.snd (.snd (.var .zero)))) ρt = 0 := rfl
  change kiEX w (natEq (.fst (.var (.succ .zero))) (.fst (.var .zero))) ρt +
    (kiEX w (eqU32 (.fst (.snd (.var (.succ .zero)))) (.fst (.snd (.var .zero)))) ρt +
      (kiEX w (eqU32 (.fst (.snd (.snd (.var (.succ .zero)))))
          (.fst (.snd (.snd (.var .zero))))) ρt +
        kiEX w (eqB (.snd (.snd (.snd (.var (.succ .zero)))))
          (.snd (.snd (.snd (.var .zero))))) ρt)) ≤ 20139
  omega

/-! ### Hoisted `KeyIndHoist` helpers (`kiPX` / `kiGX` + output invariants) -/

theorem kiPX_findHonestHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (ikP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hik : (ikP8.eval ρ).length ≤ 32) :
    kiPX w (by omega) (findHonestHC S K st ikP8) ρ ≤ kiEX w ikP8 ρ + 20310000 * K := by
  have hw0 : 0 < w := by omega
  unfold findHonestHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_findMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000)
    fun e he => ?_) _).trans ?_
  · have hmem : e ∈ (ρ.get (Ext.wk st)).2.1 := List.mem_of_mem_take he
    have hpe : e.2.2.1.length ≤ 32 := (hb.1 e hmem).2.1
    refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
      ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hpe)).trans (by change 0 + 20300000 ≤ 20300000; omega))
      fun p2 _ => ?_).trans (by omega)
    rw [kiPX_ret]
    exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hik)).trans (by change 0 + 0 + 139 ≤ 139; omega)
  · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
      have := Nat.min_le_left K S.N_dh
      calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
        _ = 20310000 * K := by ring
    change kiEX w ikP8 ρ + (0 + min K S.N_dh * 20310000) ≤ kiEX w ikP8 ρ + 20310000 * K
    omega

theorem mem_kiPSupp_findHonestHC (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (ikP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    {res : Option (ℕ × principalEntryTy.denote)}
    (hy : res ∈ kiPSupp w hw (findHonestHC S K st ikP8) ρ) :
    ∀ e ∈ res, e ∈ (ρ.get (Ext.wk st)).2.1 := by
  have hy' := mem_kiPSupp_letV hw ikP8 _ ρ hy
  rcases mem_kiPSupp_findMV hw (min K S.N_dh) _ _ _ hy' with rfl | ⟨e, he, rfl⟩
  · intro _ h; nomatch h
  · intro e' he'; injection he' with eq; subst eq; exact he

theorem kiPX_isGameSpkHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (pkP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) :
    kiPX w (by omega) (isGameSpkHC S K st pkP8) ρ ≤ kiEX w pkP8 ρ + 20310000 * K := by
  have hw0 : 0 < w := by omega
  unfold isGameSpkHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_anyMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000)
    fun e he => ?_) _).trans ?_
  · have hmem : e ∈ (ρ.get (Ext.wk st)).2.2.1 := List.mem_of_mem_take he
    have hspk : e.2.2.1.length ≤ 32 := (hb.2.1 e hmem).2.1
    refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
      ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hspk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
      fun p1 hp1 => ?_).trans (by omega)
    have hp1_len : p1.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hp1
    rw [kiPX_ret]
    exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1_len)).trans (by change 0 + 0 + 139 ≤ 139; omega)
  · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
      have := Nat.min_le_left K S.N_dh
      calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
        _ = 20310000 * K := by ring
    change kiEX w pkP8 ρ + (0 + min K S.N_dh * 20310000) ≤ kiEX w pkP8 ρ + 20310000 * K
    omega

theorem kiPX_isGameOpkHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (pkP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) :
    kiPX w (by omega) (isGameOpkHC S K st pkP8) ρ ≤ kiEX w pkP8 ρ + 20310000 * K := by
  have hw0 : 0 < w := by omega
  unfold isGameOpkHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_anyMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000)
    fun e he => ?_) _).trans ?_
  · have hmem : e ∈ (ρ.get (Ext.wk st)).2.2.2.1 := List.mem_of_mem_take he
    have hopk : e.2.2.1.length ≤ 32 := (hb.2.2.1 e hmem).2
    refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
      ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hopk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
      fun p1 hp1 => ?_).trans (by omega)
    have hp1_len : p1.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hp1
    rw [kiPX_ret]
    exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1_len)).trans (by change 0 + 0 + 139 ≤ 139; omega)
  · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
      have := Nat.min_le_left K S.N_dh
      calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
        _ = 20310000 * K := by ring
    change kiEX w pkP8 ρ + (0 + min K S.N_dh * 20310000) ≤ kiEX w pkP8 ρ + 20310000 * K
    omega

theorem kiPX_resolveSigPkHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Γ₁ Δ : List (Ty pqSig)} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32))
    (ik : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hikP8 : (ρ.get (Ext.wk ikP8)).length ≤ 32) :
    kiPX w (by omega) (resolveSigPkHC S K st ikP8 ik) ρ ≤ kiEX w ik ρ + 20310000 * K := by
  have hw0 : 0 < w := by omega
  unfold resolveSigPkHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 0) ?_
    fun f _ => ?_) _).trans (by omega)
  · exact (kiPX_findHonestHC_le S K hw64 hw192 st _ (.cons (ik.eval ρ) ρ) hb (by exact hikP8)).trans
      (by change 0 + 20310000 * K ≤ 20310000 * K; omega)
  · rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem mem_kiPSupp_resolveSigPkHC_len (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ Γ₁ Δ : List (Ty pqSig)} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32))
    (ik : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hik : (ik.eval ρ).length ≤ 32)
    {sigPk : Bytes} (hy : sigPk ∈ kiPSupp w hw (resolveSigPkHC S K st ikP8 ik) ρ) :
    sigPk.length ≤ 32 := by
  have hy1 := mem_kiPSupp_letV hw ik _ ρ hy
  obtain ⟨f, hf, hret⟩ := mem_kiPSupp_bindV hw _ _ _ hy1
  have hr := mem_kiPSupp_ret hw _ _ hret
  have hmem := mem_kiPSupp_findHonestHC S K hw st _ (.cons (ik.eval ρ) ρ) hf
  subst hr
  rcases f with _ | e
  · exact hik
  · exact (hb.1 e (hmem e rfl)).2.2.2

theorem kiPX_honestPeerHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (ikP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hik : (ikP8.eval ρ).length ≤ 32) :
    kiPX w (by omega) (honestPeerHC S K st ikP8) ρ ≤ kiEX w ikP8 ρ + 20310000 * K := by
  have hw0 : 0 < w := by omega
  unfold honestPeerHC
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := kiEX w ikP8 ρ + 20310000 * K) (B₂ := 0)
    (kiPX_findHonestHC_le S K hw64 hw192 st ikP8 ρ hb hik) fun _ _ => ?_).trans (by omega)
  rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem kiPX_checkProvHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ preKeyBundleTy)
    (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32))
    (opkP8 : Expr pqxdhOps Δ (.opt (B 32))) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hikP8 : (ρ.get (Ext.wk ikP8)).length ≤ 32) :
    kiPX w (by omega) (checkProvHC S K st bu ikP8 spkP8 opkP8) ρ ≤
      kiEX w opkP8 ρ + 61000000 * K := by
  have hw0 : 0 < w := by omega
  unfold checkProvHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _
    (B₁ := 20310000 * K) (B₂ := 40690000 * K)
    ((kiPX_findHonestHC_le S K hw64 hw192 st _ (.cons (opkP8.eval ρ) ρ) hb (by exact hikP8)).trans
      (by change 0 + 20310000 * K ≤ 20310000 * K; omega))
    fun f _ => ?_) _).trans (by omega)
  rw [kiPX_caseOptV]
  rcases f with _ | kE
  · dsimp only [Option.elim, eval_v_zero]; rw [kiPX_ret]; change 0 + 0 ≤ 40690000 * K; omega
  · dsimp only [Option.elim, eval_v_zero]
    refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _
      (B₁ := 20310000 * K) (B₂ := 20380000 * K) ?_ fun spkHon _ => ?_) _).trans
      (by change 0 + (20310000 * K + 20380000 * K) ≤ 40690000 * K; omega)
    · refine (kiPX_anyMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000) fun e he => ?_).trans ?_
      · have hmem : e ∈ (ρ.get (Ext.wk st)).2.2.1 := List.mem_of_mem_take he
        have hspk : e.2.2.1.length ≤ 32 := (hb.2.1 e hmem).2.1
        refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
          ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hspk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
          fun p1 hp1 => ?_).trans (by omega)
        have hp1_len : p1.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hp1
        rw [kiPX_ret, kiEX_and]
        exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1_len))).trans
          (by change 0 + (0 + 0 + 139) ≤ 139; omega)
      · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
          have := Nat.min_le_left K S.N_dh
          calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
            _ = 20310000 * K := by ring
        change 0 + min K S.N_dh * 20310000 ≤ 20310000 * K; omega
    · rw [kiPX_letV]
      have hpq : kiEX w (eAny K (stSpks (v st)) fun _ =>
          .and (natEq (.fst (.fst (.var .zero)))
              (.fst (v (Γ := .prod .nat principalEntryTy ::
                .opt (.prod .nat principalEntryTy) :: .opt (B 32) :: Δ) .zero)))
            (eqB (sbPqspkPk (.snd (.var .zero))) (buPqspkB (v bu))))
          (Env.cons (t := .bool) spkHon
            (Env.cons (t := .prod .nat principalEntryTy) kE
              (Env.cons (t := .opt (.prod .nat principalEntryTy)) (some kE)
                (Env.cons (t := .opt (B 32)) (opkP8.eval ρ) ρ)))) ≤ 3475 * K := by
        refine (kiEX_eAny_le w K _ _ _ (B := 3475) fun e he => ?_).trans
          (by change 0 + K * 3475 ≤ 3475 * K; omega)
        have hmem : e ∈ (ρ.get (Ext.wk st)).2.2.1 := List.mem_of_mem_take he
        have hpqk : e.2.2.2.2.2.1.length ≤ 1568 := (hb.2.1 e hmem).2.2.2.2.1
        rw [kiEX_and]
        exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiEX_eqB_le_of_left1568 hw64 _ _ _ (by exact hpqk))).trans
          (by change 0 + (0 + 0 + 3475) ≤ 3475; omega)
      refine (Nat.add_le_add hpq (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 0) ?_
        fun _ _ => by rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl])).trans (by omega)
      rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
      change 0 + Option.elim (opkP8.eval ρ) _ _ ≤ 20310000 * K
      rcases hopk : opkP8.eval ρ with _ | wOpk
      · dsimp only [Option.elim]; rw [kiPX_ret, kiEX_bool]; omega
      · dsimp only [Option.elim]
        refine (Nat.add_le_add_left (kiPX_anyMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000)
          fun e he => ?_) _).trans ?_
        · have hmem : e ∈ (ρ.get (Ext.wk st)).2.2.2.1 := List.mem_of_mem_take he
          have hopk_len : e.2.2.1.length ≤ 32 := (hb.2.2.1 e hmem).2
          refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
            ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hopk_len)).trans (by change 0 + 20300000 ≤ 20300000; omega))
            fun p1 hp1 => ?_).trans (by omega)
          have hp1_len : p1.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hp1
          rw [kiPX_ret, kiEX_and]
          exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1_len))).trans
            (by change 0 + (0 + 0 + 139) ≤ 139; omega)
        · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
            have := Nat.min_le_left K S.N_dh
            calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
              _ = 20310000 * K := by ring
          change 0 + (0 + min K S.N_dh * 20310000) ≤ 20310000 * K; omega

theorem kiPX_koskBundleOkPowsHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32))) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    (hik : (ρ.get (Ext.wk ikP8)).length ≤ 32)
    (hspk : (ρ.get (Ext.wk spkP8)).length ≤ 32)
    (hopk : ∀ x ∈ ρ.get (Ext.wk opkP8), x.length ≤ 32) :
    kiPX w (by omega) (koskBundleOkPowsHC S K st pows ikP8 spkP8 opkP8) ρ ≤
      kiEX w pows ρ + 61000000 * K := by
  have hw0 : 0 < w := by omega
  unfold koskBundleOkPowsHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 40690000 * K)
    ((kiPX_findHonestHC_le S K hw64 hw192 st _ (.cons (pows.eval ρ) ρ) hb (by exact hik)).trans
      (by change 0 + 20310000 * K ≤ 20310000 * K; omega))
    fun hp _ => ?_) _).trans (by omega)
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 20380000 * K)
    ((kiPX_isGameSpkHC_le S K hw64 hw192 st (v spkP8) _ (by exact hb)).trans
      (by change 0 + 20310000 * K ≤ 20310000 * K; omega))
    fun gSpk _ => ?_).trans (by omega)
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20311000 * K) (B₂ := 278 * K) ?_
    fun opkOk _ => ?_).trans (by omega)
  · rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
    change 0 + Option.elim (ρ.get (Ext.wk opkP8)) _ _ ≤ 20311000 * K
    rcases ho : ρ.get (Ext.wk opkP8) with _ | wOpk
    · dsimp only [Option.elim]; rw [kiPX_ret, kiEX_bool]; omega
    · dsimp only [Option.elim]
      have hwOpk : wOpk.length ≤ 32 := hopk wOpk (by simp [ho])
      refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _
        (B₁ := 20310000 * K) (B₂ := 139 * K)
        ((kiPX_isGameOpkHC_le S K hw64 hw192 st (.var .zero) _ (by exact hb)).trans
          (by change 0 + 20310000 * K ≤ 20310000 * K; omega))
        fun gOpk _ => ?_) _).trans (by change 0 + (20310000 * K + 139 * K) ≤ 20311000 * K; omega)
      rw [kiPX_ret, kiEX_orE]
      exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiEX_isAdvPowsE_le hw64 K _ _ _ (by exact hwOpk))).trans
        (by change 0 + (0 + 0 + 139 * K) ≤ 139 * K; omega)
  · rw [kiPX_ret, kiEX_and, kiEX_and, kiEX_orE, kiEX_orE, kiEX_isSomeE,
      kiEX_v, kiEX_v, kiEX_v]
    have ha1 := kiEX_isAdvPowsE_le hw64 K
      (v (Γ := .list (.prod (B 32) (B 32)) :: Δ) .zero) (v ikP8)
      (.cons opkOk (.cons gSpk (.cons hp (.cons (pows.eval ρ) ρ)))) (by exact hik)
    have ha2 := kiEX_isAdvPowsE_le hw64 K
      (v (Γ := .list (.prod (B 32) (B 32)) :: Δ) .zero) (v spkP8)
      (.cons opkOk (.cons gSpk (.cons hp (.cons (pows.eval ρ) ρ)))) (by exact hspk)
    have zp1 : kiEX w (v (Γ := .list (.prod (B 32) (B 32)) :: Δ) .zero)
      (.cons opkOk (.cons gSpk (.cons hp (.cons (pows.eval ρ) ρ)))) = 0 := rfl
    have zp2 : kiEX w (v ikP8)
      (.cons opkOk (.cons gSpk (.cons hp (.cons (pows.eval ρ) ρ)))) = 0 := rfl
    have zp3 : kiEX w (v spkP8)
      (.cons opkOk (.cons gSpk (.cons hp (.cons (pows.eval ρ) ρ)))) = 0 := rfl
    omega

theorem kiPX_koskSenderOkPowsHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Γ₁ Δ : List (Ty pqSig)} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₁ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hik : (ρ.get (Ext.wk ikP8)).length ≤ 32) :
    kiPX w (by omega) (koskSenderOkPowsHC S K st pows ikP8) ρ ≤
      kiEX w pows ρ + 20311000 * K := by
  have hw0 : 0 < w := by omega
  unfold koskSenderOkPowsHC
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 139 * K)
    ((kiPX_findHonestHC_le S K hw64 hw192 st _ (.cons (pows.eval ρ) ρ) hb (by exact hik)).trans
      (by change 0 + 20310000 * K ≤ 20310000 * K; omega))
    fun hp _ => ?_) _).trans (by omega)
  rw [kiPX_ret, kiEX_orE, kiEX_isSomeE]
  exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiEX_isAdvPowsE_le hw64 K _ _ _ (by exact hik))).trans
    (by change 0 + (0 + 0 + 139 * K) ≤ 139 * K; omega)

theorem kiPX_lookupSpkSkHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hspkP8 : (spkP8.eval ρ).length ≤ 32) :
    kiPX w (by omega) (lookupSpkSkHC S K st pows spkP8) ρ ≤
      kiEX w pows ρ + kiEX w spkP8 ρ + 20311000 * K + 50000 := by
  have hw0 : 0 < w := by omega
  unfold lookupSpkSkHC
  rw [kiPX_letV, kiEX_pair, kiPX_letV]
  refine (Nat.add_le_add_left (Nat.add_le_add (by rfl : _ ≤ 0)
    (kiPX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 139 * K + 46818) ?_
      fun foundSpk _ => ?_)) _).trans (by omega)
  · refine (kiPX_findMV_le hw0 (min K S.N_dh) _ _ _ (B := 20310000) fun sb hsb => ?_).trans ?_
    · have hmem : sb ∈ (ρ.get (Ext.wk st)).2.2.1 := List.mem_of_mem_take hsb
      have hspk : sb.2.2.1.length ≤ 32 := (hb.2.1 sb hmem).2.1
      refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 139)
        ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hspk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
        fun p1 hp1 => ?_).trans (by omega)
      have hp1_len : p1.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hp1
      rw [kiPX_ret]
      exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1_len)).trans (by change 0 + 0 + 139 ≤ 139; omega)
    · have hm : min K S.N_dh * 20310000 ≤ 20310000 * K := by
        have := Nat.min_le_left K S.N_dh
        calc min K S.N_dh * 20310000 ≤ K * 20310000 := Nat.mul_le_mul_right _ this
          _ = 20310000 * K := by ring
      change 0 + min K S.N_dh * 20310000 ≤ 20310000 * K; omega
  · rw [kiPX_ret, kiEX_eCaseOpt, kiEX_eq_zero_of_noOp w (v _) rfl]
    change 0 + Option.elim foundSpk _ _ ≤ 139 * K + 46818
    rcases foundSpk with _ | sb
    · dsimp only [Option.elim]; rw [kiEX_eCaseOpt]
      let ρf : Env (.opt (.prod (.prod .nat .nat) spkBundleEntryTy) ::
          B 32 :: .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) :=
        .cons none (.cons (spkP8.eval ρ) (.cons (pows.eval ρ, spkP8.eval ρ) ρ))
      have hf : kiEX w (eFind K
          (.fst (v (Γ := .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero))
          fun _ => eqB (.snd (.var .zero))
            (v (Γ := B 32 :: .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero)) ρf ≤
          139 * K := by
        refine (kiEX_eFind_le w K _ _ _ (B := 139) fun p _ => ?_).trans
          (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl]; omega)
        exact (kiEX_eqB_le_of_right32 hw64 _ _ _ (by exact hspkP8)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.snd _) rfl, kiEX_v])
      change 0 + (kiEX w (eFind K
          (.fst (v (Γ := .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero))
          fun _ => eqB (.snd (.var .zero))
            (v (Γ := B 32 :: .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero)) ρf +
        Option.elim ((eFind K
          (.fst (v (Γ := .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero))
          fun _ => eqB (.snd (.var .zero))
            (v (Γ := B 32 :: .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero)).eval ρf)
          _ _) ≤ 139 * K + 46818
      rcases (eFind K
          (.fst (v (Γ := .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero))
          fun _ => eqB (.snd (.var .zero))
            (v (Γ := B 32 :: .prod (.list (.prod (B 32) (B 32))) (B 32) :: Δ) .zero)).eval ρf
        with _ | p
      · dsimp only [Option.elim]
        exact (Nat.add_le_add_left (Nat.add_le_add hf (kiEX_litB_32_nil hw64 _)) 0).trans (by omega)
      · dsimp only [Option.elim]
        rw [kiEX_eq_zero_of_noOp w (.fst _) rfl]; omega
    · dsimp only [Option.elim]; rw [kiEX_eq_zero_of_noOp w (sbSpkSk _) rfl]; omega

theorem mem_kiPSupp_lookupSpkSkHC_len (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    (hpows : ∀ p ∈ pows.eval ρ, p.1.length ≤ 32)
    {sk : Bytes} (hy : sk ∈ kiPSupp w hw (lookupSpkSkHC S K st pows spkP8) ρ) :
    sk.length ≤ 32 := by
  have hy1 := mem_kiPSupp_letV hw (.pair pows spkP8) _ ρ hy
  have hy2 := mem_kiPSupp_letV hw _ _ _ hy1
  obtain ⟨foundSpk, hf, hret⟩ := mem_kiPSupp_bindV hw _ _ _ hy2
  have hr := mem_kiPSupp_ret hw _ _ hret
  rcases mem_kiPSupp_findMV hw (min K S.N_dh) _ _ _ hf with rfl | ⟨sb, hsb, rfl⟩
  · subst hr
    dsimp only [eCaseOpt, Expr.eval, eval_v_zero]
    generalize hfeq : (eFind K _ _).eval _ = fe
    rcases fe with _ | p
    · change ([] : Bytes).length ≤ 32; simp
    · have hp_mem := mem_of_eFind_eq_some K _ _ _ hfeq
      exact hpows p hp_mem
  · subst hr
    exact (hb.2.1 sb hsb).1

theorem kiPX_partnerHC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) (ρ : Env Δ)
    (hs : SessEntryShort (ρ.get (Ext.wk s))) (hr : RespEntryShort (ρ.get (Ext.wk r))) :
    kiPX w (by omega) (partnerHC s r) ρ ≤ 101600000 := by
  have hw0 : 0 < w := by omega
  unfold partnerHC
  have hsIk : (ρ.get (Ext.wk s)).2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.length ≤ 32 := hs.2.2.2.2.2.2.2.1
  have hrIk : (ρ.get (Ext.wk r)).2.2.2.2.2.1.1.length ≤ 32 := hr.2.2.2.2.1.1
  have hrResp : (ρ.get (Ext.wk r)).2.1.length ≤ 32 := hr.1
  have hrSpk : (ρ.get (Ext.wk r)).2.2.1.length ≤ 32 := hr.2.1
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 81300000)
    ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hsIk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun sIk hsIk' => ?_).trans (by omega)
  have l_sIk : sIk.length ≤ 32 := mem_kiPSupp_qPow8_len hw0 _ _ hsIk'
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 61000000)
    ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hrIk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun rIk _ => ?_).trans (by omega)
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 40700000)
    ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hrResp)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun rResp _ => ?_).trans (by omega)
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 20400000)
    ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact hrSpk)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun rSpk _ => ?_).trans (by omega)
  let ρ4 : Env (B 32 :: B 32 :: B 32 :: B 32 :: Δ) :=
    Env.cons rSpk (.cons rResp (.cons rIk (.cons sIk ρ)))
  have hg_len : ((getDBytes (reOpk (v r))).eval ρ4).length ≤ 32 :=
    eval_getDBytes_len _ ρ4 (by exact hr.2.2.1)
  have hg_ex : kiEX w (getDBytes (reOpk (v r))) ρ4 ≤ 46818 :=
    (kiEX_getDBytes_le hw64 _ ρ4).trans (by change 0 + 46818 ≤ 46818; omega)
  refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20346818) (B₂ := 10000)
    ((kiPX_qPow8_32 hw0 hw192 _ ρ4 hg_len).trans (by omega))
    fun rOpk _ => ?_).trans (by omega)
  let ρ5 : Env (B 32 :: B 32 :: B 32 :: B 32 :: B 32 :: Δ) := Env.cons rOpk ρ4
  rw [kiPX_ret, kiEX_and, kiEX_and, kiEX_and, kiEX_and, kiEX_and, kiEX_and]
  have c1 := (kiEX_eqB_le_of_left32 hw64
    (v (Γ := B 32 :: Δ) .zero) (v (Γ := B 32 :: B 32 :: Δ) .zero) ρ5 (by exact l_sIk)).trans
    (by change 0 + 0 + 139 ≤ 139; omega)
  have c2 := (kiEX_eqB_le_of_left32 hw64
    (sePeerIk (v s)) (v (Γ := B 32 :: B 32 :: B 32 :: Δ) .zero) ρ5 (by exact hs.1)).trans
    (by change 0 + 0 + 139 ≤ 139; omega)
  have c3 := (kiEX_eqB_le_of_left32 hw64
    (sePeerSpk (v s)) (v (Γ := B 32 :: B 32 :: B 32 :: B 32 :: Δ) .zero) ρ5 (by exact hs.2.1)).trans
    (by change 0 + 0 + 139 ≤ 139; omega)
  have c4 : kiEX w (optBytesEq (sePeerOpk (v s))
      (eCaseOpt (reOpk (v r)) .none fun _ =>
        .some (v (Γ := B 32 :: B 32 :: B 32 :: B 32 :: B 32 :: Δ) .zero))) ρ5 ≤ 139 := by
    refine (kiEX_optBytesEq_left32_le hw64 _ _ ρ5 (by exact hs.2.2.1)).trans ?_
    have hz1 : kiEX w (sePeerOpk (v s)) ρ5 = 0 := rfl
    have hz2 : kiEX w (eCaseOpt (reOpk (v r)) .none fun _ =>
        .some (v (Γ := B 32 :: B 32 :: B 32 :: B 32 :: B 32 :: Δ) .zero)) ρ5 = 0 :=
      kiEX_eq_zero_of_noOp w _ rfl ρ5
    omega
  have c5 := (kiEX_eqB_le_of_left32 hw64
    (hdEkAPk (seHdr (v s))) (hdEkAPk (reHdr (v r))) ρ5 (by exact hs.2.2.2.2.2.2.2.2.1)).trans
    (by change 0 + 0 + 139 ≤ 139; omega)
  have c6 := (kiEX_eqB_le_of_left1568 hw64
    (sePeerPqspk (v s)) (rePqspk (v r)) ρ5 (by exact hs.2.2.2.1)).trans
    (by change 0 + 0 + 3475 ≤ 3475; omega)
  have c7 := (kiEX_eqB_le_of_left1568 hw64
    (hdKemCt (seHdr (v s))) (hdKemCt (reHdr (v r))) ρ5 (by exact hs.2.2.2.2.2.2.2.2.2)).trans
    (by change 0 + 0 + 3475 ≤ 3475; omega)
  dsimp only [ρ5] at c1 c2 c3 c4 c5 c6 c7
  omega

theorem kiGX_chooseRespRandHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (r : Var Δ keyIndRespEntryTy) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hr : RespEntryShort (ρ.get r)) :
    kiGX w (by omega) (chooseRespRandHC S K st r) ρ ≤ 101600000 * K + 5000 := by
  have hw0 : 0 < w := by omega
  unfold chooseRespRandHC
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 101600000 * K) (B₂ := 4326) ?_ fun f _ => ?_).trans
    (by omega)
  · rw [kiGX_gPrim]
    refine (kiPX_findMV_le hw0 (min K S.N_dh) _ _ _ (B := 101600000) fun s hs => ?_).trans ?_
    · exact kiPX_partnerHC_le hw64 hw192 _ _ _ (hb.2.2.2.1 s (List.mem_of_mem_take hs)) hr
    · have hm : min K S.N_dh * 101600000 ≤ 101600000 * K := by
        have := Nat.min_le_left K S.N_dh
        calc min K S.N_dh * 101600000 ≤ K * 101600000 := Nat.mul_le_mul_right _ this
          _ = 101600000 * K := by ring
      change 0 + min K S.N_dh * 101600000 ≤ 101600000 * K; omega
  · rw [kiGX_caseOptV]
    rcases f with _ | s
    · dsimp only [Option.elim, eval_v_zero]; rw [kiGX_gPrim]
      exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiPX_sDrKey96_le hw0 _)).trans (by omega)
    · dsimp only [Option.elim, eval_v_zero]; rw [kiGX_ret]; change 0 + 0 ≤ 4326; omega

theorem mem_kiGSupp_chooseRespRandHC (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (r : Var Δ keyIndRespEntryTy) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {dk : Bytes × Bytes × Bytes} (hy : dk ∈ kiGSupp w hw (chooseRespRandHC S K st r) ρ) :
    DrKeyShort dk := by
  obtain ⟨f, hf, hk⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  have hf' : f ∈ kiPSupp w hw (findMV (min K S.N_dh) (stSess (v st)) fun s => partnerHC s r) ρ := by
    rwa [← kiGSupp_gPrim]
  rcases mem_kiPSupp_findMV hw (min K S.N_dh) _ _ _ hf' with rfl | ⟨s, hs, rfl⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨_, hd⟩ | ⟨_, hne, _⟩
    · have hd' : dk ∈ kiPSupp w hw sDrKey96
          (Env.cons (t := .opt keyIndSessionEntryTy) none ρ) := by rwa [← kiGSupp_gPrim]
      obtain ⟨l1, l2, l3⟩ := mem_kiPSupp_sDrKey96_len hw _ hd'
      exact ⟨by omega, by omega, by omega⟩
    · nomatch hne
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨hne, _⟩ | ⟨s', hs', hd⟩
    · nomatch hne
    · injection hs' with es; subst es
      have hr := mem_kiGSupp_ret hw _ _ hd; subst hr
      exact (hb.2.2.2.1 s hs).2.2.2.2.2.2.1

theorem kiGX_chooseInitRandHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (s : Var Δ keyIndSessionEntryTy) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st))) (hs : SessEntryShort (ρ.get s)) :
    kiGX w (by omega) (chooseInitRandHC S K st s) ρ ≤ 101600000 * K + 5000 := by
  have hw0 : 0 < w := by omega
  unfold chooseInitRandHC
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 101600000 * K) (B₂ := 4326) ?_ fun f _ => ?_).trans
    (by omega)
  · rw [kiGX_gPrim]
    refine (kiPX_findMV_le hw0 (min K S.N_sess_tot) _ _ _ (B := 101600000) fun r hr => ?_).trans ?_
    · exact kiPX_partnerHC_le hw64 hw192 _ _ _ hs (hb.2.2.2.2 r (List.mem_of_mem_take hr))
    · have hm : min K S.N_sess_tot * 101600000 ≤ 101600000 * K := by
        have := Nat.min_le_left K S.N_sess_tot
        calc min K S.N_sess_tot * 101600000 ≤ K * 101600000 := Nat.mul_le_mul_right _ this
          _ = 101600000 * K := by ring
      change 0 + min K S.N_sess_tot * 101600000 ≤ 101600000 * K; omega
  · rw [kiGX_caseOptV]
    rcases f with _ | r
    · dsimp only [Option.elim, eval_v_zero]; rw [kiGX_gPrim]
      exact (Nat.add_le_add (by rfl : _ ≤ 0) (kiPX_sDrKey96_le hw0 _)).trans (by omega)
    · dsimp only [Option.elim, eval_v_zero]; rw [kiGX_ret]; change 0 + 0 ≤ 4326; omega

theorem mem_kiGSupp_chooseInitRandHC (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ Δ : List (Ty pqSig)} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (s : Var Δ keyIndSessionEntryTy) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {dk : Bytes × Bytes × Bytes} (hy : dk ∈ kiGSupp w hw (chooseInitRandHC S K st s) ρ) :
    DrKeyShort dk := by
  obtain ⟨f, hf, hk⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  have hf' : f ∈ kiPSupp w hw (findMV (min K S.N_sess_tot) (stResps (v st)) fun r => partnerHC s r) ρ := by
    rwa [← kiGSupp_gPrim]
  rcases mem_kiPSupp_findMV hw (min K S.N_sess_tot) _ _ _ hf' with rfl | ⟨r, hr, rfl⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨_, hd⟩ | ⟨_, hne, _⟩
    · have hd' : dk ∈ kiPSupp w hw sDrKey96
          (Env.cons (t := .opt keyIndRespEntryTy) none ρ) := by rwa [← kiGSupp_gPrim]
      obtain ⟨l1, l2, l3⟩ := mem_kiPSupp_sDrKey96_len hw _ hd'
      exact ⟨by omega, by omega, by omega⟩
    · nomatch hne
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨hne, _⟩ | ⟨r', hr', hd⟩
    · nomatch hne
    · injection hr' with er; subst er
      have hret := mem_kiGSupp_ret hw _ _ hd; subst hret
      exact (hb.2.2.2.2 r hr).2.2.2.2.2.2

theorem kiPX_bundleP8C_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (bu : Expr pqxdhOps Γ preKeyBundleTy) (ρ : Env Γ) (hbu : BundleValShort (bu.eval ρ)) :
    kiPX w hw (bundleP8C bu) ρ ≤ kiEX w bu ρ + 61000000 := by
  unfold bundleP8C
  rw [kiPX_letV]
  refine (Nat.add_le_add_left (kiPX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 40600000)
    ((kiPX_qPow8_32 hw hw192 _ _ (by exact hbu.1)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun wIk _ => ?_) _).trans (by omega)
  refine (kiPX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 20300000)
    ((kiPX_qPow8_32 hw hw192 _ _ (by exact hbu.2.1)).trans (by change 0 + 20300000 ≤ 20300000; omega))
    fun wSpk _ => ?_).trans (by omega)
  refine (kiPX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 0) ?_
    fun _ _ => by rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
  rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w (buOpkB _) rfl]
  change 0 + Option.elim (bu.eval ρ).2.2.2.2.1 _ _ ≤ 20300000
  rcases ho : (bu.eval ρ).2.2.2.2.1 with _ | opk
  · dsimp only [Option.elim]
    rw [kiPX_ret, kiEX_none]; omega
  · dsimp only [Option.elim]
    have hopk : opk.2.length ≤ 32 := hbu.2.2.2.1 opk (by simp [ho])
    refine (Nat.add_le_add_left (kiPX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 0) ?_
      fun _ _ => by rw [kiPX_ret, kiEX_eq_zero_of_noOp w (.some _) rfl]) 0).trans (by omega)
    exact (kiPX_qPow8_32 hw hw192 _ _ (by exact hopk)).trans
      (by rw [kiEX_eq_zero_of_noOp w (.snd _) rfl])

theorem mem_kiPSupp_bundleP8C {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (bu : Expr pqxdhOps Γ preKeyBundleTy) (ρ : Env Γ)
    {bp8 : Bytes × Bytes × Option Bytes} (hy : bp8 ∈ kiPSupp w hw (bundleP8C bu) ρ) :
    bp8.1.length ≤ 32 ∧ bp8.2.1.length ≤ 32 ∧ (∀ x ∈ bp8.2.2, x.length ≤ 32) := by
  have hy1 := mem_kiPSupp_letV hw bu _ ρ hy
  obtain ⟨wIk, hwIk, h2⟩ := mem_kiPSupp_bindV hw _ _ _ hy1
  obtain ⟨wSpk, hwSpk, h3⟩ := mem_kiPSupp_bindV hw _ _ _ h2
  obtain ⟨wOpk, hwOpk, h4⟩ := mem_kiPSupp_bindV hw _ _ _ h3
  have hr := mem_kiPSupp_ret hw _ _ h4; subst hr
  refine ⟨mem_kiPSupp_qPow8_len hw _ _ hwIk, mem_kiPSupp_qPow8_len hw _ _ hwSpk, ?_⟩
  rcases mem_kiPSupp_caseOptV hw _ _ _ _ hwOpk with ⟨_, hn⟩ | ⟨o, _, hs⟩
  · have en := mem_kiPSupp_ret hw _ _ hn; subst en; intro _ h; nomatch h
  · obtain ⟨wo, hwo, hsr⟩ := mem_kiPSupp_bindV hw _ _ _ hs
    have es := mem_kiPSupp_ret hw _ _ hsr; subst es
    intro x hx; injection hx with ex; subst ex
    exact mem_kiPSupp_qPow8_len hw _ _ hwo

/-! ### GapDH position, DDH-table, & `fgPatchShadowC` helpers -/

theorem kiGX_mkSecretPosC_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (z : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) (hz : (z.eval ρ).length ≤ 32) :
    kiGX w hw (mkSecretPosC z) ρ ≤ kiEX w z ρ + 3700000 := by
  unfold mkSecretPosC
  rw [kiGX_letV]
  refine (Nat.add_le_add_left (kiGX_bindV_le hw _ _ _ (B₁ := 3700000) (B₂ := 0) ?_
    fun _ _ => by rw [kiGX_ret]; rfl) _).trans (by omega)
  rw [kiGX_gPrim]
  exact (kiPX_qIsCanonical_32 hw hw192 _ _ (by exact hz)).trans (by change 0 + 3700000 ≤ 3700000; omega)

theorem mem_kiGSupp_mkSecretPosC {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (z : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) (hz : (z.eval ρ).length ≤ 32)
    {p : fgPosTy.denote} (hy : p ∈ kiGSupp w hw (mkSecretPosC z) ρ) : FgPosShort p := by
  have hy1 := mem_kiGSupp_letV hw z _ ρ hy
  obtain ⟨c, _, hr⟩ := mem_kiGSupp_bindV hw _ _ _ hy1
  have ep := mem_kiGSupp_ret hw _ _ hr; subst ep
  exact hz

theorem kiGX_mkPairPosC_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (pk1 pk2 : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (h1 : (pk1.eval ρ).length ≤ 32) (h2 : (pk2.eval ρ).length ≤ 32) :
    kiGX w hw (mkPairPosC pk1 pk2) ρ ≤ kiEX w pk1 ρ + kiEX w pk2 ρ + 40600000 := by
  unfold mkPairPosC
  rw [kiGX_letV, kiEX_pair]
  refine (Nat.add_le_add_left (kiGX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 20300000) ?_
    fun w1 _ => ?_) _).trans (by omega)
  · rw [kiGX_gPrim]
    exact (kiPX_qPow8_32 hw hw192 _ _ (by exact h1)).trans (by change 0 + 20300000 ≤ 20300000; omega)
  · refine (kiGX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 0) ?_
      fun _ _ => by rw [kiGX_ret]; rfl).trans (by omega)
    rw [kiGX_gPrim]
    exact (kiPX_qPow8_32 hw hw192 _ _ (by exact h2)).trans (by change 0 + 20300000 ≤ 20300000; omega)

theorem mem_kiGSupp_mkPairPosC {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (pk1 pk2 : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (h1 : (pk1.eval ρ).length ≤ 32) (h2 : (pk2.eval ρ).length ≤ 32)
    {p : fgPosTy.denote} (hy : p ∈ kiGSupp w hw (mkPairPosC pk1 pk2) ρ) : FgPosShort p := by
  have hy1 := mem_kiGSupp_letV hw (.pair pk1 pk2) _ ρ hy
  obtain ⟨w1, hw1, h2'⟩ := mem_kiGSupp_bindV hw _ _ _ hy1
  obtain ⟨w2, hw2, h3'⟩ := mem_kiGSupp_bindV hw _ _ _ h2'
  have ep := mem_kiGSupp_ret hw _ _ h3'; subst ep
  have hw1' : w1 ∈ kiPSupp w hw (qPow8 (.fst (.var .zero)))
      (Env.cons (t := .prod (B 32) (B 32)) (pk1.eval ρ, pk2.eval ρ) ρ) := by
    rwa [← kiGSupp_gPrim]
  have hw2' : w2 ∈ kiPSupp w hw (qPow8 (.snd (.var (.succ .zero))))
      (Env.cons (t := B 32) w1
        (Env.cons (t := .prod (B 32) (B 32)) (pk1.eval ρ, pk2.eval ρ) ρ)) := by
    rwa [← kiGSupp_gPrim]
  exact ⟨h1, h2, mem_kiPSupp_qPow8_len hw _ _ hw1', mem_kiPSupp_qPow8_len hw _ _ hw2'⟩

theorem kiGX_computePosC_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (sk1 sk2 pk1 pk2 : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (hs1 : (sk1.eval ρ).length ≤ 32) (hs2 : (sk2.eval ρ).length ≤ 32)
    (hp1 : (pk1.eval ρ).length ≤ 32) (hp2 : (pk2.eval ρ).length ≤ 32) :
    kiGX w hw (computePosC sk1 sk2 pk1 pk2) ρ ≤
      2 * kiEX w sk1 ρ + 2 * kiEX w sk2 ρ + kiEX w pk1 ρ + kiEX w pk2 ρ + 40700000 := by
  unfold computePosC
  rw [kiGX_ite, kiEX_not, kiEX_natEq, kiEX_lenB, kiEX_nat]
  split_ifs with c1
  · refine (Nat.add_le_add_left (kiGX_bindV_le hw _ _ _
      (B₁ := kiEX w sk1 ρ + kiEX w pk2 ρ + 20400000) (B₂ := 3700000) ?_
      fun z hz => ?_) _).trans (by omega)
    · rw [kiGX_gPrim]
      exact (kiPX_qX25519_32 hw hw192 (.pair sk1 pk2) ρ hs1 hp2).trans (by rw [kiEX_pair])
    · have hz' : z ∈ kiPSupp w hw (qX25519 (.pair sk1 pk2)) ρ := by rwa [← kiGSupp_gPrim]
      exact (kiGX_mkSecretPosC_le hw hw192 _ _ (by exact mem_kiPSupp_qX25519_len hw _ ρ hz')).trans
        (by change 0 + 3700000 ≤ 3700000; omega)
  · rw [kiGX_ite, kiEX_not, kiEX_natEq, kiEX_lenB, kiEX_nat]
    split_ifs with c2
    · refine (Nat.add_le_add_left (Nat.add_le_add_left (kiGX_bindV_le hw _ _ _
        (B₁ := kiEX w sk2 ρ + kiEX w pk1 ρ + 20400000) (B₂ := 3700000) ?_
        fun z hz => ?_) _) _).trans (by omega)
      · rw [kiGX_gPrim]
        exact (kiPX_qX25519_32 hw hw192 (.pair sk2 pk1) ρ hs2 hp1).trans (by rw [kiEX_pair])
      · have hz' : z ∈ kiPSupp w hw (qX25519 (.pair sk2 pk1)) ρ := by rwa [← kiGSupp_gPrim]
        exact (kiGX_mkSecretPosC_le hw hw192 _ _ (by exact mem_kiPSupp_qX25519_len hw _ ρ hz')).trans
          (by change 0 + 3700000 ≤ 3700000; omega)
    · exact (Nat.add_le_add_left (Nat.add_le_add_left
        (kiGX_mkPairPosC_le hw hw192 pk1 pk2 ρ hp1 hp2) _) _).trans (by omega)

theorem mem_kiGSupp_computePosC {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (sk1 sk2 pk1 pk2 : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (hp1 : (pk1.eval ρ).length ≤ 32) (hp2 : (pk2.eval ρ).length ≤ 32)
    {p : fgPosTy.denote} (hy : p ∈ kiGSupp w hw (computePosC sk1 sk2 pk1 pk2) ρ) :
    FgPosShort p := by
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, h1⟩ | ⟨_, h2⟩
  · obtain ⟨z, hz, hm⟩ := mem_kiGSupp_bindV hw _ _ _ h1
    have hz' : z ∈ kiPSupp w hw (qX25519 (.pair sk1 pk2)) ρ := by rwa [← kiGSupp_gPrim]
    exact mem_kiGSupp_mkSecretPosC hw _ _ (mem_kiPSupp_qX25519_len hw _ ρ hz') hm
  · rcases mem_kiGSupp_ite hw _ _ _ ρ h2 with ⟨_, h2a⟩ | ⟨_, h2b⟩
    · obtain ⟨z, hz, hm⟩ := mem_kiGSupp_bindV hw _ _ _ h2a
      have hz' : z ∈ kiPSupp w hw (qX25519 (.pair sk2 pk1)) ρ := by rwa [← kiGSupp_gPrim]
      exact mem_kiGSupp_mkSecretPosC hw _ _ (mem_kiPSupp_qX25519_len hw _ ρ hz') hm
    · exact mem_kiGSupp_mkPairPosC hw pk1 pk2 ρ hp1 hp2 h2b

theorem kiGX_computeOptPosInitC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty pqSig)} (sk1 pk1 : Expr pqxdhOps Γ (B 32))
    (opkB? : Expr pqxdhOps Γ (.opt (.prod U32 (B 32)))) (ρ : Env Γ)
    (hs1 : (sk1.eval ρ).length ≤ 32) (hp1 : (pk1.eval ρ).length ≤ 32)
    (hopk : ∀ p ∈ opkB?.eval ρ, p.2.length ≤ 32) :
    kiGX w (by omega) (computeOptPosInitC sk1 pk1 opkB?) ρ ≤
      kiEX w sk1 ρ + kiEX w pk1 ρ + kiEX w opkB? ρ + 40800000 := by
  have hw0 : 0 < w := by omega
  unfold computeOptPosInitC
  rw [kiGX_letV, kiEX_pair, kiEX_pair, kiGX_caseOptV, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
  change (kiEX w sk1 ρ + kiEX w pk1 ρ + kiEX w opkB? ρ) +
    (0 + Option.elim (opkB?.eval ρ) _ _) ≤ _
  rcases ho : opkB?.eval ρ with _ | p
  · dsimp only [Option.elim]
    rw [kiGX_ret, kiEX_none]; omega
  · dsimp only [Option.elim]
    have hp2 : p.2.length ≤ 32 := hopk p ho
    refine (Nat.add_le_add_left (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _
      (B₁ := 40793636) (B₂ := 0) ?_
      fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.some _) rfl]) 0) _).trans (by omega)
    refine (kiGX_computePosC_le hw0 hw192 _ _ _ _ _ (by exact hs1)
      (by change ([] : Bytes).length ≤ 32; simp) (by exact hp1) (by exact hp2)).trans ?_
    rw [kiEX_litB_eq]
    have hl := opX_litB_32_nil_le hw64
    rw [kiEX_eq_zero_of_noOp w (.fst (.fst _)) rfl, kiEX_eq_zero_of_noOp w (.snd (.fst _)) rfl,
      kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
    omega

theorem mem_kiGSupp_computeOptPosInitC {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqSig)}
    (sk1 pk1 : Expr pqxdhOps Γ (B 32))
    (opkB? : Expr pqxdhOps Γ (.opt (.prod U32 (B 32)))) (ρ : Env Γ)
    (hp1 : (pk1.eval ρ).length ≤ 32) (hopk : ∀ p ∈ opkB?.eval ρ, p.2.length ≤ 32)
    {res : Option fgPosTy.denote} (hy : res ∈ kiGSupp w hw (computeOptPosInitC sk1 pk1 opkB?) ρ) :
    ∀ pos ∈ res, FgPosShort pos := by
  have hy1 := mem_kiGSupp_letV hw (.pair (.pair sk1 pk1) opkB?) _ ρ hy
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ hy1 with ⟨_, hn⟩ | ⟨p, hp, hs⟩
  · have en := mem_kiGSupp_ret hw _ _ hn; subst en; intro _ h; nomatch h
  · obtain ⟨pos, hpos, hsr⟩ := mem_kiGSupp_bindV hw _ _ _ hs
    have er := mem_kiGSupp_ret hw _ _ hsr; subst er
    intro pos' hpos'; injection hpos' with ep; subst ep
    have hp_mem : p ∈ opkB?.eval ρ := hp
    exact mem_kiGSupp_computePosC hw _ _ _ _ _ (by exact hp1) (by exact hopk p hp_mem) hpos

theorem kiGX_ddhEqC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (p1 p2 : Expr pqxdhOps Γ fgPosTy) (ρ : Env Γ)
    (hp1 : FgPosShort (p1.eval ρ)) (hp2 : FgPosShort (p2.eval ρ)) :
    kiGX w (by omega) (ddhEqC p1 p2) ρ ≤ kiEX w p1 ρ + kiEX w p2 ρ + 232000 := by
  have hw0 : 0 < w := by omega
  unfold ddhEqC
  rw [kiGX_letV, kiEX_pair, kiGX_caseSumV, kiEX_eq_zero_of_noOp w (.fst (v .zero)) rfl]
  change (kiEX w p1 ρ + kiEX w p2 ρ) + (0 + Sum.elim _ _ (p1.eval ρ)) ≤ _
  rcases e1 : p1.eval ρ with s1 | q1
  · rw [e1] at hp1
    dsimp only [Sum.elim_inl]
    rw [kiGX_caseSumV, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
    change (kiEX w p1 ρ + kiEX w p2 ρ) + (0 + (0 + Sum.elim _ _ (p2.eval ρ))) ≤ _
    rcases e2 : p2.eval ρ with s2 | q2
    · dsimp only [Sum.elim_inl]
      rw [kiGX_ret]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        ((kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_eq_zero_of_noOp w (.fst _) rfl])) 0) 0) _).trans
        (by omega)
    · rw [e2] at hp2
      dsimp only [Sum.elim_inr]
      rw [kiGX_ite, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
      split_ifs
      · exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.add_le_add_left ((kiGX_ddhQ_32 hw0 hw192 _ _ _ _
            (by exact hp2.1) (by exact hp2.2.1) (by exact hp1)).trans
              (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl,
                    kiEX_eq_zero_of_noOp w (.fst (.snd _)) rfl,
                    kiEX_eq_zero_of_noOp w (.fst _) rfl])) 0) 0) 0) _).trans (by omega)
      · rw [kiGX_ret, kiEX_bool]; omega
  · rw [e1] at hp1
    dsimp only [Sum.elim_inr]
    rw [kiGX_caseSumV, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
    change (kiEX w p1 ρ + kiEX w p2 ρ) + (0 + (0 + Sum.elim _ _ (p2.eval ρ))) ≤ _
    rcases e2 : p2.eval ρ with s2 | q2
    · rw [e2] at hp2
      dsimp only [Sum.elim_inl]
      rw [kiGX_ite, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
      split_ifs
      · exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (Nat.add_le_add_left ((kiGX_ddhQ_32 hw0 hw192 _ _ _ _
            (by exact hp1.1) (by exact hp1.2.1) (by exact hp2)).trans
              (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl,
                    kiEX_eq_zero_of_noOp w (.fst (.snd _)) rfl,
                    kiEX_eq_zero_of_noOp w (.fst _) rfl])) 0) 0) 0) _).trans (by omega)
      · rw [kiGX_ret, kiEX_bool]; omega
    · dsimp only [Sum.elim_inr]
      rw [kiGX_ret, kiEX_orE, kiEX_and, kiEX_and]
      refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        ((Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.add_le_add ?_ ?_)).trans
          (show (139 + 139) + (139 + 139) ≤ 232000 by decide)) 0) 0) _).trans (by omega)
      · exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1.2.2.1)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_eq_zero_of_noOp w (.fst _) rfl])
      · exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1.2.2.2)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.snd _) rfl, kiEX_eq_zero_of_noOp w (.snd _) rfl])
      · exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1.2.2.1)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_eq_zero_of_noOp w (.snd _) rfl])
      · exact (kiEX_eqB_le_of_left32 hw64 _ _ _ (by exact hp1.2.2.2)).trans
          (by rw [kiEX_eq_zero_of_noOp w (.snd _) rfl, kiEX_eq_zero_of_noOp w (.fst _) rfl])

theorem kiGX_ddhEqOptC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {Γ : List (Ty pqSig)}
    (p1? p2? : Expr pqxdhOps Γ (.opt fgPosTy)) (ρ : Env Γ)
    (hp1 : ∀ p ∈ p1?.eval ρ, FgPosShort p) (hp2 : ∀ p ∈ p2?.eval ρ, FgPosShort p) :
    kiGX w (by omega) (ddhEqOptC p1? p2?) ρ ≤ kiEX w p1? ρ + kiEX w p2? ρ + 232000 := by
  unfold ddhEqOptC
  rw [kiGX_letV, kiEX_pair, kiGX_caseOptV, kiEX_eq_zero_of_noOp w (.fst (v .zero)) rfl]
  change (kiEX w p1? ρ + kiEX w p2? ρ) + (0 + Option.elim (p1?.eval ρ) _ _) ≤ _
  rcases e1 : p1?.eval ρ with _ | p1
  · dsimp only [Option.elim]
    rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
    change (kiEX w p1? ρ + kiEX w p2? ρ) + (0 + (0 + Option.elim (p2?.eval ρ) _ _)) ≤ _
    rcases e2 : p2?.eval ρ with _ | p2 <;> (
      dsimp only [Option.elim]
      rw [kiGX_ret, kiEX_bool]
      omega)
  · dsimp only [Option.elim]
    rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w (.snd (v .zero)) rfl]
    change (kiEX w p1? ρ + kiEX w p2? ρ) + (0 + (0 + Option.elim (p2?.eval ρ) _ _)) ≤ _
    rcases e2 : p2?.eval ρ with _ | p2
    · dsimp only [Option.elim]
      rw [kiGX_ret, kiEX_bool]
      omega
    · dsimp only [Option.elim]
      exact (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        ((kiGX_ddhEqC_le hw64 hw192 _ _ _ (by exact hp1 p1 e1) (by exact hp2 p2 e2)).trans
          (by rw [kiEX_v, kiEX_v])) 0) 0) _).trans
        (by omega)

theorem kiGX_entryMatchesC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32)) (e : Var Δ fgPatchEntryTy) (ρ : Env Δ)
    (hp1 : FgPosShort (ρ.get (Ext.wk pos1))) (hp2 : FgPosShort (ρ.get (Ext.wk pos2)))
    (hp3 : FgPosShort (ρ.get (Ext.wk pos3))) (hp4 : ∀ p ∈ ρ.get (Ext.wk pos4?), FgPosShort p)
    (hss : (ρ.get (Ext.wk ss)).length ≤ 32) (he : FgEntryShort (ρ.get e)) :
    kiGX w (by omega) (entryMatchesC pos1 pos2 pos3 pos4? ss e) ρ ≤ 929000 := by
  have hw0 : 0 < w := by omega
  unfold entryMatchesC
  rw [kiGX_ite, kiEX_not]
  have hss_eq := (kiEX_eqB_le_of_left32 hw64 (v ss) (feSs (v e)) ρ (by exact hss)).trans
    (by change 0 + 0 + 139 ≤ 139; omega)
  split_ifs
  · rw [kiGX_ret, kiEX_bool]; exact (Nat.add_le_add hss_eq (by rfl : _ ≤ 0)).trans (by omega)
  · refine (Nat.add_le_add hss_eq (?_ : _ ≤ 928000)).trans (by omega)
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 232000) (B₂ := 696000)
      ((kiGX_ddhEqC_le hw64 hw192 _ _ _ (by exact hp1) (by exact he.1)).trans
        (by change 0 + 0 + 232000 ≤ 232000; omega))
      fun b1 _ => ?_).trans (by omega)
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 232000) (B₂ := 464000)
      ((kiGX_ddhEqC_le hw64 hw192 _ _ _ (by exact hp2) (by exact he.2.1)).trans
        (by change 0 + 0 + 232000 ≤ 232000; omega))
      fun b2 _ => ?_).trans (by omega)
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 232000) (B₂ := 232000)
      ((kiGX_ddhEqC_le hw64 hw192 _ _ _ (by exact hp3) (by exact he.2.2.1)).trans
        (by change 0 + 0 + 232000 ≤ 232000; omega))
      fun b3 _ => ?_).trans (by omega)
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 232000) (B₂ := 0)
      ((kiGX_ddhEqOptC_le hw64 hw192 _ _ _ (by exact hp4) (by exact he.2.2.2.1)).trans
        (by change 0 + 0 + 232000 ≤ 232000; omega))
      fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)

theorem kiGX_fgPatchShadowC_le (kFg : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) (ρ : Env Δ)
    (hp1 : FgPosShort (ρ.get (Ext.wk pos1))) (hp2 : FgPosShort (ρ.get (Ext.wk pos2)))
    (hp3 : FgPosShort (ρ.get (Ext.wk pos3))) (hp4 : ∀ p ∈ ρ.get (Ext.wk pos4?), FgPosShort p)
    (hss : (ρ.get (Ext.wk ss)).length ≤ 32) (hL : ∀ e ∈ fgL.eval ρ, FgEntryShort e) :
    kiGX w (by omega) (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr) ρ ≤
      kiEX w fgL ρ + kiEX w fgSess ρ + kiEX w ctr ρ + 929000 * kFg + 5000 := by
  have hw0 : 0 < w := by omega
  unfold fgPatchShadowC
  rw [kiGX_letV, kiEX_pair, kiEX_pair]
  refine (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _ (B₁ := 929000 * kFg) (B₂ := 4326) ?_
    fun hit _ => ?_) _).trans (by omega)
  · refine (kiGX_findMV_le hw0 kFg _ _ _ (B := 929000) fun e he => ?_).trans
      (by change 0 + kFg * 929000 ≤ 929000 * kFg; omega)
    exact kiGX_entryMatchesC_le hw64 hw192 pos1 pos2 pos3 pos4? ss .zero _
      hp1 hp2 hp3 hp4 hss (hL e (List.mem_of_mem_take he))
  · rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w (v .zero) rfl]
    change 0 + Option.elim hit _ _ ≤ 4326
    rcases hit with _ | e
    · dsimp only [Option.elim]
      refine (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _ (B₁ := 4326) (B₂ := 0) ?_
        fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]) 0).trans (by omega)
      rw [kiGX_gPrim]; exact kiPX_sDrKey96_le hw0 _
    · dsimp only [Option.elim]
      rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega

theorem mem_kiGSupp_fgPatchShadowC (kFg : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) (ρ : Env Δ)
    (hp1 : FgPosShort (ρ.get (Ext.wk pos1))) (hp2 : FgPosShort (ρ.get (Ext.wk pos2)))
    (hp3 : FgPosShort (ρ.get (Ext.wk pos3))) (hp4 : ∀ p ∈ ρ.get (Ext.wk pos4?), FgPosShort p)
    (hss : (ρ.get (Ext.wk ss)).length ≤ 32)
    (hL : ∀ e ∈ fgL.eval ρ, FgEntryShort e)
    (hS : ∀ se ∈ fgSess.eval ρ, FgEntryShort se.2)
    {out : drKeyTy.denote × fgListAndShadowTy.denote}
    (hy : out ∈ kiGSupp w hw (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr) ρ) :
    DrKeyShort out.1 ∧ (∀ e ∈ out.2.1, FgEntryShort e) ∧
      (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  have hy1 := mem_kiGSupp_letV hw (.pair fgL (.pair fgSess ctr)) _ ρ hy
  obtain ⟨hit, hhit, hk⟩ := mem_kiGSupp_bindV hw _ _ _ hy1
  rcases mem_kiGSupp_findMV hw kFg _ _ _ hhit with rfl | ⟨e, he, rfl⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨_, hd⟩ | ⟨_, hne, _⟩
    · obtain ⟨dk, hdk, hret⟩ := mem_kiGSupp_bindV hw _ _ _ hd
      have er := mem_kiGSupp_ret hw _ _ hret; subst er
      have hdk' : dk ∈ kiPSupp w hw sDrKey96
          (Env.cons (t := .opt fgPatchEntryTy) none
            (Env.cons (t := .prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat))
              (fgL.eval ρ, fgSess.eval ρ, ctr.eval ρ) ρ)) := by
        rwa [← kiGSupp_gPrim]
      obtain ⟨l1, l2, l3⟩ := mem_kiPSupp_sDrKey96_len hw _ hdk'
      have hdkS : DrKeyShort dk := ⟨by omega, by omega, by omega⟩
      have hnew : FgEntryShort
          (ρ.get (Ext.wk pos1), (ρ.get (Ext.wk pos2), (ρ.get (Ext.wk pos3),
            (ρ.get (Ext.wk pos4?), (ρ.get (Ext.wk ss), dk))))) :=
        ⟨hp1, hp2, hp3, hp4, hss, hdkS⟩
      refine ⟨hdkS, ?_, ?_⟩
      · intro e' he'
        rcases List.mem_cons.mp he' with rfl | hm
        · exact hnew
        · exact hL e' hm
      · intro se' hse'
        rcases List.mem_cons.mp hse' with rfl | hm
        · exact hnew
        · exact hS se' hm
    · nomatch hne
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨hne, _⟩ | ⟨e0, he0, hd⟩
    · nomatch hne
    · injection he0 with ee; subst ee
      have er := mem_kiGSupp_ret hw _ _ hd; subst er
      exact ⟨(hL e he).2.2.2.2.2, hL, hS⟩

theorem mem_kiGSupp_fgPatchShadowC_dk (kFg : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) (ρ : Env Δ)
    (hL : ∀ e ∈ fgL.eval ρ, FgEntryShort e)
    {out : drKeyTy.denote × fgListAndShadowTy.denote}
    (hy : out ∈ kiGSupp w hw (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr) ρ) :
    DrKeyShort out.1 := by
  have hy1 := mem_kiGSupp_letV hw (.pair fgL (.pair fgSess ctr)) _ ρ hy
  obtain ⟨hit, hhit, hk⟩ := mem_kiGSupp_bindV hw _ _ _ hy1
  rcases mem_kiGSupp_findMV hw kFg _ _ _ hhit with rfl | ⟨e, he, rfl⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨_, hd⟩ | ⟨_, hne, _⟩
    · obtain ⟨dk, hdk, hret⟩ := mem_kiGSupp_bindV hw _ _ _ hd
      have er := mem_kiGSupp_ret hw _ _ hret; subst er
      rw [kiGSupp_gPrim hw] at hdk
      obtain ⟨l1, l2, l3⟩ := mem_kiPSupp_sDrKey96_len hw _ hdk
      exact ⟨l1.le, l2.le, l3.le⟩
    · nomatch hne
  · rcases mem_kiGSupp_caseOptV hw _ _ _ _ hk with ⟨hne, _⟩ | ⟨e0, he0, hd⟩
    · nomatch hne
    · injection he0 with ee; subst ee
      have er := mem_kiGSupp_ret hw _ _ hd; subst er
      exact (hL e he).2.2.2.2.2

theorem kiGX_fgSessScanPackC_le (kOn : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (minIdx : ℕ) (pack : roPosPackTy.denote) (fgSess : List seqFgEntryTy.denote)
    (hpack : RoPosPackShort pack) (hS : ∀ se ∈ fgSess, FgEntryShort se.2) :
    kiGX w (by omega) (fgSessScanPackC kOn) (.cons minIdx (.cons pack (.cons fgSess .nil))) ≤
      929000 * kOn := by
  have hw0 : 0 < w := by omega
  unfold fgSessScanPackC fgSessScanC
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
    kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
    kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
    kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
    kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
  let ρ1 : Env [fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy] :=
    .cons pack.1 (.cons minIdx (.cons pack (.cons fgSess .nil)))
  let ρ2 : Env [fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy] := .cons pack.2.1 ρ1
  let ρ3 : Env [fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy] := .cons pack.2.2.1 ρ2
  let ρ4 : Env [.opt fgPosTy, fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy] :=
    .cons pack.2.2.2.1 ρ3
  let ρ5 : Env [B 32, .opt fgPosTy, fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy] :=
    .cons pack.2.2.2.2 ρ4
  refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add_left
      ((kiGX_findMV_le hw0 kOn _ _ ρ5 (B := 929000) fun se hse => ?_).trans
        (by rw [kiEX_v])) 0) 0) 0) 0) 0).trans (by omega)
  unfold sessScanMinPredC
  rw [kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl]
  split_ifs
  · rw [kiGX_ret, kiEX_bool]; omega
  · rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
    exact (Nat.add_le_add_left (Nat.add_le_add_left
      (kiGX_entryMatchesC_le hw64 hw192
        (Γ₁ := [fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy])
        (Γ₂ := [fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy])
        (Γ₃ := [fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy])
        (Γ₄ := [.opt fgPosTy, fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy])
        (Γ₅ := [B 32, .opt fgPosTy, fgPosTy, fgPosTy, fgPosTy, .nat, roPosPackTy, .list seqFgEntryTy])
        .zero .zero .zero .zero .zero .zero
        (Env.cons (t := fgPatchEntryTy) se.2 (Env.cons (t := seqFgEntryTy) se ρ5))
        (by exact hpack.1) (by exact hpack.2.1) (by exact hpack.2.2.1)
        (by exact hpack.2.2.2.1) (by exact hpack.2.2.2.2)
        (by exact hS se (List.mem_of_mem_take hse))) 0) 0).trans (by omega)

theorem mem_kiGSupp_fgSessScanPackC_mem (kOn : ℕ) {w : ℕ} (hw : 0 < w)
    (minIdx : ℕ) (pack : roPosPackTy.denote) (fgSess : List seqFgEntryTy.denote)
    {res : Option seqFgEntryTy.denote}
    (hy : res ∈ kiGSupp w hw (fgSessScanPackC kOn)
      (.cons minIdx (.cons pack (.cons fgSess .nil)))) :
    res = none ∨ ∃ se ∈ fgSess, res = some se := by
  unfold fgSessScanPackC fgSessScanC at hy
  exact mem_kiGSupp_findMV hw kOn _ _ _
    (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _
      (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ hy)))))

theorem mem_kiGSupp_fgSessScanPackC (kOn : ℕ) {w : ℕ} (hw : 0 < w)
    (minIdx : ℕ) (pack : roPosPackTy.denote) (fgSess : List seqFgEntryTy.denote)
    (hS : ∀ se ∈ fgSess, FgEntryShort se.2)
    {res : Option seqFgEntryTy.denote}
    (hy : res ∈ kiGSupp w hw (fgSessScanPackC kOn)
      (.cons minIdx (.cons pack (.cons fgSess .nil)))) :
    ∀ se ∈ res, FgEntryShort se.2 := by
  rcases mem_kiGSupp_fgSessScanPackC_mem kOn hw minIdx pack fgSess hy with rfl | ⟨se, hse, rfl⟩
  · intro _ h; nomatch h
  · intro se' hse'; injection hse' with eq; subst eq; exact hS se hse

/-! ### Shadow-indexed `.roQuery` helpers (`roParsedPrePos*`, `roRawFallback*`, `roParsedShadowAtomicC`) -/

private theorem slice32_eval_len_le (off : ℕ) {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (B 192)) (ρ : Env Γ) :
    ((slice32 off e).eval ρ).length ≤ 32 := by
  change (((e.eval ρ).drop off).take 32).length ≤ 32
  exact List.length_take_le 32 _

theorem kiGX_roParsedPrePos160C_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (sec : Bytes)
    (hsec : sec.length ≤ 192) :
    kiGX w hw (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero) (.cons sec .nil) ≤
      12000000 := by
  unfold roParsedPrePos160C
  have hs_ex : ∀ (off : ℕ) {Δ : List (Ty pqSig)} [Ext [B 192] Δ] (ρ : Env Δ),
      ρ.get (Ext.wk (Γ := [B 192]) .zero) = sec →
      kiEX w (slice32 off (v (Γ := [B 192]) .zero)) ρ ≤ 15000 := fun off {Δ} _ ρ hρ => by
    refine (kiEX_slice32_le w off _ ρ).trans ?_
    have hev : (v (Γ := [B 192]) (Δ := Δ) .zero).eval ρ = sec := hρ
    rw [hev, kiEX_v]; omega
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 8285000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 32 _ _)).trans
      (Nat.add_le_add_right (hs_ex 32 _ rfl) _))
    fun p1 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 4570000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 64 _ _)).trans
      (Nat.add_le_add_right (hs_ex 64 _ rfl) _))
    fun p2 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 855000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 96 _ _)).trans
      (Nat.add_le_add_right (hs_ex 96 _ rfl) _))
    fun p3 _ => ?_).trans (by omega)
  rw [kiGX_letV, kiGX_ret, kiEX_eq_zero_of_noOp w (.pair _ _) rfl]
  exact (Nat.add_le_add (hs_ex 128 _ rfl) (by rfl : _ ≤ 0)).trans (by omega)

theorem mem_kiGSupp_roParsedPrePos160C {w : ℕ} (hw : 0 < w) (sec : Bytes)
    {pk : roPosPackTy.denote}
    (hy : pk ∈ kiGSupp w hw (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero)
      (.cons sec .nil)) :
    RoPosPackShort pk := by
  obtain ⟨p1, hp1, h1⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  obtain ⟨p2, hp2, h2⟩ := mem_kiGSupp_bindV hw _ _ _ h1
  obtain ⟨p3, hp3, h3⟩ := mem_kiGSupp_bindV hw _ _ _ h2
  have h4 := mem_kiGSupp_letV hw _ _ _ h3
  have er := mem_kiGSupp_ret hw _ _ h4; subst er
  refine ⟨mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 32 _ _) hp1,
    mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 64 _ _) hp2,
    mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 96 _ _) hp3,
    ?_, slice32_eval_len_le 128 _ _⟩
  intro _ h; nomatch h

theorem kiGX_roParsedPrePos192C_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192) (sec : Bytes)
    (hsec : sec.length ≤ 192) :
    kiGX w hw (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero) (.cons sec .nil) ≤
      15000000 := by
  unfold roParsedPrePos192C
  have hs_ex : ∀ (off : ℕ) {Δ : List (Ty pqSig)} [Ext [B 192] Δ] (ρ : Env Δ),
      ρ.get (Ext.wk (Γ := [B 192]) .zero) = sec →
      kiEX w (slice32 off (v (Γ := [B 192]) .zero)) ρ ≤ 15000 := fun off {Δ} _ ρ hρ => by
    refine (kiEX_slice32_le w off _ ρ).trans ?_
    have hev : (v (Γ := [B 192]) (Δ := Δ) .zero).eval ρ = sec := hρ
    rw [hev, kiEX_v]; omega
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 11285000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 32 _ _)).trans
      (Nat.add_le_add_right (hs_ex 32 _ rfl) _))
    fun p1 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 7570000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 64 _ _)).trans
      (Nat.add_le_add_right (hs_ex 64 _ rfl) _))
    fun p2 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 3855000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 96 _ _)).trans
      (Nat.add_le_add_right (hs_ex 96 _ rfl) _))
    fun p3 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw _ _ _ (B₁ := 3715000) (B₂ := 140000)
    ((kiGX_mkSecretPosC_le hw hw192 _ _ (slice32_eval_len_le 128 _ _)).trans
      (Nat.add_le_add_right (hs_ex 128 _ rfl) _))
    fun p4 _ => ?_).trans (by omega)
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w (.some _) rfl, kiGX_letV, kiGX_ret,
    kiEX_eq_zero_of_noOp w (.pair _ _) rfl]
  exact (Nat.add_le_add_left (Nat.add_le_add (hs_ex 160 _ rfl) (by rfl : _ ≤ 0)) 0).trans
    (by omega)

theorem mem_kiGSupp_roParsedPrePos192C {w : ℕ} (hw : 0 < w) (sec : Bytes)
    {pk : roPosPackTy.denote}
    (hy : pk ∈ kiGSupp w hw (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero)
      (.cons sec .nil)) :
    RoPosPackShort pk := by
  obtain ⟨p1, hp1, h1⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  obtain ⟨p2, hp2, h2⟩ := mem_kiGSupp_bindV hw _ _ _ h1
  obtain ⟨p3, hp3, h3⟩ := mem_kiGSupp_bindV hw _ _ _ h2
  obtain ⟨p4, hp4, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
  have h5 := mem_kiGSupp_letV hw _ _ _ h4
  have h6 := mem_kiGSupp_letV hw _ _ _ h5
  have er := mem_kiGSupp_ret hw _ _ h6; subst er
  refine ⟨mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 32 _ _) hp1,
    mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 64 _ _) hp2,
    mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 96 _ _) hp3,
    ?_, slice32_eval_len_le 160 _ _⟩
  intro q hq; injection hq with eq; subst eq
  exact mem_kiGSupp_mkSecretPosC hw _ _ (slice32_eval_len_le 128 _ _) hp4

theorem ofU8_length_eq (bs : Bytes) :
    (CryptoVerification.E2E.ofU8 bs).length = bs.length := by
  simp [CryptoVerification.E2E.ofU8]

theorem mem_kiTSupp_runAt3 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (m : Comp pqAtomicOps pqSigAndDdhIface [A, B, C] R) (ρ : Env Γ) {y : R.denote}
    (hy : y ∈ kiTSupp w hw (runAt3 aE bE cE m) ρ) :
    y ∈ kiTSupp w hw m (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  unfold runAt3 at hy
  obtain ⟨c, hc, h1⟩ := mem_kiTSupp_bind hw _ _ ρ hy
  have hce := mem_kiTSupp_ret hw _ _ hc; subst hce
  obtain ⟨b, hb, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have hbe := mem_kiTSupp_ret hw _ _ hb
  rw [exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl)] at hbe
  subst hbe
  obtain ⟨a, ha, hm⟩ := mem_kiTSupp_bind hw _ _ _ h2
  have hae := mem_kiTSupp_ret hw _ _ ha
  rw [exprRename_eval aE (fun v => .succ (.succ v)) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl)] at hae
  subst hae
  rwa [kiTSupp_compRename hw m _
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) _
    (fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with | zero => rfl | succ v => nomatch v)] at hm

theorem mem_kiTSupp_runAt4 {w : ℕ} (hw : 0 < w) {Γ : List (Ty pqAtomicSig)}
    {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B)
    (cE : Expr pqAtomicOps Γ C) (dE : Expr pqAtomicOps Γ D)
    (m : Comp pqAtomicOps pqSigAndDdhIface [A, B, C, D] R) (ρ : Env Γ) {y : R.denote}
    (hy : y ∈ kiTSupp w hw (runAt4 aE bE cE dE m) ρ) :
    y ∈ kiTSupp w hw m
      (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  unfold runAt4 at hy
  obtain ⟨d, hd, h1⟩ := mem_kiTSupp_bind hw _ _ ρ hy
  have hde := mem_kiTSupp_ret hw _ _ hd; subst hde
  obtain ⟨c, hc, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  have hce := mem_kiTSupp_ret hw _ _ hc
  rw [exprRename_eval cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl)] at hce
  subst hce
  obtain ⟨b, hb, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
  have hbe := mem_kiTSupp_ret hw _ _ hb
  rw [exprRename_eval bE (fun v => .succ (.succ v)) ρ
    (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl)] at hbe
  subst hbe
  obtain ⟨a, ha, hm⟩ := mem_kiTSupp_bind hw _ _ _ h3
  have hae := mem_kiTSupp_ret hw _ _ ha
  rw [exprRename_eval aE (fun v => .succ (.succ (.succ v))) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl)] at hae
  subst hae
  rwa [kiTSupp_compRename hw m _
    (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) _
    (fun v => by
      cases v with
      | zero => rfl
      | succ v => cases v with
        | zero => rfl
        | succ v => cases v with
          | zero => rfl
          | succ v => cases v with | zero => rfl | succ v => nomatch v)] at hm

theorem kiTX_roRawFallbackShadowAtomicC_le_tight (f : KeyIndKFuels) {w : ℕ} (hw64 : 64 ≤ w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (roRawFallbackShadowAtomicC gdhLift1Key f) (.cons simSh (.cons sec .nil)) ≤
      14680500 * bits f.kAvl + 300000 := by
  have hw0 : 0 < w := by omega
  unfold roRawFallbackShadowAtomicC
  have hkeyX : exprExtra (pqEMF w) (aop (.pbytesToBytes 192) .v1)
      (.cons simSh (.cons sec .nil)) = 6 := by
    dsimp only [aop, exprExtra, Expr.v1]
    rw [pqEMF_opX_pbytesToBytes]
  have hlt : 2 * bits f.kAvl * (63 * sec.length + 86) ≤ 14680500 * bits f.kAvl := by
    have h1 : 2 * (63 * sec.length + 86) ≤ 14680500 := by omega
    calc 2 * bits f.kAvl * (63 * sec.length + 86)
        = (2 * (63 * sec.length + 86)) * bits f.kAvl := by ring
      _ ≤ 14680500 * bits f.kAvl := Nat.mul_le_mul_right _ h1
  have hdiv : sec.length / w ≤ 1820 := by
    calc sec.length / w ≤ sec.length / 64 := Nat.div_le_div_left hw64 (by decide)
      _ ≤ 1820 := by omega
  refine (kiTX_bind_le hw0 _ _ _ (B₁ := 14680500 * bits f.kAvl + 260000) (B₂ := 5000)
    ((kiTX_avlSearchB192C_le hw0 f.kAvl _ _ _).trans (by
      have hkeyL : ((aop (.pbytesToBytes 192) .v1).eval (.cons simSh (.cons sec .nil))).length =
          sec.length := ofU8_length_eq sec
      rw [hkeyL, hkeyX]; simp only [avlHeightCap, exprExtra, Expr.v0, Nat.zero_add]; omega))
    fun sr _ => ?_).trans (by omega)
  rw [kiTX_caseOpt]
  change 0 + Option.elim sr.1 _ _ ≤ 5000
  rw [Nat.zero_add]
  rcases sr.1 with _ | hitV
  · dsimp only [Option.elim]
    refine (kiTX_bind_le hw0 _ _ _
      (B₁ := 4326) (B₂ := 10) (kiTX_sampleDrKey96LiftC_le hw0 _) fun dk _ => ?_).trans
      (by omega)
    refine (kiTX_bind_le hw0 _ _ _ (B₁ := 10) (B₂ := 0) ?_ fun tbl' _ => ?_).trans
      (by omega)
    · refine (kiTX_avlInsertAtPathC_le hw0 f.kAvl _ _ _ _ _).trans ?_
      dsimp only [aop, exprExtra, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get]
      rw [pqEMF_opX_pbytesToBytes]; omega
    · refine (kiTX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_ fun _ _ => by
        rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]).trans (by omega)
      rw [kiTX_runAt3, kiTX_ret,
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr rawMissRespSimE)
          (exprOpsB_mapExpr_of_legacyNoOpB rawMissRespSimE rfl) _]
  · dsimp only [Option.elim]
    refine (kiTX_bind_le hw0 _ _ _
      (B₁ := 0) (B₂ := 0) ?_ fun _ _ => by
        rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]).trans (by omega)
    rw [kiTX_runAt3, kiTX_ret,
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr roHitRespSimE)
        (exprOpsB_mapExpr_of_legacyNoOpB roHitRespSimE rfl) _]

theorem kiTX_roRawFallbackShadowAtomicC_le (f : KeyIndKFuels) {w : ℕ} (hw64 : 64 ≤ w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (roRawFallbackShadowAtomicC gdhLift1Key f) (.cons simSh (.cons sec .nil)) ≤
      14680500 * bits f.kAvl + 9120000 :=
  (kiTX_roRawFallbackShadowAtomicC_le_tight f hw64 simSh sec hsec).trans (by omega)

theorem mem_kiTSupp_roRawFallbackShadowAtomicC_log (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roRawFallbackShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 ∧
      (KiLogShort (projVal simTy simSh.1) → sec.length ≤ 116508 →
        KiLogShort (projVal simTy out.2.1)) := by
  unfold roRawFallbackShadowAtomicC at hy
  obtain ⟨sr, hsr, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have hval := avlSearchB192C_preserves_val hw f.kAvl DrKeyShort
    (.snd (.snd (.snd (.snd .v0)))) (aop (.pbytesToBytes 192) .v1)
    (.cons simSh (.cons (t := PB 192) sec .nil)) hsh.2.2 hsr
  rw [mem_kiTSupp_caseOpt_iff hw] at h1
  change sr.1.elim _ _ at h1
  rcases hsr1 : sr.1 with _ | hitV
  · rw [hsr1] at h1
    dsimp only [Option.elim] at h1
    obtain ⟨dk, hdk, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
    obtain ⟨l1, l2, l3⟩ := mem_kiTSupp_sampleDrKey96LiftC_len hw _ hdk
    have hdkS : DrKeyShort dk := ⟨l1.le, l2.le, l3.le⟩
    obtain ⟨tbl', htbl', h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
    have htblS := avlInsertAtPathC_preserves_val hw f.kAvl DrKeyShort
      (.snd (.snd (.snd (.snd .v2)))) (.snd .v1) (aop (.pbytesToBytes 192) .v3) .v0
      (.cons dk (.cons sr (.cons simSh (.cons (t := PB 192) sec .nil)))) hsh.2.2 hdkS htbl'
    obtain ⟨mr, hmr, h4⟩ := mem_kiTSupp_bind hw _ _ _ h3
    have er := mem_kiTSupp_ret hw _ _ h4
    change out = (mr.1, (mr.2, (simSh.2.1, (simSh.2.2.1, (simSh.2.2.2.1, tbl'))))) at er
    have hrm3 := mem_kiTSupp_runAt3 hw .v1 (.fst .v3) (.var (.succ (.succ (.succ (.succ .zero)))))
      (.ret (mapExpr rawMissRespSimE))
      (.cons tbl' (.cons dk (.cons sr (.cons simSh (.cons (t := PB 192) sec .nil))))) hmr
    have emr := mem_kiTSupp_ret hw _ _ hrm3
    change mr = (mapExpr rawMissRespSimE).eval (.cons dk (.cons simSh.1 (.cons sec .nil))) at emr
    have hemb : (.cons dk (.cons simSh.1 (.cons sec .nil)) :
        Env [embedTy drKeyTy, embedTy simTy, embedTy (B 192)]) =
        embedEnv (.cons (projVal drKeyTy dk) (.cons (projVal simTy simSh.1) (.cons sec .nil))) := by
      simp only [embedEnv, embedVal_projVal]; rfl
    rw [hemb, mapExpr_eval] at emr
    subst er; subst emr
    refine ⟨keyIndRespShort_embedVal hdkS, ?_, ⟨hsh.1, hsh.2.1, htblS⟩, ?_⟩
    · rw [embedVal_prod_snd, projVal_embedVal]
      exact ⟨hsm.1, hsm.2.1, hsm.2.2⟩
    · intro hlog hsec
      rw [embedVal_prod_snd, projVal_embedVal]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · exact hsec
      · exact hlog s hm
  · rw [hsr1] at h1
    dsimp only [Option.elim] at h1
    have hhitS : DrKeyShort hitV := hval hitV hsr1
    obtain ⟨hr0, hhr0, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
    have er := mem_kiTSupp_ret hw _ _ h2
    change out = (hr0.1, (hr0.2, simSh.2)) at er
    have hrh3 := mem_kiTSupp_runAt3 hw .v0 (.fst .v2) .v3 (.ret (mapExpr roHitRespSimE))
      (.cons hitV (.cons sr (.cons simSh (.cons (t := PB 192) sec .nil)))) hhr0
    have ehr := mem_kiTSupp_ret hw _ _ hrh3
    change hr0 = (mapExpr roHitRespSimE).eval (.cons hitV (.cons simSh.1 (.cons sec .nil))) at ehr
    have hemb : (.cons hitV (.cons simSh.1 (.cons sec .nil)) :
        Env [embedTy drKeyTy, embedTy simTy, embedTy (B 192)]) =
        embedEnv (.cons (projVal drKeyTy hitV) (.cons (projVal simTy simSh.1) (.cons sec .nil))) := by
      simp only [embedEnv, embedVal_projVal]; rfl
    rw [hemb, mapExpr_eval] at ehr
    subst er; subst ehr
    refine ⟨keyIndRespShort_embedVal hhitS, ?_, hsh, ?_⟩
    · rw [embedVal_prod_snd, projVal_embedVal]
      exact ⟨hsm.1, hsm.2.1, hsm.2.2⟩
    · intro hlog hsec
      rw [embedVal_prod_snd, projVal_embedVal]
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · exact hsec
      · exact hlog s hm

theorem mem_kiTSupp_roRawFallbackShadowAtomicC (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roRawFallbackShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 :=
  let h := mem_kiTSupp_roRawFallbackShadowAtomicC_log f hw simSh sec hsm hsh hy
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem kiTX_roParsedPostPosShadowAtomicC_le_gen (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (pack : (embedTy roPosPackTy).denote) (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hpack : RoPosPackShort (projVal roPosPackTy pack))
    (hsh : KiShadowShort simSh.2) (L : ℕ) (hsec : sec.length ≤ L) :
    kiTX w (by omega) (roParsedPostPosShadowAtomicC gdhLift1Key f)
      (.cons pack (.cons simSh (.cons sec .nil))) ≤
      2 * (63 * L + 86) * bits f.kAvl + 929000 * f.kOn + (139 * (L / 64) + 6000) := by
  have hw0 : 0 < w := by omega
  unfold roParsedPostPosShadowAtomicC
  have hkeyX : exprExtra (pqEMF w) (aop (.pbytesToBytes 192) .v2)
      (.cons pack (.cons simSh (.cons sec .nil))) = 6 := by
    dsimp only [aop, exprExtra, Expr.v2]
    rw [pqEMF_opX_pbytesToBytes]
  have hlt : 2 * bits f.kAvl * (63 * sec.length + 86) ≤ 2 * (63 * L + 86) * bits f.kAvl := by
    have h1 : 2 * (63 * sec.length + 86) ≤ 2 * (63 * L + 86) := by omega
    calc 2 * bits f.kAvl * (63 * sec.length + 86)
        = (2 * (63 * sec.length + 86)) * bits f.kAvl := by ring
      _ ≤ 2 * (63 * L + 86) * bits f.kAvl := Nat.mul_le_mul_right _ h1
  have hdiv : sec.length / w ≤ L / 64 :=
    (Nat.div_le_div_right hsec).trans (Nat.div_le_div_left hw64 (by decide))
  refine (kiTX_bind_le hw0 _ _ _
    (B₁ := 2 * (63 * L + 86) * bits f.kAvl + 139 * (L / 64) + 1000) (B₂ := 929000 * f.kOn + 5000)
    ((kiTX_avlSearchB192C_le hw0 f.kAvl _ _ _).trans (by
      have hkeyL : ((aop (.pbytesToBytes 192) .v2).eval
          (.cons pack (.cons simSh (.cons sec .nil)))).length =
          sec.length := ofU8_length_eq sec
      rw [hkeyL, hkeyX]; simp only [avlHeightCap, exprExtra, Expr.v1, Nat.zero_add]; omega))
    fun sr _ => ?_).trans (by omega)
  refine (kiTX_bind_le hw0 _ _ _ (B₁ := 929000 * f.kOn) (B₂ := 5000) ?_
    fun scanRes _ => ?_).trans (by omega)
  · rw [kiTX_runAt3]
    have hm0 : exprExtra (pqEMF w)
        (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
        (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))) = 0 := by
      rcases sr with ⟨_ | _, _⟩ <;> rfl
    let minIdx : ℕ := (Expr.caseOpt (O := pqAtomicOps) (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))).eval
      (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))
    have hemb : (.cons minIdx (.cons pack (.cons simSh.2.1 .nil)) :
        Env [.nat, embedTy roPosPackTy, embedTy (.list seqFgEntryTy)]) =
        embedEnv (.cons (t := .nat) minIdx
          (.cons (projVal roPosPackTy pack) (.cons (projVal (.list seqFgEntryTy) simSh.2.1) .nil))) := by
      simp only [embedEnv, embedVal_projVal]; rfl
    change exprExtra (pqEMF w) _ _ + 0 + 0 +
      kiTX w hw0 (mapComp tlSigDdhKeyInd (liftGdhComp (fgSessScanPackC f.kOn)))
        (.cons minIdx (.cons pack (.cons simSh.2.1 .nil))) ≤ 929000 * f.kOn
    rw [hm0, hemb, kiTX_liftGdh_eq_kiGX]
    simp only [Nat.add_zero, Nat.zero_add]
    exact kiGX_fgSessScanPackC_le f.kOn hw64 hw192 minIdx
      (projVal roPosPackTy pack) (projVal (.list seqFgEntryTy) simSh.2.1) hpack hsh.1
  · rw [kiTX_caseOpt]
    change 0 + Option.elim scanRes _ _ ≤ 5000
    rw [Nat.zero_add]
    rcases scanRes with _ | seHit
    · dsimp only [Option.elim]
      rw [kiTX_caseOpt]
      change 0 + Option.elim sr.1 _ _ ≤ 5000
      rw [Nat.zero_add]
      rcases sr.1 with _ | avlHit
      · dsimp only [Option.elim]
        refine (kiTX_bind_le hw0 _ _ _ (B₁ := 4326) (B₂ := 10)
          (kiTX_sampleDrKey96LiftC_le hw0 _) fun dk _ => ?_).trans (by omega)
        refine (kiTX_bind_le hw0 _ _ _ (B₁ := 10) (B₂ := 0) ?_ fun tbl' _ => ?_).trans
          (by omega)
        · refine (kiTX_avlInsertAtPathC_le hw0 f.kAvl _ _ _ _ _).trans ?_
          dsimp only [aop, exprExtra, Expr.eval, Expr.v0, Expr.v2, Env.get]
          rw [pqEMF_opX_pbytesToBytes]; omega
        · refine (kiTX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_ fun _ _ => by
            rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]).trans (by omega)
          rw [kiTX_runAt4, kiTX_ret,
            exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
            exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
            exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
            exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
            exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr parsedMissRespSimE)
              (exprOpsB_mapExpr_of_legacyNoOpB parsedMissRespSimE rfl) _]
      · dsimp only [Option.elim]
        refine (kiTX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_ fun _ _ => by
          rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]).trans (by omega)
        rw [kiTX_runAt3, kiTX_ret,
          exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
          exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
          exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
          exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr roHitRespSimE)
            (exprOpsB_mapExpr_of_legacyNoOpB roHitRespSimE rfl) _]
    · dsimp only [Option.elim]
      refine (kiTX_bind_le hw0 _ _ _ (B₁ := 0) (B₂ := 0) ?_
        fun _ _ => by
          rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]).trans (by omega)
      rw [kiTX_runAt3, kiTX_ret,
        exprExtra_eq_zero_of_noOp (pqEMF w)
          (exprRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1
            (mapExpr seqFgEntryDkE)) rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl _,
        exprExtra_eq_zero_of_noOp (pqEMF w) (mapExpr roHitRespSimE)
          (exprOpsB_mapExpr_of_legacyNoOpB roHitRespSimE rfl) _]

theorem kiTX_roParsedPostPosShadowAtomicC_le (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (pack : (embedTy roPosPackTy).denote) (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hpack : RoPosPackShort (projVal roPosPackTy pack))
    (hsh : KiShadowShort simSh.2) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (roParsedPostPosShadowAtomicC gdhLift1Key f)
      (.cons pack (.cons simSh (.cons sec .nil))) ≤
      14680500 * bits f.kAvl + 929000 * f.kOn + 9120000 :=
  (kiTX_roParsedPostPosShadowAtomicC_le_gen f hw64 hw192 pack simSh sec hpack hsh 116508 hsec).trans
    (by omega)

private theorem roHitRespSimE_post {simSh : simShadowAtomicTy.denote} {sec : Bytes}
    {dk : (embedTy drKeyTy).denote}
    (hdk : DrKeyShort (projVal drKeyTy dk))
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hout : out = (((mapExpr roHitRespSimE).eval (.cons dk (.cons simSh.1 (.cons sec .nil)))).1,
      (((mapExpr roHitRespSimE).eval (.cons dk (.cons simSh.1 (.cons sec .nil)))).2, simSh.2))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 ∧
      (KiLogShort (projVal simTy simSh.1) → sec.length ≤ 116508 → KiLogShort (projVal simTy out.2.1)) := by
  have hemb3 : (.cons dk (.cons simSh.1 (.cons sec .nil)) :
      Env [embedTy drKeyTy, embedTy simTy, embedTy (B 192)]) =
      embedEnv (.cons (projVal drKeyTy dk) (.cons (projVal simTy simSh.1) (.cons sec .nil))) := by
    simp only [embedEnv, embedVal_projVal]; rfl
  rw [hemb3, mapExpr_eval] at hout; subst hout
  refine ⟨keyIndRespShort_embedVal hdk, by rw [embedVal_prod_snd, projVal_embedVal]; exact hsm, hsh, ?_⟩
  intro hlog hsec; rw [embedVal_prod_snd, projVal_embedVal]; intro s hs
  rcases List.mem_cons.mp hs with rfl | hm; exact hsec; exact hlog s hm

theorem mem_kiTSupp_roParsedPostPosShadowAtomicC_log (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (pack : (embedTy roPosPackTy).denote) (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hpack : RoPosPackShort (projVal roPosPackTy pack))
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedPostPosShadowAtomicC gdhLift1Key f)
      (.cons pack (.cons simSh (.cons sec .nil)))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 ∧
      (KiLogShort (projVal simTy simSh.1) → sec.length ≤ 116508 →
        KiLogShort (projVal simTy out.2.1)) := by
  unfold roParsedPostPosShadowAtomicC at hy
  obtain ⟨sr, hsr, h1⟩ := mem_kiTSupp_bind hw _ _ _ hy
  have hval := avlSearchB192C_preserves_val hw f.kAvl
    (fun v : fgRoValAtomicTy.denote => DrKeyShort v.1)
    (.fst (.snd (.snd (.snd .v1)))) (aop (.pbytesToBytes 192) .v2)
    (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))) hsh.2.1 hsr
  obtain ⟨scanRes, hscan, h2⟩ := mem_kiTSupp_bind hw _ _ _ h1
  let minIdx : ℕ := (Expr.caseOpt (O := pqAtomicOps) (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))).eval
    (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))
  have hscan3 := mem_kiTSupp_runAt3 hw
    (.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))) .v1 (.fst (.snd .v2))
    (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn))
    (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))) hscan
  change scanRes ∈ kiTSupp w hw (mapComp tlSigDdhKeyInd (liftGdhComp (fgSessScanPackC f.kOn)))
    (.cons minIdx (.cons pack (.cons simSh.2.1 .nil))) at hscan3
  have hembS : (.cons minIdx (.cons pack (.cons simSh.2.1 .nil)) :
      Env [.nat, embedTy roPosPackTy, embedTy (.list seqFgEntryTy)]) =
      embedEnv (.cons (t := .nat) minIdx
        (.cons (projVal roPosPackTy pack) (.cons (projVal (.list seqFgEntryTy) simSh.2.1) .nil))) := by
    simp only [embedEnv, embedVal_projVal]; rfl
  rw [hembS] at hscan3
  have hscanS := mem_kiGSupp_fgSessScanPackC f.kOn hw minIdx _ _ hsh.1
    (projVal_mem_kiGSupp hw (fgSessScanPackC f.kOn) _ hscan3)
  rw [mem_kiTSupp_caseOpt_iff hw] at h2; change scanRes.elim _ _ at h2
  rcases hsc : scanRes with _ | seHit
  · rw [hsc] at h2; dsimp only [Option.elim] at h2
    rw [mem_kiTSupp_caseOpt_iff hw] at h2; change sr.1.elim _ _ at h2
    rcases hsr1 : sr.1 with _ | avlHit
    · rw [hsr1] at h2; dsimp only [Option.elim] at h2
      obtain ⟨dk, hdk, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
      obtain ⟨l1, l2, l3⟩ := mem_kiTSupp_sampleDrKey96LiftC_len hw _ hdk
      have hdkS : DrKeyShort dk := ⟨l1.le, l2.le, l3.le⟩
      obtain ⟨tbl', htbl', h4⟩ := mem_kiTSupp_bind hw _ _ _ h3
      have htblS := avlInsertAtPathC_preserves_val hw f.kAvl
        (fun v : fgRoValAtomicTy.denote => DrKeyShort v.1)
        (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero))))))))) (.snd .v2)
        (aop (.pbytesToBytes 192) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.pair .v0 (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
        (.cons dk (.cons (t := embedTy (.opt seqFgEntryTy)) none
          (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))))
        hsh.2.1 hdkS htbl'
      obtain ⟨mr, hmr, h5⟩ := mem_kiTSupp_bind hw _ _ _ h4
      have er := mem_kiTSupp_ret hw _ _ h5
      change out = (mr.1, (mr.2, (simSh.2.1, (simSh.2.2.1 + 1, (tbl', simSh.2.2.2.2))))) at er
      have emr := mem_kiTSupp_ret hw _ _ (mem_kiTSupp_runAt4 hw .v1
        (.var (.succ (.succ (.succ (.succ .zero)))))
        (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
        (.ret (mapExpr parsedMissRespSimE))
        (.cons tbl' (.cons dk (.cons (t := embedTy (.opt seqFgEntryTy)) none
          (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))))))) hmr)
      change mr = (mapExpr parsedMissRespSimE).eval (.cons dk (.cons pack (.cons simSh.1 (.cons sec .nil)))) at emr
      have hemb4 : (.cons dk (.cons pack (.cons simSh.1 (.cons sec .nil))) :
          Env [embedTy drKeyTy, embedTy roPosPackTy, embedTy simTy, embedTy (B 192)]) =
          embedEnv (.cons (projVal drKeyTy dk)
            (.cons (projVal roPosPackTy pack) (.cons (projVal simTy simSh.1) (.cons sec .nil)))) := by
        simp only [embedEnv, embedVal_projVal]; rfl
      rw [hemb4, mapExpr_eval] at emr; subst er; subst emr
      refine ⟨keyIndRespShort_embedVal hdkS, ?_, ⟨hsh.1, htblS, hsh.2.2⟩, ?_⟩
      · rw [embedVal_prod_snd, projVal_embedVal]
        refine ⟨hsm.1, fun e' he' => ?_, hsm.2.2⟩
        rcases List.mem_cons.mp he' with rfl | hm
        · exact ⟨hpack.1, hpack.2.1, hpack.2.2.1, hpack.2.2.2.1, hpack.2.2.2.2, hdkS⟩
        · exact hsm.2.1 e' hm
      · intro hlog hsec; rw [embedVal_prod_snd, projVal_embedVal]; intro s hs
        rcases List.mem_cons.mp hs with rfl | hm; exact hsec; exact hlog s hm
    · rw [hsr1] at h2; dsimp only [Option.elim] at h2
      obtain ⟨hr0, hhr0, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
      have er := mem_kiTSupp_ret hw _ _ h3
      have ehr := mem_kiTSupp_ret hw _ _ (mem_kiTSupp_runAt3 hw (.fst .v0)
        (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
        (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
        (.ret (mapExpr roHitRespSimE))
        (.cons avlHit (.cons (t := embedTy (.opt seqFgEntryTy)) none
          (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))))) hhr0)
      exact roHitRespSimE_post (hval avlHit hsr1) hsm hsh (er.trans (by rw [ehr]; rfl))
  · rw [hsc] at h2; dsimp only [Option.elim] at h2
    have hdkHit : DrKeyShort (projVal seqFgEntryTy seHit).2.2.2.2.2.2 :=
      (hscanS _ (by rw [hsc]; rfl)).2.2.2.2.2
    obtain ⟨hr0, hhr0, h3⟩ := mem_kiTSupp_bind hw _ _ _ h2
    have er := mem_kiTSupp_ret hw _ _ h3
    have ehr := mem_kiTSupp_ret hw _ _ (mem_kiTSupp_runAt3 hw
      (exprRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1
        (mapExpr seqFgEntryDkE))
      (.fst (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
      (.ret (mapExpr roHitRespSimE))
      (.cons seHit (.cons (t := embedTy (.opt seqFgEntryTy)) (some seHit)
        (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))))) hhr0)
    have hdk_eq :
        (exprRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.ren1
          (mapExpr seqFgEntryDkE)).eval
        (.cons seHit (.cons (t := embedTy (.opt seqFgEntryTy)) (some seHit)
          (.cons sr (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil)))))) =
        (projVal seqFgEntryTy seHit).2.2.2.2.2.2 := by
      rw [exprRename_eval _ _ (.cons seHit .nil) _ (fun v => by cases v with | zero => rfl | succ v => nomatch v),
        show (.cons seHit .nil : Env [embedTy seqFgEntryTy]) = embedEnv (.cons (projVal seqFgEntryTy seHit) .nil) by
          simp only [embedEnv, embedVal_projVal], mapExpr_eval]; rfl
    exact roHitRespSimE_post hdkHit hsm hsh (er.trans (by rw [ehr, hdk_eq]; rfl))

theorem mem_kiTSupp_roParsedPostPosShadowAtomicC (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (pack : (embedTy roPosPackTy).denote) (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hpack : RoPosPackShort (projVal roPosPackTy pack))
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedPostPosShadowAtomicC gdhLift1Key f)
      (.cons pack (.cons simSh (.cons sec .nil)))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 :=
  let h := mem_kiTSupp_roParsedPostPosShadowAtomicC_log f hw pack simSh sec hpack hsm hsh hy
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem kiTX_roParsedShadowAtomicC_le_tight (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsh : KiShadowShort simSh.2) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (roParsedShadowAtomicC gdhLift1Key f) (.cons simSh (.cons sec .nil)) ≤
      14680500 * bits f.kAvl + 929000 * f.kOn + 25000000 := by
  have hw0 : 0 < w := by omega
  unfold roParsedShadowAtomicC
  let ρs : Env [B 192] := .cons sec .nil
  have hpre : exprExtra (pqEMF w) (exprRename wkSndVar (mapExpr roNotPrefixE))
      (.cons simSh (.cons sec .nil)) ≤ 4525000 := by
    rw [exprExtra_exprRename (pqEMF w) (mapExpr roNotPrefixE) wkSndVar
      (embedEnv ρs) (.cons simSh (.cons sec .nil))
      (fun v => by cases v with | zero => rfl | succ v => nomatch v),
      exprExtra_mapExpr_eq_kiEX]
    unfold roNotPrefixE
    rw [kiEX_not]
    refine (kiEX_eqB_le_of_right32 hw64 _ _ _ (by
      change F_X25519.length ≤ 32; decide)).trans ?_
    rw [kiEX_takeKB]
    have hl := kiEX_litB_32_32 hw64 F_X25519 (by decide) ρs
    change (kiEX w (v .zero) ρs + (38 * sec.length + 66)) +
      kiEX w (litB 32 F_X25519) ρs + 139 ≤ 4525000
    rw [kiEX_v]
    omega
  have hlen : ∀ k : ℕ, exprExtra (pqEMF w) (exprRename wkSndVar (mapExpr (roLenEqE k)))
      (.cons simSh (.cons sec .nil)) = 13 := fun k => by
    rw [exprExtra_exprRename (pqEMF w) (mapExpr (roLenEqE k)) wkSndVar
      (embedEnv ρs) (.cons simSh (.cons sec .nil))
      (fun v => by cases v with | zero => rfl | succ v => nomatch v),
      exprExtra_mapExpr_eq_kiEX]
    unfold roLenEqE; rw [kiEX_natEq, kiEX_lenB, kiEX_v, kiEX_nat]
  have hprePost : ∀ (preC : Comp pqxdhOps pqGapDhIface [B 192] roPosPackTy) (Bpre : ℕ),
      kiGX w hw0 preC ρs ≤ Bpre →
      (∀ p ∈ kiGSupp w hw0 preC ρs, RoPosPackShort p) → sec.length ≤ 192 →
      kiTX w hw0 (.bind (runAt1 .v1 (liftGdhAtomic gdhLift1Key preC))
          (runAt3 .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f)))
        (.cons simSh (.cons sec .nil)) ≤
        Bpre + (2 * (63 * 192 + 86) * bits f.kAvl + 929000 * f.kOn + (139 * (192 / 64) + 6000)) :=
    fun preC Bpre hB hP hL => kiTX_bind_le hw0 _ _ _ (B₁ := Bpre)
      (B₂ := 2 * (63 * 192 + 86) * bits f.kAvl + 929000 * f.kOn + (139 * (192 / 64) + 6000))
      (by rw [kiTX_runAt1]; dsimp only [exprExtra, Expr.v1, Expr.eval, Env.get]; rw [Nat.zero_add]
          exact (kiTX_liftGdh_eq_kiGX hw0 preC ρs).symm ▸ hB)
      fun pack hpack => by
        have hp := hP _ (projVal_mem_kiGSupp hw0 preC ρs
          (mem_kiTSupp_runAt1 hw0 .v1 (liftGdhAtomic gdhLift1Key preC) (.cons simSh (.cons (t := PB 192) sec .nil)) hpack))
        rw [kiTX_runAt3]; simp only [exprExtra, Expr.v0, Expr.v1, Expr.v2, Nat.zero_add]
        exact kiTX_roParsedPostPosShadowAtomicC_le_gen f hw64 hw192 pack simSh sec hp hsh 192 hL
  have hlenEq : ∀ k, (exprRename wkSndVar (mapExpr (roLenEqE k))).eval (.cons simSh (.cons sec .nil)) = true →
      sec.length = k := fun k hk => by
    rw [exprRename_eval (mapExpr (roLenEqE k)) wkSndVar (embedEnv ρs) (.cons simSh (.cons sec .nil))
      (fun v => by cases v with | zero => rfl | succ v => nomatch v), mapExpr_eval] at hk
    exact beq_iff_eq.mp hk
  rw [kiTX_ite]
  split_ifs with hp
  · exact (Nat.add_le_add hpre (kiTX_roRawFallbackShadowAtomicC_le_tight f hw64 simSh sec hsec)).trans (by omega)
  · rw [kiTX_ite, hlen 160]
    split_ifs with hl160
    · have h160 := hlenEq 160 hl160
      have hb := hprePost (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero) 12000000
        (kiGX_roParsedPrePos160C_le hw0 hw192 sec (by omega)) (fun _ => mem_kiGSupp_roParsedPrePos160C hw0 sec) (by omega)
      omega
    · rw [kiTX_ite, hlen 192]
      split_ifs with hl192
      · have h192 := hlenEq 192 hl192
        have hb := hprePost (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero) 15000000
          (kiGX_roParsedPrePos192C_le hw0 hw192 sec (by omega)) (fun _ => mem_kiGSupp_roParsedPrePos192C hw0 sec) (by omega)
        omega
      · have hr := kiTX_roRawFallbackShadowAtomicC_le_tight f hw64 simSh sec hsec; omega

theorem kiTX_roParsedShadowAtomicC_le (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsh : KiShadowShort simSh.2) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (roParsedShadowAtomicC gdhLift1Key f) (.cons simSh (.cons sec .nil)) ≤
      14680500 * bits f.kAvl + 929000 * f.kOn + 30000000 :=
  (kiTX_roParsedShadowAtomicC_le_tight f hw64 hw192 simSh sec hsh hsec).trans (by omega)

theorem mem_kiTSupp_roParsedShadowAtomicC_log (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 ∧
      (KiLogShort (projVal simTy simSh.1) → sec.length ≤ 116508 →
        KiLogShort (projVal simTy out.2.1)) := by
  let ρs : Env [B 192] := .cons sec .nil
  unfold roParsedShadowAtomicC at hy
  rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact mem_kiTSupp_roRawFallbackShadowAtomicC_log f hw simSh sec hsm hsh hy
  · rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
    · obtain ⟨pack, hpack, hpost⟩ := mem_kiTSupp_bind hw _ _ _ hy
      have hpp0 := mem_kiTSupp_runAt1 hw .v1
        (liftGdhAtomic gdhLift1Key (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero))
        (.cons simSh (.cons (t := PB 192) sec .nil)) hpack
      have hp_proj := projVal_mem_kiGSupp hw
        (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero) ρs hpp0
      have hpost3 := mem_kiTSupp_runAt3 hw .v0 .v1 .v2
        (roParsedPostPosShadowAtomicC gdhLift1Key f)
        (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))) hpost
      exact mem_kiTSupp_roParsedPostPosShadowAtomicC_log f hw pack simSh sec
        (mem_kiGSupp_roParsedPrePos160C hw sec hp_proj) hsm hsh hpost3
    · rcases mem_kiTSupp_ite' hw hy with ⟨_, hy⟩ | ⟨_, hy⟩
      · obtain ⟨pack, hpack, hpost⟩ := mem_kiTSupp_bind hw _ _ _ hy
        have hpp0 := mem_kiTSupp_runAt1 hw .v1
          (liftGdhAtomic gdhLift1Key (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero))
          (.cons simSh (.cons (t := PB 192) sec .nil)) hpack
        have hp_proj := projVal_mem_kiGSupp hw
          (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero) ρs hpp0
        have hpost3 := mem_kiTSupp_runAt3 hw .v0 .v1 .v2
          (roParsedPostPosShadowAtomicC gdhLift1Key f)
          (.cons pack (.cons simSh (.cons (t := PB 192) sec .nil))) hpost
        exact mem_kiTSupp_roParsedPostPosShadowAtomicC_log f hw pack simSh sec
          (mem_kiGSupp_roParsedPrePos192C hw sec hp_proj) hsm hsh hpost3
      · exact mem_kiTSupp_roRawFallbackShadowAtomicC_log f hw simSh sec hsm hsh hy

theorem mem_kiTSupp_roParsedShadowAtomicC (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (simSh : simShadowAtomicTy.denote) (sec : Bytes)
    (hsm : KiSimShort (projVal simTy simSh.1)) (hsh : KiShadowShort simSh.2)
    {out : (embedTy keyIndRespTy).denote × simShadowAtomicTy.denote}
    (hy : out ∈ kiTSupp w hw (roParsedShadowAtomicC gdhLift1Key f)
      (.cons simSh (.cons sec .nil))) :
    KeyIndRespShort out.1 ∧ KiSimShort (projVal simTy out.2.1) ∧ KiShadowShort out.2.2 :=
  let h := mem_kiTSupp_roParsedShadowAtomicC_log f hw simSh sec hsm hsh hy
  ⟨h.1, h.2.1, h.2.2.1⟩

/-! ### Shared `wrapBase2`, `wrapSim2`, & non-session `KeyInd` / `GapDH` arms -/

theorem kiGX_wrapBase2_le {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) (ρ : Env Δ) {B : ℕ}
    (hc : kiPX w hw c ρ ≤ B) :
    kiGX w hw (wrapBase2 pa sm c) ρ ≤ B := by
  unfold wrapBase2
  refine (kiGX_bindV_le hw _ _ _ (B₁ := B) (B₂ := 0) ?_
    fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
  rw [kiGX_gPrim]; exact hc

theorem mem_kiGSupp_wrapBase2_log {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm)))
    (hc : ∀ r ∈ kiPSupp w hw c ρ, LegacyRespShort r.1 ∧ KiBaseShort r.2)
    {out : keyIndRespTy.denote × gdhState2Ty.denote}
    (hy : out ∈ kiGSupp w hw (wrapBase2 pa sm c) ρ) :
    LegacyRespShort out.1 ∧ out.2.1 = ρ.get (Ext.wk pa) ∧ KiSimShort out.2.2 ∧
      (KiLogShort (ρ.get (Ext.wk sm)) → KiLogShort out.2.2) := by
  obtain ⟨r, hr, hret⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  have er := mem_kiGSupp_ret hw _ _ hret; subst er
  have hr' : r ∈ kiPSupp w hw c ρ := by rwa [← kiGSupp_gPrim]
  obtain ⟨hr1, hr2⟩ := hc r hr'
  exact ⟨hr1, rfl, ⟨hr2, hsm.2.1, hsm.2.2⟩, fun hlog => hlog⟩

theorem mem_kiGSupp_wrapBase2 {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps pqPrimIface Δ (.prod keyIndRespTy keyIndStateTy)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm)))
    (hc : ∀ r ∈ kiPSupp w hw c ρ, LegacyRespShort r.1 ∧ KiBaseShort r.2)
    {out : keyIndRespTy.denote × gdhState2Ty.denote}
    (hy : out ∈ kiGSupp w hw (wrapBase2 pa sm c) ρ) :
    LegacyRespShort out.1 ∧ out.2.1 = ρ.get (Ext.wk pa) ∧ KiSimShort out.2.2 :=
  let h := mem_kiGSupp_wrapBase2_log hw pa sm c ρ hsm hc hy
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem kiGX_wrapSim2_le {w : ℕ} (hw : 0 < w)
    {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (ρ : Env Δ) {B : ℕ}
    (hc : kiGX w hw c ρ ≤ B) :
    kiGX w hw (wrapSim2 pa c) ρ ≤ B := by
  unfold wrapSim2
  exact (kiGX_bindV_le hw _ _ _ (B₁ := B) (B₂ := 0) hc
    fun _ _ => by rw [kiGX_ret]; rfl).trans (by omega)

theorem mem_kiGSupp_wrapSim2_gen {w : ℕ} (hw : 0 < w)
    {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (ρ : Env Δ)
    (P : simTy.denote → Prop)
    (hc : ∀ r ∈ kiGSupp w hw c ρ, LegacyRespShort r.1 ∧ P r.2)
    {out : keyIndRespTy.denote × gdhState2Ty.denote}
    (hy : out ∈ kiGSupp w hw (wrapSim2 pa c) ρ) :
    LegacyRespShort out.1 ∧ out.2.1 = ρ.get (Ext.wk pa) ∧ P out.2.2 := by
  obtain ⟨r, hr, hret⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  have er := mem_kiGSupp_ret hw _ _ hret; subst er
  obtain ⟨hr1, hr2⟩ := hc r hr
  exact ⟨hr1, rfl, hr2⟩

theorem mem_kiGSupp_wrapSim2 {w : ℕ} (hw : 0 < w)
    {Γ₁ Δ : List (Ty pqSig)} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps pqGapDhIface Δ (.prod keyIndRespTy simTy)) (ρ : Env Δ)
    (hc : ∀ r ∈ kiGSupp w hw c ρ, LegacyRespShort r.1 ∧ KiSimShort r.2)
    {out : keyIndRespTy.denote × gdhState2Ty.denote}
    (hy : out ∈ kiGSupp w hw (wrapSim2 pa c) ρ) :
    LegacyRespShort out.1 ∧ out.2.1 = ρ.get (Ext.wk pa) ∧ KiSimShort out.2.2 :=
  mem_kiGSupp_wrapSim2_gen hw pa c ρ KiSimShort hc hy

theorem kiPX_corruptB_le (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) (ρ : Env Δ) :
    kiPX w hw (corruptB K st u) ρ ≤ 0 := by
  unfold corruptB
  rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
  rcases (eFind K (stPrin (v st)) _).eval ρ with _ | e
  · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
  · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem mem_kiPSupp_corruptB (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {out : keyIndRespTy.denote × keyIndStateTy.denote}
    (hy : out ∈ kiPSupp w hw (corruptB K st u) ρ) :
    LegacyRespShort out.1 ∧ KiBaseShort out.2 := by
  unfold corruptB at hy
  rcases mem_kiPSupp_caseOptV hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨e, he, hr⟩
  · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
    exact ⟨trivial, hb⟩
  · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
    have hmem := mem_of_eFind_eq_some K _ _ ρ he
    have hpe := hb.1 e hmem
    refine ⟨⟨hpe.1, hpe.2.2.1⟩, ?_, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_eMap_eval K _ _ (.cons e ρ) hp
    have hx' := hb.1 x hx
    dsimp only [Expr.eval]
    split_ifs <;> exact hx'

theorem kiPX_testB_le (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT) (ρ : Env Δ) :
    kiPX w hw (testB K st sid) ρ ≤ 0 := by
  unfold testB
  rw [kiPX_ite, kiEX_eq_zero_of_noOp w _ rfl]
  split_ifs
  · rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
  · rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
    rcases (eFind K (stSess (v st)) _).eval ρ with _ | e
    · rw [Option.elim, kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
      rcases (eFind K (stResps (v st)) _).eval ρ with _ | r
      · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
      · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
    · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem mem_kiPSupp_testB (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {out : keyIndRespTy.denote × keyIndStateTy.denote}
    (hy : out ∈ kiPSupp w hw (testB K st sid) ρ) :
    LegacyRespShort out.1 ∧ KiBaseShort out.2 := by
  unfold testB at hy
  rcases mem_kiPSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
  · rcases mem_kiPSupp_caseOptV hw _ _ _ ρ h1 with ⟨_, h2⟩ | ⟨e, he, hr⟩
    · rcases mem_kiPSupp_caseOptV hw _ _ _ ρ h2 with ⟨_, hr⟩ | ⟨r, hrf, hr⟩
      · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
      · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
        have hre := hb.2.2.2.2 r (mem_of_eFind_eq_some K _ _ ρ hrf)
        refine ⟨?_, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ?_⟩
        · change DrKeyShort (if (ρ.get (Ext.wk st)).1 then r.2.2.2.2.2.2.2.1 else r.2.2.2.2.2.2.2.2.1)
          split_ifs
          · exact hre.2.2.2.2.2.1
          · exact hre.2.2.2.2.2.2
        · intro y' hy'
          obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval K _ _ (.cons r ρ) hy'
          have hyS := hb.2.2.2.2 y hy0
          dsimp only [Expr.eval]; split_ifs <;> exact hyS
    · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
      have hse := hb.2.2.2.1 e (mem_of_eFind_eq_some K _ _ ρ he)
      refine ⟨?_, hb.1, hb.2.1, hb.2.2.1, ?_, hb.2.2.2.2⟩
      · change DrKeyShort (if (ρ.get (Ext.wk st)).1 then e.2.2.2.2.2.2.2.2.2.2.2.1 else e.2.2.2.2.2.2.2.2.2.2.2.2.1)
        split_ifs
        · exact hse.2.2.2.2.2.1
        · exact hse.2.2.2.2.2.2.1
      · intro y' hy'
        obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval K _ _ (.cons e ρ) hy'
        have hyS := hb.2.2.2.1 y hy0
        dsimp only [Expr.eval]; split_ifs <;> exact hyS

theorem kiPX_revealB_le (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT) (ρ : Env Δ) :
    kiPX w hw (revealB K st sid) ρ ≤ 0 := by
  unfold revealB
  rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
  rcases (eFind K (stSess (v st)) _).eval ρ with _ | e
  · rw [Option.elim, kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
    rcases (eFind K (stResps (v st)) _).eval ρ with _ | r
    · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
    · rw [Option.elim, kiPX_ite, kiEX_eq_zero_of_noOp w _ rfl]
      split_ifs <;> rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
  · rw [Option.elim, kiPX_ite, kiEX_eq_zero_of_noOp w _ rfl]
    split_ifs <;> rw [kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem mem_kiPSupp_revealB (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ _root_.SignalPqxdh.LegacyCosted.sidT) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {out : keyIndRespTy.denote × keyIndStateTy.denote}
    (hy : out ∈ kiPSupp w hw (revealB K st sid) ρ) :
    LegacyRespShort out.1 ∧ KiBaseShort out.2 := by
  unfold revealB at hy
  rcases mem_kiPSupp_caseOptV hw _ _ _ ρ hy with ⟨_, h1⟩ | ⟨e, he, h1⟩
  · rcases mem_kiPSupp_caseOptV hw _ _ _ ρ h1 with ⟨_, hr⟩ | ⟨r, hrf, h2⟩
    · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
    · rcases mem_kiPSupp_ite hw _ _ _ (.cons r ρ) h2 with ⟨_, hr⟩ | ⟨_, hr⟩
      · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
      · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
        have hre := hb.2.2.2.2 r (mem_of_eFind_eq_some K _ _ ρ hrf)
        refine ⟨hre.2.2.2.2.2.1, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ?_⟩
        intro y' hy'
        obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval K _ _ (.cons r ρ) hy'
        have hyS := hb.2.2.2.2 y hy0
        dsimp only [Expr.eval]; split_ifs <;> exact hyS
  · rcases mem_kiPSupp_ite hw _ _ _ (.cons e ρ) h1 with ⟨_, hr⟩ | ⟨_, hr⟩
    · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
    · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
      have hse := hb.2.2.2.1 e (mem_of_eFind_eq_some K _ _ ρ he)
      refine ⟨hse.2.2.2.2.2.1, hb.1, hb.2.1, hb.2.2.1, ?_, hb.2.2.2.2⟩
      intro y' hy'
      obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval K _ _ (.cons e ρ) hy'
      have hyS := hb.2.2.2.1 y hy0
      dsimp only [Expr.eval]; split_ifs <;> exact hyS

theorem kiPX_revealSpkB_le (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) (ρ : Env Δ) :
    kiPX w hw (revealSpkB K st x) ρ ≤ 0 := by
  unfold revealSpkB
  rw [kiPX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
  rcases (eFind K (stSpks (v st)) _).eval ρ with _ | bE
  · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]
  · rw [Option.elim, kiPX_ret, kiEX_eq_zero_of_noOp w _ rfl]

theorem mem_kiPSupp_revealSpkB (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)))
    {out : keyIndRespTy.denote × keyIndStateTy.denote}
    (hy : out ∈ kiPSupp w hw (revealSpkB K st x) ρ) :
    LegacyRespShort out.1 ∧ KiBaseShort out.2 := by
  unfold revealSpkB at hy
  rcases mem_kiPSupp_caseOptV hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨bE, hbf, hr⟩
  · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hb⟩
  · have e0 := mem_kiPSupp_ret hw _ _ hr; subst e0
    have hsb := hb.2.1 bE (mem_of_eFind_eq_some K _ _ ρ hbf)
    refine ⟨hsb.1, hb.1, ?_, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩
    intro y' hy'
    obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval K _ _ (.cons bE ρ) hy'
    have hyS := hb.2.1 y hy0
    dsimp only [Expr.eval]; split_ifs <;> exact hyS

theorem kiGX_registerGdhB_le_tight {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) (ρ : Env Δ) :
    kiGX w hw (registerGdhB sm bSt sk) ρ ≤ 40700000 := by
  unfold registerGdhB
  rw [kiGX_ite, kiEX_not, kiEX_natEq, kiEX_lenB, kiEX_v, kiEX_nat]
  split_ifs with hnot
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · have hlen : (ρ.get (Ext.wk sk)).length = 32 := by
      have ht : (natEq (lenB (v sk)) (.nat 32)).eval ρ = true := by
        cases h : (natEq (lenB (v sk)) (.nat 32)).eval ρ
        · dsimp only [Expr.eval] at hnot; rw [h] at hnot; nomatch hnot
        · rfl
      exact beq_iff_eq.mp ht
    refine (Nat.add_le_add_left (kiGX_bindV_le hw _ _ _
      (B₁ := 20300000) (B₂ := 20300000) ?_ fun pk hpk => ?_) _).trans (by omega)
    · rw [kiGX_gPrim]
      exact (kiPX_qX25519Base_32 hw hw192 (v sk) ρ (by exact hlen.le)).trans
        (by rw [kiEX_v])
    · have hpk' : pk ∈ kiPSupp w hw (qX25519Base (v sk)) ρ := by rwa [← kiGSupp_gPrim]
      have hpk_len := mem_kiPSupp_qX25519Base_len hw _ ρ hpk'
      refine (kiGX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := 0) ?_
        fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
      rw [kiGX_gPrim]
      exact (kiPX_qPow8_32 hw hw192 (.var .zero) (Env.cons (t := B 32) pk ρ) hpk_len).trans
        (by rw [kiEX_var])

theorem kiGX_registerGdhB_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) (ρ : Env Δ) :
    kiGX w hw (registerGdhB sm bSt sk) ρ ≤ 41000000 :=
  (kiGX_registerGdhB_le_tight hw hw192 sm bSt sk ρ).trans (by omega)

theorem mem_kiGSupp_registerGdhB_log {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw (registerGdhB sm bSt sk) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 ∧
      (KiLogShort (ρ.get (Ext.wk sm)) → KiLogShort out.2) := by
  unfold registerGdhB at hy
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨hnot, h1⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, fun h => h⟩
  · have hlen : (ρ.get (Ext.wk sk)).length = 32 := by
      have ht : (natEq (lenB (v sk)) (.nat 32)).eval ρ = true := by
        cases h : (natEq (lenB (v sk)) (.nat 32)).eval ρ
        · dsimp only [Expr.eval] at hnot; rw [h] at hnot; nomatch hnot
        · rfl
      exact beq_iff_eq.mp ht
    obtain ⟨pk, hpk, h2⟩ := mem_kiGSupp_bindV hw _ _ _ h1
    obtain ⟨wPk, hwPk, hr⟩ := mem_kiGSupp_bindV hw _ _ _ h2
    have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0
    have hpk' : pk ∈ kiPSupp w hw (qX25519Base (v sk)) ρ := by rwa [← kiGSupp_gPrim]
    have hwPk' : wPk ∈ kiPSupp w hw (qPow8 (.var .zero)) (Env.cons (t := B 32) pk ρ) := by
      rwa [← kiGSupp_gPrim]
    have l_pk := mem_kiPSupp_qX25519Base_len hw _ ρ hpk'
    have l_wPk := mem_kiPSupp_qPow8_len hw _ _ hwPk'
    refine ⟨l_pk, ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩, hsm.2.1, ?_⟩, fun h => h⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · change (ρ.get (Ext.wk sk)).length ≤ 32 ∧ wPk.length ≤ 32
      exact ⟨hlen.le, l_wPk⟩
    · exact hsm.2.2 p hm

theorem mem_kiGSupp_registerGdhB {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw (registerGdhB sm bSt sk) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 :=
  let h := mem_kiGSupp_registerGdhB_log hw sm bSt sk ρ hsm hb hy
  ⟨h.1, h.2.1⟩

/-- Shared `bindV (computePosC ...) k` bound + `FgPosShort` peeler for `CanonKiSigStepXCore`/`CanonKiGdhStepX`. -/
theorem kiGX_bind_computePosC_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Δ : List (Ty pqSig)} {t : Ty pqSig}
    (zE skE pk1E pk2E : Expr pqxdhOps Δ (B 32))
    (k : Var (fgPosTy :: Δ) fgPosTy → Comp pqxdhOps pqGapDhIface (fgPosTy :: Δ) t)
    (ρ : Env Δ) {B₂ B : ℕ}
    (ez : kiEX w zE ρ ≤ 50000) (esk : kiEX w skE ρ = 0) (ep1 : kiEX w pk1E ρ = 0) (ep2 : kiEX w pk2E ρ = 0)
    (hz : (zE.eval ρ).length ≤ 32) (hsk : (skE.eval ρ).length ≤ 32)
    (hp1 : (pk1E.eval ρ).length ≤ 32) (hp2 : (pk2E.eval ρ).length ≤ 32)
    (hB : 40800000 + B₂ ≤ B)
    (hk : ∀ p, FgPosShort p → kiGX w (by omega) (k .zero) (.cons p ρ) ≤ B₂) :
    kiGX w (by omega) (bindV (computePosC zE skE pk1E pk2E) k) ρ ≤ B := by
  have hw0 : 0 < w := by omega
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 40800000) (B₂ := B₂)
    ((kiGX_computePosC_le hw0 hw192 zE skE pk1E pk2E ρ hz hsk hp1 hp2).trans (by omega))
    fun p hp => hk p (mem_kiGSupp_computePosC hw0 zE skE pk1E pk2E ρ hp1 hp2 hp)).trans hB

/-- Shared `bindV (gPrim (qX25519 (.pair (litB 32 (replicate 32 0)) pkE))) k` bound peeler. -/
theorem kiGX_bind_qX25519_zero_le {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Δ : List (Ty pqSig)} {t : Ty pqSig} (pkE : Expr pqxdhOps Δ (B 32))
    (k : Var (B 32 :: Δ) (B 32) → Comp pqxdhOps pqGapDhIface (B 32 :: Δ) t)
    (ρ : Env Δ) {B₂ B : ℕ} (epk : kiEX w pkE ρ = 0) (hpk : (pkE.eval ρ).length ≤ 32)
    (hB : 20500000 + B₂ ≤ B)
    (hk : ∀ dh, dh.length ≤ 32 → kiGX w (by omega) (k .zero) (.cons dh ρ) ≤ B₂) :
    kiGX w (by omega) (bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0)) pkE))) k) ρ ≤ B := by
  have hw0 : 0 < w := by omega
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20500000) (B₂ := B₂) ?_ fun dh hdh =>
    hk dh (mem_kiPSupp_qX25519_len hw0 _ ρ ((Set.ext_iff.mp (kiGSupp_gPrim hw0 _ ρ) dh).mp hdh))).trans hB
  rw [kiGX_gPrim]
  refine (kiPX_qX25519_32 hw0 hw192 (.pair (litB 32 (List.replicate 32 0)) pkE) ρ
    (by change (List.replicate 32 (0 : UInt8)).length ≤ 32; simp) hpk).trans ?_
  rw [kiEX_pair, epk, kiEX_litB_eq]
  have := opX_litB_32_32_le hw64 (List.replicate 32 0) (by simp); omega

/-- Shared `bindV (gPrim (qX25519 (.pair skE pkE))) k` bound peeler (zero-work exprs). -/
theorem kiGX_bind_qX25519_32_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Δ : List (Ty pqSig)} {t : Ty pqSig} (skE pkE : Expr pqxdhOps Δ (B 32))
    (k : Var (B 32 :: Δ) (B 32) → Comp pqxdhOps pqGapDhIface (B 32 :: Δ) t)
    (ρ : Env Δ) {B₂ B : ℕ} (ez : kiEX w (.pair skE pkE) ρ = 0)
    (hsk : (skE.eval ρ).length ≤ 32) (hpk : (pkE.eval ρ).length ≤ 32)
    (hB : 20400000 + B₂ ≤ B)
    (hk : ∀ dh, dh.length ≤ 32 → kiGX w hw (k .zero) (.cons dh ρ) ≤ B₂) :
    kiGX w hw (bindV (gPrim (qX25519 (.pair skE pkE))) k) ρ ≤ B :=
  (kiGX_bindV_le hw _ _ _ (B₁ := 20400000) (B₂ := B₂)
    (by rw [kiGX_gPrim]; exact (kiPX_qX25519_32 hw hw192 (.pair skE pkE) ρ hsk hpk).trans (by rw [ez]))
    fun dh hdh => hk dh (mem_kiPSupp_qX25519_len hw _ ρ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ ρ) dh).mp hdh))).trans hB

/-- Shared `bindV (gPrim (qPow8 e)) k` bound peeler (zero-work expr). -/
theorem kiGX_bind_qPow8_32_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Δ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Δ (B 32))
    (k : Var (B 32 :: Δ) (B 32) → Comp pqxdhOps pqGapDhIface (B 32 :: Δ) t)
    (ρ : Env Δ) {B₂ B : ℕ} (ez : kiEX w e ρ = 0) (he : (e.eval ρ).length ≤ 32)
    (hB : 20300000 + B₂ ≤ B)
    (hk : ∀ p, p.length ≤ 32 → kiGX w hw (k .zero) (.cons p ρ) ≤ B₂) :
    kiGX w hw (bindV (gPrim (qPow8 e)) k) ρ ≤ B :=
  (kiGX_bindV_le hw _ _ _ (B₁ := 20300000) (B₂ := B₂)
    (by rw [kiGX_gPrim]; exact (kiPX_qPow8_32 hw hw192 e ρ he).trans (by rw [ez]))
    fun p hp => hk p (mem_kiPSupp_qPow8_len hw e ρ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ ρ) p).mp hp))).trans hB

/-- Shared `bindV (gPrim (qKemDecaps (.pair skE ctE))) k` bound peeler (`|sk| ≤ 3168`, `|ct| ≤ 116508`). -/
theorem kiGX_bind_qKemDecaps_le {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Δ : List (Ty pqSig)} {t : Ty pqSig} (skE : Expr pqxdhOps Δ (B 3168)) (ctE : Expr pqxdhOps Δ (B 1568))
    (k : Var (.opt (B 32) :: Δ) (.opt (B 32)) → Comp pqxdhOps pqGapDhIface (.opt (B 32) :: Δ) t)
    (ρ : Env Δ) {B₂ B : ℕ} (ez : kiEX w (.pair skE ctE) ρ = 0)
    (hsk : (skE.eval ρ).length ≤ 3168) (hct : (ctE.eval ρ).length ≤ 116508)
    (hB : 326400000 + B₂ ≤ B)
    (hk : ∀ ssOpt, (∀ ss ∈ ssOpt, ss.length ≤ 32) → kiGX w hw (k .zero) (.cons ssOpt ρ) ≤ B₂) :
    kiGX w hw (bindV (gPrim (qKemDecaps (.pair skE ctE))) k) ρ ≤ B :=
  (kiGX_bindV_le hw _ _ _ (B₁ := 326400000) (B₂ := B₂)
    (by rw [kiGX_gPrim]; refine (kiPX_qKemDecaps_lin hw hw192 _ ρ).trans ?_; rw [ez]; change 0 + 2520 * ((skE.eval ρ).length + (ctE.eval ρ).length) + 24763000 ≤ _; omega)
    fun ssOpt hss => hk ssOpt (mem_kiPSupp_qKemDecaps_len hw _ ρ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ ρ) ssOpt).mp hss))).trans hB

end SharedHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon
