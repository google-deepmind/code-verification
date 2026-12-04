/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.SigHKindHalts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Dynamic `exactX`, Per-Kind `stepFuel`, & State/Response Invariants for `canonKiTSigR` (#11, `CanonKiSigStepX`)

Untrusted, proof-side only. Discharges the `sig`-specific legs (`§4`) and top-level `#11`
(`PQ-KI-SIM-sig`, `canonKiTSigR`) obligations (`§5`) on top of `CanonKiSigStepXCore` (`§1–§3`):

1. **`sig`-specific legs (`§4`):** `sig1KeyKindInitC`, `sigKindInitPrinLeg`,
   `sig1KeyTargetGenSpkBH`, `sigKindGenSpkLegH`, `sigWrapGdh2NoFgLeg`, `extract1KeyActiveHC`,
   `sigKindInitiateSessLegH`, `sigKindAcceptOpkSessLegH`, `sigKindAcceptNoOpkSessLegH`, and
   `sigKindRoArm`.
2. **Top-level `#11` theorems (`§5`):** `kiTComp_gsupp_eq_kiTSupp`, `canonKiTSig_init_short`,
   `canonKiTSig_handle_short`, `canonKiTSig_forgery_short`, `canonKiTSig_targetPk_short`,
   per-kind (`kind = 0` and `kind = 1`) and uniform (`≤ 4_000_000_000 * (b.q_total + 1)`)
   `exactX` bounds, `stepFuel` bounds at `mult = 8120` (valid for both `215` and L5 `(280, 100)`
   slopes), and `canonKiTSig_compXB_handle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ramWireMax runnerIOK stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops PTag Sig Ty
  UniformSamplerTag Var bits bundleT drKeyT hdrT keyIndRT pqAtomicOps pqAtomicSig pqKeyIndCodec
  pqSigAndDdhIface sidT)
open _root_.SignalPqxdh (Bytes F_X25519 HandshakeHdr KeyIndQuery QueryBudget SessionId Setup
  TAG_EC_DJB TAG_KYBER_1024)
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
  genSpkGdh2BH sig1KeyKindHandleCH sig1KeyTargetGenSpkBH sigKeyInd1KeyKindAtomicProgH
  sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindGenSpkLegH sigKindInitiateSessLegH)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampPhase1 renClamp1)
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
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (
  FgEntryShort KeyIndRespShort KiBaseShort KiShadowShort KiSimShort LegacyRespShort Params2Short
  SigStateShort eval_v_step eval_v_zero exprExtra_accPayToNatE_le exprExtra_finPairToNatE_le
  exprExtra_finSidToNatExpr_le exprExtra_finTripleToNatE_le exprExtra_initPayToNatE_le
  keyIndGame_acceptNoOPK_kemCt_len_le keyIndGame_acceptOPK_kemCt_len_le keyIndGame_roQuery_len_le
  keyIndRSer_time_le_1200k keyIndRespShort_embedVal kiEX kiEX_and kiEX_bool kiEX_cons kiEX_eAny_le
  kiEX_eCaseOpt kiEX_encEC kiEX_encKEM kiEX_eqB_le_of_left1568 kiEX_eqB_le_of_right32
  kiEX_eq_zero_of_noOp kiEX_fst kiEX_inl kiEX_inr kiEX_ite kiEX_len kiEX_lenB kiEX_litB_32_nil kiEX_nat
  kiEX_natEq kiEX_none kiEX_not kiEX_pair kiEX_snd kiEX_some kiEX_sub kiEX_takeKB kiEX_u32OfNat
  kiEX_v kiEX_widenB kiGSupp kiGX kiGX_acceptNoOpkGdhShadowBH_le kiGX_acceptOpkGdh2ShadowBH_le
  kiGX_genOpkGdh2B_le kiGX_genSpkGdh2BH_le kiGX_initiateGdh2ShadowBH_le kiGX_registerGdhB_le
  kiGX_wrapBase2_le kiGX_wrapSim2_le kiLSupp kiLSupp_liftGdhToSigDdh kiLSupp_s1Prim kiLX
  kiLX_bindV_le kiLX_caseOptV kiLX_ite kiLX_letV kiLX_liftGdhToSigDdh kiLX_qSigDdhSign_lin
  kiLX_ret kiLX_s1Prim kiPSupp kiPX kiPX_bindV_le kiPX_corruptB_le kiPX_honestPeerHC_le kiPX_letV
  kiPX_qKemKeyGen_64 kiPX_qPow8_32 kiPX_qSigVerify_lin kiPX_qX25519Base_32 kiPX_revealB_le
  kiPX_revealSpkB_le kiPX_sBytes32_le kiPX_sRandom64_le kiPX_testB_le kiShadowShort_empty
  kiTSupp_dispatchKeyIndQ kiTX_dispatchKeyIndQ kiTX_liftSigDdhNoFgArm_le kiTX_liftSigDdhSessArm_le
  kiTX_roParsedShadowAtomicC_le legacyNoOpB mem_kiGSupp_acceptNoOpkGdhShadowBH
  mem_kiGSupp_acceptOpkGdh2ShadowBH mem_kiGSupp_genOpkGdh2B mem_kiGSupp_genSpkGdh2BH
  mem_kiGSupp_initiateGdh2ShadowBH mem_kiGSupp_registerGdhB mem_kiGSupp_wrapBase2
  mem_kiGSupp_wrapSim2 mem_kiLSupp_bindV mem_kiLSupp_caseOptV mem_kiLSupp_ite mem_kiLSupp_letV
  mem_kiLSupp_qSigDdhSign_len mem_kiLSupp_ret mem_kiPSupp_corruptB mem_kiPSupp_qKemKeyGen_len
  mem_kiPSupp_qPow8_len mem_kiPSupp_qX25519Base_len mem_kiPSupp_revealB mem_kiPSupp_revealSpkB
  mem_kiPSupp_sBytes32_len mem_kiPSupp_sRandom64_len mem_kiPSupp_testB mem_kiTSupp_ite_iff
  mem_kiTSupp_liftSigDdhNoFgArm mem_kiTSupp_liftSigDdhSessArm mem_kiTSupp_roParsedShadowAtomicC
  mem_of_eFind_eq_some noDhSecretsKeyInd_of_respShort projVal_mem_kiLSupp
)

/-! ## 4. `sig`-Specific Legs (`sig1KeyKindInitC`, `sigKind*Leg*`, `sigKindRoArm`) -/

public section SigArms

attribute [local irreducible] kiLX kiLSupp kiGX kiGSupp kiPX kiPSupp
set_option allowUnsafeReducibility true in attribute [local irreducible] kiTSupp
set_option allowUnsafeReducibility true in attribute [local irreducible] kiTX

open _root_.SignalPqxdh.LegacyCosted (B U32 pqSig pqxdhOps pqSigAndDdhIface)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext v letV bindV caseOptV eFind eAny eCaseOpt
  sBytes32 sRandom64 sBool sIndex u32OfNat
  simTy params2Ty gdhState2Ty sig1KeyStTy keyIndStateTy keyIndRespTy
  principalEntryTy preKeyBundleTy
  initQTy accQTy wrapBase2 wrapSim2
  s1Prim s1Fg s1Pk s1Target s1Budget s1Forgery s1Base s1Mk s1Upd
  emptySimE emptyStE smBase smFgL smRaw smLog smPows smMk smUpd
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stRo stKyb stAdv stSecb stMk stUpd
  peMk peIkAPk sbMk sbSpkPk sbPqspkPk
  buMk buIkB buSpkB buSpkSig buOpkB buPqspkB buPqspkSig
  rNone rInitPrin rBundle pa2Mk
  eqB natEq nat2Eq litB lenB takeKB isSomeE encEC encKEM widenEC widenB consB
  qX25519Base qSigVerify qKemKeyGen qSigDdhSign qPow8
  honestPeerHC
  corruptB testB revealB revealSpkB registerGdhB genOpkGdh2B
  liftGdhToSigDdh
)

/-! ### Surface-Matching Combinators (Zero Env Blowup, Zero Higher-Order Unfoldings) -/

private theorem kiTSupp_bind' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    {c : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface Γ t}
    {body : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {y : u.denote}
    (hy : y ∈ kiTSupp w hw (.bind c body) ρ) :
    ∃ x ∈ kiTSupp w hw c ρ, y ∈ kiTSupp w hw body (.cons x ρ) :=
  mem_kiTSupp_bind hw c body ρ hy

private theorem kiTSupp_ret' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiTSupp w hw (.ret e) ρ) :
    y = e.eval ρ :=
  mem_kiTSupp_ret hw e ρ hy

private theorem kiTSupp_runAt2_eq {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    {e₁ : Expr pqAtomicOps Γ a} {e₂ : Expr pqAtomicOps Γ b}
    {c : Comp pqAtomicOps _root_.ReductionDsl.pqSigAndDdhIface [a, b] t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiTSupp w hw (runAt2 e₁ e₂ c) ρ)
    {v₁ : a.denote} {v₂ : b.denote}
    (hv₁ : e₁.eval ρ = v₁) (hv₂ : e₂.eval ρ = v₂) :
    y ∈ kiTSupp w hw c (.cons v₁ (.cons v₂ .nil)) := by
  rw [← hv₁, ← hv₂]
  exact mem_kiTSupp_runAt2 hw e₁ e₂ c ρ hy

private theorem kiLSupp_letV_eq {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {e : Expr pqxdhOps Γ t}
    {k : Var (t :: Γ) t → Comp pqxdhOps pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {y : u.denote}
    (hy : y ∈ kiLSupp w hw (letV e k) ρ)
    {v₀ : t.denote} (hv₀ : e.eval ρ = v₀) :
    y ∈ kiLSupp w hw (k .zero) (.cons v₀ ρ) := by
  rw [← hv₀]
  exact mem_kiLSupp_letV hw e k ρ hy

private theorem kiLSupp_bindV' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {c : Comp pqxdhOps pqSigAndDdhIface Γ t}
    {k : Var (t :: Γ) t → Comp pqxdhOps pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {y : u.denote}
    (hy : y ∈ kiLSupp w hw (bindV c k) ρ) :
    ∃ x ∈ kiLSupp w hw c ρ, y ∈ kiLSupp w hw (k .zero) (.cons x ρ) :=
  mem_kiLSupp_bindV hw c k ρ hy

private theorem kiLSupp_ite' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqSigAndDdhIface Γ t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiLSupp w hw (.ite b c d) ρ) :
    (b.eval ρ = true ∧ y ∈ kiLSupp w hw c ρ) ∨ (b.eval ρ = false ∧ y ∈ kiLSupp w hw d ρ) :=
  mem_kiLSupp_ite hw b c d ρ hy

private theorem kiLSupp_caseOptV' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {α t : Ty pqSig}
    {e : Expr pqxdhOps Γ (.opt α)}
    {kn : Comp pqxdhOps pqSigAndDdhIface Γ t}
    {ks : Var (α :: Γ) α → Comp pqxdhOps pqSigAndDdhIface (α :: Γ) t}
    {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiLSupp w hw (caseOptV e kn ks) ρ) :
    (e.eval ρ = none ∧ y ∈ kiLSupp w hw kn ρ) ∨
      ∃ a, e.eval ρ = some a ∧ y ∈ kiLSupp w hw (ks .zero) (.cons a ρ) :=
  mem_kiLSupp_caseOptV hw e kn ks ρ hy

private theorem kiLSupp_ret' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {e : Expr pqxdhOps Γ t} {ρ : Env Γ} {y : t.denote}
    (hy : y ∈ kiLSupp w hw (.ret e) ρ) :
    y = e.eval ρ :=
  mem_kiLSupp_ret hw e ρ hy

private theorem kiLSupp_s1Prim_mem {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t}
    {ρ : Env Γ} {x : t.denote}
    (hx : x ∈ kiLSupp w hw (s1Prim c) ρ) :
    x ∈ kiPSupp w hw c ρ :=
  (Set.ext_iff.mp (kiLSupp_s1Prim hw c ρ) x).mp hx

private theorem kiLSupp_qSigDdhSign_len' {w : ℕ} (hw : 0 < w) {m : ℕ+}
    {Γ : List (Ty pqSig)} {e : Expr pqxdhOps Γ (B m)} {ρ : Env Γ} {y : Bytes}
    (hy : y ∈ kiLSupp w hw (qSigDdhSign m e) ρ) :
    y.length ≤ 64 :=
  mem_kiLSupp_qSigDdhSign_len hw m e ρ hy

private theorem kiLX_letV_le_eq {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {e : Expr pqxdhOps Γ t}
    {k : Var (t :: Γ) t → Comp pqxdhOps pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {v₀ : t.denote} (hv₀ : e.eval ρ = v₀) {B₁ B₂ : ℕ}
    (he : kiEX w e ρ ≤ B₁) (hb : kiLX w hw (k .zero) (.cons v₀ ρ) ≤ B₂) :
    kiLX w hw (letV e k) ρ ≤ B₁ + B₂ := by
  rw [kiLX_letV hw, hv₀]
  exact Nat.add_le_add he hb

private theorem kiLX_letV_noOp_eq {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {e : Expr pqxdhOps Γ t}
    {k : Var (t :: Γ) t → Comp pqxdhOps pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {v₀ : t.denote} (hno : legacyNoOpB e = true) (hv₀ : e.eval ρ = v₀) :
    kiLX w hw (letV e k) ρ = kiLX w hw (k .zero) (.cons v₀ ρ) := by
  rw [kiLX_letV hw, kiEX_eq_zero_of_noOp w e hno ρ, Nat.zero_add, hv₀]

private theorem kiPX_letV_noOp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {e : Expr pqxdhOps Γ t}
    {k : Var (t :: Γ) t →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface (t :: Γ) u}
    {ρ : Env Γ} (hno : legacyNoOpB e = true) :
    kiPX w hw (letV e k) ρ = kiPX w hw (k .zero) (.cons (e.eval ρ) ρ) := by
  rw [kiPX_letV hw, kiEX_eq_zero_of_noOp w e hno ρ, Nat.zero_add]

private theorem kiLX_bindV_le' {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t u : Ty pqSig}
    {c : Comp pqxdhOps pqSigAndDdhIface Γ t}
    {k : Var (t :: Γ) t → Comp pqxdhOps pqSigAndDdhIface (t :: Γ) u}
    {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hc : kiLX w hw c ρ ≤ B₁)
    (hb : ∀ x ∈ kiLSupp w hw c ρ, kiLX w hw (k .zero) (.cons x ρ) ≤ B₂) :
    kiLX w hw (bindV c k) ρ ≤ B₁ + B₂ :=
  kiLX_bindV_le hw c k ρ hc hb

private theorem kiLX_ite_noOp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {b : Expr pqxdhOps Γ .bool}
    {c d : Comp pqxdhOps pqSigAndDdhIface Γ t}
    {ρ : Env Γ} (hno : legacyNoOpB b = true) :
    kiLX w hw (.ite b c d) ρ = (if b.eval ρ then kiLX w hw c ρ else kiLX w hw d ρ) := by
  rw [kiLX_ite hw, kiEX_eq_zero_of_noOp w b hno ρ, Nat.zero_add]

private theorem ite_bytes_le {c : Prop} [Decidable c] {a b : Bytes}
    (ha : a.length ≤ 32) (hb : b.length ≤ 32) :
    (if c then a else b).length ≤ 32 := by
  split_ifs <;> assumption

private theorem mem_ite_opt {c : Prop} [Decidable c] {α : Type} {a b : Option α} {x : α}
    (h : x ∈ (if c then a else b)) : x ∈ a ∨ x ∈ b := by
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

/-! ### `sig1KeyKindInitC` & Individual `sig` Legs -/

private theorem kiEX_pa2Zero_le {w : ℕ} (hw : 64 ≤ w) {Γ : List (Ty pqSig)}
    (pkE : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ) :
    kiEX w (pa2Mk (litB 32 []) pkE (litB 32 []) .none (.bool false) .none .none
      (.bool false) .none (.nat 1)) ρ ≤ kiEX w pkE ρ + 100000 := by
  simp only [pa2Mk, kiEX_pair, kiEX_none, kiEX_bool, kiEX_nat]
  have h1 := kiEX_litB_32_nil hw ρ
  omega

private theorem params2Short_pa2Zero {Γ : List (Ty pqSig)} (pkE : Expr pqxdhOps Γ (B 32)) (ρ : Env Γ)
    (hpk : (pkE.eval ρ).length ≤ 32) :
    Params2Short ((pa2Mk (litB 32 []) pkE (litB 32 []) .none (.bool false) .none .none
      (.bool false) .none (.nat 1)).eval ρ) :=
  ⟨by change ([] : Bytes).length ≤ 32; simp, hpk, by change ([] : Bytes).length ≤ 32; simp⟩

theorem mem_kiTSupp_sig1KeyKindInitC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (pk : Bytes) (hpk : SigInHonest pk)
    {out : Unit × sig1KeyActiveKindStTy.denote}
    (hy : out ∈ kiTSupp w hw (sig1KeyKindInitC S b) (.cons pk .nil)) :
    SigStateShort out.2 := by
  unfold sig1KeyKindInitC at hy
  obtain ⟨z, hz, hr⟩ := kiTSupp_bind' hw hy
  have er := kiTSupp_ret' hw hr
  have hsh0 : KiShadowShort (emptyFgShadowE.eval (Env.cons z (Env.cons (t := PB 32) pk .nil))) :=
    kiShadowShort_empty (Env.cons z (Env.cons (t := PB 32) pk .nil))
  have hout2 : out.2 =
      (z.2, emptyFgShadowE.eval (Env.cons z (Env.cons (t := PB 32) pk .nil))) := by
    rw [er]; rfl
  generalize emptyFgShadowE.eval (Env.cons z (Env.cons (t := PB 32) pk .nil)) = sh0 at hsh0 hout2
  have hz' : projVal (.prod .unit sig1KeyActiveStTy) z ∈
      kiLSupp w hw (sig1KeyKindBaseInit S b) (.cons (t := B 32) pk .nil) :=
    projVal_mem_kiLSupp hw (sig1KeyKindBaseInit S b) (.cons (t := B 32) pk .nil) hz
  unfold sig1KeyKindBaseInit at hz'
  obtain ⟨k, _, hz1⟩ := kiLSupp_bindV' hw hz'
  obtain ⟨secb, _, hz2⟩ := kiLSupp_bindV' hw hz1
  have ez := congrArg Prod.snd (kiLSupp_ret' hw hz2)
  have hz_snd : projVal sig1KeyActiveStTy z.2 = (projVal (.prod .unit sig1KeyActiveStTy) z).2 := rfl
  unfold SigStateShort
  rw [hout2]
  dsimp only
  rw [hz_snd, ez]
  dsimp only [s1Mk, emptySimE, emptyStE, smMk, stMk, Expr.eval, Env.get]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hpk, ?_, hsh0⟩ <;> (intro _ h; nomatch h)

theorem kiLX_sigKindInitPrinLeg_le (K_on : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (st : sig1KeyActiveStTy.denote) (u : ℕ) :
    kiLX w (by omega) (sigKindInitPrinLeg K_on) (.cons st (.cons u .nil)) ≤ 21000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindInitPrinLeg
  rw [kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · unfold sig1KeyActiveInitPrinB
    rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2) rfl, kiLX_ite_noOp hw0 rfl]
    split_ifs
    · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
    · refine (kiLX_bindV_le' hw0 (B₁ := 1442) (B₂ := 20500000)
        (by rw [kiLX_s1Prim]; exact kiPX_sBytes32_le hw0 _) fun s0 hs0 => ?_).trans (by omega)
      have l_s0 := mem_kiPSupp_sBytes32_len hw0 _ (kiLSupp_s1Prim_mem hw0 hs0)
      refine (kiLX_bindV_le' hw0 (B₁ := 20300000) (B₂ := 150000)
        (by rw [kiLX_s1Prim]
            exact (kiPX_qX25519Base_32 hw0 hw192 _ _ (by exact l_s0.le)).trans
              (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]))
        fun ik _ => ?_).trans (by omega)
      dsimp only
      rw [kiLX_ret]
      generalize (Env.cons ik (Env.cons s0 (Env.cons st.2
        (Env.cons st (Env.cons (t := .nat) u Env.nil))))) = ρ₀
      have hl := kiEX_litB_32_nil hw64 ρ₀
      simp only [rInitPrin, s1Upd, s1Mk, smUpd, smMk, stUpd, stMk, peMk,
        saTP, s1Fg, s1Base, s1Pk, s1Target, s1Budget, s1Forgery,
        smBase, smFgL, smRaw, smLog, smPows,
        stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stRo, stKyb, stAdv,
        kiEX_pair, kiEX_inr, kiEX_inl, kiEX_ite, kiEX_natEq, kiEX_len, kiEX_fst,
        kiEX_snd, kiEX_v, kiEX_some, kiEX_cons, kiEX_bool]
      omega

theorem mem_kiLSupp_sigKindInitPrinLeg (K_on : ℕ) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveStTy.denote) (u : ℕ)
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    {out : S1ARS.denote}
    (hy : out ∈ kiLSupp w hw (sigKindInitPrinLeg K_on) (.cons st (.cons u .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.2.1 ∧ out.2.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) := by
  unfold sigKindInitPrinLeg at hy
  rcases kiLSupp_ite' hw hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg⟩
  · unfold sig1KeyActiveInitPrinB at h1
    have h2 := kiLSupp_letV_eq hw h1 (v₀ := st.2) rfl
    rcases kiLSupp_ite' hw h2 with ⟨_, hr⟩ | ⟨_, h3⟩
    · have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨trivial, hsm, hpk, hfg⟩
    · obtain ⟨s0, hs0, h4⟩ := kiLSupp_bindV' hw h3
      obtain ⟨ik, hik, hr⟩ := kiLSupp_bindV' hw h4
      have l_s0 := mem_kiPSupp_sBytes32_len hw _ (kiLSupp_s1Prim_mem hw hs0)
      have l_ik := mem_kiPSupp_qX25519Base_len hw _ _ (kiLSupp_s1Prim_mem hw hik)
      have e0 := kiLSupp_ret' hw hr; subst e0
      dsimp only [rInitPrin, s1Upd, s1Mk, smUpd, smMk, stUpd, stMk, peMk,
        saTP, saInner, s1Fg, s1Base, s1Pk, s1Target, s1Budget, s1Forgery,
        smBase, smFgL, smRaw, smLog, smPows,
        stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stAdv,
        Expr.eval, eval_v_step, eval_v_zero]
      have hlit0 :
          ((litB 32 []).eval
            (.cons ik (.cons s0 (.cons st.2 (.cons st (.cons (t := .nat) u .nil)))))).length ≤
            32 := by
        change ([] : Bytes).length ≤ 32; simp
      refine ⟨⟨ite_bytes_le hpk l_ik, ite_bytes_le hpk l_ik⟩,
        ⟨⟨?_, hsm.1.2.1, hsm.1.2.2.1, hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩,
        hpk, hfg⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hm
      · exact ⟨ite_bytes_le hlit0 l_s0.le, ite_bytes_le hpk l_ik,
          ite_bytes_le hlit0 l_s0.le, ite_bytes_le hpk l_ik⟩
      · exact hsm.1.1 p hm

theorem kiLX_sig1KeyTargetGenSpkBH_le (K : ℕ) {w : ℕ} (hw : 0 < w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) (ρ : Env Δ) :
    kiLX w hw (sig1KeyTargetGenSpkBH K s x) ρ ≤ 106000000 := by
  unfold sig1KeyTargetGenSpkBH
  rw [kiLX_ite_noOp hw rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
    rcases (eFind K (stPrin (s1Base (v s))) _).eval ρ with _ | uE
    · dsimp only [Option.elim]; rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
    · dsimp only [Option.elim]
      rw [kiLX_ite_noOp hw rfl]
      split_ifs
      · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
      · refine (kiLX_bindV_le' hw (B₁ := 1442) (B₂ := 105900000)
          (by rw [kiLX_s1Prim]; exact kiPX_sBytes32_le hw _) fun spkSk hsk => ?_).trans (by omega)
        have l_sk := mem_kiPSupp_sBytes32_len hw _ (kiLSupp_s1Prim_mem hw hsk)
        refine (kiLX_bindV_le' hw (B₁ := 20300000) (B₂ := 85550000)
          (by rw [kiLX_s1Prim]
              exact (kiPX_qX25519Base_32 hw hw192 _ _ (by exact l_sk.le)).trans
                (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]))
          fun spkPk hpk => ?_).trans (by omega)
        have l_pk := mem_kiPSupp_qX25519Base_len hw _ _ (kiLSupp_s1Prim_mem hw hpk)
        refine (kiLX_bindV_le' hw (B₁ := 20300000) (B₂ := 65200000)
          ((kiLX_qSigDdhSign_lin hw hw192 33 (by decide) _ _).trans
            (by rw [kiEX_encEC, kiEX_takeKB, kiEX_eq_zero_of_noOp w _ rfl]
                have l_tk := List.length_take_le 32 spkPk
                have l_enc : (TAG_EC_DJB :: List.take 32 spkPk).length =
                    (List.take 32 spkPk).length + 1 := rfl
                have h_ev : ((v (Γ := B 32 :: B 32 :: .prod .nat principalEntryTy :: Δ) .zero).eval
                  (.cons spkPk (.cons spkSk (.cons uE ρ)))) = spkPk := rfl
                have h_tk : ((takeKB 32 32
                  (v (Γ := B 32 :: B 32 :: .prod .nat principalEntryTy :: Δ) .zero)).eval
                  (.cons spkPk (.cons spkSk (.cons uE ρ)))) = List.take 32 spkPk := rfl
                have h_enc :
                    ((encEC (takeKB 32 32
                      (v (Γ := B 32 :: B 32 :: .prod .nat principalEntryTy :: Δ) .zero))).eval
                      (.cons spkPk (.cons spkSk (.cons uE ρ)))) =
                      TAG_EC_DJB :: List.take 32 spkPk := rfl
                rw [h_ev, h_tk, h_enc]; omega))
          fun sig1 _ => ?_).trans (by omega)
        refine (kiLX_bindV_le' hw (B₁ := 5500) (B₂ := 65150000)
          (by rw [kiLX_s1Prim]; exact kiPX_sRandom64_le hw _) fun seed hseed => ?_).trans (by omega)
        have l_seed := mem_kiPSupp_sRandom64_len hw _ (kiLSupp_s1Prim_mem hw hseed)
        refine (kiLX_bindV_le' hw (B₁ := 41300000) (B₂ := 23810000)
          (by rw [kiLX_s1Prim]
              exact (kiPX_qKemKeyGen_64 hw hw192 _ _ (by exact l_seed.le)).trans
                (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]))
          fun kp hkp => ?_).trans (by omega)
        have l_kp := mem_kiPSupp_qKemKeyGen_len hw _ _ (kiLSupp_s1Prim_mem hw hkp)
        refine (kiLX_bindV_le' hw (B₁ := 23800000) (B₂ := 100)
          ((kiLX_qSigDdhSign_lin hw hw192 1569 (by decide) _ _).trans
            (by rw [kiEX_encKEM, kiEX_takeKB, kiEX_eq_zero_of_noOp w _ rfl]
                have l_kp1 : kp.1.length ≤ 1568 := l_kp.1
                have l_tk := List.length_take_le 1568 kp.1
                have l_enc : (TAG_KYBER_1024 :: List.take 1568 kp.1).length =
                    (List.take 1568 kp.1).length + 1 := rfl
                have h_ev : ((Expr.fst (v (Γ := .prod (B 1568) (B 3168) :: B 64 :: B 64 :: B 32 ::
                  B 32 :: .prod .nat principalEntryTy :: Δ) .zero)).eval
                  (.cons kp (.cons seed (.cons sig1 (.cons spkPk (.cons spkSk (.cons uE ρ))))))) =
                  kp.1 := rfl
                have h_tk : ((takeKB 1568 1568 (.fst
                  (v (Γ := .prod (B 1568) (B 3168) :: B 64 :: B 64 :: B 32 ::
                    B 32 :: .prod .nat principalEntryTy :: Δ) .zero))).eval
                  (.cons kp (.cons seed (.cons sig1 (.cons spkPk (.cons spkSk (.cons uE ρ))))))) =
                  List.take 1568 kp.1 := rfl
                have h_enc :
                    ((encKEM (takeKB 1568 1568 (.fst
                      (v (Γ := .prod (B 1568) (B 3168) :: B 64 :: B 64 :: B 32 ::
                        B 32 :: .prod .nat principalEntryTy :: Δ) .zero)))).eval
                      (.cons kp (.cons seed (.cons sig1 (.cons spkPk (.cons spkSk (.cons uE ρ))))))) =
                      TAG_KYBER_1024 :: List.take 1568 kp.1 := rfl
                rw [h_ev, h_tk, h_enc]; omega))
          fun sig2 _ => ?_).trans (by omega)
        rw [kiLX_ret]
        generalize (Env.cons sig2 (Env.cons kp (Env.cons seed
          (Env.cons sig1 (Env.cons spkPk (Env.cons spkSk (Env.cons uE ρ))))))) = ρ₀
        simp only [rBundle, buMk, s1Upd, s1Mk, smUpd, smMk, stUpd, stMk, sbMk,
          s1Fg, s1Base, s1Pk, s1Target, s1Budget, s1Forgery,
          smBase, smFgL, smRaw, smLog, smPows,
          stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stRo, stKyb, stAdv,
          peIkAPk, kiEX_pair, kiEX_inr, kiEX_inl, kiEX_u32OfNat, kiEX_snd, kiEX_fst, kiEX_v,
          kiEX_none, kiEX_cons, kiEX_bool, kiEX_sub, kiEX_nat]
        omega

theorem mem_kiLSupp_sig1KeyTargetGenSpkBH (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ sig1KeyStTy) (x : Var Γ₂ (.prod .nat .nat)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk s)).1)
    (hpk : (ρ.get (Ext.wk s)).2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ (ρ.get (Ext.wk s)).2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    {out : keyIndRespTy.denote × sig1KeyStTy.denote}
    (hy : out ∈ kiLSupp w hw (sig1KeyTargetGenSpkBH K s x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ out.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) := by
  unfold sig1KeyTargetGenSpkBH at hy
  rcases kiLSupp_ite' hw hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg⟩
  · rcases kiLSupp_caseOptV' hw h1 with ⟨_, hr⟩ | ⟨uE, huE, h2⟩
    · have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨trivial, hsm, hpk, hfg⟩
    · have hpe := hsm.1.1 uE (mem_of_eFind_eq_some K _ _ ρ huE)
      rcases kiLSupp_ite' hw h2 with ⟨_, hr⟩ | ⟨_, h3⟩
      · have e0 := kiLSupp_ret' hw hr; subst e0
        exact ⟨trivial, hsm, hpk, hfg⟩
      · obtain ⟨spkSk, hsk, h4⟩ := kiLSupp_bindV' hw h3
        obtain ⟨spkPk, hpk', h5⟩ := kiLSupp_bindV' hw h4
        obtain ⟨sig1, hsig1, h6⟩ := kiLSupp_bindV' hw h5
        obtain ⟨seed, _, h7⟩ := kiLSupp_bindV' hw h6
        obtain ⟨kp, hkp, h8⟩ := kiLSupp_bindV' hw h7
        obtain ⟨sig2, hsig2, hr⟩ := kiLSupp_bindV' hw h8
        have l_sk := mem_kiPSupp_sBytes32_len hw _ (kiLSupp_s1Prim_mem hw hsk)
        have l_pk := mem_kiPSupp_qX25519Base_len hw _ _ (kiLSupp_s1Prim_mem hw hpk')
        have l_sig1 := kiLSupp_qSigDdhSign_len' hw hsig1
        have l_kp := mem_kiPSupp_qKemKeyGen_len hw _ _ (kiLSupp_s1Prim_mem hw hkp)
        have l_sig2 := kiLSupp_qSigDdhSign_len' hw hsig2
        have e0 := kiLSupp_ret' hw hr; subst e0
        dsimp only [rBundle, buMk, s1Upd, s1Mk, smUpd, smMk, stUpd, stMk, sbMk,
          s1Fg, s1Base, s1Pk, s1Target, s1Budget, s1Forgery,
          smBase, smFgL, smRaw, smLog, smPows,
          stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stAdv,
          peIkAPk, Expr.eval, eval_v_step, eval_v_zero]
        have hvs : (v s).eval ρ = ρ.get (Ext.wk s) := rfl
        rw [hvs]
        refine ⟨⟨hpe.2.1, l_pk, l_sig1, (by dsimp only; intro _ h; nomatch h), l_kp.1, l_sig2⟩,
          ⟨⟨hsm.1.1, ?_, hsm.1.2.2.1, hsm.1.2.2.2.1, hsm.1.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩,
          hpk, hfg⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hm
        · exact ⟨l_sk.le, l_pk, l_sig1, l_kp.2, l_kp.1, l_sig2⟩
        · exact hsm.1.2.1 b hm

theorem kiLX_sigKindGenSpkLegH_le (K_on : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (st : sig1KeyActiveStTy.denote) (x : ℕ × ℕ)
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32) :
    kiLX w (by omega) (sigKindGenSpkLegH K_on) (.cons st (.cons x .nil)) ≤ 108000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindGenSpkLegH
  rw [kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_ite_noOp hw0 rfl]
    split_ifs
    · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2) rfl]
      refine (kiLX_bindV_le' hw0 (B₁ := 106000000) (B₂ := 0)
        (kiLX_sig1KeyTargetGenSpkBH_le K_on hw0 hw192
          (Γ₁ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat])
          (Γ₂ := [sig1KeyActiveStTy, .prod .nat .nat]) .zero (.succ .zero) _)
        fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
    · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2) rfl]
      let ρg : Env [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat] :=
        .cons st.2 (.cons st (.cons x .nil))
      set paV := (pa2Mk (litB 32 [])
        (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat]) .zero))
        (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρg
      have hpa := (kiEX_pa2Zero_le hw64
        (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat]) .zero)) ρg).trans
        (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add])
      have hpaS : Params2Short paV := params2Short_pa2Zero
        (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat]) .zero)) ρg
        (by exact hpk)
      refine (kiLX_letV_le_eq hw0 (v₀ := paV) rfl (B₁ := 100000) (B₂ := 107000000) hpa ?_).trans
        (by omega)
      rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2.1) rfl,
        kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2.1.1) rfl]
      refine (kiLX_bindV_le' hw0 (B₁ := 107000000) (B₂ := 0) ?_
        fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
      rw [kiLX_liftGdhToSigDdh]
      exact kiGX_wrapSim2_le hw0 _ _ _
        (kiGX_genSpkGdh2BH_le K_on hw64 hw192 _ _ _ _ _ (by exact hpaS) (by exact hsm.1))

theorem mem_kiLSupp_sigKindGenSpkLegH (K_on : ℕ) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveStTy.denote) (x : ℕ × ℕ)
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    {out : S1ARS.denote}
    (hy : out ∈ kiLSupp w hw (sigKindGenSpkLegH K_on) (.cons st (.cons x .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.2.1 ∧ out.2.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) := by
  unfold sigKindGenSpkLegH at hy
  rcases kiLSupp_ite' hw hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg⟩
  · rcases kiLSupp_ite' hw h1 with ⟨_, h2⟩ | ⟨_, h2⟩
    · have h3 := kiLSupp_letV_eq hw h2 (v₀ := st.2) rfl
      obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h3
      have sr : LegacyRespShort r.1 ∧ KiSimShort r.2.1 ∧ r.2.2.2.1.length ≤ 32 ∧
          (∀ fg ∈ r.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) := by
        refine mem_kiLSupp_sig1KeyTargetGenSpkBH K_on hw _ _ _ ?_ ?_ ?_ hr0
        · exact hsm
        · exact hpk
        · exact hfg
      have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨sr.1, sr.2.1, sr.2.2.1, sr.2.2.2⟩
    · let ρg : Env [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat] :=
        .cons st.2 (.cons st (.cons x .nil))
      set paV := (pa2Mk (litB 32 [])
        (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat]) .zero))
        (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρg
      have hpaS : Params2Short paV := params2Short_pa2Zero
        (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, .prod .nat .nat]) .zero)) ρg
        (by exact hpk)
      have h3 := kiLSupp_letV_eq hw h2 (v₀ := st.2) rfl
      have h4 := kiLSupp_letV_eq hw h3 (v₀ := paV) rfl
      have h5 := kiLSupp_letV_eq hw h4 (v₀ := st.2.1) rfl
      have h6 := kiLSupp_letV_eq hw h5 (v₀ := st.2.1.1) rfl
      obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h6
      rw [kiLSupp_liftGdhToSigDdh] at hr0
      obtain ⟨sr1, -, sr2⟩ : LegacyRespShort r.1 ∧ r.2.1 = paV ∧ KiSimShort r.2.2 := by
        refine mem_kiGSupp_wrapSim2 hw _ _ _ (fun _ h => ?_) hr0
        refine mem_kiGSupp_genSpkGdh2BH K_on hw _ _ _ _ _ ?_ ?_ ?_ h
        · exact hpaS
        · exact hsm
        · exact hsm.1
      have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨sr1, sr2, hpk, hfg⟩

theorem kiLX_sigWrapGdh2NoFgLeg_le {qPayTy : Ty pqSig} {w : ℕ} (hw64 : 64 ≤ w)
    (gdhBody : Var [params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (st : sig1KeyActiveStTy.denote) (x : qPayTy.denote) {B : ℕ}
    (hb : ∀ paV : params2Ty.denote, Params2Short paV →
      kiGX w (by omega) (gdhBody .zero .zero .zero (.succ .zero))
        (.cons st.2.1.1 (.cons st.2.1 (.cons paV (.cons st.2 (.cons st (.cons x .nil)))))) ≤ B)
    (hpk : st.2.2.2.1.length ≤ 32) :
    kiLX w (by omega) (sigWrapGdh2NoFgLeg gdhBody) (.cons st (.cons x .nil)) ≤ B + 100000 := by
  have hw0 : 0 < w := by omega
  unfold sigWrapGdh2NoFgLeg
  rw [kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2) rfl]
    let ρw : Env [sig1KeyStTy, sig1KeyActiveStTy, qPayTy] := .cons st.2 (.cons st (.cons x .nil))
    set paV := (pa2Mk (litB 32 [])
      (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) .zero))
      (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρw
    have hpa := (kiEX_pa2Zero_le hw64
      (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) .zero)) ρw).trans
      (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add])
    have hpaS : Params2Short paV := params2Short_pa2Zero
      (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) .zero)) ρw (by exact hpk)
    refine (kiLX_letV_le_eq hw0 (v₀ := paV) rfl (B₁ := 100000) (B₂ := B) hpa ?_).trans (by omega)
    rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2.1) rfl,
      kiLX_letV_noOp_eq hw0 rfl (v₀ := st.2.1.1) rfl]
    refine (kiLX_bindV_le' hw0 (B₁ := B) (B₂ := 0) ?_
      fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
    rw [kiLX_liftGdhToSigDdh]
    exact hb paV hpaS

theorem mem_kiLSupp_sigWrapGdh2NoFgLeg {qPayTy : Ty pqSig} {w : ℕ} (hw : 0 < w)
    (gdhBody : Var [params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] params2Ty →
      Var [simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] simTy →
      Var [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy] keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
        [keyIndStateTy, simTy, params2Ty, sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod keyIndRespTy gdhState2Ty))
    (st : sig1KeyActiveStTy.denote) (x : qPayTy.denote)
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hb : ∀ paV : params2Ty.denote, Params2Short paV →
      ∀ r ∈ kiGSupp w hw (gdhBody .zero .zero .zero (.succ .zero))
        (.cons st.2.1.1 (.cons st.2.1 (.cons paV (.cons st.2 (.cons st (.cons x .nil)))))),
        LegacyRespShort r.1 ∧ KiSimShort r.2.2)
    {out : S1ARS.denote}
    (hy : out ∈ kiLSupp w hw (sigWrapGdh2NoFgLeg gdhBody) (.cons st (.cons x .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.2.1 ∧ out.2.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) := by
  unfold sigWrapGdh2NoFgLeg at hy
  rcases kiLSupp_ite' hw hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg⟩
  · let ρw : Env [sig1KeyStTy, sig1KeyActiveStTy, qPayTy] := .cons st.2 (.cons st (.cons x .nil))
    set paV := (pa2Mk (litB 32 [])
      (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) .zero))
      (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρw
    have hpaS : Params2Short paV := params2Short_pa2Zero
      (s1Pk (v (Γ := [sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) .zero)) ρw (by exact hpk)
    have h2 := kiLSupp_letV_eq hw h1 (v₀ := st.2) rfl
    have h3 := kiLSupp_letV_eq hw h2 (v₀ := paV) rfl
    have h4 := kiLSupp_letV_eq hw h3 (v₀ := st.2.1) rfl
    have h5 := kiLSupp_letV_eq hw h4 (v₀ := st.2.1.1) rfl
    obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h5
    rw [kiLSupp_liftGdhToSigDdh] at hr0
    obtain ⟨sr1, sr2⟩ := hb paV hpaS r hr0
    have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨sr1, sr2, hpk, hfg⟩

private theorem kiEX_widenEC (w : ℕ) {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (B 33)) (ρ : Env Γ) :
    kiEX w (widenEC e) ρ = kiEX w e ρ + 6 := by
  unfold widenEC
  exact kiEX_widenB w 33 1536 e ρ

theorem kiLX_extract1KeyActiveHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk st)).2.1.1)
    (hpk : (ρ.get (Ext.wk st)).2.2.2.1.length ≤ 32) :
    kiLX w (by omega) (extract1KeyActiveHC S K st bu) ρ ≤ 20320000 * K + 30000000 := by
  have hw0 : 0 < w := by omega
  unfold extract1KeyActiveHC
  dsimp only
  rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := (ρ.get (Ext.wk st)).2) rfl, kiLX_ite]
  have hlenX : kiEX w
      (Expr.and (.and (.and (.and
        (natEq (lenB (buIkB (v (Δ := sig1KeyStTy :: Δ) bu))) (.nat 32))
        (natEq (lenB (buSpkB (v (Δ := sig1KeyStTy :: Δ) bu))) (.nat 32)))
        (natEq (lenB (buPqspkB (v (Δ := sig1KeyStTy :: Δ) bu))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v (Δ := sig1KeyStTy :: Δ) bu))) (.nat 64)))
        (natEq (lenB (buPqspkSig (v (Δ := sig1KeyStTy :: Δ) bu))) (.nat 64)))
      (.cons (ρ.get (Ext.wk st)).2 ρ) = 65 := by
    rw [kiEX_and, kiEX_and, kiEX_and, kiEX_and,
      kiEX_natEq, kiEX_natEq, kiEX_natEq, kiEX_natEq, kiEX_natEq,
      kiEX_lenB, kiEX_lenB, kiEX_lenB, kiEX_lenB, kiEX_lenB,
      kiEX_nat, kiEX_nat, kiEX_nat,
      kiEX_eq_zero_of_noOp w (buIkB _) rfl,
      kiEX_eq_zero_of_noOp w (buSpkB _) rfl,
      kiEX_eq_zero_of_noOp w (buPqspkB _) rfl,
      kiEX_eq_zero_of_noOp w (buSpkSig _) rfl,
      kiEX_eq_zero_of_noOp w (buPqspkSig _) rfl]
  rw [hlenX]
  split_ifs with hlen
  · obtain ⟨a1234, a5⟩ := Bool.and_eq_true _ _ |>.mp hlen
    obtain ⟨a123, a4⟩ := Bool.and_eq_true _ _ |>.mp a1234
    obtain ⟨a12, a3⟩ := Bool.and_eq_true _ _ |>.mp a123
    obtain ⟨a1, a2⟩ := Bool.and_eq_true _ _ |>.mp a12
    have l_ikB : (ρ.get (Ext.wk bu)).1.length = 32 := beq_iff_eq.mp a1
    have l_spkB : (ρ.get (Ext.wk bu)).2.2.1.length = 32 := beq_iff_eq.mp a2
    have l_pqspkB : (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1.length = 1568 := beq_iff_eq.mp a3
    have l_spkSig : (ρ.get (Ext.wk bu)).2.2.2.1.length = 64 := beq_iff_eq.mp a4
    have l_pqspkSig : (ρ.get (Ext.wk bu)).2.2.2.2.2.2.2.length = 64 := beq_iff_eq.mp a5
    refine (Nat.add_le_add_left (kiLX_bindV_le' hw0
      (B₁ := 20310000 * K + 20300000) (B₂ := 5000 * K + 9650000) ?_
      fun peer _ => ?_) 65).trans (by omega)
    · rw [kiLX_s1Prim]
      refine (kiPX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 20310000 * K)
        ((kiPX_qPow8_32 hw0 hw192 _ _ (by exact l_ikB.le)).trans
          (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]))
        fun ikP8 hik => ?_).trans (by omega)
      have l_ikP8 := mem_kiPSupp_qPow8_len hw0 _ _ hik
      rw [kiPX_letV_noOp hw0 rfl]
      exact (kiPX_honestPeerHC_le S K hw64 hw192 .zero _ _ (by exact hb) (by exact l_ikP8)).trans
        (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add])
    · refine (kiLX_bindV_le' hw0
        (B₁ := 3820000) (B₂ := 5000 * K + 5820000)
        (by rw [kiLX_s1Prim]
            refine (kiPX_qSigVerify_lin hw0 hw192 33 (by decide) _ _).trans ?_
            rw [kiEX_pair, kiEX_pair, kiEX_encEC, kiEX_takeKB,
              kiEX_eq_zero_of_noOp w (s1Pk _) rfl,
              kiEX_eq_zero_of_noOp w (buSpkB _) rfl,
              kiEX_eq_zero_of_noOp w (buSpkSig _) rfl]
            have l_tk := List.length_take_le 32 (ρ.get (Ext.wk bu)).2.2.1
            have l_enc : (TAG_EC_DJB :: List.take 32 (ρ.get (Ext.wk bu)).2.2.1).length =
              (List.take 32 (ρ.get (Ext.wk bu)).2.2.1).length + 1 := rfl
            change (0 + ((0 + (38 * (ρ.get (Ext.wk bu)).2.2.1.length + 66) +
                (38 * (List.take 32 (ρ.get (Ext.wk bu)).2.2.1).length + 66)) + 0)) +
              1107 * ((ρ.get (Ext.wk st)).2.2.2.1.length +
                (TAG_EC_DJB :: List.take 32 (ρ.get (Ext.wk bu)).2.2.1).length +
                (ρ.get (Ext.wk bu)).2.2.2.1.length) + 3665000 ≤ 3820000
            omega)
        fun v1 _ => ?_).trans (by omega)
      refine (kiLX_bindV_le' hw0
        (B₁ := 5650000) (B₂ := 5000 * K + 150000)
        (by rw [kiLX_s1Prim]
            refine (kiPX_qSigVerify_lin hw0 hw192 1569 (by decide) _ _).trans ?_
            rw [kiEX_pair, kiEX_pair, kiEX_encKEM, kiEX_takeKB,
              kiEX_eq_zero_of_noOp w (s1Pk _) rfl,
              kiEX_eq_zero_of_noOp w (buPqspkB _) rfl,
              kiEX_eq_zero_of_noOp w (buPqspkSig _) rfl]
            have l_tk := List.length_take_le 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1
            have l_enc :
              (TAG_KYBER_1024 :: List.take 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1).length =
                (List.take 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1).length + 1 := rfl
            change (0 + ((0 + (38 * (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1.length + 66) +
                (38 * (List.take 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1).length + 66)) + 0)) +
              1107 * ((ρ.get (Ext.wk st)).2.2.2.1.length +
                (TAG_KYBER_1024 :: List.take 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1).length +
                (ρ.get (Ext.wk bu)).2.2.2.2.2.2.2.length) + 3665000 ≤ 5650000
            omega)
        fun v2 _ => ?_).trans (by omega)
      rw [kiLX_ret, kiEX_eCaseOpt, kiEX_eq_zero_of_noOp w (s1Forgery _) rfl, Nat.zero_add]
      rcases (s1Forgery _).eval _ with _ | fg0
      · dsimp only [Option.elim]
        rw [kiEX_eCaseOpt, kiEX_v, Nat.zero_add]
        rcases (v _).eval _ with _ | k
        · dsimp only [Option.elim]
          rw [kiEX_none]; omega
        · dsimp only [Option.elim]
          rw [kiEX_ite, kiEX_eq_zero_of_noOp w (optNatMatchesE (saTP (v st)) _) rfl]
          rw [kiEX_ite, kiEX_and, kiEX_not, kiEX_some, kiEX_pair, kiEX_widenEC,
            kiEX_encEC, kiEX_takeKB, kiEX_takeKB,
            kiEX_ite, kiEX_and, kiEX_not, kiEX_some, kiEX_pair, kiEX_encKEM,
            kiEX_takeKB, kiEX_takeKB, kiEX_none,
            kiEX_eq_zero_of_noOp w (buSpkB _) rfl,
            kiEX_eq_zero_of_noOp w (buSpkSig _) rfl,
            kiEX_eq_zero_of_noOp w (buPqspkB _) rfl,
            kiEX_eq_zero_of_noOp w (buPqspkSig _) rfl]
          have l_tk1 := List.length_take_le 32 (ρ.get (Ext.wk bu)).2.2.1
          have l_tk2 := List.length_take_le 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1
          rw [Nat.zero_add]
          refine Nat.max_le.mpr ⟨?_, Nat.zero_le _⟩
          refine (Nat.add_le_add (b := 139 * K) (d := 3475 * K + 130000) ?_
            (Nat.max_le.mpr ⟨?_, ?_⟩)).trans (by omega)
          · rw [kiEX_v, Nat.zero_add]
            refine (kiEX_eAny_le w K _ _ _ (B := 139) fun e _ => ?_).trans
              (by change 0 + K * 139 ≤ 139 * K; omega)
            rw [kiEX_and]
            exact (Nat.add_le_add (by rfl : _ ≤ 0)
              (kiEX_eqB_le_of_right32 hw64 _ _ _ (by exact l_spkB.le))).trans
              (by change 0 + (0 + 0 + 139) ≤ 139; omega)
          · let ρ_k : Env (.nat :: .bool :: .bool :: .opt .nat :: sig1KeyStTy :: Δ) :=
              .cons k (.cons v2 (.cons v1 (.cons peer (.cons (ρ.get (Ext.wk st)).2 ρ))))
            have h_tk1 : ((takeKB 32 32 (buSpkB (v (Δ := .nat :: .bool :: .bool :: .opt .nat ::
                sig1KeyStTy :: Δ) bu))).eval ρ_k) = List.take 32 (ρ.get (Ext.wk bu)).2.2.1 := rfl
            have h_b1 : ((buSpkB (v (Δ := .nat :: .bool :: .bool :: .opt .nat ::
                sig1KeyStTy :: Δ) bu)).eval ρ_k) = (ρ.get (Ext.wk bu)).2.2.1 := rfl
            have h_s1 : ((buSpkSig (v (Δ := .nat :: .bool :: .bool :: .opt .nat ::
                sig1KeyStTy :: Δ) bu)).eval ρ_k) = (ρ.get (Ext.wk bu)).2.2.2.1 := rfl
            rw [h_tk1, h_b1, h_s1]
            omega
          · refine (Nat.add_le_add (b := 3475 * K) (d := 130000) ?_ ?_).trans (by omega)
            · rw [kiEX_v, Nat.zero_add]
              refine (kiEX_eAny_le w K _ _ _ (B := 3475) fun e he => ?_).trans
                (by change 0 + K * 3475 ≤ 3475 * K; omega)
              have hmem : e ∈ (ρ.get (Ext.wk st)).2.1.1.2.2.1 := List.mem_of_mem_take he
              rw [kiEX_and]
              exact (Nat.add_le_add (by rfl : _ ≤ 0)
                (kiEX_eqB_le_of_left1568 hw64 _ _ _ (by exact (hb.2.1 e hmem).2.2.2.2.1))).trans
                (by change 0 + (0 + 0 + 3475) ≤ 3475; omega)
            · let ρ_k : Env (.nat :: .bool :: .bool :: .opt .nat :: sig1KeyStTy :: Δ) :=
                .cons k (.cons v2 (.cons v1 (.cons peer (.cons (ρ.get (Ext.wk st)).2 ρ))))
              have h_tk2 : ((takeKB 1568 1568 (buPqspkB (v (Δ := .nat :: .bool :: .bool ::
                  .opt .nat :: sig1KeyStTy :: Δ) bu))).eval ρ_k) =
                  List.take 1568 (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1 := rfl
              have h_b2 : ((buPqspkB (v (Δ := .nat :: .bool :: .bool :: .opt .nat ::
                  sig1KeyStTy :: Δ) bu)).eval ρ_k) = (ρ.get (Ext.wk bu)).2.2.2.2.2.2.1 := rfl
              have h_s2 : ((buPqspkSig (v (Δ := .nat :: .bool :: .bool :: .opt .nat ::
                  sig1KeyStTy :: Δ) bu)).eval ρ_k) = (ρ.get (Ext.wk bu)).2.2.2.2.2.2.2 := rfl
              rw [h_tk2, h_b2, h_s2]
              omega
      · dsimp only [Option.elim]
        rw [kiEX_some, kiEX_v]; omega
  · rw [kiLX_ret, kiEX_eCaseOpt, kiEX_eq_zero_of_noOp w (s1Forgery _) rfl, kiEX_none]
    rcases (s1Forgery _).eval _ with _ | fg0
    · dsimp only [Option.elim]; omega
    · dsimp only [Option.elim]; rw [kiEX_some, kiEX_v]; omega

theorem mem_kiLSupp_extract1KeyActiveHC (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) (ρ : Env Δ)
    (hfg : ∀ fg ∈ (ρ.get (Ext.wk st)).2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    {out : Option (Bytes × Bytes)}
    (hy : out ∈ kiLSupp w hw (extract1KeyActiveHC S K st bu) ρ) :
    ∀ fg ∈ out, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64 := by
  unfold extract1KeyActiveHC at hy
  dsimp only at hy
  have h1 := kiLSupp_letV_eq hw hy (v₀ := (ρ.get (Ext.wk st)).2) rfl
  rcases kiLSupp_ite' hw h1 with ⟨_, htrue⟩ | ⟨_, hfalse⟩
  · obtain ⟨peer, _, h2⟩ := kiLSupp_bindV' hw htrue
    obtain ⟨v1, _, h3⟩ := kiLSupp_bindV' hw h2
    obtain ⟨v2, _, hr⟩ := kiLSupp_bindV' hw h3
    have e0 := kiLSupp_ret' hw hr
    clear hy h1 htrue h2 h3 hr
    subst e0
    intro fg hfg_mem
    dsimp only [eCaseOpt, s1Forgery, eval_v_zero, eval_v_step, Expr.eval] at hfg_mem
    rcases hfo : (ρ.get (Ext.wk st)).2.2.2.2.2 with _ | fg0
    · rw [hfo] at hfg_mem; dsimp only at hfg_mem
      rcases peer with _ | k
      · dsimp only at hfg_mem; nomatch hfg_mem
      · dsimp only at hfg_mem
        rcases mem_ite_opt hfg_mem with hfg_mem | hfg_mem
        · rcases mem_ite_opt hfg_mem with hfg_mem | hfg_mem
          · change fg ∈ (some (TAG_EC_DJB :: List.take 32 ((v bu).eval ρ).2.2.1,
              List.take 64 ((v bu).eval ρ).2.2.2.1) : Option (Bytes × Bytes)) at hfg_mem
            injection hfg_mem with efg; subst efg
            have b1 := List.length_take_le 32 ((v bu).eval ρ).2.2.1
            have b2 := List.length_take_le 64 ((v bu).eval ρ).2.2.2.1
            exact ⟨by simp only [List.length_cons]; omega, b2⟩
          · rcases mem_ite_opt hfg_mem with hfg_mem | hfg_mem
            · change fg ∈ (some (TAG_KYBER_1024 :: List.take 1568 ((v bu).eval ρ).2.2.2.2.2.2.1,
                List.take 64 ((v bu).eval ρ).2.2.2.2.2.2.2) : Option (Bytes × Bytes)) at hfg_mem
              injection hfg_mem with efg; subst efg
              have b1 := List.length_take_le 1568 ((v bu).eval ρ).2.2.2.2.2.2.1
              have b2 := List.length_take_le 64 ((v bu).eval ρ).2.2.2.2.2.2.2
              exact ⟨by simp only [List.length_cons]; omega, b2⟩
            · nomatch hfg_mem
        · nomatch hfg_mem
    · rw [hfo] at hfg_mem; dsimp only at hfg_mem
      injection hfg_mem with efg; subst efg
      exact hfg fg0 hfo
  · have e0 := kiLSupp_ret' hw hfalse
    subst e0
    intro fg hfg_mem
    dsimp only [eCaseOpt, s1Forgery, eval_v_zero, eval_v_step, Expr.eval] at hfg_mem
    rcases hfo : (ρ.get (Ext.wk st)).2.2.2.2.2 with _ | fg0
    · rw [hfo] at hfg_mem; nomatch hfg_mem
    · rw [hfo] at hfg_mem; dsimp only at hfg_mem
      injection hfg_mem with efg; subst efg
      exact hfg fg0 hfo

theorem kiLX_sigKindInitiateSessLegH_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : initQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hpk : stSc.1.2.2.2.1.length ≤ 32) :
    kiLX w (by omega) (sigKindInitiateSessLegH S f hasOpk) (.cons stSc (.cons x .nil)) ≤
      327000000 * f.kOn + 929000 * f.kFg + 350000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindInitiateSessLegH
  rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1) rfl,
    kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.2) rfl,
    kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := x.2.2) rfl]
    let ρb : Env [preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, initQTy] :=
      .cons x.2.2 (.cons stSc.2 (.cons stSc.1 (.cons stSc (.cons x .nil))))
    refine (kiLX_bindV_le' hw0
      (B₁ := 20320000 * f.kOn + 30000000)
      (B₂ := 306000000 * f.kOn + 929000 * f.kFg + 310200000)
      (kiLX_extract1KeyActiveHC_le S f.kOn hw64 hw192
        (Γ₁ := [sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
        (Γ₂ := [preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy,
          .prod sig1KeyActiveStTy fgSessCtrTy, initQTy])
        .zero .zero ρb (by exact hsm.1) (by exact hpk))
      fun fg _ => ?_).trans (by omega)
    rw [kiLX_ite_noOp hw0 rfl]
    split_ifs
    · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
    · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2) rfl]
      let ρp : Env [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy] :=
        .cons stSc.1.2 (.cons fg ρb)
      set paV := (pa2Mk (litB 32 [])
        (s1Pk (v (Γ := [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]) .zero))
        (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρp
      have hpa := (kiEX_pa2Zero_le hw64
        (s1Pk (v (Γ := [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]) .zero)) ρp).trans
        (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add])
      have hpaS : Params2Short paV := params2Short_pa2Zero
        (s1Pk (v (Γ := [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]) .zero)) ρp
        (by exact hpk)
      refine (kiLX_letV_le_eq hw0 (v₀ := paV) rfl (B₁ := 100000)
        (B₂ := 306000000 * f.kOn + 929000 * f.kFg + 310000000) hpa ?_).trans (by omega)
      rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1) rfl,
        kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1.1) rfl]
      refine (kiLX_bindV_le' hw0
        (B₁ := 306000000 * f.kOn + 929000 * f.kFg + 310000000) (B₂ := 0) ?_
        fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
      rw [kiLX_liftGdhToSigDdh]
      exact kiGX_initiateGdh2ShadowBH_le S f hw64 hw192 _ _ _ _ hasOpk _ _
        (by exact hpaS) (by exact hsm) (by exact hsm.1)

theorem mem_kiLSupp_sigKindInitiateSessLegH (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) {w : ℕ}
    (hw : 0 < w)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : initQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hpk : stSc.1.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ stSc.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    {out : keyIndRespTy.denote × sig1KeyActiveStTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (sigKindInitiateSessLegH S f hasOpk) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1.2.1 ∧ out.2.1.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) ∧
      (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold sigKindInitiateSessLegH at hy
  have h1 := kiLSupp_letV_eq hw hy (v₀ := stSc.1) rfl
  have h2 := kiLSupp_letV_eq hw h1 (v₀ := stSc.2) rfl
  rcases kiLSupp_ite' hw h2 with ⟨_, hr⟩ | ⟨_, h3⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg, hfS⟩
  · have h4 := kiLSupp_letV_eq hw h3 (v₀ := x.2.2) rfl
    obtain ⟨fg, hfg', h5⟩ := kiLSupp_bindV' hw h4
    have s_fg : ∀ p ∈ fg, p.1.length ≤ 1569 ∧ p.2.length ≤ 64 := by
      refine mem_kiLSupp_extract1KeyActiveHC S f.kOn hw _ _ _ ?_ hfg'
      exact hfg
    rcases kiLSupp_ite' hw h5 with ⟨_, hr⟩ | ⟨_, h6⟩
    · have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨trivial, hsm, hpk, s_fg, hfS⟩
    · let ρb : Env [preKeyBundleTy, fgSessCtrTy, sig1KeyActiveStTy,
          .prod sig1KeyActiveStTy fgSessCtrTy, initQTy] :=
        .cons x.2.2 (.cons stSc.2 (.cons stSc.1 (.cons stSc (.cons x .nil))))
      let ρp : Env [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy] :=
        .cons stSc.1.2 (.cons fg ρb)
      set paV := (pa2Mk (litB 32 [])
        (s1Pk (v (Γ := [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]) .zero))
        (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρp
      have hpaS : Params2Short paV := params2Short_pa2Zero
        (s1Pk (v (Γ := [sig1KeyStTy, .opt (.prod (B 1569) (B 64)), preKeyBundleTy, fgSessCtrTy,
          sig1KeyActiveStTy, .prod sig1KeyActiveStTy fgSessCtrTy, initQTy]) .zero)) ρp
        (by exact hpk)
      have h7 := kiLSupp_letV_eq hw h6 (v₀ := stSc.1.2) rfl
      have h8 := kiLSupp_letV_eq hw h7 (v₀ := paV) rfl
      have h9 := kiLSupp_letV_eq hw h8 (v₀ := stSc.1.2.1) rfl
      have h10 := kiLSupp_letV_eq hw h9 (v₀ := stSc.1.2.1.1) rfl
      obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h10
      rw [kiLSupp_liftGdhToSigDdh] at hr0
      have sr : LegacyRespShort r.1 ∧ KiSimShort r.2.1 ∧ (∀ se ∈ r.2.2.1, FgEntryShort se.2) := by
        refine mem_kiGSupp_initiateGdh2ShadowBH S f hw _ _ _ _ hasOpk _ _ ?_ ?_ ?_ ?_ hr0
        · exact hpaS
        · exact hsm
        · exact hsm.1
        · exact hfS
      have e0 := kiLSupp_ret' hw hr; subst e0
      exact ⟨sr.1, sr.2.1, hpk, hfg, sr.2.2⟩

theorem kiLX_sigKindAcceptOpkSessLegH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiLX w (by omega) (sigKindAcceptOpkSessLegH S f) (.cons stSc (.cons x .nil)) ≤
      143000000 * f.kOn + 929000 * f.kFg + 571000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindAcceptOpkSessLegH
  rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1) rfl,
    kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.2) rfl,
    kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2) rfl]
    let ρa : Env [sig1KeyStTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, accQTy] :=
      .cons stSc.1.2 (.cons stSc.2 (.cons stSc.1 (.cons stSc (.cons x .nil))))
    set paV := (pa2Mk (litB 32 [])
      (s1Pk (v (Γ := [sig1KeyStTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, accQTy]) .zero))
      (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρa
    have hpa := (kiEX_pa2Zero_le hw64
      (s1Pk (v (Γ := [sig1KeyStTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, accQTy]) .zero)) ρa).trans
      (by rw [kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add])
    refine (kiLX_letV_le_eq hw0 (v₀ := paV) rfl (B₁ := 100000)
      (B₂ := 143000000 * f.kOn + 929000 * f.kFg + 570000000) hpa ?_).trans (by omega)
    rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1) rfl,
      kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1.1) rfl]
    refine (kiLX_bindV_le' hw0
      (B₁ := 143000000 * f.kOn + 929000 * f.kFg + 570000000) (B₂ := 0) ?_
      fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
    rw [kiLX_liftGdhToSigDdh]
    exact kiGX_acceptOpkGdh2ShadowBH_le S f hw64 hw192 _ _ _ _ _ _
      (by exact hsm) (by exact hsm.1) (by exact hct)

theorem mem_kiLSupp_sigKindAcceptOpkSessLegH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hpk : stSc.1.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ stSc.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × sig1KeyActiveStTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (sigKindAcceptOpkSessLegH S f) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1.2.1 ∧ out.2.1.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) ∧
      (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold sigKindAcceptOpkSessLegH at hy
  have h1 := kiLSupp_letV_eq hw hy (v₀ := stSc.1) rfl
  have h2 := kiLSupp_letV_eq hw h1 (v₀ := stSc.2) rfl
  rcases kiLSupp_ite' hw h2 with ⟨_, hr⟩ | ⟨_, h3⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg, hfS⟩
  · let ρa : Env [sig1KeyStTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, accQTy] :=
      .cons stSc.1.2 (.cons stSc.2 (.cons stSc.1 (.cons stSc (.cons x .nil))))
    set paV := (pa2Mk (litB 32 [])
      (s1Pk (v (Γ := [sig1KeyStTy, fgSessCtrTy, sig1KeyActiveStTy,
        .prod sig1KeyActiveStTy fgSessCtrTy, accQTy]) .zero))
      (litB 32 []) .none (.bool false) .none .none (.bool false) .none (.nat 1)).eval ρa
    have h4 := kiLSupp_letV_eq hw h3 (v₀ := stSc.1.2) rfl
    have h5 := kiLSupp_letV_eq hw h4 (v₀ := paV) rfl
    have h6 := kiLSupp_letV_eq hw h5 (v₀ := stSc.1.2.1) rfl
    have h7 := kiLSupp_letV_eq hw h6 (v₀ := stSc.1.2.1.1) rfl
    obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h7
    rw [kiLSupp_liftGdhToSigDdh] at hr0
    have sr : LegacyRespShort r.1 ∧ KiSimShort r.2.1 ∧ (∀ se ∈ r.2.2.1, FgEntryShort se.2) := by
      refine mem_kiGSupp_acceptOpkGdh2ShadowBH S f hw _ _ _ _ _ _ ?_ ?_ ?_ ?_ hr0
      · exact hsm
      · exact hsm.1
      · exact hfS
      · exact hct
    have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨sr.1, sr.2.1, hpk, hfg, sr.2.2⟩

theorem kiLX_sigKindAcceptNoOpkSessLegH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiLX w (by omega) (sigKindAcceptNoOpkSessLegH S f) (.cons stSc (.cons x .nil)) ≤
      143000000 * f.kOn + 929000 * f.kFg + 530000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindAcceptNoOpkSessLegH
  rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1) rfl,
    kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.2) rfl,
    kiLX_ite_noOp hw0 rfl]
  split_ifs
  · rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2) rfl,
      kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1) rfl,
      kiLX_letV_noOp_eq hw0 rfl (v₀ := stSc.1.2.1.1) rfl]
    refine (kiLX_bindV_le' hw0
      (B₁ := 143000000 * f.kOn + 929000 * f.kFg + 530000000) (B₂ := 0) ?_
      fun _ _ => by rw [kiLX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
    rw [kiLX_liftGdhToSigDdh]
    exact kiGX_acceptNoOpkGdhShadowBH_le S f hw64 hw192 _ _ _ _ _
      (by exact hsm) (by exact hsm.1) (by exact hct)

theorem mem_kiLSupp_sigKindAcceptNoOpkSessLegH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (stSc : sig1KeyActiveStTy.denote × fgSessCtrTy.denote) (x : accQTy.denote)
    (hsm : KiSimShort stSc.1.2.1) (hpk : stSc.1.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ stSc.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hfS : ∀ se ∈ stSc.2.1, FgEntryShort se.2)
    (hct : x.2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × sig1KeyActiveStTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiLSupp w hw (sigKindAcceptNoOpkSessLegH S f) (.cons stSc (.cons x .nil))) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1.2.1 ∧ out.2.1.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) ∧
      (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold sigKindAcceptNoOpkSessLegH at hy
  have h1 := kiLSupp_letV_eq hw hy (v₀ := stSc.1) rfl
  have h2 := kiLSupp_letV_eq hw h1 (v₀ := stSc.2) rfl
  rcases kiLSupp_ite' hw h2 with ⟨_, hr⟩ | ⟨_, h3⟩
  · have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨trivial, hsm, hpk, hfg, hfS⟩
  · have h4 := kiLSupp_letV_eq hw h3 (v₀ := stSc.1.2) rfl
    have h5 := kiLSupp_letV_eq hw h4 (v₀ := stSc.1.2.1) rfl
    have h6 := kiLSupp_letV_eq hw h5 (v₀ := stSc.1.2.1.1) rfl
    obtain ⟨r, hr0, hr⟩ := kiLSupp_bindV' hw h6
    rw [kiLSupp_liftGdhToSigDdh] at hr0
    have sr : LegacyRespShort r.1 ∧ KiSimShort r.2.1 ∧ (∀ se ∈ r.2.2.1, FgEntryShort se.2) := by
      refine mem_kiGSupp_acceptNoOpkGdhShadowBH S f hw _ _ _ _ _ ?_ ?_ ?_ ?_ hr0
      · exact hsm
      · exact hsm.1
      · exact hfS
      · exact hct
    have e0 := kiLSupp_ret' hw hr; subst e0
    exact ⟨sr.1, sr.2.1, hpk, hfg, sr.2.2⟩

theorem kiTX_sigKindRoArm_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (sec : Bytes) (st : sig1KeyActiveKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hst : SigStateShort st) (hsec : sec.length ≤ 116508) :
    kiTX w (by omega) (sigKindRoArm S f) (.cons sec (.cons st (.cons q .nil))) ≤
      14680500 * bits f.kAvl + 929000 * f.kOn + 30000000 := by
  have hw0 : 0 < w := by omega
  unfold sigKindRoArm
  rw [kiTX_ite, exprExtra_eq_zero_of_noOp (pqEMF w) (sigHasForgeryAtomicE _) rfl]
  split_ifs
  · rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]; omega
  · refine (Nat.add_le_add_left (kiTX_bind_le hw0 _ _ _
      (B₁ := 14680500 * bits f.kAvl + 929000 * f.kOn + 30000000) (B₂ := 0) ?_
      fun _ _ => by rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]) _).trans (by omega)
    rw [kiTX_runAt2, exprExtra_eq_zero_of_noOp (pqEMF w) (.pair (sigGetFgAtomicE _) _) rfl]
    exact (Nat.add_le_add (by rfl : _ ≤ 0)
      (kiTX_roParsedShadowAtomicC_le f hw64 hw192 _ sec hst.2.2.2 hsec)).trans (by omega)

theorem mem_kiTSupp_sigKindRoArm (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    (sec : Bytes) (st : sig1KeyActiveKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote)
    (hst : SigStateShort st)
    {out : ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote}
    (hy : out ∈ kiTSupp w hw (sigKindRoArm S f) (.cons sec (.cons st (.cons q .nil)))) :
    KeyIndRespShort out.1 ∧ SigStateShort out.2 := by
  unfold sigKindRoArm at hy
  rw [mem_kiTSupp_ite_iff] at hy
  split_ifs at hy
  · have e0 := kiTSupp_ret' hw hy; subst e0
    exact ⟨trivial, hst⟩
  · obtain ⟨r, hr0, hr⟩ := kiTSupp_bind' hw hy
    let ρ0 : Env [PB 192, sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] :=
      .cons sec (.cons st (.cons q .nil))
    set smAt := (sigGetFgAtomicE (.fst .v1)).eval ρ0
    have hr0' := kiTSupp_runAt2_eq hw hr0 (v₁ := (smAt, st.2)) (v₂ := sec) rfl rfl
    have hsm_eq : projVal simTy smAt = (projVal sig1KeyActiveStTy st.1).2.1 := by
      dsimp only [smAt, ρ0]
      unfold sigGetFgAtomicE
      dsimp only [Expr.eval, Expr.v1, Env.get]
      rw [exprRename_eval _ ren1 (.cons st.1 .nil) _
        (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
      have hemb : (Env.cons st.1 .nil : Env [embedTy sig1KeyActiveStTy]) =
          embedEnv (.cons (projVal sig1KeyActiveStTy st.1) .nil) := by
        simp only [embedEnv, embedVal_projVal]
      rw [hemb, mapExpr_eval, projVal_embedVal]; rfl
    have hsmS : KiSimShort (projVal simTy smAt) := by
      rw [hsm_eq]; exact hst.1
    obtain ⟨sr1, sr2, sr3⟩ :=
      mem_kiTSupp_roParsedShadowAtomicC f hw (smAt, st.2) sec hsmS hst.2.2.2 hr0'
    have hset_eq : projVal sig1KeyActiveStTy
        ((sigSetFgAtomicE (.fst .v2) (.fst (.snd .v0))).eval
          (Env.cons (t := .prod ((pqKeyIndCodec S).R) (.prod (embedTy simTy) fgShadowAtomicTy))
            r ρ0)) =
        ((projVal sig1KeyActiveStTy st.1).1,
          (projVal simTy r.2.1, (projVal sig1KeyActiveStTy st.1).2.2)) := by
      unfold sigSetFgAtomicE
      dsimp only [ρ0, Expr.eval, Expr.v0, Expr.v2, Env.get]
      rw [exprRename_eval _ ren1 (.cons (st.1, r.2.1) .nil) _
        (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
      have hemb : (Env.cons (st.1, r.2.1) .nil : Env [embedTy (.prod sig1KeyActiveStTy simTy)]) =
          embedEnv (.cons (projVal sig1KeyActiveStTy st.1, projVal simTy r.2.1) .nil) := by
        dsimp only [embedEnv]
        rw [show embedVal (.prod sig1KeyActiveStTy simTy)
            (projVal sig1KeyActiveStTy st.1, projVal simTy r.2.1) =
            (embedVal sig1KeyActiveStTy (projVal sig1KeyActiveStTy st.1),
             embedVal simTy (projVal simTy r.2.1)) from rfl,
          embedVal_projVal, embedVal_projVal]
      rw [hemb, mapExpr_eval, projVal_embedVal]; rfl
    dsimp only [ρ0] at hset_eq
    have e0 := kiTSupp_ret' hw hr; subst e0
    refine ⟨sr1, ?_⟩
    unfold SigStateShort
    dsimp only [Expr.eval]
    rw [hset_eq]
    exact ⟨sr2, hst.2.1, hst.2.2.1, sr3⟩

end SigArms

/-! ## 5. Top-Level `#11` (`PQ-KI-SIM-sig` / `canonKiTSigR`) Theorems -/

public section TopLevel

/-- Guarded-support equality between `keyIndNativeSigDdhAns keyIndAnsCap` and `kiTSupp`
on every normalized `pqSigAndDdhIface` computation `kiTComp w hw c`. -/
theorem kiTComp_gsupp_eq_kiTSupp {w : ℕ} (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) (ρ : Env Γ) :
    gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap) (wireEval (kiTComp w hw c) ρ) =
      kiTSupp w hw c ρ :=
  Computational.Proofs.WordRAM.Compile.CompXBCongrA.wireEval_gsupp_congr
    (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
    (keyIndNativeSigDdhAns keyIndAnsCap) (kiNRAns keyIndAnsCap)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite.keyIndNativeSigDdhAns_iff_kiNRAns
      tightWidths keyIndAnsCap)
    (kiTComp w hw c)
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin.canonKiTrunc_queriesIn
      (pqBaseSampFn w hw) tightWidths c) ρ

private theorem exactX_handle_eq_kiTX (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (st : sig1KeyActiveKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw)
      (canonKiTSigR S b w hw).handle (.cons st (.cons q .nil)) =
      kiTX w hw (sig1KeyKindHandleCH S b) (.cons st (.cons q .nil)) := rfl

attribute [local irreducible] kiLX kiLSupp kiGX kiGSupp kiPX kiPSupp
set_option allowUnsafeReducibility true in attribute [local irreducible] kiTSupp
set_option allowUnsafeReducibility true in attribute [local irreducible] kiTX

private theorem liftNoFgArm_bound {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy)}
    {pay : PayAtomic.denote} {st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    {q : ((pqKeyIndCodec S).Q).denote} {xPay : qPayTy.denote} {Bp Ba B : ℕ}
    (hx : projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil)))) = xPay)
    (hp : exprExtra (pqEMF w) payE (.cons pay (.cons st (.cons q .nil))) ≤ Bp)
    (ha : kiLX w hw arm (.cons (projVal stTy st.1) (.cons xPay .nil)) ≤ Ba)
    (hB : Bp + Ba ≤ B) :
    kiTX w hw (liftSigDdhNoFgArm S payE arm) (.cons pay (.cons st (.cons q .nil))) ≤ B := by
  rw [← hx] at ha
  exact (kiTX_liftSigDdhNoFgArm_le hw payE arm pay st q hp ha).trans hB

private theorem liftSessArm_bound {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy))}
    {pay : PayAtomic.denote} {st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    {q : ((pqKeyIndCodec S).Q).denote} {xPay : qPayTy.denote} {Bp Ba B : ℕ}
    (hx : projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil)))) = xPay)
    (hp : exprExtra (pqEMF w) payE (.cons pay (.cons st (.cons q .nil))) ≤ Bp)
    (ha : kiLX w hw arm
      (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (.cons xPay .nil)) ≤ Ba)
    (hB : Bp + Ba ≤ B) :
    kiTX w hw (liftSigDdhSessArm S payE arm) (.cons pay (.cons st (.cons q .nil))) ≤ B := by
  rw [← hx] at ha
  exact (kiTX_liftSigDdhSessArm_le hw payE arm pay st q hp ha).trans hB

private theorem kiTSupp_noFgArm_eq {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [stTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy stTy)}
    {pay : PayAtomic.denote} {st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    {q : ((pqKeyIndCodec S).Q).denote}
    {out : ((pqKeyIndCodec S).R).denote × (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    (hout : out ∈ kiTSupp w hw (liftSigDdhNoFgArm S payE arm)
      (.cons pay (.cons st (.cons q .nil))))
    {xPay : qPayTy.denote}
    (hx : projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil)))) = xPay) :
    ∃ r ∈ kiLSupp w hw arm (.cons (projVal stTy st.1) (.cons xPay .nil)),
      out = (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1,
        (embedVal stTy r.2, st.2)) := by
  rw [← hx]
  exact mem_kiTSupp_liftSigDdhNoFgArm hw payE arm pay st q hout

private theorem kiTSupp_sessArm_eq {S : Setup} {w : ℕ} (hw : 0 < w)
    {stTy qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {PayAtomic : Ty pqAtomicSig}
    {payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy)}
    {arm : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps
      _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface [.prod stTy fgSessCtrTy, qPayTy]
      (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy (.prod stTy fgSessCtrTy))}
    {pay : PayAtomic.denote} {st : (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    {q : ((pqKeyIndCodec S).Q).denote}
    {out : ((pqKeyIndCodec S).R).denote × (Ty.prod (embedTy stTy) fgShadowAtomicTy).denote}
    (hout : out ∈ kiTSupp w hw (liftSigDdhSessArm S payE arm)
      (.cons pay (.cons st (.cons q .nil))))
    {xPay : qPayTy.denote}
    (hx : projVal qPayTy (payE.eval (.cons pay (.cons st (.cons q .nil)))) = xPay) :
    ∃ r ∈ kiLSupp w hw arm
      (.cons (projVal stTy st.1, projVal fgSessCtrTy (st.2.1, st.2.2.1)) (.cons xPay .nil)),
      out = (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1,
        (embedVal stTy r.2.1,
          ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, st.2.2.2)))) := by
  rw [← hx]
  exact mem_kiTSupp_liftSigDdhSessArm hw payE arm pay st q hout

private theorem sigNoFg_done {st : sig1KeyActiveKindStTy.denote} {r : S1ARS.denote}
    (hst : SigStateShort st) (h1 : LegacyRespShort r.1) (h2 : KiSimShort r.2.2.1)
    (h3 : r.2.2.2.2.1.length ≤ 32)
    (h4 : ∀ fg ∈ r.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) :
    KeyIndRespShort (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1) ∧
      SigStateShort (embedVal sig1KeyActiveStTy r.2, st.2) :=
  ⟨keyIndRespShort_embedVal h1, by unfold SigStateShort; rw [projVal_embedVal]; exact ⟨h2, h3, h4, hst.2.2.2⟩⟩

private theorem sigSess_done {st : sig1KeyActiveKindStTy.denote}
    {r : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy.denote ×
      sig1KeyActiveStTy.denote × fgSessCtrTy.denote}
    (hst : SigStateShort st) (h1 : LegacyRespShort r.1) (h2 : KiSimShort r.2.1.2.1)
    (h3 : r.2.1.2.2.2.1.length ≤ 32)
    (h4 : ∀ fg ∈ r.2.1.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (h5 : ∀ se ∈ r.2.2.1, FgEntryShort se.2) :
    KeyIndRespShort (embedVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy r.1) ∧
      SigStateShort (embedVal sig1KeyActiveStTy r.2.1,
        (embedVal fgSessCtrTy r.2.2).1, (embedVal fgSessCtrTy r.2.2).2, st.2.2.2) := by
  refine ⟨keyIndRespShort_embedVal h1, ?_⟩
  unfold SigStateShort; rw [projVal_embedVal]
  refine ⟨h2, h3, h4, ?_, hst.2.2.2.2.1, hst.2.2.2.2.2⟩
  change ∀ se ∈ projVal (.list seqFgEntryTy) (embedVal (.list seqFgEntryTy) r.2.2.1), FgEntryShort se.2
  rw [projVal_embedVal]; exact h5

private theorem sigWrapNoFg_mem {qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {w : ℕ}
    (hw : 0 < w)
    {gdhBody : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty →
      Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy →
      Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
        [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhState2Ty)}
    {st : sig1KeyActiveStTy.denote} {x : qPayTy.denote} {out : S1ARS.denote}
    (hy : out ∈ kiLSupp w hw (sigWrapGdh2NoFgLeg gdhBody) (.cons st (.cons x .nil)))
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hb : ∀ paV : _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty.denote, Params2Short paV →
      ∀ r ∈ kiGSupp w hw (gdhBody .zero .zero .zero (.succ .zero))
        (.cons st.2.1.1 (.cons st.2.1 (.cons paV (.cons st.2 (.cons st (.cons x .nil)))))),
        LegacyRespShort r.1 ∧ KiSimShort r.2.2) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.2.1 ∧ out.2.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) :=
  mem_kiLSupp_sigWrapGdh2NoFgLeg hw gdhBody st x hsm hpk hfg hb hy

private theorem sigWrapBase_mem {qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {w : ℕ}
    (hw : 0 < w)
    (body : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
        [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy))
    {st : sig1KeyActiveStTy.denote} {x : qPayTy.denote} {out : S1ARS.denote}
    (hy : out ∈ kiLSupp w hw (sigWrapGdh2NoFgLeg fun pa2 sm bSt u =>
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm (body bSt u)) (.cons st (.cons x .nil)))
    (hsm : KiSimShort st.2.1) (hpk : st.2.2.2.1.length ≤ 32)
    (hfg : ∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64)
    (hbody : ∀ (ρ' : Env [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]) r,
      r ∈ kiPSupp w hw (body .zero (.succ .zero)) ρ' → KiBaseShort (ρ'.get .zero) →
      LegacyRespShort r.1 ∧ KiBaseShort r.2) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.2.1 ∧ out.2.2.2.2.1.length ≤ 32 ∧
      (∀ fg ∈ out.2.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) :=
  sigWrapNoFg_mem hw hy hsm hpk hfg fun _ _ _ h => by
    obtain ⟨c1, -, c2⟩ := by
      refine mem_kiGSupp_wrapBase2 hw
        (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy])
        (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy])
        .zero .zero _ _ ?_ (fun r hc => ?_) h
      · exact hsm
      · exact hbody _ r hc hsm.1
    exact ⟨c1, c2⟩

private theorem sigWrapBase_le {qPayTy : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} {w : ℕ}
    (hw64 : 64 ≤ w)
    (body : Var [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy →
      Var [sig1KeyActiveStTy, qPayTy] qPayTy →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
        [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy]
        (.prod _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespTy
          _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy))
    (st : sig1KeyActiveStTy.denote) (x : qPayTy.denote) (hpk : st.2.2.2.1.length ≤ 32)
    (hzero : ∀ ρ', kiPX w (by omega) (body .zero (.succ .zero)) ρ' ≤ 0) :
    kiLX w (by omega) (sigWrapGdh2NoFgLeg fun pa2 sm bSt u =>
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.wrapBase2 pa2 sm (body bSt u)) (.cons st (.cons x .nil)) ≤ 100000 :=
  kiLX_sigWrapGdh2NoFgLeg_le hw64 _ st x (B := 0)
    (fun _ _ => kiGX_wrapBase2_le (by omega)
      (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy])
      (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, qPayTy])
      .zero .zero _ _ (hzero _)) hpk

set_option linter.constructorNameAsVariable false in
/-- **`canonKiTSigR.init` establishes `SigStateShort` unconditionally** for every `pk : Bytes`
(via `clampIn1` clamping `pk` to `pk.take 32`). -/
theorem canonKiTSig_init_short_any (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (pk : Bytes)
    {v : Unit × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hw).init (.cons pk .nil))) :
    SigStateShort v.2 := by
  have hv' : v ∈ kiTSupp w hw (clampPhase1 (sig1KeyKindInitC S b)) (.cons pk .nil) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (clampPhase1 (sig1KeyKindInitC S b)) (.cons pk .nil)]
  change v ∈ kiTSupp w hw
    (.bind (.ret (clampFixedE (PB 32) (.var .zero))) (compRename renClamp1 (sig1KeyKindInitC S b)))
    (.cons pk .nil) at hv'
  obtain ⟨pkC, hpkC, hv1⟩ := mem_kiTSupp_bind hw _ _ _ hv'
  have epkC : pkC = List.take 32 pk := mem_kiTSupp_ret hw _ _ hpkC
  rw [kiTSupp_compRename hw (sig1KeyKindInitC S b) renClamp1 (.cons pkC .nil)
    (.cons pkC (.cons pk .nil)) (fun u => by cases u with | zero => rfl | succ u' => cases u')] at hv1
  exact mem_kiTSupp_sig1KeyKindInitC S b hw pkC (epkC ▸ List.length_take_le 32 pk) hv1

/-- **`canonKiTSigR.handle` preserves `SigStateShort` and produces `KeyIndRespShort` responses**
(`NoDhSecretsKeyInd v.1` and `5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010`, directly discharging
`PqPhaseCodecAt.keyInd_dsStep_at`'s `hResp` premise!) **unconditionally** for every `t` with
`((keyIndGame S).encQ t).length ≤ n`. -/
theorem canonKiTSig_handle_short (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : n ≤ ramWireMax) (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    {v : ((pqKeyIndCodec S).R).denote × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval (canonKiTSigR S b w hw).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧
      5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧ SigStateShort v.2 := by
  have hv' : v ∈ kiTSupp w hw (sig1KeyKindHandleCH S b) (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    rwa [← kiTComp_gsupp_eq_kiTSupp hw (sig1KeyKindHandleCH S b) _]
  clear hv
  suffices hs : KeyIndRespShort v.1 ∧ SigStateShort v.2 by
    have hnd := noDhSecretsKeyInd_of_respShort hs.1
    have htm := keyIndRSer_time_le_1200k w (π := []) (by simp) t hs.1
    exact ⟨hs.1, hnd, by omega, hs.2⟩
  let f := keyIndKFuelsOfBudget S b
  let st0 := projVal sig1KeyActiveStTy st.1
  let sc0 := projVal fgSessCtrTy (st.2.1, st.2.2.1)
  have hfS0 : ∀ se ∈ sc0.1, FgEntryShort se.2 := hst.2.2.2.1
  unfold sig1KeyKindHandleCH at hv'; rw [kiTSupp_dispatchKeyIndQ] at hv'
  cases t with
  | initPrin u =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := u.val) rfl
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_sigKindInitPrinLeg f.kOn hw st0 u.val hst.1 hst.2.1 hst.2.2.1 hr
    exact sigNoFg_done hst h1 h2 h3 h4
  | corruptIK u =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := u.val) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapBase_mem hw (fun bSt u => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB f.kOn bSt u) hr hst.1 hst.2.1 hst.2.2.1
      (fun ρ' _ hc hb => mem_kiPSupp_corruptB f.kOn hw .zero (.succ .zero) ρ' hb hc)
    exact sigNoFg_done hst h1 h2 h3 h4
  | genSPK u j =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := (u.val, j.val)) rfl
    obtain ⟨h1, h2, h3, h4⟩ := mem_kiLSupp_sigKindGenSpkLegH f.kOn hw st0 (u.val, j.val) hst.1 hst.2.1 hst.2.2.1 hr
    exact sigNoFg_done hst h1 h2 h3 h4
  | genOPK u j o =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := (u.val, (j.val, o.val))) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapNoFg_mem hw hr hst.1 hst.2.1 hst.2.2.1
      (fun _ hpa _ h => by
        obtain ⟨c1, -, c2⟩ := by
          refine mem_kiGSupp_wrapSim2 hw
            (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            .zero _ _ (fun _ hc => ?_) h
          refine mem_kiGSupp_genOpkGdh2B f.kOn hw
            (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₃ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy,
              sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₄ := [sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)]) .zero .zero .zero (.succ .zero) _ ?_ ?_ ?_ hc
          · exact hpa
          · exact hst.1
          · exact hst.1.1
        exact ⟨c1, c2⟩)
    exact sigNoFg_done hst h1 h2 h3 h4
  | initiateOPK u i bu =>
    set buLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy (_root_.ReductionDsl.bundleV bu)
    obtain ⟨r, hr, rfl⟩ := kiTSupp_sessArm_eq hw hv' (xPay := (u.val, (i.val, buLeg))) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_sigKindInitiateSessLegH S f true hw (st0, sc0) (u.val, (i.val, buLeg)) hst.1 hst.2.1 hst.2.2.1 hfS0 hr
    exact sigSess_done hst h1 h2 h3 h4 h5
  | initiateNoOPK u i bu =>
    set buLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy (_root_.ReductionDsl.bundleV bu)
    obtain ⟨r, hr, rfl⟩ := kiTSupp_sessArm_eq hw hv' (xPay := (u.val, (i.val, buLeg))) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_sigKindInitiateSessLegH S f false hw (st0, sc0) (u.val, (i.val, buLeg)) hst.1 hst.2.1 hst.2.2.1 hfS0 hr
    exact sigSess_done hst h1 h2 h3 h4 h5
  | acceptOPK k j o h =>
    set hdrLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.handshakeHdrTy (_root_.ReductionDsl.hdrV h)
    obtain ⟨r, hr, rfl⟩ := kiTSupp_sessArm_eq hw hv' (xPay := (k.val, (j.val, (o.val, hdrLeg)))) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_sigKindAcceptOpkSessLegH S f hw (st0, sc0) (k.val, (j.val, (o.val, hdrLeg))) hst.1 hst.2.1 hst.2.2.1 hfS0 (keyIndGame_acceptOPK_kemCt_len_le hn hq) hr
    exact sigSess_done hst h1 h2 h3 h4 h5
  | acceptNoOPK k j l h =>
    set hdrLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.handshakeHdrTy (_root_.ReductionDsl.hdrV h)
    obtain ⟨r, hr, rfl⟩ := kiTSupp_sessArm_eq hw hv' (xPay := (k.val, (j.val, (l.val, hdrLeg)))) rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_kiLSupp_sigKindAcceptNoOpkSessLegH S f hw (st0, sc0) (k.val, (j.val, (l.val, hdrLeg))) hst.1 hst.2.1 hst.2.2.1 hfS0 (keyIndGame_acceptNoOPK_kemCt_len_le hn hq) hr
    exact sigSess_done hst h1 h2 h3 h4 h5
  | testSession sid =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := _) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapBase_mem hw (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB f.kOn bSt sid) hr hst.1 hst.2.1 hst.2.2.1
      (fun ρ' _ hc hb => mem_kiPSupp_testB f.kOn hw .zero (.succ .zero) ρ' hb hc)
    exact sigNoFg_done hst h1 h2 h3 h4
  | roQuery sec =>
    exact mem_kiTSupp_sigKindRoArm S f hw sec st _ hst hv'
  | revealDhSecrets =>
    have e0 := mem_kiTSupp_ret hw _ _ hv'; subst e0; exact ⟨trivial, hst⟩
  | revealSessionKey sid =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := _) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapBase_mem hw (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB f.kOn bSt sid) hr hst.1 hst.2.1 hst.2.2.1
      (fun ρ' _ hc hb => mem_kiPSupp_revealB f.kOn hw .zero (.succ .zero) ρ' hb hc)
    exact sigNoFg_done hst h1 h2 h3 h4
  | registerKey sk =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := sk) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapNoFg_mem hw hr hst.1 hst.2.1 hst.2.2.1
      (fun _ _ _ h => by
        obtain ⟨c1, -, c2⟩ := by
          refine mem_kiGSupp_wrapSim2 hw
            (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
            .zero _ _ (fun _ hc => ?_) h
          refine mem_kiGSupp_registerGdhB hw
            (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
            (Γ₃ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy,
              _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy,
              sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
            (Γ₄ := [sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32]) .zero .zero (.succ .zero) _ ?_ ?_ hc
          · exact hst.1
          · exact hst.1.1
        exact ⟨c1, c2⟩)
    exact sigNoFg_done hst h1 h2 h3 h4
  | revealSpkSk u j =>
    obtain ⟨r, hr, rfl⟩ := kiTSupp_noFgArm_eq hw hv' (xPay := (u.val, j.val)) rfl
    obtain ⟨h1, h2, h3, h4⟩ := sigWrapBase_mem hw (fun bSt x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB f.kOn bSt x) hr hst.1 hst.2.1 hst.2.2.1
      (fun ρ' _ hc hb => mem_kiPSupp_revealSpkB f.kOn hw .zero (.succ .zero) ρ' hb hc)
    exact sigNoFg_done hst h1 h2 h3 h4

/-- **Per-kind `0` (`online`) dynamic `exactX` bound for `canonKiTSigR.handle`:**
`≤ 330_000_000 * min b.q_on b.q_total + 930_000 * min b.q_ro b.q_total + 600_000_000`. -/
theorem canonKiTSig_exactX_handle_kind0 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTSigR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      330000000 * min b.q_on b.q_total + 930000 * min b.q_ro b.q_total + 600_000_000 := by
  have hw0 : 0 < w := by omega
  rw [exactX_handle_eq_kiTX S b hw0 st ((pqKeyIndCodec S).qenc t)]
  have ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hFit
  let f := keyIndKFuelsOfBudget S b
  have hkFg : f.kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total := Nat.min_le_right _ _
  have hkOn : f.kOn = min b.q_on b.q_total := rfl
  have hfinId : ∀ (u : Fin S.N_id) (st' : sig1KeyActiveKindStTy.denote) (q' : (pqKeyIndCodec S).Q.denote),
      exprExtra (pqEMF w) (aop (.finVal S.N_id) .v0) (.cons u (.cons st' (.cons q' .nil))) ≤ 10000 :=
    fun u _ _ => by dsimp only [aop, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, Expr.v0, exprExtra, Expr.eval, Env.get]; rw [Nat.zero_add]; exact pqEMF_opX_finVal_le_10k hw64 hId u
  unfold sig1KeyKindHandleCH; dsimp only; rw [kiTX_dispatchKeyIndQ]
  cases t with
  | initPrin u =>
    exact liftNoFgArm_bound hw0 (xPay := u.val) (Bp := 10000) (Ba := 21000000) rfl (hfinId u _ _)
      (kiLX_sigKindInitPrinLeg_le _ hw64 hw192 _ _) (by omega)
  | corruptIK u =>
    exact liftNoFgArm_bound hw0 (xPay := u.val) (Bp := 10000) (Ba := 100000) rfl (hfinId u _ _)
      (sigWrapBase_le hw64 (fun bSt u => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.corruptB f.kOn bSt u) _ _ hst.2.1
        (fun ρ' => kiPX_corruptB_le f.kOn hw0 .zero (.succ .zero) ρ')) (by omega)
  | genSPK u j =>
    exact liftNoFgArm_bound hw0 (xPay := (u.val, j.val)) (Bp := 20000) (Ba := 108000000) rfl
      ((exprExtra_finPairToNatE_le hw64 hId hRecv .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigKindGenSpkLegH_le _ hw64 hw192 _ _ hst.1 hst.2.1) (by omega)
  | genOPK u j o =>
    exact liftNoFgArm_bound hw0 (xPay := (u.val, (j.val, o.val))) (Bp := 30000) (Ba := 21100000) rfl
      ((exprExtra_finTripleToNatE_le hw64 hId hRecv hOpk .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigWrapGdh2NoFgLeg_le hw64 _ _ _ (B := 21000000)
        (fun _ _ => kiGX_wrapSim2_le hw0
          (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
          .zero _ _ (kiGX_genOpkGdh2B_le f.kOn hw64 hw192
            (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₃ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)])
            (Γ₄ := [sig1KeyActiveStTy, .prod .nat (.prod .nat .nat)]) .zero .zero .zero (.succ .zero) _)) hst.2.1) (by omega)
  | initiateOPK u i bu =>
    set buLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy (_root_.ReductionDsl.bundleV bu)
    exact liftSessArm_bound hw0 (xPay := (u.val, (i.val, buLeg))) (Bp := 20000) (Ba := 327000000 * f.kOn + 929000 * f.kFg + 350000000) rfl
      ((exprExtra_initPayToNatE_le hw64 hId hSendOpk .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigKindInitiateSessLegH_le S f true hw64 hw192 _ _ hst.1 hst.2.1) (by rw [hkOn]; omega)
  | initiateNoOPK u i bu =>
    set buLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.preKeyBundleTy (_root_.ReductionDsl.bundleV bu)
    exact liftSessArm_bound hw0 (xPay := (u.val, (i.val, buLeg))) (Bp := 20000) (Ba := 327000000 * f.kOn + 929000 * f.kFg + 350000000) rfl
      ((exprExtra_initPayToNatE_le hw64 hId hSendNoOpk .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigKindInitiateSessLegH_le S f false hw64 hw192 _ _ hst.1 hst.2.1) (by rw [hkOn]; omega)
  | acceptOPK k j o h =>
    set hdrLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.handshakeHdrTy (_root_.ReductionDsl.hdrV h)
    exact liftSessArm_bound hw0 (xPay := (k.val, (j.val, (o.val, hdrLeg)))) (Bp := 30000) (Ba := 143000000 * f.kOn + 929000 * f.kFg + 571000000) rfl
      ((exprExtra_accPayToNatE_le hw64 hId hRecv hOpk .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigKindAcceptOpkSessLegH_le S f hw64 hw192 _ _ hst.1 (keyIndGame_acceptOPK_kemCt_len_le hn hq)) (by rw [hkOn]; omega)
  | acceptNoOPK k j l h =>
    set hdrLeg := projVal _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.handshakeHdrTy (_root_.ReductionDsl.hdrV h)
    exact liftSessArm_bound hw0 (xPay := (k.val, (j.val, (l.val, hdrLeg)))) (Bp := 30000) (Ba := 143000000 * f.kOn + 929000 * f.kFg + 530000000) rfl
      ((exprExtra_accPayToNatE_le hw64 hId hRecv hNoOpk .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (kiLX_sigKindAcceptNoOpkSessLegH_le S f hw64 hw192 _ _ hst.1 (keyIndGame_acceptNoOPK_kemCt_len_le hn hq)) (by rw [hkOn]; omega)
  | testSession sid =>
    exact liftNoFgArm_bound hw0 (xPay := _) (Bp := 30000) (Ba := 100000) rfl
      ((exprExtra_finSidToNatExpr_le hw64 hFit .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (sigWrapBase_le hw64 (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.testB f.kOn bSt sid) _ _ hst.2.1
        (fun ρ' => kiPX_testB_le f.kOn hw0 .zero (.succ .zero) ρ')) (by omega)
  | roQuery sec => nomatch hk
  | revealDhSecrets =>
    rw [kiTX_ret, exprExtra_eq_zero_of_noOp (pqEMF w) _ rfl]; exact Nat.zero_le _
  | revealSessionKey sid =>
    exact liftNoFgArm_bound hw0 (xPay := _) (Bp := 30000) (Ba := 100000) rfl
      ((exprExtra_finSidToNatExpr_le hw64 hFit .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (sigWrapBase_le hw64 (fun bSt sid => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealB f.kOn bSt sid) _ _ hst.2.1
        (fun ρ' => kiPX_revealB_le f.kOn hw0 .zero (.succ .zero) ρ')) (by omega)
  | registerKey sk =>
    exact liftNoFgArm_bound hw0 (xPay := sk) (Bp := 0) (Ba := 41100000) rfl (by dsimp only [Expr.v0, exprExtra]; omega)
      (kiLX_sigWrapGdh2NoFgLeg_le hw64 _ _ _ (B := 41000000)
        (fun _ _ => kiGX_wrapSim2_le hw0
          (Γ₁ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
          .zero _ _ (kiGX_registerGdhB_le hw0 hw192
            (Γ₂ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
            (Γ₃ := [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndStateTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.simTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.params2Ty, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy, sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32])
            (Γ₄ := [sig1KeyActiveStTy, _root_.SignalPqxdh.LegacyCosted.B 32]) .zero .zero (.succ .zero) _)) hst.2.1) (by omega)
  | revealSpkSk u j =>
    exact liftNoFgArm_bound hw0 (xPay := (u.val, j.val)) (Bp := 20000) (Ba := 100000) rfl
      ((exprExtra_finPairToNatE_le hw64 hId hRecv .v0 _).trans (by dsimp only [Expr.v0, exprExtra]; omega))
      (sigWrapBase_le hw64 (fun bSt x => _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.revealSpkB f.kOn bSt x) _ _ hst.2.1
        (fun ρ' => kiPX_revealSpkB_le f.kOn hw0 .zero (.succ .zero) ρ')) (by omega)

/-- **Per-kind `1` (`roQuery`) dynamic `exactX` bound for `canonKiTSigR.handle`:**
`≤ 14_680_500 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
   929_000 * min b.q_on b.q_total + 30_000_000`. -/
theorem canonKiTSig_exactX_handle_kind1 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTSigR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      14680500 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
        929000 * min b.q_on b.q_total + 30000000 := by
  have hw0 : 0 < w := by omega
  rw [exactX_handle_eq_kiTX S b hw0 st ((pqKeyIndCodec S).qenc t)]
  unfold sig1KeyKindHandleCH
  dsimp only
  rw [kiTX_dispatchKeyIndQ]
  cases t with
  | roQuery sec =>
    exact kiTX_sigKindRoArm_le S _ hw64 hw192 sec st _ hst (keyIndGame_roQuery_len_le hn hq)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | initiateOPK _ _ _ | initiateNoOPK _ _ _
  | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ | testSession _ | revealDhSecrets | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ => nomatch hk

/-- **Uniform dynamic `exactX` bound for `canonKiTSigR.handle`:**
`exactX ≤ 4_000_000_000 * (b.q_total + 1)` across ALL queries (`kind = 0` and `kind = 1`). -/
theorem canonKiTSig_exactX_handle_unif (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
      (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
      (canonKiTSigR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      4000000000 * (b.q_total + 1) := by
  have hmOn : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hmOff : min b.q_ro b.q_total ≤ b.q_total := Nat.min_le_right _ _
  have hk01 : keyIndQueryKind t = 0 ∨ keyIndQueryKind t = 1 := by
    rcases h : keyIndQueryKind t with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk01 with hkind | hkind
  · refine (canonKiTSig_exactX_handle_kind0 S b hw64 hw192 hn hFit st t hkind hst hq).trans ?_
    omega
  · refine (canonKiTSig_exactX_handle_kind1 S b hw64 hw192 hn st t hkind hst hq).trans ?_
    have hb : bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) ≤
        3 * b.q_total + 2 := by
      have hlog : bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) ≤
          (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) + 1 :=
        Nat.add_le_add_right (Nat.log_le_self 2 _) 1
      omega
    omega

/-- Exposed nominal split-cost triple `(cFix, cOn, cOff)` for `sigKeyInd1KeyKindAtomicProgH`
(identical formula to `PqCanonSplitCosts.sigKeyInd1KeyKindAtomicProgH_splitCert`, marked `@[expose]`
so downstream leaf files can reduce `.cOn` / `.cOff` directly). -/
@[expose] def sigCanonSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let M_on := min b.q_on b.q_total
  let M_off := min b.q_ro b.q_total
  let M_dh := min M_on S.N_dh
  let M_sess := min M_on S.N_sess_tot
  let bAvl := bits (M_off + 2 * M_on + 1)
  { cFix := (22 * Nat.log 2 S.N_dh + 11 * M_on + 2922) + 10000
    cOn := 1336 * M_off + 22536 * M_on + 25100 * M_dh + 23100 * M_sess + 102226
    cOff := 4420 * bAvl + 1345 * M_on + 8820 }

theorem sigCanonSplitNums_costAtS_on_le (S : Setup) (b : QueryBudget)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (hk : keyIndQueryKind t = 0) :
    costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ (sigCanonSplitNums S b).cOn := by
  have h := Computational.Proofs.WordRAM.Form1.SigHKindHalts.sig1KeyKindHandleCH_costAtS_le S b st t
  rw [hk, Computational.Proofs.WordRAM.Form1.SigHKindHalts.sigHArmBound_zero] at h
  have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total :=
    Nat.min_le_right _ _
  dsimp only [sigKeyInd1KeyKindAtomicProgH]
  refine h.trans ?_
  dsimp only [sigCanonSplitNums,
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost.sigOnlineArmBudget,
    keyIndKFuelsOfBudget] at hkFg ⊢
  omega

theorem sigCanonSplitNums_costAtS_off_le (S : Setup) (b : QueryBudget)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (hk : keyIndQueryKind t = 1) :
    costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ (sigCanonSplitNums S b).cOff := by
  have h := Computational.Proofs.WordRAM.Form1.SigHKindHalts.sig1KeyKindHandleCH_costAtS_le S b st t
  rw [hk] at h
  dsimp only [sigKeyInd1KeyKindAtomicProgH]
  refine h.trans ((Computational.Proofs.WordRAM.Form1.SigHKindHalts.sigHArmBound_one_le S b).trans ?_)
  dsimp only [sigCanonSplitNums, keyIndKFuelsOfBudget]
  omega

/-- **Per-kind `0` (`online`) combined `35 * costAtS + exactX` body bound at `mult = 8120`** for
any split-cost triple `s` whose `cOn` bounds `costAtS` and contains `≥ 1336 * M_off + 102226`:
`≤ 8120 * s.cOn + 330_000_000 * min b.q_on b.q_total` (`12×` slack inside `4_000_000_000 * (mOn + 1)`!). -/
theorem canonKiTSig_body_le_kind0 (S : Setup) (b : QueryBudget) (s : ArmSplitNums) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hcOn : costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ s.cOn)
    (hSlOn : 1336 * min b.q_ro b.q_total + 102226 ≤ s.cOn)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * s.cOn + 330000000 * min b.q_on b.q_total := by
  have hT := (sigKH_toAuth_inRange S b).handle
  have hmul : costAtS (canonKiTSigR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      58 * costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiTSigR, reSampR]
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.costAtS_reSampC]
    exact canonKiTruncC_costAtS_le _ hT _
  have hx := canonKiTSig_exactX_handle_kind0 S b hw64 hw192 hn hFit st t hk hst hq
  omega

/-- Instantiated `kind = 0` body bound at `sigCanonSplitNums S b`. -/
theorem canonKiTSig_body_le_kind0_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 0)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * (sigCanonSplitNums S b).cOn + 330000000 * min b.q_on b.q_total :=
  canonKiTSig_body_le_kind0 S b (sigCanonSplitNums S b) hw64 hw192 hn hFit st t hk
    (sigCanonSplitNums_costAtS_on_le S b st t hk)
    (by dsimp only [sigCanonSplitNums]; omega) hst hq

/-- **Per-kind `1` (`roQuery`) combined `35 * costAtS + exactX` body bound at `mult = 8120`:**
`≤ 8120 * s.cOff` (fits inside `8120 * cOff` with **zero** additive constant, leaving 100% of
both `800_000_000` and L5's `400_000_000` spare!). -/
theorem canonKiTSig_body_le_kind1 (S : Setup) (b : QueryBudget) (s : ArmSplitNums) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hcOff : costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ s.cOff)
    (hSlOff : 4420 * bits (min b.q_ro b.q_total + 2 * min b.q_on b.q_total + 1) +
      1345 * min b.q_on b.q_total + 8820 ≤ s.cOff)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * s.cOff := by
  have hT := (sigKH_toAuth_inRange S b).handle
  have hmul : costAtS (canonKiTSigR S b w (by omega)).handle
      (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      58 * costAtS (sigKeyInd1KeyKindAtomicProgH S b).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) := by
    dsimp only [canonKiTSigR, reSampR]
    rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels.costAtS_reSampC]
    exact canonKiTruncC_costAtS_le _ hT _
  have hx := canonKiTSig_exactX_handle_kind1 S b hw64 hw192 hn st t hk hst hq
  omega

/-- Instantiated `kind = 1` body bound at `sigCanonSplitNums S b`. -/
theorem canonKiTSig_body_le_kind1_canon (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hk : keyIndQueryKind t = 1)
    (hst : SigStateShort st)
    (hq : ((keyIndGame S).encQ t).length ≤ n) :
    35 * costAtS (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega)))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w (by omega))
        (canonKiTSigR S b w (by omega)).handle
        (.cons st (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * (sigCanonSplitNums S b).cOff :=
  canonKiTSig_body_le_kind1 S b (sigCanonSplitNums S b) hw64 hw192 hn st t hk
    (sigCanonSplitNums_costAtS_off_le S b st t hk)
    (by dsimp only [sigCanonSplitNums]; omega) hst hq

end TopLevel

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX
