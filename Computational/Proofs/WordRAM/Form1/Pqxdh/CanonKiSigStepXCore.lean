/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon  -- proof-setup: allow-public-import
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
# Dynamic `exactX`, Per-Kind `stepFuel`, & State/Response Invariants for `canonKiTSigR` (#11, `CanonKiSigStepX`)

Untrusted, proof-side only. Discharges the dynamic `handle` obligations for leaf **`#11`
(`PQ-KI-SIM-sig`, `canonKiTSigR`)** and re-exports the shared `KeyInd` `kiEX`/`kiLX`/`kiGX`/`kiPX` engine, invariants, and
helper bounds from `CanonKiStepXCommon` (shared with `CanonKiGdhStepXCore`), retaining
`SigStateShort` and the `sig`-side GapDH arm bounds:

1. **Legacy-to-atomic `kiEX` / `kiLX` / `kiGX` / `kiPX` engine (`§1`):** homomorphic `exprExtra`,
   `exactX`, and `gsupp` combinators across `AtomicLift.mapExpr` / `mapComp tlSigDdhKeyInd`,
   `liftGdhToSigDdh = liftGdhComp`, `s1Prim = liftGdhComp ∘ gPrim`, `dispatchKeyIndQ`,
   `liftSigDdhNoFgArm`, `liftSigDdhSessArm`, and `KeyInd` wire-length extraction.
2. **Shared `KeyInd` state, query, & response invariants (`§2`):** `KiBaseShort`, `KiSimShort`,
   `KiShadowShort`, `SigStateShort`, `KeyIndQueryBundleFullShort` (matching L5 `B5-part1` 1:1),
   `KeyIndRespShort`, `NoDhSecretsKeyInd`, and `keyIndRSer` bit/time bounds (`≤ 1,200,000`).
3. **Shared primitive, GapDH, & AVL RO helper bounds (`§3`):** `kiPX` / `kiGX` / `kiTX` +
   postcondition preservation for all hoisted `KeyIndHoist` helpers, `fgPatchShadowC`,
   `roParsedShadowAtomicC`, and shared `gdh` arms (`corruptB`, `testB`, `revealB`, `revealSpkB`,
   `registerGdhB`, `genOpkGdh2B`, `genSpkGdh2B`, `acceptOpkGdh2ShadowBH`,
   `acceptNoOpkGdhShadowBH`, `initiateGdh2ShadowBH`).
4. **`sig`-specific legs (`§4`):** `sig1KeyKindInitC`, `sigKindInitPrinLeg`, `sigKindGenSpkLeg`,
   `extract1KeyActiveHC`, `sigWrapGdh2NoFgLeg`, `sigKindInitiateSessLegH`,
   `sigKindAcceptOpkSessLegH`, `sigKindAcceptNoOpkSessLegH`, `sigKindRoArm`.
5. **Top-level `#11` theorems (`§5`):** `canonKiTSig_init_short`, `canonKiTSig_handle_short`,
   per-kind (`kind = 0` and `kind = 1`) and uniform (`≤ 4_000_000_000 * (b.q_total + 1)`)
   `exactX` bounds, `stepFuel` bounds at `mult = 8120` (valid for both `215` and L5 `(280, 100)`
   slopes), and `canonKiTSig_compXB_handle`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore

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

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (BundleValShort DrKeyShort
  FgEntryShort FgPosShort HdrValShort KiBaseShort KiLogShort KiShadowShort KiSimShort LegacyRespShort
  OpkEntryShort Params2Short PrinEntryShort SpkEntryShort eval_v_step eval_v_zero ite_bytes_len_le
  kiEX kiEX_and kiEX_bool kiEX_eCaseOpt kiEX_encEC kiEX_encKEM kiEX_eqU32_le kiEX_eq_zero_of_noOp
  kiEX_fst kiEX_inl kiEX_inr kiEX_ite kiEX_kyberCheckE_le kiEX_lenB kiEX_litB_eq kiEX_nat
  kiEX_natEq kiEX_nonZero32_le kiEX_none kiEX_not kiEX_optU32Eq_le kiEX_pair kiEX_snd kiEX_some
  kiEX_takeKB kiEX_u32OfNat kiEX_v kiGSupp kiGSupp_gPrim kiGX kiGX_bindV_le kiGX_bind_computePosC_le
  kiGX_bind_qKemDecaps_le kiGX_bind_qPow8_32_le kiGX_bind_qX25519_32_le kiGX_bind_qX25519_zero_le
  kiGX_caseOptV
  kiGX_chooseInitRandHC_le kiGX_chooseRespRandHC_le kiGX_computeOptPosInitC_le kiGX_computePosC_le
  kiGX_fgPatchShadowC_le kiGX_gPrim kiGX_ite kiGX_letV kiGX_mkSecretPosC_le kiGX_ret
  kiPX_bundleP8C_le kiPX_checkProvHC_le kiPX_findHonestHC_le kiPX_honestPeerHC_le
  kiPX_koskBundleOkPowsHC_le kiPX_koskSenderOkPowsHC_le kiPX_lookupSpkSkHC_le kiPX_qIsCanonical_32
  kiPX_qKemDecaps_lin kiPX_qKemEncaps_1568 kiPX_qKemKeyGen_64 kiPX_qPow8_32 kiPX_qSigSign_lin
  kiPX_qSigVerify_lin kiPX_qX25519Base_32 kiPX_qX25519_32 kiPX_resolveSigPkHC_le kiPX_sBytes32_le
  kiPX_sRandom64_le mem_eMap_eval mem_kiGSupp_bindV mem_kiGSupp_caseOptV
  mem_kiGSupp_chooseInitRandHC mem_kiGSupp_chooseRespRandHC mem_kiGSupp_computeOptPosInitC
  mem_kiGSupp_computePosC mem_kiGSupp_fgPatchShadowC mem_kiGSupp_fgPatchShadowC_dk mem_kiGSupp_ite
  mem_kiGSupp_letV mem_kiGSupp_mkSecretPosC mem_kiGSupp_ret mem_kiPSupp_bundleP8C
  mem_kiPSupp_lookupSpkSkHC_len mem_kiPSupp_qKemDecaps_len mem_kiPSupp_qKemEncaps_len
  mem_kiPSupp_qKemKeyGen_len mem_kiPSupp_qPow8_len mem_kiPSupp_qSigSign_len
  mem_kiPSupp_qX25519Base_len mem_kiPSupp_qX25519_len mem_kiPSupp_resolveSigPkHC_len
  mem_kiPSupp_sBytes32_len mem_kiPSupp_sRandom64_len mem_of_eFind_eq_some opX_litB_32_32_le
  opX_litB_32_nil_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle

/-! ## 2. `sig`-Specific Reachable-State Invariant (`SigStateShort`) -/

public section Invariants

/-- Full reachable-state invariant on `sig1KeyActiveKindStTy.denote` (`canonKiTSigR.σ`). -/
@[expose] def SigStateShort (s : sig1KeyActiveKindStTy.denote) : Prop :=
  let st := projVal sig1KeyActiveStTy s.1
  KiSimShort st.2.1 ∧
    st.2.2.2.1.length ≤ 32 ∧
    (∀ fg ∈ st.2.2.2.2.2, fg.1.length ≤ 1569 ∧ fg.2.length ≤ 64) ∧
    KiShadowShort s.2

end Invariants

/-! ## 3. `sig`-Specific GapDH Arm Bounds (`genOpkGdh2B`, `genSpkGdh2BH`, `accept*`, `initiate*`) -/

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

attribute [local irreducible] CanonKiStepXCommon.kiPSupp CanonKiStepXCommon.kiGSupp
  CanonKiStepXCommon.kiLSupp

theorem kiGX_genOpkGdh2B_le (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat (.prod .nat .nat))) (ρ : Env Δ) :
    kiGX w (by omega) (genOpkGdh2B K pa sm bSt x) ρ ≤ 21000000 := by
  have hw0 : 0 < w := by omega
  unfold genOpkGdh2B
  rw [kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl]
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
    refine (Nat.add_le_add_left (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _
      (B₁ := 1442) (B₂ := 20400000)
      (by rw [kiGX_gPrim]; exact kiPX_sBytes32_le hw0 _)
      fun opkSkRaw hsk => ?_) _) _).trans (by omega)
    have hsk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 sBytes32 _) opkSkRaw).mp hsk
    have l_sk := mem_kiPSupp_sBytes32_len hw0 _ hsk'
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 50000) ?_
      fun opkPkRaw _ => ?_).trans (by omega)
    · rw [kiGX_gPrim]
      exact (kiPX_qX25519Base_32 hw0 hw192 _ _ (by exact l_sk.le)).trans
        (by change 0 + 20300000 ≤ 20300000; omega)
    · rw [kiGX_letV, kiGX_letV, kiGX_ret,
        kiEX_eq_zero_of_noOp w (.ite _ (pa2V _) _) rfl,
        kiEX_eq_zero_of_noOp w (.pair _ _) rfl,
        kiEX_ite, kiEX_v, kiEX_v, kiEX_litB_eq]
      have hl := opX_litB_32_nil_le hw64
      omega

theorem mem_kiGSupp_genOpkGdh2B (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat (.prod .nat .nat))) (ρ : Env Δ)
    (hpa : Params2Short (ρ.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw (genOpkGdh2B K pa sm bSt x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 := by
  unfold genOpkGdh2B at hy
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm⟩
  · have h2 := mem_kiGSupp_letV hw _ _ ρ h1
    obtain ⟨skR, hskR, h3⟩ := mem_kiGSupp_bindV hw _ _ _ h2
    obtain ⟨pkR, hpkR, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
    have h5 := mem_kiGSupp_letV hw _ _ _ h4
    have h6 := mem_kiGSupp_letV hw _ _ _ h5
    have e0 := mem_kiGSupp_ret hw _ _ h6; subst e0
    have hskR' := (Set.ext_iff.mp (kiGSupp_gPrim hw sBytes32 _) skR).mp hskR
    have hpkR' := (Set.ext_iff.mp (kiGSupp_gPrim hw (qX25519Base (.var .zero)) _) pkR).mp hpkR
    have l_sk := mem_kiPSupp_sBytes32_len hw _ hskR'
    have l_pk := mem_kiPSupp_qX25519Base_len hw _ _ hpkR'
    refine ⟨ite_bytes_len_le _ hpa.2.1 l_pk,
      ⟨hb.1, hb.2.1, ?_, hb.2.2.2.1, hb.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩
    intro o ho
    rcases List.mem_cons.mp ho with rfl | hm
    · exact ⟨ite_bytes_len_le _ (by change ([] : Bytes).length ≤ 32; simp) l_sk.le,
        ite_bytes_len_le _ hpa.2.1 l_pk⟩
    · exact hb.2.2.1 o hm

theorem kiGX_genSpkGdh2BH_le (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (hpa : Params2Short (ρ.get (Ext.wk pa))) (hb : KiBaseShort (ρ.get (Ext.wk bSt))) :
    kiGX w (by omega) (genSpkGdh2BH K pa sm bSt x) ρ ≤ 107000000 := by
  have hw0 : 0 < w := by omega
  unfold genSpkGdh2BH
  rw [kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl]
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl]
    rcases hue : (eFind K (stPrin (v bSt)) _).eval ρ with _ | ue
    · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
    · rw [Option.elim, kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
      have hpe := hb.1 ue (mem_of_eFind_eq_some K _ _ ρ hue)
      refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (kiGX_bindV_le hw0 _ _ _ (B₁ := 1442) (B₂ := 106800000)
          (by rw [kiGX_gPrim]; exact kiPX_sBytes32_le hw0 _)
          fun spkSkRaw hsk => ?_) _) _) _).trans (by omega)
      have hsk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 sBytes32 _) spkSkRaw).mp hsk
      have l_sk := mem_kiPSupp_sBytes32_len hw0 _ hsk'
      refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20300000) (B₂ := 86500000) ?_
        fun spkPkRaw hpk => ?_).trans (by omega)
      · rw [kiGX_gPrim]
        exact (kiPX_qX25519Base_32 hw0 hw192 _ _ (by exact l_sk.le)).trans
          (by change 0 + 20300000 ≤ 20300000; omega)
      · have hpk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 (qX25519Base (.var .zero)) _) spkPkRaw).mp hpk
        have l_pk := mem_kiPSupp_qX25519Base_len hw0 _ _ hpk'
        rw [kiGX_letV, kiGX_letV, kiEX_ite, kiEX_v, kiEX_v, kiEX_litB_eq,
          kiEX_eq_zero_of_noOp w (.ite _ (pa2V _) _) rfl]
        have hl := opX_litB_32_nil_le hw64
        let isTV : Bool := ((eCaseOpt (pa2SpkTarget (v pa)) (.bool false)
          fun sp => nat2Eq (v x) (v sp)).eval (.cons ue ρ))
        let spkPkV : Bytes := if isTV then (ρ.get (Ext.wk pa)).2.1 else spkPkRaw
        have l_spkPk : spkPkV.length ≤ 32 := ite_bytes_len_le isTV hpa.2.1 l_pk
        refine (Nat.add_le_add (by change 0 + max _ 0 ≤ 46818; omega)
          (Nat.add_le_add (by rfl : 0 ≤ 0)
            (kiGX_bindV_le hw0 _ _ _ (B₁ := 5500) (B₂ := 86400000)
              (by rw [kiGX_gPrim]; exact kiPX_sRandom64_le hw0 _)
              fun rSpk hrSpk => ?_))).trans (by omega)
        have hrSpk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 sRandom64 _) rSpk).mp hrSpk
        have l_rSpk := mem_kiPSupp_sRandom64_len hw0 _ hrSpk'
        refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20500000) (B₂ := 65900000) ?_
          fun spkSig _ => ?_).trans (by omega)
        · rw [kiGX_gPrim]
          refine (kiPX_qSigSign_lin hw0 hw192 33 (by decide) _ _).trans ?_
          rw [kiEX_pair, kiEX_pair, kiEX_encEC, kiEX_takeKB,
            kiEX_eq_zero_of_noOp w (peSecIKAsign _) rfl,
            kiEX_eq_zero_of_noOp w (v _) rfl,
            kiEX_eq_zero_of_noOp w (v _) rfl]
          have l_sign : ue.2.2.2.1.length ≤ 32 := hpe.2.2.1
          have l_tk := List.length_take_le 32 spkPkV
          have l_enc : (TAG_EC_DJB :: List.take 32 spkPkV).length =
            (List.take 32 spkPkV).length + 1 := rfl
          change (0 + ((0 + (38 * spkPkV.length + 66) +
              (38 * (List.take 32 spkPkV).length + 66)) + 0)) +
            2205 * (ue.2.2.2.1.length + (TAG_EC_DJB :: List.take 32 spkPkV).length + rSpk.length) +
            20212000 ≤ 20500000
          omega
        · refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 5500) (B₂ := 65850000)
            (by rw [kiGX_gPrim]; exact kiPX_sRandom64_le hw0 _)
            fun seed hseed => ?_).trans (by omega)
          have hseed' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 sRandom64 _) seed).mp hseed
          have l_seed := mem_kiPSupp_sRandom64_len hw0 _ hseed'
          refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 41300000) (B₂ := 24500000) ?_
            fun kp hkp => ?_).trans (by omega)
          · rw [kiGX_gPrim]
            exact (kiPX_qKemKeyGen_64 hw0 hw192 _ _ (by exact l_seed.le)).trans
              (by change 0 + 41300000 ≤ 41300000; omega)
          · have hkp' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 (qKemKeyGen (.var .zero)) _) kp).mp hkp
            have l_kp := mem_kiPSupp_qKemKeyGen_len hw0 _ _ hkp'
            refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 5500) (B₂ := 24400000)
              (by rw [kiGX_gPrim]; exact kiPX_sRandom64_le hw0 _)
              fun rPq hrPq => ?_).trans (by omega)
            have hrPq' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 sRandom64 _) rPq).mp hrPq
            have l_rPq := mem_kiPSupp_sRandom64_len hw0 _ hrPq'
            refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 24100000) (B₂ := 100) ?_
              fun pqSig _ => ?_).trans (by omega)
            · rw [kiGX_gPrim]
              refine (kiPX_qSigSign_lin hw0 hw192 1569 (by decide) _ _).trans ?_
              rw [kiEX_pair, kiEX_pair, kiEX_encKEM, kiEX_takeKB,
                kiEX_eq_zero_of_noOp w (peSecIKAsign _) rfl,
                kiEX_eq_zero_of_noOp w (.fst _) rfl,
                kiEX_eq_zero_of_noOp w (v _) rfl]
              have l_sign : ue.2.2.2.1.length ≤ 32 := hpe.2.2.1
              have l_kp1 : kp.1.length ≤ 1568 := l_kp.1
              have l_tk := List.length_take_le 1568 kp.1
              have l_enc : (TAG_KYBER_1024 :: List.take 1568 kp.1).length =
                (List.take 1568 kp.1).length + 1 := rfl
              change (0 + ((0 + (38 * kp.1.length + 66) +
                  (38 * (List.take 1568 kp.1).length + 66)) + 0)) +
                2205 * (ue.2.2.2.1.length + (TAG_KYBER_1024 :: List.take 1568 kp.1).length + rPq.length) +
                20212000 ≤ 24100000
              omega
            · rw [kiGX_ret, kiEX_pair, kiEX_eq_zero_of_noOp w (smUpd _ _ _) rfl]
              unfold rBundle buMk
              rw [kiEX_inr, kiEX_inr, kiEX_inr, kiEX_inr, kiEX_inl,
                kiEX_pair, kiEX_pair, kiEX_pair, kiEX_pair, kiEX_pair, kiEX_pair, kiEX_pair,
                kiEX_u32OfNat,
                kiEX_eq_zero_of_noOp w (peIkAPk _) rfl,
                kiEX_eq_zero_of_noOp w (.snd _) rfl,
                kiEX_v, kiEX_v, kiEX_none,
                kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_v]
              omega

theorem mem_kiGSupp_genSpkGdh2BH (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (hpa : Params2Short (ρ.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw (genSpkGdh2BH K pa sm bSt x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 := by
  unfold genSpkGdh2BH at hy
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨_, h1⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm⟩
  · rcases mem_kiGSupp_caseOptV hw _ _ _ ρ h1 with ⟨_, hr⟩ | ⟨ue, hue, h2⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm⟩
    · have hpe := hb.1 ue (mem_of_eFind_eq_some K _ _ ρ hue)
      have h3 := mem_kiGSupp_letV hw _ _ _ h2
      obtain ⟨skR, hskR, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
      obtain ⟨pkR, hpkR, h5⟩ := mem_kiGSupp_bindV hw _ _ _ h4
      have h6 := mem_kiGSupp_letV hw _ _ _ h5
      have h7 := mem_kiGSupp_letV hw _ _ _ h6
      obtain ⟨rSpk, _, h8⟩ := mem_kiGSupp_bindV hw _ _ _ h7
      obtain ⟨spkSig, hsig1, h9⟩ := mem_kiGSupp_bindV hw _ _ _ h8
      obtain ⟨seed, _, h10⟩ := mem_kiGSupp_bindV hw _ _ _ h9
      obtain ⟨kp, hkp, h11⟩ := mem_kiGSupp_bindV hw _ _ _ h10
      obtain ⟨rPq, _, h12⟩ := mem_kiGSupp_bindV hw _ _ _ h11
      obtain ⟨pqSig, hsig2, h13⟩ := mem_kiGSupp_bindV hw _ _ _ h12
      have e0 := mem_kiGSupp_ret hw _ _ h13; subst e0
      have hskR' := (Set.ext_iff.mp (kiGSupp_gPrim hw sBytes32 _) skR).mp hskR
      have hpkR' := (Set.ext_iff.mp (kiGSupp_gPrim hw (qX25519Base (.var .zero)) _) pkR).mp hpkR
      have hsig1' := (Set.ext_iff.mp (kiGSupp_gPrim hw _ _) spkSig).mp hsig1
      have hkp' := (Set.ext_iff.mp (kiGSupp_gPrim hw (qKemKeyGen (.var .zero)) _) kp).mp hkp
      have hsig2' := (Set.ext_iff.mp (kiGSupp_gPrim hw _ _) pqSig).mp hsig2
      have l_sk := mem_kiPSupp_sBytes32_len hw _ hskR'
      have l_pk := mem_kiPSupp_qX25519Base_len hw _ _ hpkR'
      have l_sig1 := mem_kiPSupp_qSigSign_len hw 33 _ _ hsig1'
      have l_kp := mem_kiPSupp_qKemKeyGen_len hw _ _ hkp'
      have l_sig2 := mem_kiPSupp_qSigSign_len hw 1569 _ _ hsig2'
      dsimp only [LegacyRespShort, rBundle, buMk, smUpd,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smMk, stUpd,
        _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk, sbMk, pa2V,
        Expr.eval, eval_v_step, eval_v_zero]
      refine ⟨⟨hpe.2.1, ite_bytes_len_le _ hpa.2.1 l_pk, l_sig1,
        (fun _ h => nomatch h), l_kp.1, l_sig2⟩,
        ⟨hb.1, ?_, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2⟩, hsm.2.1, hsm.2.2⟩
      intro b hb'
      rcases List.mem_cons.mp hb' with rfl | hm
      · exact ⟨ite_bytes_len_le _ (by change ([] : Bytes).length ≤ 32; simp) l_sk.le,
          ite_bytes_len_le _ hpa.2.1 l_pk, l_sig1, l_kp.2, l_kp.1, l_sig2⟩
      · exact hb.2.1 b hm

theorem kiGX_finishAcceptGdhHC_le (S : Setup) (K : ℕ) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) (ρ : Env Δ)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hke : PrinEntryShort (ρ.get (Ext.wk ke)).2)
    (hbe : SpkEntryShort (ρ.get (Ext.wk be)).2)
    (hopk : ∀ o ∈ opkPkOpt.eval ρ, o.length ≤ 32)
    (hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2)
    (hdk : DrKeyShort (ρ.get (Ext.wk patchR)).1)
    (hikP8 : (ρ.get (Ext.wk ikP8)).length ≤ 32) :
    kiGX w (by omega)
      (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8) ρ ≤
      kiEX w opkPkOpt ρ + kiEX w opks' ρ + kiEX w usedO' ρ + kiEX w usedN' ρ + kiEX w kyb' ρ +
        122000000 * K + 10000 := by
  have hw0 : 0 < w := by omega
  unfold finishAcceptGdhHC
  rw [kiGX_letV, kiEX_pair, kiEX_pair, kiEX_pair, kiEX_pair, kiGX_letV, kiGX_letV]
  refine (Nat.add_le_add_left (Nat.add_le_add (by rfl : _ ≤ 0) (Nat.add_le_add (by rfl : _ ≤ 0)
    (kiGX_bindV_le hw0 _ _ _ (B₁ := 20310000 * K) (B₂ := 101600000 * K + 5000) ?_
      fun shOpt _ => ?_))) _).trans (by omega)
  · rw [kiGX_gPrim]
    exact (kiPX_findHonestHC_le S K hw64 hw192 bSt _ _ (by exact hb) (by exact hikP8)).trans
      (by rw [kiEX_v]; omega)
  · rw [kiGX_letV]
    refine (Nat.add_le_add
      (by cases hasOpk <;> exact (kiEX_eq_zero_of_noOp w _ rfl _).le)
      (kiGX_bindV_le hw0 _ _ _ (B₁ := 101600000 * K + 5000) (B₂ := 0) ?_
        fun _ _ => by
          rw [kiGX_letV, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl,
            kiEX_eq_zero_of_noOp w _ rfl])).trans (by omega)
    refine kiGX_chooseRespRandHC_le S K hw64 hw192 bSt .zero _ hb ?_
    exact ⟨hke.2.1, hbe.2.1, hopk, hbe.2.2.2.2.1, hhdr, hdk, hdk⟩

theorem mem_kiGSupp_finishAcceptGdhHC_log (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) (ρ : Env Δ)
    {P : List Bytes → Prop}
    (hsm : KiSimShort (ρ.get (Ext.wk sm)))
    (hlog : P (ρ.get (Ext.wk sm)).2.2.2.1)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hke : PrinEntryShort (ρ.get (Ext.wk ke)).2)
    (hbe : SpkEntryShort (ρ.get (Ext.wk be)).2)
    (hopk : ∀ o ∈ opkPkOpt.eval ρ, o.length ≤ 32)
    (hopks' : ∀ o ∈ opks'.eval ρ, OpkEntryShort o.2)
    (hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2)
    (hdk : DrKeyShort (ρ.get (Ext.wk patchR)).1)
    (hfgL' : ∀ e ∈ (ρ.get (Ext.wk patchR)).2, FgEntryShort e)
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw
      (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 ∧ P out.2.2.2.2.1 := by
  unfold finishAcceptGdhHC at hy
  have h1 := mem_kiGSupp_letV hw _ _ ρ hy
  have h2 := mem_kiGSupp_letV hw _ _ _ h1
  have h3 := mem_kiGSupp_letV hw _ _ _ h2
  obtain ⟨shOpt, _, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
  have h5 := mem_kiGSupp_letV hw _ _ _ h4
  obtain ⟨dkRand, hdkR, h6⟩ := mem_kiGSupp_bindV hw _ _ _ h5
  have h7 := mem_kiGSupp_letV hw _ _ _ h6
  have er := mem_kiGSupp_ret hw _ _ h7; subst er
  have hdkRand := mem_kiGSupp_chooseRespRandHC S K hw bSt .zero _ hb hdkR
  rcases shOpt with _ | sh <;>
    exact ⟨by first | exact hdk | trivial,
      ⟨⟨hb.1, hb.2.1, hopks', hb.2.2.2.1, fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hm
        · exact ⟨hke.2.1, hbe.2.1, hopk, hbe.2.2.2.2.1, hhdr, hdk, hdkRand⟩
        · exact hb.2.2.2.2 r hm⟩, hfgL', hsm.2.2⟩, hlog⟩

theorem mem_kiGSupp_finishAcceptGdhHC (S : Setup) (K : ℕ) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hke : PrinEntryShort (ρ.get (Ext.wk ke)).2)
    (hbe : SpkEntryShort (ρ.get (Ext.wk be)).2)
    (hopk : ∀ o ∈ opkPkOpt.eval ρ, o.length ≤ 32)
    (hopks' : ∀ o ∈ opks'.eval ρ, OpkEntryShort o.2)
    (hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2)
    (hdk : DrKeyShort (ρ.get (Ext.wk patchR)).1)
    (hfgL' : ∀ e ∈ (ρ.get (Ext.wk patchR)).2, FgEntryShort e)
    {out : keyIndRespTy.denote × simTy.denote}
    (hy : out ∈ kiGSupp w hw
      (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2 :=
  let h := mem_kiGSupp_finishAcceptGdhHC_log (P := fun _ => True) S K hw sm bSt hasOpk x ke be opkPkOpt opks' usedO'
    usedN' kyb' patchR ikP8 ρ hsm trivial hb hke hbe hopk hopks' hhdr hdk hfgL' hy
  ⟨h.1, h.2.1⟩

private theorem kiEX_litB_nil_le50k {w : ℕ} (hw64 : 64 ≤ w) {Δ : List (Ty pqSig)} (ρ : Env Δ) :
    kiEX w (litB 32 []) ρ ≤ 50000 := by
  rw [kiEX_litB_eq]; have := opX_litB_32_nil_le hw64; omega

private theorem nil_len_le32 : ([] : Bytes).length ≤ 32 := by decide

private theorem kiEX_acceptGuard_le {w : ℕ} (hw64 : 64 ≤ w) {Γ Δ : List (Ty pqSig)} [Ext Γ Δ]
    (x : Var Γ accQTy) (opkIdE : Expr pqxdhOps Δ (.opt U32)) (ρ : Env Δ)
    (hOpk : kiEX w opkIdE ρ ≤ 16) :
    kiEX w (.not (.and (.and (.and (.and
      (eqU32 (hdSpkId (qHdr (v x))) (u32OfNat (qJ (v x))))
      (eqU32 (hdPqspkId (qHdr (v x))) (u32OfNat (qJ (v x)))))
      (optU32Eq (hdOpkId (qHdr (v x))) opkIdE))
      (natEq (lenB (hdIkAPk (qHdr (v x)))) (.nat 32)))
      (natEq (lenB (hdEkAPk (qHdr (v x)))) (.nat 32)))) ρ ≤ 31000 := by
  rw [kiEX_not, kiEX_and, kiEX_and, kiEX_and, kiEX_and]
  have u1 := kiEX_eqU32_le hw64 (hdSpkId (qHdr (v x))) (u32OfNat (qJ (v x))) ρ
  have u2 := kiEX_eqU32_le hw64 (hdPqspkId (qHdr (v x))) (u32OfNat (qJ (v x))) ρ
  have u3 := kiEX_optU32Eq_le hw64 (hdOpkId (qHdr (v x))) opkIdE ρ
  simp only [kiEX_u32OfNat, hdSpkId, hdPqspkId, hdOpkId, hdIkAPk, hdEkAPk, qHdr, qJ,
    kiEX_fst, kiEX_snd, kiEX_v, kiEX_natEq, kiEX_lenB, kiEX_nat] at u1 u2 u3 ⊢
  omega

private theorem acceptGuard_extract {Δ : List (Ty pqSig)} (e : Expr pqxdhOps Δ .bool)
    (b1 b2 : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ)
    (hnot : (Expr.not (.and (.and e (natEq (lenB b1) (.nat 32))) (natEq (lenB b2) (.nat 32)))).eval ρ = false) :
    (b1.eval ρ).length = 32 ∧ (b2.eval ρ).length = 32 := by
  have hgOk : ((Expr.and (.and e (natEq (lenB b1) (.nat 32))) (natEq (lenB b2) (.nat 32))).eval ρ) = true := by
    cases h : ((Expr.and (.and e (natEq (lenB b1) (.nat 32))) (natEq (lenB b2) (.nat 32))).eval ρ)
    · change (!_) = false at hnot; rw [h] at hnot; nomatch hnot
    · rfl
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hgOk).1).2,
    beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hgOk).2⟩

private theorem kiGX_acceptPatchFinish_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ_p1 Γ_p2 Γ_p3 Γ_ss Γ_p8 Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    [Ext Γ_p1 Δ] [Ext Γ_p2 Δ] [Ext Γ_p3 Δ] [Ext Γ_ss Δ] [Ext Γ_p8 Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (fgSh : Var Γ₅ fgSessCtrTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₆ (.prod .nat principalEntryTy))
    (be : Var Γ₇ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (p1 : Var Γ_p1 fgPosTy) (p2 : Var Γ_p2 fgPosTy) (p3 : Var Γ_p3 fgPosTy)
    (p4OptE : Expr pqxdhOps Δ (.opt fgPosTy)) (ss : Var Γ_ss (B 32))
    (opkPkOpt : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ) (.opt (B 32)))
    (opks' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (ikP8 : Var Γ_p8 (B 32)) (ρ : Env Δ)
    (ep4 : kiEX w p4OptE ρ = 0)
    (ez1 : ∀ r, kiEX w opkPkOpt r = 0) (ez2 : ∀ r, kiEX w opks' r = 0)
    (ez3 : ∀ r, kiEX w usedO' r = 0) (ez4 : ∀ r, kiEX w usedN' r = 0) (ez5 : ∀ r, kiEX w kyb' r = 0)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hke : PrinEntryShort (ρ.get (Ext.wk ke)).2) (hbe : SpkEntryShort (ρ.get (Ext.wk be)).2)
    (hopk : ∀ pf : drKeyTy.denote × (List fgPatchEntryTy.denote × fgSessCtrTy.denote),
      ∀ o ∈ opkPkOpt.eval (Env.cons (t := .prod drKeyTy (.list fgPatchEntryTy)) (pf.1, pf.2.1)
        (Env.cons (t := .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)) pf
          (Env.cons (t := .opt fgPosTy) (p4OptE.eval ρ) ρ))), o.length ≤ 32)
    (hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2)
    (hikP8 : (ρ.get (Ext.wk ikP8)).length ≤ 32)
    (sp1 : FgPosShort (ρ.get (Ext.wk p1))) (sp2 : FgPosShort (ρ.get (Ext.wk p2)))
    (sp3 : FgPosShort (ρ.get (Ext.wk p3))) (sp4 : ∀ q ∈ p4OptE.eval ρ, FgPosShort q)
    (l_ss : (ρ.get (Ext.wk ss)).length ≤ 32) :
    kiGX w (by omega)
      (letV p4OptE fun p4 =>
       bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)))
         fun patchFull =>
       letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
       bindV (finishAcceptGdhHC S f.kOn sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8)
         fun accRes => .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))) ρ ≤
      122050000 * f.kOn + 929000 * f.kFg + 20000 := by
  have hw0 : 0 < w := by omega
  rw [kiGX_letV, ep4, Nat.zero_add]
  let ρ1 : Env (.opt fgPosTy :: Δ) := Env.cons (t := .opt fgPosTy) (p4OptE.eval ρ) ρ
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 929000 * f.kFg + 5000) (B₂ := 122050000 * f.kOn + 10000)
    ?_ fun patchFull hpf => ?_).trans (by omega)
  · refine (kiGX_fgPatchShadowC_le f.kFg hw64 hw192 p1 p2 p3 (Γ₄ := .opt fgPosTy :: Δ) .zero ss
      (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)) ρ1 sp1 sp2 sp3 sp4 l_ss (by exact hsm.2.1)).trans ?_
    rw [kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl]; omega
  · have hdkS : DrKeyShort patchFull.1 :=
      mem_kiGSupp_fgPatchShadowC_dk f.kFg hw0 p1 p2 p3 (Γ₄ := .opt fgPosTy :: Δ) .zero ss
        (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)) ρ1 (by exact hsm.2.1) hpf
    rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
    refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 122000000 * f.kOn + 10000) (B₂ := 0) ?_
      fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
    let ρ2 := Env.cons (t := .prod drKeyTy (.list fgPatchEntryTy)) (patchFull.1, patchFull.2.1)
      (Env.cons (t := .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)) patchFull ρ1)
    refine (kiGX_finishAcceptGdhHC_le S f.kOn hw64 hw192 sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb'
      .zero ikP8 ρ2 hb hke hbe (hopk patchFull) hhdr (by exact hdkS) hikP8).trans ?_
    rw [ez1, ez2, ez3, ez4, ez5]; omega

private theorem mem_kiGSupp_acceptPatchFinish_log (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ_p1 Γ_p2 Γ_p3 Γ_ss Γ_p8 Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ]
    [Ext Γ_p1 Δ] [Ext Γ_p2 Δ] [Ext Γ_p3 Δ] [Ext Γ_ss Δ] [Ext Γ_p8 Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (fgSh : Var Γ₅ fgSessCtrTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₆ (.prod .nat principalEntryTy))
    (be : Var Γ₇ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (p1 : Var Γ_p1 fgPosTy) (p2 : Var Γ_p2 fgPosTy) (p3 : Var Γ_p3 fgPosTy)
    (p4OptE : Expr pqxdhOps Δ (.opt fgPosTy)) (ss : Var Γ_ss (B 32))
    (opkPkOpt : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ) (.opt (B 32)))
    (opks' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' usedN' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps (.prod drKeyTy (.list fgPatchEntryTy) ::
      .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy) :: .opt fgPosTy :: Δ)
      (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (ikP8 : Var Γ_p8 (B 32)) (ρ : Env Δ) {P : List Bytes → Prop}
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw
      (letV p4OptE fun p4 =>
       bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)))
         fun patchFull =>
       letV (.pair (.fst (v patchFull)) (.fst (.snd (v patchFull)))) fun patchR =>
       bindV (finishAcceptGdhHC S f.kOn sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8)
         fun accRes => .ret (.pair (.fst (v accRes)) (.pair (.snd (v accRes)) (.snd (.snd (v patchFull)))))) ρ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hlog : P (ρ.get (Ext.wk sm)).2.2.2.1)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt))) (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hke : PrinEntryShort (ρ.get (Ext.wk ke)).2) (hbe : SpkEntryShort (ρ.get (Ext.wk be)).2)
    (hopk : ∀ pf : drKeyTy.denote × (List fgPatchEntryTy.denote × fgSessCtrTy.denote),
      ∀ o ∈ opkPkOpt.eval (Env.cons (t := .prod drKeyTy (.list fgPatchEntryTy)) (pf.1, pf.2.1)
        (Env.cons (t := .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)) pf
          (Env.cons (t := .opt fgPosTy) (p4OptE.eval ρ) ρ))), o.length ≤ 32)
    (hopks' : ∀ pf : drKeyTy.denote × (List fgPatchEntryTy.denote × fgSessCtrTy.denote),
      ∀ o ∈ opks'.eval (Env.cons (t := .prod drKeyTy (.list fgPatchEntryTy)) (pf.1, pf.2.1)
        (Env.cons (t := .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)) pf
          (Env.cons (t := .opt fgPosTy) (p4OptE.eval ρ) ρ))), OpkEntryShort o.2)
    (hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2)
    (sp1 : FgPosShort (ρ.get (Ext.wk p1))) (sp2 : FgPosShort (ρ.get (Ext.wk p2)))
    (sp3 : FgPosShort (ρ.get (Ext.wk p3))) (sp4 : ∀ q ∈ p4OptE.eval ρ, FgPosShort q)
    (l_ss : (ρ.get (Ext.wk ss)).length ≤ 32) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) ∧ P out.2.1.2.2.2.1 := by
  have h1 := mem_kiGSupp_letV hw _ _ ρ hy
  let ρ1 : Env (.opt fgPosTy :: Δ) := Env.cons (t := .opt fgPosTy) (p4OptE.eval ρ) ρ
  obtain ⟨patchFull, hpf, h2⟩ := mem_kiGSupp_bindV hw _ _ ρ1 h1
  have h3 := mem_kiGSupp_letV hw _ _ _ h2
  obtain ⟨accRes, hacc, hr⟩ := mem_kiGSupp_bindV hw _ _ _ h3
  have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0
  have spf := mem_kiGSupp_fgPatchShadowC f.kFg hw p1 p2 p3 (Γ₄ := .opt fgPosTy :: Δ) .zero ss
    (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh)) ρ1 sp1 sp2 sp3 sp4 l_ss (by exact hsm.2.1) (by exact hfS) hpf
  let ρ2 := Env.cons (t := .prod drKeyTy (.list fgPatchEntryTy)) (patchFull.1, patchFull.2.1)
    (Env.cons (t := .prod drKeyTy (.prod (.list fgPatchEntryTy) fgSessCtrTy)) patchFull ρ1)
  have sacc := mem_kiGSupp_finishAcceptGdhHC_log (P := P) S f.kOn hw sm bSt hasOpk x ke be
    opkPkOpt opks' usedO' usedN' kyb' .zero ikP8 ρ2 hsm hlog hb hke hbe (hopk patchFull) (hopks' patchFull) hhdr
    (by exact spf.1) (by exact spf.2.1) hacc
  exact ⟨sacc.1, sacc.2.1, spf.2.2, sacc.2.2⟩

private abbrev AccKybRTy : Ty pqSig :=
  .prod .bool (.list (.prod .nat (.prod U32 (.prod U32 (B 32)))))

private abbrev AccKeCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .prod .nat principalEntryTy :: .bool :: B 32 :: Δ

private abbrev AccBeCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .prod (.prod .nat .nat) spkBundleEntryTy :: AccKeCtx Δ

private abbrev AccOpkOeCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .prod (.prod .nat (.prod .nat .nat)) opkEntryTy :: AccBeCtx Δ

private abbrev AccDh2Ctx (Δ' : List (Ty pqSig)) : List (Ty pqSig) :=
  B 32 :: B 32 :: .bool :: AccKybRTy :: Δ'

private theorem kiGX_acceptKybDh2_le (K : ℕ) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₃ Γ₄ Δ' : List (Ty pqSig)} [Ext Γ₃ Δ'] [Ext Γ₄ Δ']
    (bSt : Var Γ₃ keyIndStateTy) (x : Var Γ₄ accQTy)
    (kMid : Var (AccKybRTy :: Δ') AccKybRTy →
      Var (.bool :: AccKybRTy :: Δ') .bool →
      Var (B 32 :: .bool :: AccKybRTy :: Δ') (B 32) →
      Var (AccDh2Ctx Δ') (B 32) →
      Comp pqxdhOps pqGapDhIface (AccDh2Ctx Δ')
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ' : Env Δ') {B_mid : ℕ}
    (l_ik : (ρ'.get (Ext.wk x)).2.2.2.1.length ≤ 32)
    (l_ek : (ρ'.get (Ext.wk x)).2.2.2.2.1.length ≤ 32)
    (hkMid : ∀ (ρ_dh2 : Env (AccDh2Ctx Δ')),
      (∀ {Γ : List (Ty pqSig)} [Ext Γ Δ'] {τ} (u : Var Γ τ),
        ρ_dh2.get (Ext.wk u) = ρ'.get (Ext.wk u)) →
      kiGX w (by omega) (kMid .zero .zero .zero .zero) ρ_dh2 ≤ B_mid) :
    kiGX w (by omega)
      (letV (kyberCheckE K (stKyb (v bSt)) (.pair (qK (v x))
          (.pair (hdPqspkId (qHdr (v x)))
            (.pair (hdSpkId (qHdr (v x))) (hdEkAPk (qHdr (v x))))))) fun kybR =>
       bindV (gPrim (qIsCanonical (hdEkAPk (qHdr (v x))))) fun canon =>
       bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
         (hdIkAPk (qHdr (v x)))))) fun dh1Z =>
       bindV (gPrim (qX25519 (.pair (litB 32 (List.replicate 32 0))
         (hdEkAPk (qHdr (v x)))))) fun dh2Z =>
       kMid kybR canon dh1Z dh2Z) ρ' ≤
      20139 * K + B_mid + 45700000 := by
  have hw0 : 0 < w := by omega
  rw [kiGX_letV]
  refine (Nat.add_le_add (b := 20139 * K) (d := B_mid + 45700000) ?_ ?_).trans (by omega)
  · refine le_trans (kiEX_kyberCheckE_le hw64 K _ _ _ ?_) ?_
    · exact l_ek
    · rw [kiEX_eq_zero_of_noOp w (stKyb _) rfl, kiEX_eq_zero_of_noOp w (.pair _ _) rfl]; omega
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 3700000) (B₂ := B_mid + 42000000)
    (by rw [kiGX_gPrim]; exact (kiPX_qIsCanonical_32 hw0 hw192 _ _ (by exact l_ek)).trans (by rw [kiEX_eq_zero_of_noOp w _ rfl]))
    fun canon _ => ?_).trans (by omega)
  refine kiGX_bind_qX25519_zero_le hw64 hw192 _ _ _ (B₂ := B_mid + 21000000)
    (kiEX_eq_zero_of_noOp w _ rfl _) l_ik (by omega) fun dh1Z _ => ?_
  refine kiGX_bind_qX25519_zero_le hw64 hw192 _ _ _ (B₂ := B_mid)
    (kiEX_eq_zero_of_noOp w _ rfl _) l_ek (by omega) fun dh2Z _ => ?_
  exact hkMid _ (fun _ => rfl)

private theorem kiGX_acceptKemGuardSs_le {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₄ Γ₅ Γ_be Γ_k Γ_c Γ_d1 Γ_d2 Δ'' : List (Ty pqSig)}
    [Ext Γ₂ Δ''] [Ext Γ₄ Δ''] [Ext Γ₅ Δ'']
    [Ext Γ_be Δ''] [Ext Γ_k Δ''] [Ext Γ_c Δ''] [Ext Γ_d1 Δ''] [Ext Γ_d2 Δ'']
    (sm : Var Γ₂ simTy) (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy)
    (be : Var Γ_be (.prod (.prod .nat .nat) spkBundleEntryTy))
    (kybR : Var Γ_k AccKybRTy) (canon : Var Γ_c .bool)
    (dh1Z : Var Γ_d1 (B 32)) (dh2Z : Var Γ_d2 (B 32))
    (kSs : Var (B 32 :: .opt (B 32) :: Δ'') (B 32) →
      Comp pqxdhOps pqGapDhIface (B 32 :: .opt (B 32) :: Δ'')
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_b : Env Δ'') {B_ss : ℕ}
    (hbeS : SpkEntryShort (ρ_b.get (Ext.wk be)).2)
    (hct : (ρ_b.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    (hkSs : ∀ (ρ_ss : Env (B 32 :: .opt (B 32) :: Δ'')),
      (∀ {Γ : List (Ty pqSig)} [Ext Γ Δ''] {τ} (u : Var Γ τ),
        ρ_ss.get (Ext.wk u) = ρ_b.get (Ext.wk u)) →
      (ρ_ss.get .zero).length ≤ 32 →
      kiGX w (by omega) (kSs .zero) ρ_ss ≤ B_ss) :
    kiGX w (by omega)
      (bindV (gPrim (qKemDecaps (.pair (sbPqspkSk (.snd (v be)))
        (hdKemCt (qHdr (v x)))))) fun ssOpt =>
       .ite (.not (.and (.and (.and (.fst (v kybR)) (v canon))
         (nonZero32 (v dh1Z))) (nonZero32 (v dh2Z))))
         (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         (caseOptV (v ssOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun ss =>
           kSs ss)) ρ_b ≤
      326600000 + B_ss := by
  have hw0 : 0 < w := by omega
  refine kiGX_bind_qKemDecaps_le hw0 hw192 _ _ _ _ (B₂ := 185000 + B_ss)
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by exact hbeS.2.2.2.1) (by exact hct) (by omega) fun ssOpt l_ssOpt => ?_
  rw [kiGX_ite]
  refine (Nat.add_le_add (b := 185000) (d := B_ss) ?_ ?_).trans (by omega)
  · rw [kiEX_not, kiEX_and, kiEX_and, kiEX_and, kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_v]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) (le_refl 0))
      ((kiEX_nonZero32_le hw64 _ _).trans (by rw [kiEX_v])))
      ((kiEX_nonZero32_le hw64 _ _).trans (by rw [kiEX_v]))).trans (by omega)
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  rw [kiGX_caseOptV, kiEX_v, Nat.zero_add]
  rcases hss : ssOpt with _ | ss
  · rw [show (v .zero).eval _ = none from rfl]
    dsimp only [Option.elim]; rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  · rw [show (v .zero).eval _ = some ss from rfl]
    dsimp only [Option.elim]
    exact hkSs _ (fun _ => rfl) (l_ssOpt ss (by rw [hss]; rfl))

private theorem kiGX_acceptOpkFalseToSs_le {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₄ Γ₅ Γ_be Γ_oe Γ_k Γ_c Γ_d1 Γ_d2 Δ'' : List (Ty pqSig)}
    [Ext Γ₂ Δ''] [Ext Γ₄ Δ''] [Ext Γ₅ Δ'']
    [Ext Γ_be Δ''] [Ext Γ_oe Δ''] [Ext Γ_k Δ''] [Ext Γ_c Δ''] [Ext Γ_d1 Δ''] [Ext Γ_d2 Δ'']
    (sm : Var Γ₂ simTy) (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy)
    (be : Var Γ_be (.prod (.prod .nat .nat) spkBundleEntryTy))
    (oe : Var Γ_oe (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy))
    (kybR : Var Γ_k AccKybRTy) (canon : Var Γ_c .bool)
    (dh1Z : Var Γ_d1 (B 32)) (dh2Z : Var Γ_d2 (B 32))
    (kSs : Var (B 32 :: Δ'') (B 32) →
      Var (B 32 :: .opt (B 32) :: B 32 :: Δ'') (B 32) →
      Comp pqxdhOps pqGapDhIface (B 32 :: .opt (B 32) :: B 32 :: Δ'')
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_b : Env Δ'') {B_ss : ℕ}
    (hbeS : SpkEntryShort (ρ_b.get (Ext.wk be)).2)
    (hoeS : OpkEntryShort (ρ_b.get (Ext.wk oe)).2)
    (l_ek : (ρ_b.get (Ext.wk x)).2.2.2.2.1.length ≤ 32)
    (hct : (ρ_b.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    (hkSs : ∀ (ρ_ss : Env (B 32 :: .opt (B 32) :: B 32 :: Δ'')),
      (∀ {Γ : List (Ty pqSig)} [Ext Γ Δ''] {τ} (u : Var Γ τ),
        ρ_ss.get (Ext.wk u) = ρ_b.get (Ext.wk u)) →
      (ρ_ss.get (.succ (.succ .zero))).length ≤ 32 →
      (ρ_ss.get .zero).length ≤ 32 →
      kiGX w (by omega) (kSs .zero .zero) ρ_ss ≤ B_ss) :
    kiGX w (by omega)
      (bindV (gPrim (qX25519 (.pair (oeOpkSk (.snd (v oe)))
        (hdEkAPk (qHdr (v x)))))) fun dh4 =>
       bindV (gPrim (qKemDecaps (.pair (sbPqspkSk (.snd (v be)))
         (hdKemCt (qHdr (v x)))))) fun ssOpt =>
       .ite (.not (.and (.and (.and (.and (.fst (v kybR)) (v canon))
         (nonZero32 (v dh1Z))) (nonZero32 (v dh2Z))) (nonZero32 (v dh4))))
         (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         (caseOptV (v ssOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun ss =>
           kSs dh4 ss)) ρ_b ≤
      347300000 + B_ss := by
  have hw0 : 0 < w := by omega
  refine kiGX_bind_qX25519_32_le hw0 hw192 _ _ _ _ (B₂ := 326700000 + B_ss)
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by exact hoeS.1) (by exact l_ek) (by omega) fun dh4 l_dh4 => ?_
  refine kiGX_bind_qKemDecaps_le hw0 hw192 _ _ _ _ (B₂ := 278000 + B_ss)
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by exact hbeS.2.2.2.1) (by exact hct) (by omega) fun ssOpt l_ssOpt => ?_
  rw [kiGX_ite]
  refine (Nat.add_le_add (b := 278000) (d := B_ss) ?_ ?_).trans (by omega)
  · rw [kiEX_not, kiEX_and, kiEX_and, kiEX_and, kiEX_and, kiEX_eq_zero_of_noOp w (.fst _) rfl, kiEX_v]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 0) (le_refl 0))
      ((kiEX_nonZero32_le hw64 _ _).trans (by rw [kiEX_v])))
      ((kiEX_nonZero32_le hw64 _ _).trans (by rw [kiEX_v])))
      ((kiEX_nonZero32_le hw64 _ _).trans (by rw [kiEX_v]))).trans (by omega)
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  rw [kiGX_caseOptV, kiEX_v, Nat.zero_add]
  rcases hss : ssOpt with _ | ss
  · rw [show (v .zero).eval _ = none from rfl]
    dsimp only [Option.elim]; rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  · rw [show (v .zero).eval _ = some ss from rfl]
    dsimp only [Option.elim]
    exact hkSs _ (fun _ => rfl) l_dh4 (l_ssOpt ss (by rw [hss]; rfl))

private theorem kiGX_acceptCompute3Pos_le {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₄ Γ_ke Γ_be Δ_ss : List (Ty pqSig)}
    [Ext Γ₄ Δ_ss] [Ext Γ_ke Δ_ss] [Ext Γ_be Δ_ss]
    (x : Var Γ₄ accQTy)
    (ke : Var Γ_ke (.prod .nat principalEntryTy))
    (be : Var Γ_be (.prod (.prod .nat .nat) spkBundleEntryTy))
    (kPos : Var (fgPosTy :: Δ_ss) fgPosTy →
      Var (fgPosTy :: fgPosTy :: Δ_ss) fgPosTy →
      Var (fgPosTy :: fgPosTy :: fgPosTy :: Δ_ss) fgPosTy →
      Comp pqxdhOps pqGapDhIface (fgPosTy :: fgPosTy :: fgPosTy :: Δ_ss)
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_ss : Env Δ_ss) {B_p3 : ℕ}
    (hkeS : PrinEntryShort (ρ_ss.get (Ext.wk ke)).2)
    (hbeS : SpkEntryShort (ρ_ss.get (Ext.wk be)).2)
    (l_ik : (ρ_ss.get (Ext.wk x)).2.2.2.1.length ≤ 32)
    (l_ek : (ρ_ss.get (Ext.wk x)).2.2.2.2.1.length ≤ 32)
    (hkPos : ∀ (ρ_p3 : Env (fgPosTy :: fgPosTy :: fgPosTy :: Δ_ss)),
      (∀ {Γ : List (Ty pqSig)} [Ext Γ Δ_ss] {τ} (u : Var Γ τ),
        ρ_p3.get (Ext.wk u) = ρ_ss.get (Ext.wk u)) →
      FgPosShort (ρ_p3.get (.succ (.succ .zero))) →
      FgPosShort (ρ_p3.get (.succ .zero)) →
      FgPosShort (ρ_p3.get .zero) →
      kiGX w (by omega) (kPos .zero .zero .zero) ρ_p3 ≤ B_p3) :
    kiGX w (by omega)
      (bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
        (hdIkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p1 =>
       bindV (computePosC (litB 32 []) (peSecIKA0 (.snd (v ke)))
         (hdEkAPk (qHdr (v x))) (peIkAPk (.snd (v ke)))) fun p2 =>
       bindV (computePosC (litB 32 []) (sbSpkSk (.snd (v be)))
         (hdEkAPk (qHdr (v x))) (sbSpkPk (.snd (v be)))) fun p3 =>
       kPos p1 p2 p3) ρ_ss ≤
      122400000 + B_p3 := by
  refine kiGX_bind_computePosC_le hw64 hw192 _ _ _ _ _ _ (B₂ := 81600000 + B_p3)
    (by exact kiEX_litB_nil_le50k hw64 _) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by exact nil_len_le32) (by exact hbeS.1) (by exact l_ik) (by exact hbeS.2.1) (by omega) fun p1 s_p1 => ?_
  refine kiGX_bind_computePosC_le hw64 hw192 _ _ _ _ _ _ (B₂ := 40800000 + B_p3)
    (by exact kiEX_litB_nil_le50k hw64 _) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by exact nil_len_le32) (by exact hkeS.1) (by exact l_ek) (by exact hkeS.2.1) (by omega) fun p2 s_p2 => ?_
  refine kiGX_bind_computePosC_le hw64 hw192 _ _ _ _ _ _ (B₂ := B_p3)
    (by exact kiEX_litB_nil_le50k hw64 _) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
    (by exact nil_len_le32) (by exact hbeS.1) (by exact l_ek) (by exact hbeS.2.1) (by omega) fun p3 s_p3 => ?_
  exact hkPos _ (fun _ => rfl) s_p1 s_p2 s_p3

theorem kiGX_acceptOpkGdhCoreShadowBH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiGX w (by omega) (acceptOpkGdhCoreShadowBH S f opkModeB sm bSt fgSh x) ρ ≤
      143000000 * f.kOn + 929000 * f.kFg + 570000000 := by
  have hw0 : 0 < w := by omega
  unfold acceptOpkGdhCoreShadowBH
  have hguard := kiEX_acceptGuard_le hw64 x (.some (u32OfNat (qO (v x)))) ρ (by
    simp only [kiEX_some, kiEX_u32OfNat, qO, kiEX_fst, kiEX_snd, kiEX_v]; omega)
  rw [kiGX_ite]; split_ifs with hg
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  obtain ⟨l_ik, l_ek⟩ := acceptGuard_extract _ _ _ ρ (Bool.eq_false_iff.mpr hg)
  have hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2 := ⟨l_ik.le, l_ek.le, hct⟩
  refine (Nat.add_le_add hguard (?_ : _ ≤ 143000000 * f.kOn + 929000 * f.kFg + 569000000)).trans (by omega)
  rw [kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]; split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  refine kiGX_bind_qPow8_32_le hw0 hw192 _ _ ρ (B₂ := 143000000 * f.kOn + 929000 * f.kFg + 548000000)
    (kiEX_eq_zero_of_noOp w _ rfl ρ) l_ik.le (by omega) fun ikP8 l_ikP8 => ?_
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20311000 * f.kOn) (B₂ := 122500000 * f.kOn + 929000 * f.kFg + 540000000)
    (by rw [kiGX_gPrim]; exact (kiPX_koskSenderOkPowsHC_le S f.kOn hw64 hw192 bSt (smPows (v sm))
      (Γ₁ := B 32 :: Δ) .zero (Env.cons (t := B 32) ikP8 ρ) hb l_ikP8).trans (by rw [kiEX_eq_zero_of_noOp w _ rfl]; omega))
    fun sOk _ => ?_).trans (by omega)
  rw [kiGX_ite, kiEX_not, kiEX_v, Nat.zero_add]; split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  rcases hke : (eFind f.kOn (stPrin (v bSt)) _).eval _ with _ | ke
  · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [Option.elim, kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  have hkeS := hb.1 ke (mem_of_eFind_eq_some f.kOn _ _ _ hke)
  rcases hbe : (eFind f.kOn (stSpks (v bSt)) _).eval _ with _ | be
  · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [Option.elim, kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  have hbeS := hb.2.1 be (mem_of_eFind_eq_some f.kOn _ _ _ hbe)
  rcases hoe : (eFind f.kOn (stOpks (v bSt)) _).eval _ with _ | oe
  · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [Option.elim, kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  have hoeS := hb.2.2.1 oe (mem_of_eFind_eq_some f.kOn _ _ _ hoe)
  clear hguard hg hke hbe hoe
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  refine (kiGX_acceptKybDh2_le f.kOn hw64 hw192 (Δ' := AccOpkOeCtx Δ) bSt x _ _
    (B_mid := 122100000 * f.kOn + 929000 * f.kFg + 494000000) ?_ ?_ ?_).trans (by omega)
  · exact l_ik.le
  · exact l_ek.le
  · intro ρ_b hρ
    rw [kiGX_ite, kiEX_v, Nat.zero_add]; split_ifs
    · refine (kiGX_acceptKemGuardSs_le hw64 hw192 sm fgSh x
        (Γ_be := AccBeCtx Δ) .zero (Γ_k := AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_c := .bool :: AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_d1 := B 32 :: .bool :: AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_d2 := AccDh2Ctx (AccOpkOeCtx Δ)) .zero _ ρ_b
        (B_ss := 122050000 * f.kOn + 929000 * f.kFg + 163500000)
        (by rw [hρ]; exact hbeS) (by rw [hρ]; exact hct) ?_).trans (by omega)
      intro ρ_ss hρ2 l_ss
      refine (kiGX_acceptCompute3Pos_le hw64 hw192 x
        (Γ_ke := AccKeCtx Δ) .zero (Γ_be := AccBeCtx Δ) .zero _ ρ_ss
        (B_p3 := 122050000 * f.kOn + 929000 * f.kFg + 41000000)
        (by rw [hρ2, hρ]; exact hkeS) (by rw [hρ2, hρ]; exact hbeS)
        (by rw [hρ2, hρ]; exact l_ik.le) (by rw [hρ2, hρ]; exact l_ek.le) ?_).trans (by omega)
      intro ρ_p3 hρ3 s_p1 s_p2 s_p3
      have hsm3 : KiSimShort (ρ_p3.get (Ext.wk sm)) := by rw [hρ3, hρ2, hρ]; exact hsm
      have hb3 : KiBaseShort (ρ_p3.get (Ext.wk bSt)) := by rw [hρ3, hρ2, hρ]; exact hb
      have hke3 : PrinEntryShort (ρ_p3.get (Ext.wk (Γ := AccKeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hkeS
      have hbe3 : SpkEntryShort (ρ_p3.get (Ext.wk (Γ := AccBeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hbeS
      have hoe3 : OpkEntryShort (ρ_p3.get (Ext.wk (Γ := AccOpkOeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hoeS
      have hhdr3 : HdrValShort 116508 (ρ_p3.get (Ext.wk x)).2.2.2 := by rw [hρ3, hρ2, hρ]; exact hhdr
      have l_ek3 : (ρ_p3.get (Ext.wk x)).2.2.2.2.1.length ≤ 32 := by rw [hρ3, hρ2, hρ]; exact l_ek.le
      have l_ikP8_3 : (ρ_p3.get (Ext.wk (Γ := B 32 :: Δ) .zero)).length ≤ 32 := by rw [hρ3, hρ2, hρ]; exact l_ikP8
      have l_ss3 : (ρ_p3.get (Ext.wk (Γ := B 32 :: .opt (B 32) :: AccDh2Ctx (AccOpkOeCtx Δ)) .zero)).length ≤ 32 := by
        rw [hρ3]; exact l_ss
      refine kiGX_bind_computePosC_le hw64 hw192 _ _ _ _ _ _
        (B₂ := 122050000 * f.kOn + 929000 * f.kFg + 20000)
        (by exact kiEX_litB_nil_le50k hw64 _) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
        (by rw [kiEX_eq_zero_of_noOp w _ rfl]) (by rw [kiEX_eq_zero_of_noOp w _ rfl])
        (by exact nil_len_le32) (by exact hoe3.1) (by exact l_ek3) (by exact hoe3.2)
        (by omega) fun p4Raw s_p4 => ?_
      refine kiGX_acceptPatchFinish_le S f hw64 hw192 sm bSt fgSh true x _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [kiEX_eq_zero_of_noOp w (.some _) rfl]) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (by exact hsm3) (by exact hb3) (by exact hke3) (by exact hbe3) ?_
        (by exact hhdr3) (by exact l_ikP8_3)
        (by exact s_p1) (by exact s_p2) (by exact s_p3) ?_ (by exact l_ss3)
      · intro _ o ho
        change o ∈ some (ρ_p3.get (Ext.wk (Γ := AccOpkOeCtx Δ) .zero)).2.2.1 at ho
        injection ho with e; subst e; exact hoe3.2
      · intro q hq; injection hq with e; subst e; exact s_p4
    · refine (kiGX_acceptOpkFalseToSs_le hw64 hw192 sm fgSh x
        (Γ_be := AccBeCtx Δ) .zero (Γ_oe := AccOpkOeCtx Δ) .zero
        (Γ_k := AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_c := .bool :: AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_d1 := B 32 :: .bool :: AccKybRTy :: AccOpkOeCtx Δ) .zero
        (Γ_d2 := AccDh2Ctx (AccOpkOeCtx Δ)) .zero _ ρ_b
        (B_ss := 122050000 * f.kOn + 929000 * f.kFg + 146200000)
        (by rw [hρ]; exact hbeS) (by rw [hρ]; exact hoeS)
        (by rw [hρ]; exact l_ek.le) (by rw [hρ]; exact hct) ?_).trans (by omega)
      intro ρ_ss hρ2 l_dh4 l_ss
      refine (kiGX_acceptCompute3Pos_le hw64 hw192 x
        (Γ_ke := AccKeCtx Δ) .zero (Γ_be := AccBeCtx Δ) .zero _ ρ_ss
        (B_p3 := 122050000 * f.kOn + 929000 * f.kFg + 23800000)
        (by rw [hρ2, hρ]; exact hkeS) (by rw [hρ2, hρ]; exact hbeS)
        (by rw [hρ2, hρ]; exact l_ik.le) (by rw [hρ2, hρ]; exact l_ek.le) ?_).trans (by omega)
      intro ρ_p3 hρ3 s_p1 s_p2 s_p3
      have hsm3 : KiSimShort (ρ_p3.get (Ext.wk sm)) := by rw [hρ3, hρ2, hρ]; exact hsm
      have hb3 : KiBaseShort (ρ_p3.get (Ext.wk bSt)) := by rw [hρ3, hρ2, hρ]; exact hb
      have hke3 : PrinEntryShort (ρ_p3.get (Ext.wk (Γ := AccKeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hkeS
      have hbe3 : SpkEntryShort (ρ_p3.get (Ext.wk (Γ := AccBeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hbeS
      have hoe3 : OpkEntryShort (ρ_p3.get (Ext.wk (Γ := AccOpkOeCtx Δ) .zero)).2 := by rw [hρ3, hρ2, hρ]; exact hoeS
      have hhdr3 : HdrValShort 116508 (ρ_p3.get (Ext.wk x)).2.2.2 := by rw [hρ3, hρ2, hρ]; exact hhdr
      have l_ikP8_3 : (ρ_p3.get (Ext.wk (Γ := B 32 :: Δ) .zero)).length ≤ 32 := by rw [hρ3, hρ2, hρ]; exact l_ikP8
      have l_dh4_3 : (ρ_p3.get (Ext.wk (Γ := B 32 :: AccDh2Ctx (AccOpkOeCtx Δ)) .zero)).length ≤ 32 := by
        rw [hρ3]; exact l_dh4
      have l_ss3 : (ρ_p3.get (Ext.wk (Γ := B 32 :: .opt (B 32) :: B 32 :: AccDh2Ctx (AccOpkOeCtx Δ)) .zero)).length ≤ 32 := by
        rw [hρ3]; exact l_ss
      refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 3700000) (B₂ := 122050000 * f.kOn + 929000 * f.kFg + 20000)
        (by refine le_trans (kiGX_mkSecretPosC_le hw0 hw192 _ _ ?_) ?_
            · exact l_dh4_3
            · rw [kiEX_eq_zero_of_noOp w _ rfl])
        fun p4Raw hp4 => ?_).trans (by omega)
      have s_p4 : FgPosShort p4Raw := by
        refine mem_kiGSupp_mkSecretPosC hw0 _ _ ?_ hp4; exact l_dh4_3
      refine kiGX_acceptPatchFinish_le S f hw64 hw192 sm bSt fgSh true x _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [kiEX_eq_zero_of_noOp w (.some _) rfl]) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
        (by exact hsm3) (by exact hb3) (by exact hke3) (by exact hbe3) ?_
        (by exact hhdr3) (by exact l_ikP8_3)
        (by exact s_p1) (by exact s_p2) (by exact s_p3) ?_ (by exact l_ss3)
      · intro _ o ho
        change o ∈ some (ρ_p3.get (Ext.wk (Γ := AccOpkOeCtx Δ) .zero)).2.2.1 at ho
        injection ho with e; subst e; exact hoe3.2
      · intro q hq; injection hq with e; subst e; exact s_p4

theorem mem_kiGSupp_acceptOpkGdhCoreShadowBH_log (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    {P : List Bytes → Prop}
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hlog : P (ρ.get (Ext.wk sm)).2.2.2.1)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptOpkGdhCoreShadowBH S f opkModeB sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) ∧
      P out.2.1.2.2.2.1 := by
  unfold acceptOpkGdhCoreShadowBH at hy
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨hnot, h1⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  obtain ⟨l_ik, l_ek⟩ := acceptGuard_extract _ _ _ ρ hnot
  have hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2 := ⟨l_ik.le, l_ek.le, hct⟩
  rcases mem_kiGSupp_ite hw _ _ _ ρ h1 with ⟨_, hr⟩ | ⟨_, h2⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  obtain ⟨ikP8, _, h3⟩ := mem_kiGSupp_bindV hw _ _ _ h2
  obtain ⟨sOk, _, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
  rcases mem_kiGSupp_ite hw _ _ _ _ h4 with ⟨_, hr⟩ | ⟨_, h5⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h5 with ⟨_, hr⟩ | ⟨ke, hke, h6⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have hkeS := hb.1 ke (mem_of_eFind_eq_some f.kOn _ _ _ hke)
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h6 with ⟨_, hr⟩ | ⟨be, hbe, h7⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have hbeS := hb.2.1 be (mem_of_eFind_eq_some f.kOn _ _ _ hbe)
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h7 with ⟨_, hr⟩ | ⟨oe, hoe, h8⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have hoeS := hb.2.2.1 oe (mem_of_eFind_eq_some f.kOn _ _ _ hoe)
  rcases mem_kiGSupp_ite hw _ _ _ _ h8 with ⟨_, hr⟩ | ⟨_, h9⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have h10 := mem_kiGSupp_letV hw _ _ _ h9
  obtain ⟨canon, _, h11⟩ := mem_kiGSupp_bindV hw _ _ _ h10
  obtain ⟨dh1Z, _, h12⟩ := mem_kiGSupp_bindV hw _ _ _ h11
  obtain ⟨dh2Z, _, h13⟩ := mem_kiGSupp_bindV hw _ _ _ h12
  have hopkP : ∀ (o : Bytes), o ∈ some oe.2.2.1 → o.length ≤ 32 := fun o ho => by injection ho with e; subst e; exact hoeS.2
  rcases mem_kiGSupp_ite hw _ _ _ _ h13 with ⟨_, hbrT⟩ | ⟨_, hbrF⟩
  · obtain ⟨ssOpt, hssOpt, h14⟩ := mem_kiGSupp_bindV hw _ _ _ hbrT
    have l_ssOpt := mem_kiPSupp_qKemDecaps_len hw _ _ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ _) ssOpt).mp hssOpt)
    rcases mem_kiGSupp_ite hw _ _ _ _ h14 with ⟨_, hr⟩ | ⟨_, h15⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
    rcases mem_kiGSupp_caseOptV hw _ _ _ _ h15 with ⟨_, hr⟩ | ⟨ss, hss, h16⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
    obtain ⟨p1, hp1, h17⟩ := mem_kiGSupp_bindV hw _ _ _ h16
    obtain ⟨p2, hp2, h18⟩ := mem_kiGSupp_bindV hw _ _ _ h17
    obtain ⟨p3, hp3, h19⟩ := mem_kiGSupp_bindV hw _ _ _ h18
    obtain ⟨p4Raw, hp4, h20⟩ := mem_kiGSupp_bindV hw _ _ _ h19
    refine mem_kiGSupp_acceptPatchFinish_log (P := P) S f hw sm bSt fgSh true x _ _ _ _ _ _ _ _ _ _ _ _ _ _ h20
      hsm hlog hb hfS hkeS hbeS (fun _ o ho => hopkP o ho)
      (fun _ o ho => by obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval f.kOn _ _ _ ho; have hyS := hb.2.2.1 y hy0; dsimp only [oeUpd, oeMk, Expr.eval, eval_v_step, eval_v_zero]; split_ifs <;> exact hyS)
      hhdr (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp1; exact l_ik.le; exact hbeS.2.1)
      (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp2; exact l_ek.le; exact hkeS.2.1)
      (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp3; exact l_ek.le; exact hbeS.2.1)
      (fun q hq => by injection hq with e; subst e; refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp4; exact l_ek.le; exact hoeS.2)
      (l_ssOpt ss hss)
  · obtain ⟨dh4, hdh4, h14⟩ := mem_kiGSupp_bindV hw _ _ _ hbrF
    have l_dh4 := mem_kiPSupp_qX25519_len hw _ _ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ _) dh4).mp hdh4)
    obtain ⟨ssOpt, hssOpt, h15⟩ := mem_kiGSupp_bindV hw _ _ _ h14
    have l_ssOpt := mem_kiPSupp_qKemDecaps_len hw _ _ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ _) ssOpt).mp hssOpt)
    rcases mem_kiGSupp_ite hw _ _ _ _ h15 with ⟨_, hr⟩ | ⟨_, h16⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
    rcases mem_kiGSupp_caseOptV hw _ _ _ _ h16 with ⟨_, hr⟩ | ⟨ss, hss, h17⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
    obtain ⟨p1, hp1, h18⟩ := mem_kiGSupp_bindV hw _ _ _ h17
    obtain ⟨p2, hp2, h19⟩ := mem_kiGSupp_bindV hw _ _ _ h18
    obtain ⟨p3, hp3, h20⟩ := mem_kiGSupp_bindV hw _ _ _ h19
    obtain ⟨p4Raw, hp4, h21⟩ := mem_kiGSupp_bindV hw _ _ _ h20
    refine mem_kiGSupp_acceptPatchFinish_log (P := P) S f hw sm bSt fgSh true x _ _ _ _ _ _ _ _ _ _ _ _ _ _ h21
      hsm hlog hb hfS hkeS hbeS (fun _ o ho => hopkP o ho)
      (fun _ o ho => by obtain ⟨y, hy0, rfl⟩ := mem_eMap_eval f.kOn _ _ _ ho; have hyS := hb.2.2.1 y hy0; dsimp only [oeUpd, oeMk, Expr.eval, eval_v_step, eval_v_zero]; split_ifs <;> exact hyS)
      hhdr (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp1; exact l_ik.le; exact hbeS.2.1)
      (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp2; exact l_ek.le; exact hkeS.2.1)
      (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp3; exact l_ek.le; exact hbeS.2.1)
      (fun q hq => by injection hq with e; subst e; refine mem_kiGSupp_mkSecretPosC hw _ _ ?_ hp4; exact l_dh4)
      (l_ssOpt ss hss)


theorem mem_kiGSupp_acceptOpkGdhCoreShadowBH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptOpkGdhCoreShadowBH S f opkModeB sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) :=
  let h := mem_kiGSupp_acceptOpkGdhCoreShadowBH_log (P := fun _ => True) S f hw opkModeB sm bSt fgSh x ρ hsm trivial hb hfS hct hy
  ⟨h.1, h.2.1, h.2.2.1⟩
theorem kiGX_acceptOpkGdh2ShadowBH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiGX w (by omega) (acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x) ρ ≤
      143000000 * f.kOn + 929000 * f.kFg + 570000000 := by
  unfold acceptOpkGdh2ShadowBH
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
  exact (Nat.add_le_add_left
    (kiGX_acceptOpkGdhCoreShadowBH_le S f hw64 hw192 (Γ₁ := .bool :: Δ) .zero sm bSt fgSh x
      (Env.cons (t := .bool) ((pa2OpkMode (v pa)).eval ρ) ρ)
      (by exact hsm) (by exact hb) (by exact hct)) 0).trans
    (by omega)

theorem mem_kiGSupp_acceptOpkGdh2ShadowBH_log (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    {P : List Bytes → Prop}
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hlog : P (ρ.get (Ext.wk sm)).2.2.2.1)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) ∧
      P out.2.1.2.2.2.1 := by
  unfold acceptOpkGdh2ShadowBH at hy
  exact mem_kiGSupp_acceptOpkGdhCoreShadowBH_log (P := P) S f hw (Γ₁ := .bool :: Δ) .zero sm bSt fgSh x
    (Env.cons (t := .bool) ((pa2OpkMode (v pa)).eval ρ) ρ)
    (by exact hsm) (by exact hlog) (by exact hb) (by exact hfS) (by exact hct)
    (mem_kiGSupp_letV hw (pa2OpkMode (v pa)) _ ρ hy)

theorem mem_kiGSupp_acceptOpkGdh2ShadowBH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptOpkGdh2ShadowBH S f pa sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold acceptOpkGdh2ShadowBH at hy
  exact mem_kiGSupp_acceptOpkGdhCoreShadowBH S f hw (Γ₁ := .bool :: Δ) .zero sm bSt fgSh x
    (Env.cons (t := .bool) ((pa2OpkMode (v pa)).eval ρ) ρ)
    (by exact hsm) (by exact hb) (by exact hfS) (by exact hct)
    (mem_kiGSupp_letV hw (pa2OpkMode (v pa)) _ ρ hy)

theorem kiGX_acceptNoOpkGdhShadowBH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508) :
    kiGX w (by omega) (acceptNoOpkGdhShadowBH S f sm bSt fgSh x) ρ ≤
      143000000 * f.kOn + 929000 * f.kFg + 530000000 := by
  have hw0 : 0 < w := by omega
  unfold acceptNoOpkGdhShadowBH
  have hguard := kiEX_acceptGuard_le hw64 x .none ρ (by simp only [kiEX_none]; omega)
  rw [kiGX_ite]; split_ifs with hg
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  obtain ⟨l_ik, l_ek⟩ := acceptGuard_extract _ _ _ ρ (Bool.eq_false_iff.mpr hg)
  have hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2 := ⟨l_ik.le, l_ek.le, hct⟩
  refine (Nat.add_le_add hguard (?_ : _ ≤ 143000000 * f.kOn + 929000 * f.kFg + 529000000)).trans (by omega)
  rw [kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]; split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  refine kiGX_bind_qPow8_32_le hw0 hw192 _ _ ρ (B₂ := 143000000 * f.kOn + 929000 * f.kFg + 508000000)
    (kiEX_eq_zero_of_noOp w _ rfl ρ) l_ik.le (by omega) fun ikP8 l_ikP8 => ?_
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20311000 * f.kOn) (B₂ := 122500000 * f.kOn + 929000 * f.kFg + 500000000)
    (by rw [kiGX_gPrim]; exact (kiPX_koskSenderOkPowsHC_le S f.kOn hw64 hw192 bSt (smPows (v sm))
      (Γ₁ := B 32 :: Δ) .zero (Env.cons (t := B 32) ikP8 ρ) hb l_ikP8).trans (by rw [kiEX_eq_zero_of_noOp w _ rfl]; omega))
    fun sOk _ => ?_).trans (by omega)
  rw [kiGX_ite, kiEX_not, kiEX_v, Nat.zero_add]; split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  rcases hke : (eFind f.kOn (stPrin (v bSt)) _).eval _ with _ | ke
  · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [Option.elim, kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  have hkeS := hb.1 ke (mem_of_eFind_eq_some f.kOn _ _ _ hke)
  rcases hbe : (eFind f.kOn (stSpks (v bSt)) _).eval _ with _ | be
  · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [Option.elim]
  have hbeS := hb.2.1 be (mem_of_eFind_eq_some f.kOn _ _ _ hbe)
  refine (kiGX_acceptKybDh2_le f.kOn hw64 hw192 (Δ' := AccBeCtx Δ) bSt x _ _
    (B_mid := 122100000 * f.kOn + 929000 * f.kFg + 453000000) ?_ ?_ ?_).trans (by omega)
  · exact l_ik.le
  · exact l_ek.le
  · intro ρ_b hρ
    refine (kiGX_acceptKemGuardSs_le hw64 hw192 sm fgSh x
      (Γ_be := AccBeCtx Δ) .zero (Γ_k := AccKybRTy :: AccBeCtx Δ) .zero
      (Γ_c := .bool :: AccKybRTy :: AccBeCtx Δ) .zero
      (Γ_d1 := B 32 :: .bool :: AccKybRTy :: AccBeCtx Δ) .zero
      (Γ_d2 := AccDh2Ctx (AccBeCtx Δ)) .zero _ ρ_b
      (B_ss := 122050000 * f.kOn + 929000 * f.kFg + 124500000)
      (by rw [hρ]; exact hbeS) (by rw [hρ]; exact hct) ?_).trans (by omega)
    intro ρ_ss hρ2 l_ss
    refine (kiGX_acceptCompute3Pos_le hw64 hw192 x
      (Γ_ke := AccKeCtx Δ) .zero (Γ_be := AccBeCtx Δ) .zero _ ρ_ss
      (B_p3 := 122050000 * f.kOn + 929000 * f.kFg + 20000)
      (by rw [hρ2, hρ]; exact hkeS) (by rw [hρ2, hρ]; exact hbeS)
      (by rw [hρ2, hρ]; exact l_ik.le) (by rw [hρ2, hρ]; exact l_ek.le) ?_).trans (by omega)
    intro ρ_p3 hρ3 s_p1 s_p2 s_p3
    refine kiGX_acceptPatchFinish_le S f hw64 hw192 sm bSt fgSh false x _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (kiEX_eq_zero_of_noOp w .none rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
      (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
      (fun _ => kiEX_eq_zero_of_noOp w _ rfl _) (fun _ => kiEX_eq_zero_of_noOp w _ rfl _)
      (by rw [hρ3, hρ2, hρ]; exact hsm) (by rw [hρ3, hρ2, hρ]; exact hb)
      (by rw [hρ3, hρ2, hρ]; exact hkeS) (by rw [hρ3, hρ2, hρ]; exact hbeS) ?_
      (by rw [hρ3, hρ2, hρ]; exact hhdr) (by rw [hρ3, hρ2, hρ]; exact l_ikP8)
      s_p1 s_p2 s_p3 ?_ (by rw [hρ3]; exact l_ss)
    · intro _ _ h; change _ ∈ (none : Option Bytes) at h; nomatch h
    · intro _ h; nomatch h

theorem mem_kiGSupp_acceptNoOpkGdhShadowBH_log (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    {P : List Bytes → Prop}
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hlog : P (ρ.get (Ext.wk sm)).2.2.2.1)
    (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptNoOpkGdhShadowBH S f sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) ∧
      P out.2.1.2.2.2.1 := by
  unfold acceptNoOpkGdhShadowBH at hy
  rcases mem_kiGSupp_ite hw _ _ _ ρ hy with ⟨_, hr⟩ | ⟨hnot, h1⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  obtain ⟨l_ik, l_ek⟩ := acceptGuard_extract _ _ _ ρ hnot
  have hhdr : HdrValShort 116508 (ρ.get (Ext.wk x)).2.2.2 := ⟨l_ik.le, l_ek.le, hct⟩
  rcases mem_kiGSupp_ite hw _ _ _ ρ h1 with ⟨_, hr⟩ | ⟨_, h2⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  obtain ⟨ikP8, _, h3⟩ := mem_kiGSupp_bindV hw _ _ _ h2
  obtain ⟨sOk, _, h4⟩ := mem_kiGSupp_bindV hw _ _ _ h3
  rcases mem_kiGSupp_ite hw _ _ _ _ h4 with ⟨_, hr⟩ | ⟨_, h5⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h5 with ⟨_, hr⟩ | ⟨ke, hke, h6⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have hkeS := hb.1 ke (mem_of_eFind_eq_some f.kOn _ _ _ hke)
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h6 with ⟨_, hr⟩ | ⟨be, hbe, h7⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  have hbeS := hb.2.1 be (mem_of_eFind_eq_some f.kOn _ _ _ hbe)
  have h8 := mem_kiGSupp_letV hw _ _ _ h7
  obtain ⟨canon, _, h9⟩ := mem_kiGSupp_bindV hw _ _ _ h8
  obtain ⟨dh1Z, _, h10⟩ := mem_kiGSupp_bindV hw _ _ _ h9
  obtain ⟨dh2Z, _, h11⟩ := mem_kiGSupp_bindV hw _ _ _ h10
  obtain ⟨ssOpt, hssOpt, h12⟩ := mem_kiGSupp_bindV hw _ _ _ h11
  have l_ssOpt := mem_kiPSupp_qKemDecaps_len hw _ _ ((Set.ext_iff.mp (kiGSupp_gPrim hw _ _) ssOpt).mp hssOpt)
  rcases mem_kiGSupp_ite hw _ _ _ _ h12 with ⟨_, hr⟩ | ⟨_, h13⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  rcases mem_kiGSupp_caseOptV hw _ _ _ _ h13 with ⟨_, hr⟩ | ⟨ss, hss, h14⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS, hlog⟩
  obtain ⟨p1, hp1, h15⟩ := mem_kiGSupp_bindV hw _ _ _ h14
  obtain ⟨p2, hp2, h16⟩ := mem_kiGSupp_bindV hw _ _ _ h15
  obtain ⟨p3, hp3, h17⟩ := mem_kiGSupp_bindV hw _ _ _ h16
  refine mem_kiGSupp_acceptPatchFinish_log (P := P) S f hw sm bSt fgSh false x _ _ _ _ _ _ _ _ _ _ _ _ _ _ h17
    hsm hlog hb hfS hkeS hbeS (fun _ _ h => nomatch h) (fun _ => hb.2.2.1) hhdr
    (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp1; exact l_ik.le; exact hbeS.2.1)
    (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp2; exact l_ek.le; exact hkeS.2.1)
    (by refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp3; exact l_ek.le; exact hbeS.2.1)
    (fun _ h => nomatch h) (l_ssOpt ss hss)


theorem mem_kiGSupp_acceptNoOpkGdhShadowBH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ accQTy) (ρ : Env Δ)
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hct : (ρ.get (Ext.wk x)).2.2.2.2.2.2.2.2.length ≤ 116508)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (acceptNoOpkGdhShadowBH S f sm bSt fgSh x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) :=
  let h := mem_kiGSupp_acceptNoOpkGdhShadowBH_log (P := fun _ => True) S f hw sm bSt fgSh x ρ hsm trivial hb hfS hct hy
  ⟨h.1, h.2.1, h.2.2.1⟩
private abbrev InitBp8Ctx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .prod (B 32) (.prod (B 32) (.opt (B 32))) ::
    .prod .nat principalEntryTy ::
    _root_.SignalPqxdh.LegacyCosted.sidT ::
    preKeyBundleTy :: Δ

private abbrev InitKrCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .prod (B 32) (B 1568) :: .opt (.prod (B 32) (B 1568)) ::
    .bool :: .bool :: B 32 :: B 32 :: B 32 ::
    .bool :: .bool ::
    .opt (B 32) :: B 32 :: B 32 :: InitBp8Ctx Δ

private abbrev InitTailCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  B 32 :: B 32 :: B 32 :: InitKrCtx Δ

private def initiateGdh2TailC (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (fgSh : Var Γ₅ fgSessCtrTy) :
    Comp pqxdhOps pqGapDhIface (InitTailCtx Δ)
      (.prod keyIndRespTy (.prod simTy fgSessCtrTy)) :=
  let K := f.kOn
  let bu : Var (preKeyBundleTy :: Δ) preKeyBundleTy := .zero
  let sid : Var (_root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ)
      _root_.SignalPqxdh.LegacyCosted.sidT := .zero
  let ue : Var (.prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ)
      (.prod .nat principalEntryTy) := .zero
  let ikP8 : Var (B 32 :: InitBp8Ctx Δ) (B 32) := .zero
  let spkP8 : Var (B 32 :: B 32 :: InitBp8Ctx Δ) (B 32) := .zero
  let opkP8 : Var (.opt (B 32) :: B 32 :: B 32 :: InitBp8Ctx Δ) (.opt (B 32)) := .zero
  let kr : Var (InitKrCtx Δ) (.prod (B 32) (B 1568)) := .zero
  let ekSk : Var (B 32 :: B 32 :: InitKrCtx Δ) (B 32) := .zero
  let ekPk : Var (InitTailCtx Δ) (B 32) := .zero
  bindV (gPrim (lookupSpkSkHC S K bSt (smPows (v sm)) (v spkP8))) fun spkSk =>
  bindV (computePosC (peSecIKA0 (.snd (v ue))) (v spkSk)
    (peIkAPk (.snd (v ue))) (buSpkB (v bu))) fun p1 =>
  bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buIkB (v bu))) fun p2 =>
  bindV (computePosC (v ekSk) (litB 32 []) (v ekPk) (buSpkB (v bu))) fun p3 =>
  bindV (computeOptPosInitC (v ekSk) (v ekPk) (buOpkB (v bu))) fun p4 =>
  letV (.fst (v kr)) fun ss =>
  bindV (fgPatchShadowC f.kFg p1 p2 p3 p4 ss
    (smFgL (v sm)) (.fst (v fgSh)) (.snd (v fgSh))) fun patchR =>
  letV (.fst (v patchR)) fun dkReal =>
  letV (.fst (.snd (v patchR))) fun fgL' =>
  letV (.snd (.snd (v patchR))) fun fgSh' =>
  letV (hdMk (peIkAPk (.snd (v ue))) (v ekPk) (buSpkId (v bu))
    (optFst (buOpkB (v bu))) (buPqspkId (v bu)) (.snd (v kr))) fun hdr =>
  bindV (gPrim (honestPeerHC S K bSt (v ikP8))) fun hp =>
  bindV (gPrim (checkProvHC S K bSt bu ikP8 spkP8 (v opkP8))) fun prov =>
  letV (seMk (v sid) (v hp) (v ikP8) (v spkP8) (v opkP8) (buPqspkB (v bu)) (.fst (v prov))
    (.fst (.snd (v prov))) (.snd (.snd (v prov))) (v ekSk)
    (isSomeE (v hp)) (v dkReal) (v dkReal) (v hdr)
    (.bool false) (.bool false)) fun sInit =>
  bindV (chooseInitRandHC S K bSt sInit) fun dkRand =>
  let sFinal := seUpd (v sInit) (drRand := v dkRand)
  let bSt' := stUpd (v bSt) (sess := .cons sFinal (stSess (v bSt)))
  letV (smUpd (v sm) (base := bSt') (fgL := v fgL')) fun smV =>
  bindV (gPrim (findHonestHC S K bSt (v ikP8))) fun fh =>
  .ret (eCaseOpt (v fh)
    (.pair (rInitUnfresh (v dkReal) (v hdr)) (.pair (v smV) (v fgSh')))
    fun _ => .pair (rHdr (v hdr)) (.pair (v smV) (v fgSh')))

private theorem kiGX_initiateGdh2TailC_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₂ Γ₃ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (fgSh : Var Γ₅ fgSessCtrTy)
    (ρ_ek : Env (InitTailCtx Δ))
    (hsm : KiSimShort (ρ_ek.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ_ek.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_ek.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)))
    (hpe : PrinEntryShort (ρ_ek.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2)
    (l_ikP8 : (ρ_ek.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_spkP8 : (ρ_ek.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_opkP8 : ∀ o ∈ ρ_ek.get (Ext.wk (Γ := .opt (B 32) :: B 32 :: B 32 :: InitBp8Ctx Δ) .zero),
      o.length ≤ 32)
    (l_kr : (ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).1.length ≤ 32 ∧
      (ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).2.length ≤ 1568)
    (l_ekSk : (ρ_ek.get (.succ .zero)).length ≤ 32)
    (l_ekPk : (ρ_ek.get .zero).length ≤ 32) :
    kiGX w (by omega) (initiateGdh2TailC S f sm bSt fgSh) ρ_ek ≤
      224000000 * f.kOn + 929000 * f.kFg + 163400000 := by
  have hw0 : 0 < w := by omega
  unfold initiateGdh2TailC
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20311000 * f.kOn + 50000) (B₂ := 203600000 * f.kOn + 929000 * f.kFg + 163300000)
    ?_ fun spkSk hspkSk => ?_).trans (by omega)
  · rw [kiGX_gPrim]
    refine le_trans (kiPX_lookupSpkSkHC_le S f.kOn hw64 hw192 bSt _ _ _ hb ?_) ?_
    · exact l_spkP8
    · rw [kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl]; omega
  have l_spkSk : spkSk.length ≤ 32 := by
    refine mem_kiPSupp_lookupSpkSkHC_len S f.kOn hw0 bSt _ _ _ ?_ ?_ ((Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) spkSk).mp hspkSk)
    · exact hb
    · exact fun p hp => (hsm.2.2 p hp).1
  refine kiGX_bind_computePosC_le hw64 hw192 _ _ _ _ _ _ (B₂ := 203600000 * f.kOn + 929000 * f.kFg + 122420000)
    ((kiEX_eq_zero_of_noOp w _ rfl _).le.trans (Nat.zero_le _)) (kiEX_eq_zero_of_noOp w _ rfl _)
    (kiEX_eq_zero_of_noOp w _ rfl _) (kiEX_eq_zero_of_noOp w _ rfl _) hpe.1 l_spkSk hpe.2.1 hbu.2.1 (by omega) fun p1 s_p1 => ?_
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 40800000) (B₂ := 203600000 * f.kOn + 929000 * f.kFg + 81620000)
    ?_ fun p2 hp2 => ?_).trans (by omega)
  · refine le_trans (kiGX_computePosC_le hw0 hw192 _ _ _ _ _ l_ekSk nil_len_le32 l_ekPk hbu.1) ?_
    have := kiEX_litB_nil_le50k hw64 (Env.cons p1 (Env.cons spkSk ρ_ek))
    rw [kiEX_eq_zero_of_noOp w (v _) rfl, kiEX_eq_zero_of_noOp w (v _) rfl, kiEX_eq_zero_of_noOp w (buIkB _) rfl]; omega
  have s_p2 : FgPosShort p2 := by refine mem_kiGSupp_computePosC hw0 _ _ _ _ _ ?_ ?_ hp2; exact l_ekPk; exact hbu.1
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 40800000) (B₂ := 203600000 * f.kOn + 929000 * f.kFg + 40820000)
    ?_ fun p3 hp3 => ?_).trans (by omega)
  · refine le_trans (kiGX_computePosC_le hw0 hw192 _ _ _ _ _ l_ekSk nil_len_le32 l_ekPk hbu.2.1) ?_
    have := kiEX_litB_nil_le50k hw64 (Env.cons p2 (Env.cons p1 (Env.cons spkSk ρ_ek)))
    rw [kiEX_eq_zero_of_noOp w (v _) rfl, kiEX_eq_zero_of_noOp w (v _) rfl, kiEX_eq_zero_of_noOp w (buSpkB _) rfl]; omega
  have s_p3 : FgPosShort p3 := by refine mem_kiGSupp_computePosC hw0 _ _ _ _ _ ?_ ?_ hp3; exact l_ekPk; exact hbu.2.1
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 40800000) (B₂ := 203600000 * f.kOn + 929000 * f.kFg + 20000)
    ?_ fun p4 hp4 => ?_).trans (by omega)
  · refine le_trans (kiGX_computeOptPosInitC_le hw64 hw192 _ _ _ _ l_ekSk l_ekPk (fun q hq => hbu.2.2.2.1 q hq)) ?_
    rw [kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl]
  have s_p4 : ∀ pos ∈ p4, FgPosShort pos := by
    refine mem_kiGSupp_computeOptPosInitC hw0 _ _ _ _ ?_ ?_ hp4; exact l_ekPk; exact fun q hq => hbu.2.2.2.1 q hq
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 929000 * f.kFg + 5000) (B₂ := 203600000 * f.kOn + 10000)
    ?_ fun patchR hpr => ?_).trans (by omega)
  · refine le_trans (kiGX_fgPatchShadowC_le f.kFg hw64 hw192 _ _ _ _ _ _ _ _ _ s_p1 s_p2 s_p3 s_p4 l_kr.1 hsm.2.1) ?_
    rw [kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl, kiEX_eq_zero_of_noOp w _ rfl]; omega
  have hdkS : DrKeyShort patchR.1 := by
    refine mem_kiGSupp_fgPatchShadowC_dk f.kFg hw0 _ _ _ _ _ _ _ _ _ ?_ hpr; exact hsm.2.1
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
    kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add, Nat.zero_add, Nat.zero_add]
  change kiGX w hw0 _ (Env.cons (t := fgSessCtrTy) patchR.2.2
    (Env.cons (t := .list fgPatchEntryTy) patchR.2.1 (Env.cons (t := drKeyTy) patchR.1 _))) ≤ _
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20310000 * f.kOn) (B₂ := 183250000 * f.kOn + 5000)
    ?_ fun hp _ => ?_).trans (by omega)
  · rw [kiGX_gPrim]; refine le_trans (kiPX_honestPeerHC_le S f.kOn hw64 hw192 bSt _ _ hb ?_) ?_
    · exact l_ikP8
    · rw [kiEX_eq_zero_of_noOp w _ rfl]; omega
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 61000000 * f.kOn) (B₂ := 122000000 * f.kOn + 5000)
    ?_ fun prov _ => ?_).trans (by omega)
  · rw [kiGX_gPrim]; refine le_trans (kiPX_checkProvHC_le S f.kOn hw64 hw192 bSt _ _ _ _ _ hb ?_) ?_
    · exact l_ikP8
    · rw [kiEX_eq_zero_of_noOp w _ rfl]; omega
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 101600000 * f.kOn + 5000) (B₂ := 20310000 * f.kOn)
    ?_ fun dkRand _ => ?_).trans (by omega)
  · refine kiGX_chooseInitRandHC_le S f.kOn hw64 hw192 bSt .zero _ hb ?_
    exact ⟨l_ikP8, l_spkP8, l_opkP8, hbu.2.2.2.2.1, l_ekSk, hdkS, hdkS, ⟨hpe.2.1, l_ekPk, l_kr.2⟩⟩
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
  refine (kiGX_bindV_le hw0 _ _ _ (B₁ := 20310000 * f.kOn) (B₂ := 0)
    ?_ fun _ _ => by rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]).trans (by omega)
  rw [kiGX_gPrim]; refine le_trans (kiPX_findHonestHC_le S f.kOn hw64 hw192 bSt _ _ hb ?_) ?_
  · exact l_ikP8
  · rw [kiEX_eq_zero_of_noOp w _ rfl]; omega

private theorem mem_kiGSupp_initiateGdh2TailC (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₂ Γ₃ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (fgSh : Var Γ₅ fgSessCtrTy)
    (ρ_ek : Env (InitTailCtx Δ))
    (hsm : KiSimShort (ρ_ek.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ_ek.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ_ek.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    (hbu : BundleValShort (ρ_ek.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)))
    (hpe : PrinEntryShort (ρ_ek.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2)
    (l_ikP8 : (ρ_ek.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_spkP8 : (ρ_ek.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_opkP8 : ∀ o ∈ ρ_ek.get (Ext.wk (Γ := .opt (B 32) :: B 32 :: B 32 :: InitBp8Ctx Δ) .zero),
      o.length ≤ 32)
    (l_kr : (ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).1.length ≤ 32 ∧
      (ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).2.length ≤ 1568)
    (l_ekSk : (ρ_ek.get (.succ .zero)).length ≤ 32)
    (l_ekPk : (ρ_ek.get .zero).length ≤ 32)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (initiateGdh2TailC S f sm bSt fgSh) ρ_ek) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold initiateGdh2TailC at hy
  obtain ⟨spkSk, _, h24⟩ := mem_kiGSupp_bindV hw _ _ _ hy
  obtain ⟨p1, hp1, h25⟩ := mem_kiGSupp_bindV hw _ _ _ h24
  obtain ⟨p2, hp2, h26⟩ := mem_kiGSupp_bindV hw _ _ _ h25
  obtain ⟨p3, hp3, h27⟩ := mem_kiGSupp_bindV hw _ _ _ h26
  obtain ⟨p4, hp4, h28⟩ := mem_kiGSupp_bindV hw _ _ _ h27
  obtain ⟨patchR, hpr, h30⟩ := mem_kiGSupp_bindV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h28)
  obtain ⟨hp, _, h35⟩ := mem_kiGSupp_bindV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h30))))
  obtain ⟨prov, _, h36⟩ := mem_kiGSupp_bindV hw _ _ _ h35
  obtain ⟨dkRand, hdkR, h38⟩ := mem_kiGSupp_bindV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h36)
  obtain ⟨fh, _, hr⟩ := mem_kiGSupp_bindV hw _ _ _ (mem_kiGSupp_letV hw _ _ _ h38)
  have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0
  have spr : DrKeyShort patchR.1 ∧ (∀ e ∈ patchR.2.1, FgEntryShort e) ∧ (∀ se ∈ patchR.2.2.1, FgEntryShort se.2) := by
    refine mem_kiGSupp_fgPatchShadowC f.kFg hw _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hpr
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp1; exact hpe.2.1; exact hbu.2.1
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp2; exact l_ekPk; exact hbu.1
    · refine mem_kiGSupp_computePosC hw _ _ _ _ _ ?_ ?_ hp3; exact l_ekPk; exact hbu.2.1
    · refine mem_kiGSupp_computeOptPosInitC hw _ _ _ _ ?_ ?_ hp4; exact l_ekPk; exact fun q hq => hbu.2.2.2.1 q hq
    · exact l_kr.1
    · exact hsm.2.1
    · exact hfS
  have hdkRand := mem_kiGSupp_chooseInitRandHC S f.kOn hw bSt .zero _ hb hdkR
  dsimp only [eCaseOpt, rInitUnfresh, rHdr, hdMk, smUpd, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.smMk,
    stUpd, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.stMk, seUpd, seMk, pa2U, Expr.eval, eval_v_step, eval_v_zero]
  rcases fh with _ | _ <;>
    exact ⟨by first | exact ⟨spr.1, ⟨hpe.2.1, l_ekPk, l_kr.2⟩⟩ | exact ⟨hpe.2.1, l_ekPk, l_kr.2⟩,
      ⟨⟨hb.1, hb.2.1, hb.2.2.1, fun se' hse' => by
        rcases List.mem_cons.mp hse' with rfl | hm
        · exact ⟨l_ikP8, l_spkP8, l_opkP8, hbu.2.2.2.2.1, l_ekSk, spr.1, hdkRand, ⟨hpe.2.1, l_ekPk, l_kr.2⟩⟩
        · exact hb.2.2.2.1 se' hm, hb.2.2.2.2⟩, spr.2.1, hsm.2.2⟩, spr.2.2⟩

@[expose] def initGuardOkE (hasOpk : Bool) {Δ : List (Ty pqSig)} :
    Expr pqxdhOps (preKeyBundleTy :: Δ) .bool :=
  let bu : Var (preKeyBundleTy :: Δ) preKeyBundleTy := .zero
  let opkOk := if hasOpk then
      eCaseOpt (buOpkB (v bu)) (.bool false) fun p => natEq (lenB (.snd (v p))) (.nat 32)
    else .not (isSomeE (buOpkB (v bu)))
  Expr.and
    (.and (.and (.and (.and opkOk
        (natEq (lenB (buIkB (v bu))) (.nat 32)))
        (natEq (lenB (buSpkB (v bu))) (.nat 32)))
        (natEq (lenB (buPqspkB (v bu))) (.nat 1568)))
        (natEq (lenB (buSpkSig (v bu))) (.nat 64)))
    (natEq (lenB (buPqspkSig (v bu))) (.nat 64))

theorem kiEX_not_initGuardOkE_le (w : ℕ) (hasOpk : Bool) {Δ : List (Ty pqSig)}
    (buVal : preKeyBundleTy.denote) (ρ : Env Δ) :
    kiEX w (.not (initGuardOkE hasOpk)) (.cons buVal ρ) ≤ 80 := by
  unfold initGuardOkE
  rw [kiEX_not, kiEX_and, kiEX_and, kiEX_and, kiEX_and, kiEX_and,
    kiEX_natEq, kiEX_natEq, kiEX_natEq, kiEX_natEq, kiEX_natEq,
    kiEX_lenB, kiEX_lenB, kiEX_lenB, kiEX_lenB, kiEX_lenB,
    kiEX_nat, kiEX_nat, kiEX_nat,
    kiEX_eq_zero_of_noOp w (buIkB _) rfl,
    kiEX_eq_zero_of_noOp w (buSpkB _) rfl,
    kiEX_eq_zero_of_noOp w (buPqspkB _) rfl,
    kiEX_eq_zero_of_noOp w (buSpkSig _) rfl,
    kiEX_eq_zero_of_noOp w (buPqspkSig _) rfl]
  cases hasOpk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [kiEX_eq_zero_of_noOp w _ rfl]; omega
  · simp only [↓reduceIte]
    rw [kiEX_eCaseOpt, kiEX_eq_zero_of_noOp w (buOpkB _) rfl]
    have hbo : (buOpkB (v (Γ := preKeyBundleTy :: Δ) .zero)).eval (.cons buVal ρ) =
        buVal.2.2.2.2.1 := rfl
    rw [hbo]
    rcases buVal.2.2.2.2.1 with _ | q
    · dsimp only [Option.elim]; rw [kiEX_bool]; omega
    · dsimp only [Option.elim]
      rw [kiEX_natEq, kiEX_lenB, kiEX_snd, kiEX_v, kiEX_nat]; omega

theorem bundleValShort_of_not_initGuardOkE_false (hasOpk : Bool) {Δ : List (Ty pqSig)}
    (buVal : preKeyBundleTy.denote) (ρ : Env Δ)
    (hnot : (Expr.not (initGuardOkE hasOpk)).eval (.cons buVal ρ) = false) :
    BundleValShort buVal := by
  have hg : (initGuardOkE hasOpk).eval (.cons buVal ρ) = true := by
    cases h : (initGuardOkE hasOpk).eval (.cons buVal ρ)
    · change (!((initGuardOkE hasOpk).eval (.cons buVal ρ))) = false at hnot
      rw [h] at hnot; nomatch hnot
    · rfl
  unfold initGuardOkE at hg
  obtain ⟨a01234, a5⟩ := Bool.and_eq_true _ _ |>.mp hg
  obtain ⟨a0123, a4⟩ := Bool.and_eq_true _ _ |>.mp a01234
  obtain ⟨a012, a3⟩ := Bool.and_eq_true _ _ |>.mp a0123
  obtain ⟨a01, a2⟩ := Bool.and_eq_true _ _ |>.mp a012
  obtain ⟨a0, a1⟩ := Bool.and_eq_true _ _ |>.mp a01
  have l1 : buVal.1.length = 32 := beq_iff_eq.mp a1
  have l2 : buVal.2.2.1.length = 32 := beq_iff_eq.mp a2
  have l3 : buVal.2.2.2.2.2.2.1.length = 1568 := beq_iff_eq.mp a3
  have l4 : buVal.2.2.2.1.length = 64 := beq_iff_eq.mp a4
  have l5 : buVal.2.2.2.2.2.2.2.length = 64 := beq_iff_eq.mp a5
  have hbo : (v (Γ := preKeyBundleTy :: Δ) (Δ := preKeyBundleTy :: Δ) .zero).eval (.cons buVal ρ) =
      buVal := rfl
  refine ⟨l1.le, l2.le, l4.le, ?_, l3.le, l5.le⟩
  cases hasOpk
  · simp only [Bool.false_eq_true, ↓reduceIte] at a0
    dsimp only [isSomeE, eCaseOpt, Expr.eval] at a0
    rw [hbo] at a0
    rcases hop : buVal.2.2.2.2.1 with _ | q
    · intro _ hp; nomatch hp
    · rw [hop] at a0; nomatch a0
  · simp only [↓reduceIte] at a0
    dsimp only [eCaseOpt, Expr.eval] at a0
    rw [hbo] at a0
    rcases hop : buVal.2.2.2.2.1 with _ | q
    · rw [hop] at a0; nomatch a0
    · rw [hop] at a0
      have lq : q.2.length = 32 := beq_iff_eq.mp a0
      intro p hp; injection hp with ep; subst ep; exact lq.le

private abbrev InitBpCtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .opt (B 32) :: B 32 :: B 32 :: InitBp8Ctx Δ

private abbrev InitIsTECtx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .bool :: .bool :: InitBpCtx Δ

private abbrev InitV2Ctx (Δ : List (Ty pqSig)) : List (Ty pqSig) :=
  .bool :: .bool :: B 32 :: B 32 :: B 32 :: InitIsTECtx Δ

private theorem kiGX_initiateGdh2PostV2_le {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy)
    (kTail : Var (InitKrCtx Δ) (.prod (B 32) (B 1568)) →
      Var (B 32 :: B 32 :: InitKrCtx Δ) (B 32) →
      Var (InitTailCtx Δ) (B 32) →
      Comp pqxdhOps pqGapDhIface (InitTailCtx Δ)
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_v2 : Env (InitV2Ctx Δ)) {B_tail : ℕ}
    (hpa : Params2Short (ρ_v2.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ_v2.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ_v2.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_v2.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)))
    (hpe : PrinEntryShort (ρ_v2.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2)
    (l_ikP8 : (ρ_v2.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_spkP8 : (ρ_v2.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_opkP8 : ∀ o ∈ ρ_v2.get (Ext.wk (Γ := InitBpCtx Δ) .zero), o.length ≤ 32)
    (l_ekSkR : (ρ_v2.get (Ext.wk (Γ := B 32 :: InitIsTECtx Δ) .zero)).length ≤ 32)
    (l_coins : (ρ_v2.get (Ext.wk (Γ := B 32 :: B 32 :: InitIsTECtx Δ) .zero)).length ≤ 32)
    (hkTail : ∀ (ρ_ek : Env (InitTailCtx Δ)),
      KiSimShort (ρ_ek.get (Ext.wk sm)) →
      KiBaseShort (ρ_ek.get (Ext.wk bSt)) →
      BundleValShort (ρ_ek.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)) →
      PrinEntryShort (ρ_ek.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
        _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2 →
      (ρ_ek.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (ρ_ek.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (∀ o ∈ ρ_ek.get (Ext.wk (Γ := InitBpCtx Δ) .zero), o.length ≤ 32) →
      ((ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).1.length ≤ 32 ∧
        (ρ_ek.get (Ext.wk (Γ := InitKrCtx Δ) .zero)).2.length ≤ 1568) →
      (ρ_ek.get (.succ .zero)).length ≤ 32 →
      (ρ_ek.get .zero).length ≤ 32 →
      kiGX w (by omega) (kTail .zero .zero .zero) ρ_ek ≤ B_tail) :
    kiGX w (by omega)
      (.ite (.not (.and (v (.zero : Var (.bool :: B 32 :: B 32 :: B 32 :: InitIsTECtx Δ) .bool))
          (v (.zero : Var (InitV2Ctx Δ) .bool))))
        (.ret (.pair rNone (.pair (v sm) (v fgSh))))
        (bindV (gPrim (qKemEncaps (.pair
            (buPqspkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy)))
            (v (.zero : Var (B 32 :: B 32 :: InitIsTECtx Δ) (B 32)))))) fun krOpt =>
         caseOptV (v krOpt) (.ret (.pair rNone (.pair (v sm) (v fgSh)))) fun kr =>
           bindV (gPrim (qX25519Base (v (.zero : Var (B 32 :: InitIsTECtx Δ) (B 32))))) fun ekPkRaw =>
           letV (.ite (v (.zero : Var (InitIsTECtx Δ) .bool)) (litB 32 [])
             (v (.zero : Var (B 32 :: InitIsTECtx Δ) (B 32)))) fun ekSk =>
           letV (.ite (v (.zero : Var (InitIsTECtx Δ) .bool)) (pa2U (v pa)) (v ekPkRaw)) fun ekPk =>
           kTail kr ekSk ekPk)) ρ_v2 ≤
      B_tail + 72600000 := by
  have hw0 : 0 < w := by omega
  rw [kiGX_ite, kiEX_not, kiEX_and, kiEX_v, kiEX_v]
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  · refine (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _
      (B₁ := 52000000) (B₂ := B_tail + 20500000)
      (by rw [kiGX_gPrim]
          refine (kiPX_qKemEncaps_1568 hw0 hw192 _ _
            (by exact hbu.2.2.2.2.1) (by exact l_coins)).trans ?_
          rw [kiEX_eq_zero_of_noOp w _ rfl])
      fun krOpt hkrOpt => ?_) _).trans (by omega)
    have hkrOpt' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) krOpt).mp hkrOpt
    have l_krOpt := mem_kiPSupp_qKemEncaps_len hw0 _ _ hkrOpt'
    rw [kiGX_caseOptV, kiEX_v]
    rcases hkr : krOpt with _ | kr
    · rw [show (v .zero).eval _ = none from rfl]
      dsimp only [Option.elim]
      rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
    · rw [show (v .zero).eval _ = some kr from rfl]
      dsimp only [Option.elim]
      have l_kr := l_krOpt kr (by rw [hkr]; rfl)
      refine (Nat.add_le_add_left (kiGX_bindV_le hw0 _ _ _
        (B₁ := 20300000) (B₂ := B_tail + 100000)
        (by rw [kiGX_gPrim]
            refine (kiPX_qX25519Base_32 hw0 hw192 _ _ (by exact l_ekSkR)).trans ?_
            rw [kiEX_eq_zero_of_noOp w _ rfl])
        fun ekPkRaw hekPk => ?_) _).trans (by omega)
      have hekPk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) ekPkRaw).mp hekPk
      have l_ekPkR := mem_kiPSupp_qX25519Base_len hw0 _ _ hekPk'
      let isTEV : Bool := ρ_v2.get (Ext.wk (Γ := InitIsTECtx Δ) .zero)
      let ekSkRawV : Bytes := ρ_v2.get (Ext.wk (Γ := B 32 :: InitIsTECtx Δ) .zero)
      let ekSkV : Bytes := if isTEV then [] else ekSkRawV
      let ekPkV : Bytes := if isTEV then (ρ_v2.get (Ext.wk pa)).1 else ekPkRaw
      have l_ekSk : ekSkV.length ≤ 32 :=
        ite_bytes_len_le isTEV (by change ([] : Bytes).length ≤ 32; simp) l_ekSkR
      have l_ekPk : ekPkV.length ≤ 32 := ite_bytes_len_le isTEV hpa.1 l_ekPkR
      rw [kiGX_letV, kiGX_letV, kiEX_ite, kiEX_litB_eq, kiEX_eq_zero_of_noOp w (v _) rfl]
      have hl0 := opX_litB_32_nil_le hw64
      refine (Nat.add_le_add (b := 46818)
        (d := 0 + B_tail)
        (by rw [kiEX_v]; change 0 + max _ 0 ≤ 46818; omega)
        (Nat.add_le_add (b := 0) (d := B_tail)
          (kiEX_eq_zero_of_noOp w _ rfl _).le ?_)).trans (by omega)
      exact hkTail (Env.cons (t := B 32) ekPkV (Env.cons (t := B 32) ekSkV _))
        hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_kr l_ekSk l_ekPk

private theorem kiGX_initiateGdh2Mid_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (kMid : Var (B 32 :: InitIsTECtx Δ) (B 32) →
      Var (B 32 :: B 32 :: InitIsTECtx Δ) (B 32) →
      Var (.bool :: B 32 :: B 32 :: B 32 :: InitIsTECtx Δ) .bool →
      Var (InitV2Ctx Δ) .bool →
      Comp pqxdhOps pqGapDhIface (InitV2Ctx Δ)
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_isTE : Env (InitIsTECtx Δ)) {B_v2 : ℕ}
    (hpa : Params2Short (ρ_isTE.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ_isTE.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ_isTE.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_isTE.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)))
    (hpe : PrinEntryShort (ρ_isTE.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2)
    (l_ikP8 : (ρ_isTE.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_spkP8 : (ρ_isTE.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_opkP8 : ∀ o ∈ ρ_isTE.get (Ext.wk (Γ := InitBpCtx Δ) .zero), o.length ≤ 32)
    (hkMid : ∀ (ρ_v2 : Env (InitV2Ctx Δ)),
      Params2Short (ρ_v2.get (Ext.wk pa)) →
      KiSimShort (ρ_v2.get (Ext.wk sm)) →
      KiBaseShort (ρ_v2.get (Ext.wk bSt)) →
      BundleValShort (ρ_v2.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)) →
      PrinEntryShort (ρ_v2.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
        _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2 →
      (ρ_v2.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (ρ_v2.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (∀ o ∈ ρ_v2.get (Ext.wk (Γ := InitBpCtx Δ) .zero), o.length ≤ 32) →
      (ρ_v2.get (Ext.wk (Γ := B 32 :: InitIsTECtx Δ) .zero)).length ≤ 32 →
      (ρ_v2.get (Ext.wk (Γ := B 32 :: B 32 :: InitIsTECtx Δ) .zero)).length ≤ 32 →
      kiGX w (by omega) (kMid .zero .zero .zero .zero) ρ_v2 ≤ B_v2) :
    kiGX w (by omega)
      (bindV (gPrim sBytes32) fun ekSkRaw =>
       bindV (gPrim sBytes32) fun coins =>
       bindV (gPrim (resolveSigPkHC S f.kOn bSt (.zero : Var (B 32 :: InitBp8Ctx Δ) (B 32))
         (buIkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy))))) fun sigPk =>
       bindV (gPrim (qSigVerify 33 (.pair (v sigPk)
         (.pair (encEC (takeKB 32 32 (buSpkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy)))))
           (buSpkSig (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy))))))) fun v1 =>
       bindV (gPrim (qSigVerify 1569 (.pair (v sigPk)
         (.pair (encKEM (takeKB 1568 1568 (buPqspkB (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy)))))
           (buPqspkSig (v (.zero : Var (preKeyBundleTy :: Δ) preKeyBundleTy))))))) fun v2 =>
       kMid ekSkRaw coins v1 v2) ρ_isTE ≤
      20400000 * f.kOn + B_v2 + 11000000 := by
  have hw0 : 0 < w := by omega
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 1442) (B₂ := 20400000 * f.kOn + B_v2 + 10500000)
    (by rw [kiGX_gPrim]; exact kiPX_sBytes32_le hw0 _)
    fun ekSkRaw hekSk => ?_).trans (by omega)
  have hekSk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) ekSkRaw).mp hekSk
  have l_ekSkR := mem_kiPSupp_sBytes32_len hw0 _ hekSk'
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 1442) (B₂ := 20400000 * f.kOn + B_v2 + 10000000)
    (by rw [kiGX_gPrim]; exact kiPX_sBytes32_le hw0 _)
    fun coins hcoins => ?_).trans (by omega)
  have hcoins' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) coins).mp hcoins
  have l_coins := mem_kiPSupp_sBytes32_len hw0 _ hcoins'
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 20310000 * f.kOn) (B₂ := B_v2 + 10000000)
    (by rw [kiGX_gPrim]
        refine (kiPX_resolveSigPkHC_le S f.kOn hw64 hw192 bSt _ _ _
          (by exact hb) (by exact l_ikP8)).trans ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl]; omega)
    fun sigPk hsigPk => ?_).trans (by omega)
  have hsigPk' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) sigPk).mp hsigPk
  have l_sigPk : sigPk.length ≤ 32 := by
    refine mem_kiPSupp_resolveSigPkHC_len S f.kOn hw0 bSt _ _ _ ?_ ?_ hsigPk'
    · exact hb
    · exact hbu.1
  let buVal := ρ_isTE.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 3820000) (B₂ := B_v2 + 6000000)
    (by rw [kiGX_gPrim]
        refine (kiPX_qSigVerify_lin hw0 hw192 33 (by decide) _ _).trans ?_
        rw [kiEX_pair, kiEX_pair, kiEX_encEC, kiEX_takeKB,
          kiEX_eq_zero_of_noOp w (v _) rfl,
          kiEX_eq_zero_of_noOp w (buSpkB _) rfl,
          kiEX_eq_zero_of_noOp w (buSpkSig _) rfl]
        have l_bSpk : buVal.2.2.1.length ≤ 32 := hbu.2.1
        have l_bSpkSig : buVal.2.2.2.1.length ≤ 64 := hbu.2.2.1
        have l_tk := List.length_take_le 32 buVal.2.2.1
        have l_enc : (TAG_EC_DJB :: List.take 32 buVal.2.2.1).length =
          (List.take 32 buVal.2.2.1).length + 1 := rfl
        change (0 + ((0 + (38 * buVal.2.2.1.length + 66) +
            (38 * (List.take 32 buVal.2.2.1).length + 66)) + 0)) +
          1107 * (sigPk.length +
            (TAG_EC_DJB :: List.take 32 buVal.2.2.1).length +
            buVal.2.2.2.1.length) + 3665000 ≤ 3820000
        omega)
    fun v1 _ => ?_).trans (by omega)
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 5650000) (B₂ := B_v2)
    (by rw [kiGX_gPrim]
        refine (kiPX_qSigVerify_lin hw0 hw192 1569 (by decide) _ _).trans ?_
        rw [kiEX_pair, kiEX_pair, kiEX_encKEM, kiEX_takeKB,
          kiEX_eq_zero_of_noOp w (v _) rfl,
          kiEX_eq_zero_of_noOp w (buPqspkB _) rfl,
          kiEX_eq_zero_of_noOp w (buPqspkSig _) rfl]
        have l_bPq : buVal.2.2.2.2.2.2.1.length ≤ 1568 := hbu.2.2.2.2.1
        have l_bPqSig : buVal.2.2.2.2.2.2.2.length ≤ 64 := hbu.2.2.2.2.2
        have l_tk := List.length_take_le 1568 buVal.2.2.2.2.2.2.1
        have l_enc :
          (TAG_KYBER_1024 :: List.take 1568 buVal.2.2.2.2.2.2.1).length =
            (List.take 1568 buVal.2.2.2.2.2.2.1).length + 1 := rfl
        change (0 + ((0 + (38 * buVal.2.2.2.2.2.2.1.length + 66) +
            (38 * (List.take 1568 buVal.2.2.2.2.2.2.1).length + 66)) + 0)) +
          1107 * (sigPk.length +
            (TAG_KYBER_1024 :: List.take 1568 buVal.2.2.2.2.2.2.1).length +
            buVal.2.2.2.2.2.2.2.length) + 3665000 ≤ 5650000
        omega)
    fun v2 _ => ?_).trans (by omega)
  exact hkMid _ hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_ekSkR.le l_coins.le

private theorem kiGX_initiateGdh2PostBp_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy)
    (kIsTE : Var (InitIsTECtx Δ) .bool →
      Comp pqxdhOps pqGapDhIface (InitIsTECtx Δ)
        (.prod keyIndRespTy (.prod simTy fgSessCtrTy)))
    (ρ_bp : Env (InitBpCtx Δ)) {B_isTE : ℕ}
    (hpa : Params2Short (ρ_bp.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ_bp.get (Ext.wk sm)))
    (hb : KiBaseShort (ρ_bp.get (Ext.wk bSt)))
    (hbu : BundleValShort (ρ_bp.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)))
    (hpe : PrinEntryShort (ρ_bp.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
      _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2)
    (l_ikP8 : (ρ_bp.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_spkP8 : (ρ_bp.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32)
    (l_opkP8 : ∀ o ∈ ρ_bp.get .zero, o.length ≤ 32)
    (hkIsTE : ∀ (ρ_isTE : Env (InitIsTECtx Δ)),
      Params2Short (ρ_isTE.get (Ext.wk pa)) →
      KiSimShort (ρ_isTE.get (Ext.wk sm)) →
      KiBaseShort (ρ_isTE.get (Ext.wk bSt)) →
      BundleValShort (ρ_isTE.get (Ext.wk (Γ := preKeyBundleTy :: Δ) .zero)) →
      PrinEntryShort (ρ_isTE.get (Ext.wk (Γ := .prod .nat principalEntryTy ::
        _root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ) .zero)).2 →
      (ρ_isTE.get (Ext.wk (Γ := B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (ρ_isTE.get (Ext.wk (Γ := B 32 :: B 32 :: InitBp8Ctx Δ) .zero)).length ≤ 32 →
      (∀ o ∈ ρ_isTE.get (Ext.wk (Γ := InitBpCtx Δ) .zero), o.length ≤ 32) →
      kiGX w (by omega) (kIsTE .zero) ρ_isTE ≤ B_isTE) :
    kiGX w (by omega)
      (bindV (gPrim (koskBundleOkPowsHC S f.kOn bSt (smPows (v sm))
          (.zero : Var (B 32 :: InitBp8Ctx Δ) (B 32))
          (.zero : Var (B 32 :: B 32 :: InitBp8Ctx Δ) (B 32))
          (.zero : Var (InitBpCtx Δ) (.opt (B 32))))) fun ok =>
       .ite (.not (v ok)) (.ret (.pair rNone (.pair (v sm) (v fgSh))))
         (letV (.and (.not (pa2DhFlag (v pa)))
           (ephSidMatchesE (.zero : Var (_root_.SignalPqxdh.LegacyCosted.sidT :: preKeyBundleTy :: Δ)
             _root_.SignalPqxdh.LegacyCosted.sidT) (pa2EphTarget (v pa)))) fun isTE =>
          kIsTE isTE)) ρ_bp ≤
      61000000 * f.kOn + B_isTE + 100 := by
  have hw0 : 0 < w := by omega
  refine (kiGX_bindV_le hw0 _ _ _
    (B₁ := 61000000 * f.kOn) (B₂ := B_isTE)
    (by rw [kiGX_gPrim]
        refine (kiPX_koskBundleOkPowsHC_le S f.kOn hw64 hw192 bSt _ _ _ .zero _
          (by exact hb) (by exact l_ikP8) (by exact l_spkP8) (by exact l_opkP8)).trans ?_
        rw [kiEX_eq_zero_of_noOp w _ rfl]; omega)
    fun ok _ => ?_).trans (by omega)
  rw [kiGX_ite, kiEX_not, kiEX_v]
  split_ifs
  · rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair rNone _) rfl]; omega
  · rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
    refine (Nat.add_le_add_left (Nat.add_le_add_left
      (hkIsTE _ hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8) 0) 0).trans (by omega)

theorem kiGX_initiateGdh2ShadowBH_le (S : Setup) (f : KeyIndKFuels) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) (ρ : Env Δ)
    (hpa : Params2Short (ρ.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt))) :
    kiGX w (by omega) (initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x) ρ ≤
      306000000 * f.kOn + 929000 * f.kFg + 310000000 := by
  have hw0 : 0 < w := by omega
  unfold initiateGdh2ShadowBH
  dsimp only
  rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl, kiGX_ite]
  have hg0 : kiEX w (.not (initGuardOkE hasOpk))
      (Env.cons (t := preKeyBundleTy) ((Expr.snd (.snd (v x))).eval ρ) ρ) ≤ 80 :=
    kiEX_not_initGuardOkE_le w hasOpk _ ρ
  change 0 + (kiEX w (.not (initGuardOkE hasOpk))
      (Env.cons (t := preKeyBundleTy) ((Expr.snd (.snd (v x))).eval ρ) ρ) +
    (if (Expr.not (initGuardOkE hasOpk)).eval
        (Env.cons (t := preKeyBundleTy) ((Expr.snd (.snd (v x))).eval ρ) ρ)
      then kiGX w hw0 (.ret _) _ else kiGX w hw0 (letV _ _) _)) ≤ _
  cases hgo : (Expr.not (initGuardOkE hasOpk)).eval
      (Env.cons (t := preKeyBundleTy) ((Expr.snd (.snd (v x))).eval ρ) ρ)
  swap
  · simp only [↓reduceIte]
    rw [kiGX_ret, kiEX_eq_zero_of_noOp w (.pair _ _) rfl]; omega
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hbu : BundleValShort (ρ.get (Ext.wk x)).2.2 :=
      bundleValShort_of_not_initGuardOkE_false hasOpk _ ρ hgo
    refine (Nat.add_le_add_left (Nat.add_le_add hg0 (?_: kiGX w hw0 _ _ ≤
      306000000 * f.kOn + 929000 * f.kFg + 309900000)) 0).trans (by omega)
    rw [kiGX_letV]
    have hs0 : kiEX w (initSidE hasOpk (v (Δ := preKeyBundleTy :: Δ) x))
        (Env.cons (t := preKeyBundleTy) ((Expr.snd (.snd (v x))).eval ρ) ρ) = 0 := by
      cases hasOpk <;> exact kiEX_eq_zero_of_noOp w _ rfl _
    rw [hs0, Nat.zero_add, kiGX_ite, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
    split_ifs
    · rw [kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
    · rw [kiGX_caseOptV, kiEX_eq_zero_of_noOp w _ rfl, Nat.zero_add]
      rcases hue : (eFind f.kOn (stPrin (v bSt)) _).eval _ with _ | ue
      · rw [Option.elim, kiGX_ret, kiEX_eq_zero_of_noOp w _ rfl]; omega
      · rw [Option.elim]
        have hpe := hb.1 ue (mem_of_eFind_eq_some f.kOn _ _ _ hue)
        refine (kiGX_bindV_le hw0 _ _ _
          (B₁ := 61000000) (B₂ := 305500000 * f.kOn + 929000 * f.kFg + 247500000)
          (by rw [kiGX_gPrim]
              refine (kiPX_bundleP8C_le hw0 hw192 _ _ (by exact hbu)).trans ?_
              change 0 + 61000000 ≤ 61000000; omega)
          fun bp8 hbp8 => ?_).trans (by omega)
        have hbp8' := (Set.ext_iff.mp (kiGSupp_gPrim hw0 _ _) bp8).mp hbp8
        obtain ⟨l_ikP8, l_spkP8, l_opkP8⟩ := mem_kiPSupp_bundleP8C hw0 _ _ hbp8'
        rw [kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
          kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl,
          kiGX_letV, kiEX_eq_zero_of_noOp w _ rfl]
        refine (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
          (?_ : kiGX w hw0 _ _ ≤ 305500000 * f.kOn + 929000 * f.kFg + 247500000) 0) 0) 0).trans (by omega)
        refine (kiGX_initiateGdh2PostBp_le S f hw64 hw192 pa sm bSt fgSh _ _
          (B_isTE := 244400000 * f.kOn + 929000 * f.kFg + 247000000)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans (by omega)
        · exact hpa
        · exact hsm
        · exact hb
        · exact hbu
        · exact hpe
        · exact l_ikP8
        · exact l_spkP8
        · intro o ho; exact l_opkP8 o ho
        · intro ρ_isTE hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8
          refine (kiGX_initiateGdh2Mid_le S f hw64 hw192 pa sm bSt _ ρ_isTE
            (B_v2 := 224000000 * f.kOn + 929000 * f.kFg + 236000000)
            hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 ?_).trans (by omega)
          intro ρ_v2 hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_ekSkR l_coins
          refine (kiGX_initiateGdh2PostV2_le hw64 hw192 pa sm bSt fgSh _ ρ_v2
            (B_tail := 224000000 * f.kOn + 929000 * f.kFg + 163400000)
            hpa hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_ekSkR l_coins ?_).trans (by omega)
          intro ρ_ek hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_kr l_ekSk l_ekPk
          exact kiGX_initiateGdh2TailC_le S f hw64 hw192 sm bSt fgSh ρ_ek
            hsm hb hbu hpe l_ikP8 l_spkP8 l_opkP8 l_kr l_ekSk l_ekPk

theorem mem_kiGSupp_initiateGdh2ShadowBH (S : Setup) (f : KeyIndKFuels) {w : ℕ} (hw : 0 < w)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty pqSig)}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (hasOpk : Bool) (x : Var Γ₄ initQTy) (ρ : Env Δ)
    (hpa : Params2Short (ρ.get (Ext.wk pa)))
    (hsm : KiSimShort (ρ.get (Ext.wk sm))) (hb : KiBaseShort (ρ.get (Ext.wk bSt)))
    (hfS : ∀ se ∈ (ρ.get (Ext.wk fgSh)).1, FgEntryShort se.2)
    {out : keyIndRespTy.denote × simTy.denote × fgSessCtrTy.denote}
    (hy : out ∈ kiGSupp w hw (initiateGdh2ShadowBH S f pa sm bSt fgSh hasOpk x) ρ) :
    LegacyRespShort out.1 ∧ KiSimShort out.2.1 ∧ (∀ se ∈ out.2.2.1, FgEntryShort se.2) := by
  unfold initiateGdh2ShadowBH at hy
  dsimp only at hy
  have h1 := mem_kiGSupp_letV hw _ _ ρ hy
  rcases mem_kiGSupp_ite hw _ _ _ _ h1 with ⟨_, hr⟩ | ⟨hnot, h2⟩
  · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
  · have hbu : BundleValShort (ρ.get (Ext.wk x)).2.2 :=
      bundleValShort_of_not_initGuardOkE_false hasOpk _ ρ hnot
    have h3 := mem_kiGSupp_letV hw _ _ _ h2
    rcases mem_kiGSupp_ite hw _ _ _ _ h3 with ⟨_, hr⟩ | ⟨_, h4⟩
    · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
    · rcases mem_kiGSupp_caseOptV hw _ _ _ _ h4 with ⟨_, hr⟩ | ⟨ue, hue, h5⟩
      · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
      · have hpe := hb.1 ue (mem_of_eFind_eq_some f.kOn _ _ _ hue)
        obtain ⟨bp8, hbp8, h6⟩ := mem_kiGSupp_bindV hw _ _ _ h5
        have hbp8' := (Set.ext_iff.mp (kiGSupp_gPrim hw _ _) bp8).mp hbp8
        obtain ⟨l_ikP8, l_spkP8, l_opkP8⟩ := mem_kiPSupp_bundleP8C hw _ _ hbp8'
        have h7 := mem_kiGSupp_letV hw _ _ _ h6
        have h8 := mem_kiGSupp_letV hw _ _ _ h7
        have h9 := mem_kiGSupp_letV hw _ _ _ h8
        obtain ⟨ok, _, h10⟩ := mem_kiGSupp_bindV hw _ _ _ h9
        rcases mem_kiGSupp_ite hw _ _ _ _ h10 with ⟨_, hr⟩ | ⟨_, h11⟩
        · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
        · have h12 := mem_kiGSupp_letV hw _ _ _ h11
          obtain ⟨ekSkRaw, hekSk, h13⟩ := mem_kiGSupp_bindV hw _ _ _ h12
          have hekSk' := (Set.ext_iff.mp (kiGSupp_gPrim hw sBytes32 _) ekSkRaw).mp hekSk
          have l_ekSkR := mem_kiPSupp_sBytes32_len hw _ hekSk'
          obtain ⟨coins, _, h14⟩ := mem_kiGSupp_bindV hw _ _ _ h13
          obtain ⟨sigPk, _, h15⟩ := mem_kiGSupp_bindV hw _ _ _ h14
          obtain ⟨v1, _, h16⟩ := mem_kiGSupp_bindV hw _ _ _ h15
          obtain ⟨v2, _, h17⟩ := mem_kiGSupp_bindV hw _ _ _ h16
          rcases mem_kiGSupp_ite hw _ _ _ _ h17 with ⟨_, hr⟩ | ⟨_, h18⟩
          · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
          · obtain ⟨krOpt, hkrOpt, h19⟩ := mem_kiGSupp_bindV hw _ _ _ h18
            have hkrOpt' := (Set.ext_iff.mp (kiGSupp_gPrim hw _ _) krOpt).mp hkrOpt
            have l_krOpt := mem_kiPSupp_qKemEncaps_len hw _ _ hkrOpt'
            rcases mem_kiGSupp_caseOptV hw _ _ _ _ h19 with ⟨_, hr⟩ | ⟨kr, hkr, h20⟩
            · have e0 := mem_kiGSupp_ret hw _ _ hr; subst e0; exact ⟨trivial, hsm, hfS⟩
            · have l_kr := l_krOpt kr hkr
              obtain ⟨ekPkRaw, hekPk, h21⟩ := mem_kiGSupp_bindV hw _ _ _ h20
              have hekPk' := (Set.ext_iff.mp (kiGSupp_gPrim hw _ _) ekPkRaw).mp hekPk
              have l_ekPkR := mem_kiPSupp_qX25519Base_len hw _ _ hekPk'
              have h22 := mem_kiGSupp_letV hw _ _ _ h21
              have h23 := mem_kiGSupp_letV hw _ _ _ h22
              change out ∈ kiGSupp w hw (initiateGdh2TailC S f sm bSt fgSh) _ at h23
              refine mem_kiGSupp_initiateGdh2TailC S f hw sm bSt fgSh _
                ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h23
              · exact hsm
              · exact hb
              · exact hfS
              · exact hbu
              · exact hpe
              · exact l_ikP8
              · exact l_spkP8
              · intro o ho; exact l_opkP8 o ho
              · exact l_kr
              · exact ite_bytes_len_le _ (by change ([] : Bytes).length ≤ 32; simp) l_ekSkR.le
              · exact ite_bytes_len_le _ hpa.1 l_ekPkR

end SharedHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore

-- AUTO-BRIDGE BEGIN
namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
export Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiStepXCommon (liftGdhToSigDdh_eq_liftGdhComp
  s1Prim_eq_liftGdh_gPrim kiEX kiLX kiLSupp kiGX kiGSupp kiPX kiPSupp kiLX_liftGdhToSigDdh
  kiLSupp_liftGdhToSigDdh kiGX_gPrim kiGSupp_gPrim eval_v_zero eval_v_step eval_v_refl kiEX_var
  kiEX_v kiEX_unit kiEX_bool kiEX_nat kiEX_none kiEX_nil kiEX_fst kiEX_snd kiEX_pair kiEX_some
  kiEX_inl kiEX_inr kiEX_cons kiEX_len kiEX_not kiEX_and kiEX_add kiEX_sub kiEX_lt kiEX_eqN
  kiEX_natEq kiEX_ite kiEX_orE kiEX_isSomeE kiEX_letE kiEX_eLet kiEX_eLet2 kiEX_caseOpt
  kiEX_eCaseOpt kiEX_eCaseSum kiEX_eFind_le kiEX_eAny_le kiEX_eMap_le legacyNoOpB
  exprOpsB_mapExpr_of_legacyNoOpB kiEX_eq_zero_of_noOp kiEX_litB_32_nil kiEX_litB_32_32 kiEX_lenB
  kiEX_u32OfNat kiEX_eqU32_le kiEX_optU32Eq_le kiEX_widenB kiEX_consB kiEX_encEC kiEX_encKEM
  kiEX_takeKB kiEX_dropB kiEX_slice32_le kiEX_eqB_le kiEX_eqB_le_of_left32 kiEX_eqB_le_of_right32
  kiEX_eqB_le_of_left1568 kiEX_nonZero32_le kiLX_ret kiGX_ret kiPX_ret mem_kiLSupp_ret
  mem_kiGSupp_ret mem_kiPSupp_ret kiLX_letV kiGX_letV kiPX_letV mem_kiLSupp_letV mem_kiGSupp_letV
  mem_kiPSupp_letV kiLX_bindV_le kiGX_bindV_le kiPX_bindV_le mem_kiLSupp_bindV mem_kiGSupp_bindV
  mem_kiPSupp_bindV kiLX_ite kiGX_ite kiPX_ite mem_kiLSupp_ite mem_kiGSupp_ite mem_kiPSupp_ite
  kiLX_caseOptV kiGX_caseOptV kiPX_caseOptV mem_kiLSupp_caseOptV mem_kiGSupp_caseOptV
  mem_kiPSupp_caseOptV kiLX_caseSumV kiGX_caseSumV kiLX_findMV_le kiGX_findMV_le kiPX_findMV_le
  mem_kiLSupp_findMV mem_kiGSupp_findMV mem_kiPSupp_findMV kiPX_anyMV_le kiPX_sBytes32_le
  mem_kiPSupp_sBytes32_len kiPX_sDrKey96_le mem_kiPSupp_sDrKey96_len kiPX_sRandom64_le
  mem_kiPSupp_sRandom64_len kiTX_sampleDrKey96LiftC_le mem_kiTSupp_sampleDrKey96LiftC_len
  kiPX_qPow8_32 mem_kiPSupp_qPow8_len kiPX_qX25519Base_32 mem_kiPSupp_qX25519Base_len
  kiPX_qSigPkGen_32 mem_kiPSupp_qSigPkGen_len kiPX_qX25519_32 mem_kiPSupp_qX25519_len
  kiPX_qIsCanonical_32 kiPX_qSigVerify_lin kiPX_qSigSign_lin mem_kiPSupp_qSigSign_len
  kiLX_qSigDdhSign_lin mem_kiLSupp_qSigDdhSign_len kiPX_qKemKeyGen_64 mem_kiPSupp_qKemKeyGen_len
  kiPX_qKemEncaps_1568 mem_kiPSupp_qKemEncaps_len kiPX_qKemDecaps_lin mem_kiPSupp_qKemDecaps_len
  kiGX_ddhQ_32 exprExtra_finPairToNatE_le exprExtra_finTripleToNatE_le exprExtra_initPayToNatE_le
  exprExtra_accPayToNatE_le exprExtra_finSidToNatExpr_le kiTX_dispatchKeyIndQ
  kiTSupp_dispatchKeyIndQ kiTX_liftSigDdhNoFgArm_le mem_kiTSupp_liftSigDdhNoFgArm
  kiTX_liftSigDdhSessArm_le mem_kiTSupp_liftSigDdhSessArm handshakeHdr_kemCt_encode_len_ge
  keyIndGame_acceptOPK_kemCt_len_le keyIndGame_acceptNoOPK_kemCt_len_le keyIndGame_roQuery_len_le
  exprExtra_mapExpr_eq_kiEX kiTX_liftGdh_eq_kiGX projVal_mem_kiLSupp projVal_mem_kiGSupp
  kiLX_s1Prim kiLSupp_s1Prim mem_kiTSupp_ite' mem_kiTSupp_ite_iff mem_kiTSupp_caseOpt_iff
  DrKeyShort PrinEntryShort SpkEntryShort OpkEntryShort HdrValShort BundleValShort
  PreKeyBundleFullShort KeyIndQueryBundleFullShort SessEntryShort RespEntryShort FgPosShort
  FgEntryShort KiBaseShort KiSimShort KiShadowShort Params2Short ParamsShort LegacyRespShort
  KeyIndRespShort keyIndRespShort_embedVal noDhSecretsKeyInd_of_respShort
  keyIndResp_encode_len_le_18000 keyIndRSer_time_le_1200k kiShadowShort_empty
  avlInsertAtPathC_preserves_val avlSearchB192C_preserves_val RoPosPackShort mem_of_eFind_eq_some
  mem_eMap_eval kiEX_getDBytes_le eval_getDBytes_len kiEX_optBytesEq_left32_le kiEX_isAdvPowsE_le
  kiEX_kyberCheckE_le kiPX_findHonestHC_le mem_kiPSupp_findHonestHC kiPX_isGameSpkHC_le
  kiPX_isGameOpkHC_le kiPX_resolveSigPkHC_le mem_kiPSupp_resolveSigPkHC_len kiPX_honestPeerHC_le
  kiPX_checkProvHC_le kiPX_koskBundleOkPowsHC_le kiPX_koskSenderOkPowsHC_le kiPX_lookupSpkSkHC_le
  mem_kiPSupp_lookupSpkSkHC_len kiPX_partnerHC_le kiGX_chooseRespRandHC_le
  mem_kiGSupp_chooseRespRandHC kiGX_chooseInitRandHC_le mem_kiGSupp_chooseInitRandHC
  kiPX_bundleP8C_le mem_kiPSupp_bundleP8C kiGX_mkSecretPosC_le mem_kiGSupp_mkSecretPosC
  kiGX_mkPairPosC_le mem_kiGSupp_mkPairPosC kiGX_computePosC_le mem_kiGSupp_computePosC
  kiGX_computeOptPosInitC_le mem_kiGSupp_computeOptPosInitC kiGX_ddhEqC_le kiGX_ddhEqOptC_le
  kiGX_entryMatchesC_le kiGX_fgPatchShadowC_le mem_kiGSupp_fgPatchShadowC kiGX_fgSessScanPackC_le
  mem_kiGSupp_fgSessScanPackC kiGX_roParsedPrePos160C_le mem_kiGSupp_roParsedPrePos160C
  kiGX_roParsedPrePos192C_le mem_kiGSupp_roParsedPrePos192C kiTX_roRawFallbackShadowAtomicC_le
  mem_kiTSupp_roRawFallbackShadowAtomicC kiTX_roParsedPostPosShadowAtomicC_le
  mem_kiTSupp_roParsedPostPosShadowAtomicC kiTX_roParsedShadowAtomicC_le
  mem_kiTSupp_roParsedShadowAtomicC kiGX_wrapBase2_le mem_kiGSupp_wrapBase2 kiGX_wrapSim2_le
  mem_kiGSupp_wrapSim2 kiPX_corruptB_le mem_kiPSupp_corruptB kiPX_testB_le mem_kiPSupp_testB
  kiPX_revealB_le mem_kiPSupp_revealB kiPX_revealSpkB_le mem_kiPSupp_revealSpkB
  kiGX_registerGdhB_le mem_kiGSupp_registerGdhB)
end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
-- AUTO-BRIDGE END
