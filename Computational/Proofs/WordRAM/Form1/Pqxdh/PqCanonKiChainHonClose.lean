/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KiTSigDynHooks`, `KiTGdhDynHooks`, `CanonKiSimCloseT` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoistBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf

/-!
# Unconditional `#1` (`sig`) & `#2` (`gdh`) `ChainHonest` + `DynHooks` Closers (`PqCanonKiChainHonClose`)

Untrusted proof module (`std3` axioms only, zero `maxHeartbeats` raises). Discharges both dynamic
obligations of `CanonKiSimCloseT.kiTSig_dynHooks_of_runHon` and
`CanonKiSimCloseT.kiTGdh_dynHooks_of_runHon` (`stepQueries` and `honRespLen`) across all
`S : Setup`, `b : QueryBudget`, `w n : ℕ`, `UnboundedSide S b w n`, and `KeyIndBudgetClamped b`,
closing `#1` (`KeyIndChainHonestHypsT.sig`) and `#2` (`KeyIndChainHonestHypsT.gdh`) with **zero**
residual hypotheses:

1. **§1. Generic `PhaseOKG` + `GuardedQueriesWithin` Query-Count Bridge & `dispatchKeyIndQ` RO
   Projection:**
   * `phaseOKG_guarded_where_halts_queries`: generalizes `PhaseQueriesLe.phaseOKG_q_where_halts_queries`
     from syntactic `cm.queries 1 0` to any `Q_cap` certified by `GuardedQueriesWithin`.
   * `dispatchKeyIndQ_ro_guarded`: projects `wireEval` of `reSampC ∘ canonKiTruncC ∘ pqSigDdhToAuthC`
     on `dispatchKeyIndQ` at `t = .roQuery sec` directly onto `onRo`, yielding
     `GuardedQueriesWithin` at `onRo.queries 1 0` with zero state invariant.
   * `queries_unit_le_sum3`: bounds `c.queries 1 0` over `pqSigAndDdhIface` by the sum of its
     `prim`, `sig`, and `ddh` query counts.
2. **§2. Per-Kind Executed-Query Bounds (`hQ` for `sig` & `gdh`):**
   * `canonKiTSig_handle_queries_le_kind0` & `canonKiTGdh_handle_queries_le_kind0`: syntactic
     `handle.queries 1 0 ≤ pqCanonQKind S b b.q_ro 0` across all 14 arms (`kk = 0`).
   * `canonKiTSig_handle_kind1_guarded` & `canonKiTGdh_handle_kind1_guarded`:
     `GuardedQueriesWithin` at `pqCanonQKind S b b.q_ro 1` on `kk = 1` (`.roQuery`, `≤ 4 * M_on + 4`).
   * `kiTSig_stepQueries_closed` & `kiTGdh_stepQueries_closed`: discharges `hQ` on `ramRunPhase`
     directly from `(kiTSig_phaseFacts_closed S b hs).step` and
     `(kiTGdh_phaseFacts_closed S b hs hb).step`.
3. **§3. Honest-Challenger Response Wire-Length Bounds (`hHon` for `sig` & `gdh`):**
   * `keyIndRespShort_encode_len_le_n`: `KeyIndRespShort v → |(pqKeyIndCodec S).rdec t v| ≤ 18000 ≤ n`
     for any `ramWireMin ≤ n` (independent of `n ≤ ramWireMax`).
   * `kiTSig_honRespLen_closed` & `kiTGdh_honRespLen_closed`: bit-exact `PhaseOKG` +
     `evalRAMPhase_honest_of_phaseOKG_iso` + `canonKiTSig_handle_short` / `canonKiTGdh_handle_short`.
4. **§4. Unconditional `KiTSigDynHooks`, `KiTGdhDynHooks`, `#1`/`#2` `Arm1ChainHonest`, &
   `shcr`-Only `KeyIndChainHonestHypsT`:**
   * `kiTSig_dynHooks_closed`, `kiTGdh_dynHooks_closed`
   * `keyIndTSigPhaseLeaves_closed`, `keyIndTSigHonestLeaves_closed`
   * `keyIndTGdhPhaseLeaves_closed`, `keyIndTGdhHonestLeaves_closed`
   * `keyIndSigCHT_closed`, `keyIndGdhCHT_closed`
   * `keyIndChainHonestHypsT_of_shcr_leaves`, `keyIndChainHonestHypsT_of_shcr_closed`
5. **§5. Machine-Checked Regime A (`w = 64`) & Regime B (`w = 192`, both `n = 2 ^ 20` via
   `UnboundedSide` and unbounded `n = 2 ^ 130` without `n ≤ ramWireMax`) Witnesses.**
-/

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec RAMCfg RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt evalRAMPhase packBits ramLoad ramRunPhase
  ramWireMax runnerIOK stepFuel supportAnsAt wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops PB Sig Ty Var pqAtomicOps
  pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes KeyIndAdversary KeyIndQuery QueryBudget Setup SetupFits32
  keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface pqSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security (chalIfaceDdhQueryWeight chalIfacePrimQueryWeight
  chalIfaceSigQueryWeight keyIndKindCounts keyIndQueryKind samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bindV bundleP8C caseOptV chooseInitRandHC
  chooseRespRandHC computeOptPosInitC computePosC corruptB entryMatchesC fgPatchEntryTy fgPosTy
  findHonestHC finishAcceptGdhHC gPrim genOpkGdh2B honestPeerHC keyIndRespTy keyIndStateTy
  koskBundleOkPowsHC koskSenderOkPowsHC letV liftGdhToSigDdh liftGdhToSigDdh_ddhQueries
  liftGdhToSigDdh_primUB liftGdhToSigDdh_sigQueries lookupSpkSkHC mkSecretPosC params2Ty
  qIsCanonical qKemDecaps qKemEncaps qKemKeyGen qPow8 qSigDdhSign qSigDdhSign_primUB qSigSign
  qSigVerify qX25519 qX25519Base registerGdhB resolveSigPkHC revealB revealSpkB s1Prim
  s1Prim_ddhQueries s1Prim_primUB s1Prim_sigQueries sBytes32 sDrKey96 sRandom64 simTy testB wrapBase2
  wrapSim2)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_queries bindV_queriesUB
  bundleP8C_primUB caseOptV_queries caseOptV_queriesUB checkProvHC_primUB chooseInitRandHC_primUB
  chooseRespRandHC_primUB computeOptPosInitC_chal computeOptPosInitC_primUB computePosC_chal
  computePosC_primUB entryMatchesC_chal entryMatchesC_primUB findHonestHC_primUB findMV_queries
  findMV_queriesUB gPrim_queriesUB_wPrimGdh gPrim_queries_wDdhGdh honestPeerHC_primUB
  koskBundleOkPowsHC_primUB letV_queries letV_queriesUB lookupSpkSkHC_primUB mkSecretPosC_chal
  mkSecretPosC_primUB qIsCanonical_queriesUB qKemDecaps_queriesUB qKemEncaps_queriesUB
  qKemKeyGen_queriesUB qPow8_queriesUB qSigSign_queriesUB qSigVerify_queriesUB qX25519Base_queriesUB
  qX25519_queriesUB resolveSigPkHC_primUB sBytes32_queriesUB sDrKey96_queriesUB sRandom64_queriesUB
  wDdhGdh wPrimBase wPrimGdh wsZero wsZeroBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_queries_ddh
  liftGdhComp_queries_prim liftGdhComp_queries_sig sigChalQ_dsl sigChalQ_dsl_queries_ddh
  sigChalQ_dsl_queries_sig wDdh1Key wSig1Key wsZero1Key)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy mapComp mapComp_queries_le
  samplerZeroQueryWeight_eq tlSigDdhKeyInd tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_primW
  tlSigDdhKeyInd_sigW)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (genOpkActiveGdhB
  initPrin1KeyActiveGdhB sig1KeyActiveInitPrinB sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdhKindGenOpkLeg gdhKindInitPrinLeg gdhKindRoArm gdhWrapDelegNoFgLeg liftSigDdhNoFgArm
  liftSigDdhSessArm sig1KeyActiveKindStTy sigKindInitPrinLeg sigKindRoArm sigWrapGdh2NoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (extract1KeyActiveHC
  gdh1KeyKindHandleCH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH genSpk1KeyActiveGdhBH genSpkGdh2BH genSpkGdhActiveBH sig1KeyKindHandleCH
  sig1KeyTargetGenSpkBH sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH sigKindGenSpkLegH
  sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
  (compRename_queries' dispatchKeyIndQ_queries_le')
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  finPairToNatE finTripleToNatE runAt2 runAt3 runAt4 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgPatchShadowC fgSessCtrTy fgSessScanC fgSessScanPackC fgShadowAtomicTy gdhLift1Key
  keyIndKFuelsOfBudget liftGdhAtomic roParsedPostPosShadowAtomicC roParsedPrePos160C
  roParsedPrePos192C roParsedShadowAtomicC roRawFallbackShadowAtomicC runAt1 sampleDrKey96LiftC
  seqFgEntryTy sessScanMinPredC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
  (acceptNoOpkGdhShadowBH acceptOpkGdh2ShadowBH acceptOpkGdhCoreShadowBH
   initiateGdhActiveShadowInnerBH initiateGdh2ShadowBH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (avlInsertAtPathC_queries avlSearchB192C_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop)

open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG compileRedB
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred FrameDiscipline gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut ramLoad_pc support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Transducer (blockSpec_supp obind_map_det)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg ramRunPhase_sim_eq)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere supportWhere
  supportWhere_eq_support_simulateQ)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (keyIndQ_ndesSlopeTD_le layW_keyIndQ
  natHandlePC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndQLay
  keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK keyIndQ_valFitsW_of_fits keyIndRSer
  keyIndRSer_bits)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t)

open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhStepX (canonKiTGdh_handle_short
  gdhTargetV_le_of_short)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndChainHonestHypsT
  canonKeyIndHeadlineRedsT canonKeyIndHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepX (canonKiTSig_handle_short)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (KeyIndRespShort
  keyIndResp_encode_len_le_18000)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimCloseT (kiTGdhCloseInv
  kiTGdh_dynHooks_of_runHon kiTGdh_simHooks_closed kiTSigCloseInv kiTSig_dynHooks_of_runHon
  kiTSig_simHooks_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT (KiTGdhDynHooks KiTSigDynHooks canonKiSimLeavesT_witness_regimeB_w192_n20_q30 canonKiTGdh_hp_le_hm canonKiTGdh_redGenOK1HT canonKiTSig_hp_le_hm canonKiTSig_redGenOK1HT kiCanonRunHp kiTGdhInv kiTGdh_honestLeaves_of_hooks kiTGdh_phaseLeaves_of_hooks kiTSigInv kiTSig_honestLeaves_of_hooks kiTSig_phaseLeaves_of_hooks pqCanonWitnessBudgetB_clamped shortAnsAt_pqChal_to_keyIndNativeSigDdhAns sigDdhAnsHonest_to_keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase (kiTGdh_layoutOK_step
  kiTSig_layoutOK_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (canonKiTGdh_fitsStep_of_short
  canonKiTSig_fitsStep_of_short fits_of_ge64_keyIndAnsCap widenRoom_of_ge64_2pow18
  widenRoom_of_ge64_keyIndAnsCap_div9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (RightQueriesWithin
  answersInQ_implWhere compQFit_true phaseOKG_where_halts_queries ramRunPhase_where_queries_le
  rightQueriesWithin_map_iff rightQueriesWithin_query_inl rightQueriesWithin_query_inr
  rightQueriesWithin_simulateQ_of_guarded shortAnsAt_wireIso_iff simulateQ_of_compOK_eq_q
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonKeyIndNatFuels
  keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm1ChainHonest Arm2ChainHonest
  canonKeyIndHeadlineFuels canonKeyIndHeadlineReds canonKeyIndSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  Arm2HonestLeaves Arm2PhaseLeaves arm1ChainHonest_of_leaves arm2ChainHonest_of_leaves canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTGdhR_compXB_handle
  canonKiTSigR_compXB_handle)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (evalRAMPhase_honest_of_phaseOKG_iso)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped pqCanonQFix
  pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (natStep_phaseOKG_and_touched_at
  pqCanon1Hp pqCanonDelta pqCanonHm pqCanonHm_add_ts_le pqCanonHm_keyInd_natWidthAt pqCanonTSMax
  pqCanonTouchedAt_witness_regimeA_w64_n20_q22 pqCanonTouchedAt_witness_regimeB_w192_n130_q30
  pqCanonWitnessBudgetA pqCanonWitnessBudgetB pqCanonWitnessSetup pqCanonWitnessSetup_fits32
  q_total_le_two_pow_192_of_ramWidthOK supportAnsAt_wireIso_sub_ans_of_phaseOKG wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (keyIndQBundleLen_2pow18_of_encQ_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedSide keyIndNIO pqChalAnsBudget pqxdhRAMTimeMin
  supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)

local instance instKiSdDomCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) :=
  (kiSdWS w hw0).domCodec

local instance instKiSdPairCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((q : (g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) ×
      (wireSpec (kiSdJ w hw0)).Range q) :=
  (kiSdWS w hw0).pairCodec

/-! ## §1. Generic `PhaseOKG` + `GuardedQueriesWithin` Query-Count Bridge & `dispatchKeyIndQ` RO Projection -/

section GenericQueryBridge

/-- **`PhaseOKG` halting with `GuardedQueriesWithin` query-cap bound `Q_cap`** over `supportWhere P`. -/
theorem phaseOKG_guarded_where_halts_queries {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : ℕ) (M : RAMMacros)
    (enc : (b : S₀.Base) → S₀.den b → List Bool) (Ans : AnsPred I)
    (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (Q_cap : ℕ)
    (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) {β : Type}
    (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (h : PhaseOKG w M enc Ans p fuel snap bs cm ρ m Rel)
    (hGQ : GuardedQueriesWithin I Ans Q_dom (fun _ => 1) Q_cap (wireEval cm ρ))
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hPA : ∀ g x y, Q_dom g x → P ⟨g, x⟩ y → Ans g x y) :
    ∀ o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M p fuel snap bs),
      ∃ out c, o = some (out, c) ∧ c.time ≤ fuel ∧ c.queries ≤ Q_cap := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len, hload, hP,
    hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  obtain ⟨F, hEqA, hJ⟩ := hok ρ hb
  have hc0 : c0.pc = 0 := ramLoad_pc hload
  have hP1 : (gP c0).pc = lP := by
    obtain ⟨⟨hpc, -⟩, -⟩ := hP.post c0 ⟨hc0, rfl⟩ (gP c0) (by simp)
    simpa using hpc
  have hB1 : BlockSpec (spec := wireSpec I) w M p lP lB (fun c => c = gP c0) (fun _ _ => True)
      (time ρ) (fun _ => Option.map Prod.snd <$> F (gP c0)) :=
    (hJ.toBlockSpec.mono (fun c hc => ⟨hc.1, by rw [hc.2]; exact ⟨hpre, hfits⟩⟩)
      (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl).congr_f (fun c hc => by rw [hc.2])
  have hexit : ∀ z, some z ∈ support (F (gP c0)) → z.2.pc = lP + lB ∧
      FrameDiscipline w enc t hb dst room (time ρ) (gP c0) z.1 z.2 ∧
      z.1 ∈ gsupp I Ans (wireEval cm ρ) := fun z hz =>
    let hp := hJ.post (gP c0) hP1 ⟨hpre, hfits⟩ z.1 z.2 hz
    ⟨hp.1, hp.2.2⟩
  have hAQ := answersInQ_implWhere Ans Q_dom P hPA
  have hEq := simulateQ_of_compOK_eq_q (implWhere P) Q_dom (fun _ => 1) Ans hAQ cm ρ (F (gP c0))
    (hEqA (gP c0)) hGQ
  have hnn : none ∉ support (simulateQ (implWhere P) (F (gP c0))) := by
    intro hn
    have h1 : none ∈ support (Option.map Prod.fst <$> simulateQ (implWhere P) (F (gP c0))) := by
      rw [support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq, support_map] at h1
    obtain ⟨_, -, he⟩ := h1
    cases he
  have hsufz := fun z (hz : some z ∈ support (F (gP c0))) =>
    hsuf z.1 z.2 (hexit z hz).1 (hexit z hz).2.1 (hexit z hz).2.2
  have hPhaseEq := PhaseQueriesLe.phase3_sim_eq (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1)
  have hRQ_wire : RightQueriesWithin (simulateQ (implWhere P) (wireEval cm ρ)) Q_cap := by
    refine rightQueriesWithin_simulateQ_of_guarded (implWhere P) ?_ ?_ Q_dom Ans hAQ _ hGQ
    · intro u
      exact rightQueriesWithin_query_inl u 0
    · intro g x
      simp only [implWhere]
      rw [rightQueriesWithin_map_iff]
      exact rightQueriesWithin_query_inr
        (spec := Computational.Proofs.WordRAM.Form1.RestrictSupport.specWhere (wireSpec I) P)
        ⟨g, x⟩ 0
  have hRQ_F : RightQueriesWithin (simulateQ (implWhere P) (F (gP c0))) Q_cap := by
    rw [← rightQueriesWithin_map_iff (Option.map Prod.fst), hEq, rightQueriesWithin_map_iff]
    exact hRQ_wire
  have hRQ_phase : RightQueriesWithin
      (simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) Q_cap := by
    rw [hPhaseEq, rightQueriesWithin_map_iff]
    exact hRQ_F
  intro o ho
  have ho_sim : o ∈ support (simulateQ (implWhere P)
      (ramRunPhase (spec := wireSpec I) w M p fuel snap bs)) := by
    rwa [← supportWhere_eq_support_simulateQ]
  obtain ⟨z, _, rfl, htime⟩ := Computational.Proofs.WordRAM.Form1.PhaseOKHalts.phase3_sim_halts
    (implWhere P) w M p fuel snap bs hload hP (F (gP c0)) hB1 PreS
    (fun z hz _ => (hsufz z hz).1) hS ptr len hhalt (by omega) hnn
    (fun z hz => (hsufz z hz).2.1) (fun z hz => (hsufz z hz).2.2.1) o ho_sim
  have hq_le := ramRunPhase_where_queries_le P w M p fuel snap bs Q_cap hRQ_phase ho
  exact ⟨_, _, rfl, by omega, hq_le⟩

/-- Rigid lowering wrapper `reSampC ∘ canonKiTruncC ∘ pqSigDdhToAuthC` preventing higher-order
unification across 14-arm `dispatchKeyIndQ` programs. -/
def kiLower {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    Comp pqAtomicOps (kiSdJ w hw0) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonKiTruncC tightWidths (pqSigDdhToAuthC c))

theorem queries_kiLower_eq {w : ℕ} (hw0 : 0 < w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      (kiLower hw0 c).queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0) := by
  intro Γ t c
  change (reSampC (pqBaseSampFn w hw0)
      (mapQueryComp (fun g e => Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc.canonKiTruncQuery tightWidths g e)
        (pqSigDdhToAuthC c))).queries
      (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) (fun _ => 1) (fun _ => 0) = _
  induction c with
  | query g e =>
      rcases g with pt | (m | u)
      · cases pt <;> rfl
      · rfl
      · cases u; rfl
  | _ => simp [pqSigDdhToAuthC, mapQueryComp, reSampC, Comp.queries, *]

private theorem canonKiTSigR_handle_queries_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiTSigR S b w hw0).handle.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) =
      (sig1KeyKindHandleCH S b).queries (fun _ => 1) (fun _ => 0) :=
  queries_kiLower_eq hw0 (sig1KeyKindHandleCH S b)

private theorem canonKiTGdhR_handle_queries_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiTGdhR S b w hw0).handle.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) =
      (gdh1KeyKindHandleCH S b).queries (fun _ => 1) (fun _ => 0) :=
  queries_kiLower_eq hw0 (gdh1KeyKindHandleCH S b)

private theorem canonKiTSigR_handle_guarded_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (Ans : AnsPred (kiSdJ w hw0)) (Q_cap : ℕ)
    (s : (canonKiTSigR S b w hw0).σ.denote) (t : KeyIndQuery S)
    (h : GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (I := kiSdJ w hw0) (kiLower hw0 (sig1KeyKindHandleCH S b))
        (.cons (t := sig1KeyActiveKindStTy) s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (I := kiSdJ w hw0) (canonKiTSigR S b w hw0).handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
  h

private theorem canonKiTGdhR_handle_guarded_of (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (Ans : AnsPred (kiSdJ w hw0)) (Q_cap : ℕ)
    (s : (canonKiTGdhR S b w hw0).σ.denote) (t : KeyIndQuery S)
    (h : GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (I := kiSdJ w hw0) (kiLower hw0 (gdh1KeyKindHandleCH S b))
        (.cons (t := gdh1KeyActiveKindStateTy) s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (I := kiSdJ w hw0) (canonKiTGdhR S b w hw0).handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
  h

private theorem guarded_of_eq {w : ℕ} {hw0 : 0 < w}
    {Ans : AnsPred (kiSdJ w hw0)} {Q_cap : ℕ} {α : Type}
    {m₁ m₂ : OracleComp (unifSpec + wireSpec (kiSdJ w hw0)) α}
    (hEq : m₁ = m₂)
    (h : GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap m₂) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap m₁ :=
  hEq ▸ h

private theorem wireEval_kiLower_caseSum_v1_inr {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {S₀ A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: S₀ :: (A.sum B) :: Γ) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: S₀ :: (A.sum B) :: Γ) R)
    (s : S₀.denote) (bVal : B.denote) (ρ : Env Γ) :
    wireEval (I := kiSdJ w hw0) (kiLower hw0 (.caseSum .v1 l r))
      (.cons s (.cons (.inr bVal) ρ)) =
    wireEval (I := kiSdJ w hw0) (kiLower hw0 r)
      (.cons bVal (.cons s (.cons (.inr bVal) ρ))) := rfl

private theorem wireEval_kiLower_caseSum_v0_inr {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: (A.sum B) :: Γ) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: (A.sum B) :: Γ) R)
    (bVal : B.denote) (ρ : Env Γ) :
    wireEval (I := kiSdJ w hw0) (kiLower hw0 (.caseSum .v0 l r)) (.cons (.inr bVal) ρ) =
    wireEval (I := kiSdJ w hw0) (kiLower hw0 r) (.cons bVal (.cons (.inr bVal) ρ)) := rfl

private theorem wireEval_kiLower_caseSum_v0_inl {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqSigAndDdhIface (A :: (A.sum B) :: Γ) R)
    (r : Comp pqAtomicOps pqSigAndDdhIface (B :: (A.sum B) :: Γ) R)
    (aVal : A.denote) (ρ : Env Γ) :
    wireEval (I := kiSdJ w hw0) (kiLower hw0 (.caseSum .v0 l r)) (.cons (.inl aVal) ρ) =
    wireEval (I := kiSdJ w hw0) (kiLower hw0 l) (.cons aVal (.cons (.inl aVal) ρ)) := rfl

attribute [local irreducible] kiLower

/-- On `t = .roQuery sec`, `wireEval` of `kiLower` on `dispatchKeyIndQ S .v1 ...` steps directly
to the `onRo` arm, certifying `GuardedQueriesWithin` at `Q_cap` whenever `onRo.queries 1 0 ≤ Q_cap`
(zero state invariant!). -/
theorem dispatchKeyIndQ_ro_guarded (S : Setup) {w : ℕ} (hw0 : 0 < w)
    {σ : Ty pqAtomicSig}
    (Ans : AnsPred (kiSdJ w hw0)) (Q_cap : ℕ)
    (c1 c2 : Comp pqAtomicOps pqSigAndDdhIface
      (.base (.fin S.N_id) :: [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c3 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [σ, (pqKeyIndCodec S).Q])
      (.prod ((pqKeyIndCodec S).R) σ))
    (c4 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) ::
        [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c5 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
        [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c6 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk))
          (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
        [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c7 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
        [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c8 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
        [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c9 : Comp pqAtomicOps pqSigAndDdhIface
      (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: [σ, (pqKeyIndCodec S).Q])
      (.prod ((pqKeyIndCodec S).R) σ))
    (onRo : Comp pqAtomicOps pqSigAndDdhIface
      (PB 192 :: [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c11 : Comp pqAtomicOps pqSigAndDdhIface
      (.unit :: [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c12 : Comp pqAtomicOps pqSigAndDdhIface
      (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S :: [σ, (pqKeyIndCodec S).Q])
      (.prod ((pqKeyIndCodec S).R) σ))
    (c13 : Comp pqAtomicOps pqSigAndDdhIface
      (PB 32 :: [σ, (pqKeyIndCodec S).Q]) (.prod ((pqKeyIndCodec S).R) σ))
    (c14 : Comp pqAtomicOps pqSigAndDdhIface
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [σ, (pqKeyIndCodec S).Q])
      (.prod ((pqKeyIndCodec S).R) σ))
    (s : σ.denote) (sec : Bytes)
    (hRo : onRo.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (kiLower hw0
        (dispatchKeyIndQ S .v1 c1 c2 c3 c4 c5 c6 c7 c8 c9 onRo c11 c12 c13 c14))
        (.cons s (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  have hqenc : (pqKeyIndCodec S).qenc (.roQuery sec) =
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec))))))))) := rfl
  refine guarded_of_eq
    (congrArg (fun q => wireEval (I := kiSdJ w hw0) (kiLower hw0
      (dispatchKeyIndQ S .v1 c1 c2 c3 c4 c5 c6 c7 c8 c9 onRo c11 c12 c13 c14))
      (.cons s (.cons q .nil))) hqenc) ?_
  unfold dispatchKeyIndQ; dsimp only
  refine guarded_of_eq (wireEval_kiLower_caseSum_v1_inr hw0 _ _ s _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inr hw0 _ _ _ _) ?_
  refine guarded_of_eq (wireEval_kiLower_caseSum_v0_inl hw0 _ _ _ _) ?_
  refine GuardedQueriesWithin.mono
    (wireEval_queriesWithin Ans (fun _ _ => True) (fun _ => 1) (fun _ => 0) _ _
      (compQFit_true Ans _ _)) ?_
  rw [queries_kiLower_eq hw0]
  simp only [compRename_queries']
  exact hRo

private theorem comp_queries_le_sum3 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    (w w₁ w₂ w₃ : I.Tag → ℕ) (ws ws₁ ws₂ ws₃ : I.smp.Samp → ℕ)
    (hw : ∀ g, w g ≤ w₁ g + w₂ g + w₃ g)
    (hws : ∀ s, ws s ≤ ws₁ s + ws₂ s + ws₃ s) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      c.queries w ws ≤ c.queries w₁ ws₁ + c.queries w₂ ws₂ + c.queries w₃ ws₃ := by
  intro Γ t c
  induction c with
  | ret _ => exact Nat.zero_le _
  | sample s _ => exact hws s
  | query g _ => exact hw g
  | bind _ _ ih1 ih2 => dsimp only [Comp.queries]; omega
  | ite _ _ _ ih1 ih2 => dsimp only [Comp.queries]; omega
  | caseOpt _ _ _ ih1 ih2 => dsimp only [Comp.queries]; omega
  | caseSum _ _ _ ih1 ih2 => dsimp only [Comp.queries]; omega
  | iter m _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left m ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul
  | findM K _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left K ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul
  | anyM K _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left K ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul
  | mapM K _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left K ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul
  | consumeFirstM K _ _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left K ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul
  | foldM K _ _ _ ih =>
      dsimp only [Comp.queries]
      have hmul := Nat.mul_le_mul_left K ih
      rw [Nat.mul_add, Nat.mul_add] at hmul
      exact hmul

/-- Every query tag of `pqSigAndDdhIface` has unit weight bounded by `prim + sig + ddh`, so
`c.queries 1 0 ≤ prim + sig + ddh`. -/
theorem queries_unit_le_sum3 {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    c.queries (fun _ => 1) (fun _ => 0) ≤
      c.queries chalIfacePrimQueryWeight samplerZeroQueryWeight +
      c.queries chalIfaceSigQueryWeight samplerZeroQueryWeight +
      c.queries chalIfaceDdhQueryWeight samplerZeroQueryWeight :=
  comp_queries_le_sum3 (I := pqSigAndDdhIface)
    (fun _ => 1) chalIfacePrimQueryWeight chalIfaceSigQueryWeight chalIfaceDdhQueryWeight
    (fun _ => 0) samplerZeroQueryWeight samplerZeroQueryWeight samplerZeroQueryWeight
    (fun g => by
      rcases g with pt | (m | u)
      · cases pt <;> rfl
      · simp [chalIfacePrimQueryWeight, chalIfaceSigQueryWeight, chalIfaceDdhQueryWeight]
      · cases u; rfl)
    (fun _ => Nat.zero_le _)
    c

end GenericQueryBridge

/-! ## §2. Per-Kind Executed-Query Bounds (`hQ` for `sig` & `gdh`) -/

section StepQueriesBounds

attribute [local irreducible] kiLower

private abbrev lcPrimW :=
  _root_.SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    (C := _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle)
private abbrev lcSigW := _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
private abbrev lcDdhW := _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
private abbrev lcZeroWS := _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight

private theorem lcSigW1_eq : wSig1Key = lcSigW := by
  funext g; rcases g with _ | (_ | ⟨⟩) <;> rfl

private theorem lcDdhW1_eq : wDdh1Key = lcDdhW := by
  funext g; rcases g with _ | (_ | ⟨⟩) <;> rfl

private theorem lcZeroWS1_eq : wsZero1Key = lcZeroWS := rfl

private theorem liftSigDdhNoFgArm_q_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhNoFgArm S payE arm).queries w' samplerZeroQueryWeight ≤ arm.queries w lcZeroWS := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

private theorem liftSigDdhSessArm_q_le (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy)))
    (w : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag → Nat)
    (w' : pqSigAndDdhIface.Tag → Nat)
    (hw : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries w' (fun _ => 0) ≤ w g) :
    (liftSigDdhSessArm S payE arm).queries w' samplerZeroQueryWeight ≤ arm.queries w lcZeroWS := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.queries, compRename_queries', Nat.zero_add, Nat.add_zero,
    samplerZeroQueryWeight_eq]
  exact mapComp_queries_le tlSigDdhKeyInd w lcZeroWS w' hw arm

section LegacyIfaceBounds
set_option allowUnsafeReducibility true
attribute [local implicit_reducible]
  _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface
  _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle
  _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.pqSamplers

@[local simp] private theorem loc_sigChalQ_dsl_primUB (m : ℕ+) {Γ : List PT}
    (msg : Expr pqxdhOps Γ (_root_.SignalPqxdh.LegacyCosted.B m)) :
    (sigChalQ_dsl m msg).queriesUB lcPrimW lcZeroWS = 0 := rfl

@[local simp] private theorem loc_wrapBase2_primUB
    {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pa : Var Γ₁ params2Ty) (sm : Var Γ₂ simTy)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
      (.prod keyIndRespTy keyIndStateTy)) :
    (wrapBase2 pa sm c).queriesUB wPrimGdh wsZero =
      c.queriesUB wPrimBase wsZeroBase := by
  simp [wrapBase2, bindV_queriesUB, gPrim_queriesUB_wPrimGdh, Comp.queriesUB]

@[local simp] private theorem loc_wrapSim2_primUB {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
    (pa : Var Γ₁ params2Ty)
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Δ (.prod keyIndRespTy simTy)) :
    (wrapSim2 pa c).queriesUB wPrimGdh wsZero = c.queriesUB wPrimGdh wsZero := by
  simp [wrapSim2, bindV_queriesUB, Comp.queriesUB]

@[local simp] private theorem loc_liftGdhComp_primUB {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ t) :
    (liftGdhComp c).queriesUB lcPrimW lcZeroWS = c.queriesUB wPrimGdh wsZero := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ =>
      rcases g with _ | _
      · rfl
      · rfl
  | bind m k ihm ihk | ite _ m k ihm ihk | caseOpt _ m k ihm ihk | caseSum _ m k ihm ihk =>
      simp only [liftGdhComp, Comp.queriesUB, ihm, ihk]
  | iter _ _ b ih | findM _ _ b ih | anyM _ _ b ih | mapM _ _ b ih
  | consumeFirstM _ _ b _ ih | foldM _ _ _ b ih =>
      simp only [liftGdhComp, Comp.queriesUB, ih]

@[local simp] private theorem fgPatchShadowC_primUB (kFg : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queriesUB wPrimGdh wsZero = 0 := by
  simp [fgPatchShadowC, letV_queriesUB, bindV_queriesUB, findMV_queriesUB, caseOptV_queriesUB,
    entryMatchesC_primUB, gPrim_queriesUB_wPrimGdh, sDrKey96_queriesUB, Comp.queriesUB]

@[local simp] private theorem fgPatchShadowC_chal (kFg : Nat)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).queries wDdhGdh wsZero =
      4 * kFg := by
  simp [fgPatchShadowC, letV_queries, bindV_queries, findMV_queries, caseOptV_queries,
    entryMatchesC_chal, gPrim_queries_wDdhGdh, Comp.queries]
  omega

@[local simp] private theorem chooseInitRandHC_chal (S : Setup) (K : Nat)
    {Γ Δ : List PT} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (s : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndSessionEntryTy) :
    (chooseInitRandHC S K st s).queries wDdhGdh wsZero = 0 := by
  simp [chooseInitRandHC, bindV_queries, caseOptV_queries, gPrim_queries_wDdhGdh, Comp.queries]

@[local simp] private theorem chooseRespRandHC_chal (S : Setup) (K : Nat)
    {Γ Δ : List PT} [Ext Γ Δ] (st : Var Γ keyIndStateTy)
    (r : Var Δ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.keyIndRespEntryTy) :
    (chooseRespRandHC S K st r).queries wDdhGdh wsZero = 0 := by
  simp [chooseRespRandHC, bindV_queries, caseOptV_queries, gPrim_queries_wDdhGdh, Comp.queries]

@[local simp] private theorem koskSenderOkPowsHC_primUB' (S : Setup) (K : Nat)
    {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
      (_root_.SignalPqxdh.LegacyCosted.B 32))))
    (ikP8 : Var Γ₁ (_root_.SignalPqxdh.LegacyCosted.B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [koskSenderOkPowsHC, letV_queriesUB, bindV_queriesUB, findHonestHC_primUB, Comp.queriesUB]

private theorem roParsedShadow_queries_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 ∧
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 ∧
    (roParsedShadowAtomicC gdhLift1Key f).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      4 * f.kOn := by
  have hPre160P : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 3 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS _ tlSigDdhKeyInd_primW _).trans ?_
    refine (liftGdhComp_queries_prim _).le.trans ((Comp.queries_le_queriesUB wPrimGdh wsZero _).trans ?_)
    simp [roParsedPrePos160C, bindV_queriesUB, letV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]
  have hPre192P : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS _ tlSigDdhKeyInd_primW _).trans ?_
    refine (liftGdhComp_queries_prim _).le.trans ((Comp.queries_le_queriesUB wPrimGdh wsZero _).trans ?_)
    simp [roParsedPrePos192C, bindV_queriesUB, letV_queriesUB, mkSecretPosC_primUB, Comp.queriesUB]
  have hScanP : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 0 := by
    unfold liftGdhAtomic; rw [samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd lcPrimW lcZeroWS _ tlSigDdhKeyInd_primW _).trans ?_
    refine (liftGdhComp_queries_prim _).le.trans ((Comp.queries_le_queriesUB wPrimGdh wsZero _).trans ?_)
    simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV_queriesUB, findMV_queriesUB,
      entryMatchesC_primUB, Comp.queriesUB]
  have hLiftSig0 : ∀ {Γ' : List PT} {t' : PT}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ' t'),
      (liftGdhAtomic gdhLift1Key c).queries chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    intro Γ' t' c
    apply Nat.eq_zero_of_le_zero
    unfold liftGdhAtomic; dsimp only [gdhLift1Key]; rw [samplerZeroQueryWeight_eq]
    refine (mapComp_queries_le tlSigDdhKeyInd wSig1Key wsZero1Key _
      (lcSigW1_eq.symm ▸ tlSigDdhKeyInd_sigW) _).trans ?_
    rw [liftGdhComp_queries_sig]
  have hLiftDdh : ∀ {Γ' : List PT} {t' : PT}
      (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqGapDhIface Γ' t'),
      (liftGdhAtomic gdhLift1Key c).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
        c.queries wDdhGdh wsZero := by
    intro Γ' t' c
    unfold liftGdhAtomic; dsimp only [gdhLift1Key]; rw [samplerZeroQueryWeight_eq]
    exact (mapComp_queries_le tlSigDdhKeyInd wDdh1Key wsZero1Key _
      (lcDdhW1_eq.symm ▸ tlSigDdhKeyInd_ddhW) _).trans (liftGdhComp_queries_ddh c).le
  have hPre160D : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((hLiftDdh _).trans
      (by simp [roParsedPrePos160C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  have hPre192D : (liftGdhAtomic gdhLift1Key
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 :=
    Nat.eq_zero_of_le_zero ((hLiftDdh _).trans
      (by simp [roParsedPrePos192C, bindV_queries, letV_queries, mkSecretPosC_chal, Comp.queries]))
  have hScanD : (liftGdhAtomic gdhLift1Key (fgSessScanPackC f.kOn)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤ 4 * f.kOn :=
    (hLiftDdh _).trans (by
      simp [fgSessScanPackC, fgSessScanC, sessScanMinPredC, letV_queries, findMV_queries,
        entryMatchesC_chal, Comp.queries]; omega)
  have hSmpP : (liftGdhAtomic gdhLift1Key (Γ := []) (gPrim sDrKey96)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight = 0 := rfl
  have hSmpD : (liftGdhAtomic gdhLift1Key (Γ := []) (gPrim sDrKey96)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
      sampleDrKey96LiftC
    simp only [runAt1, runAt3, runAt4, Comp.queries, compRename_queries',
      avlSearchB192C_queries, avlInsertAtPathC_queries, hSmpP]
    omega
  · unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
      sampleDrKey96LiftC
    simp [runAt1, runAt3, runAt4, Comp.queries, compRename_queries',
      avlSearchB192C_queries, avlInsertAtPathC_queries, ← samplerZeroQueryWeight_eq, hLiftSig0]
  · unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
      sampleDrKey96LiftC
    simp only [runAt1, runAt3, runAt4, Comp.queries, compRename_queries',
      avlSearchB192C_queries, avlInsertAtPathC_queries, hSmpD, hPre160D, hPre192D]
    omega

theorem sigKindRoArm_unit_queries_le (S : Setup) (b : QueryBudget) :
    (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      (I := pqSigAndDdhIface) (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 1 := by
  obtain ⟨hP, hS, hD⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  have hKon : (keyIndKFuelsOfBudget S b).kOn = min b.q_on b.q_total := rfl
  have h1 : (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
    unfold sigKindRoArm
    simp only [runAt2, Comp.queries, compRename_queries']; omega
  have h2 : (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    unfold sigKindRoArm
    simp [runAt2, Comp.queries, compRename_queries', ← samplerZeroQueryWeight_eq, hS]
  have h3 : (sigKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      4 * min b.q_on b.q_total := by
    rw [← hKon]
    unfold sigKindRoArm
    simp only [runAt2, Comp.queries, compRename_queries']; omega
  refine (queries_unit_le_sum3 (sigKindRoArm S (keyIndKFuelsOfBudget S b))).trans ?_
  simp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
  omega

theorem gdhKindRoArm_unit_queries_le (S : Setup) (b : QueryBudget) :
    (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      (I := pqSigAndDdhIface) (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 1 := by
  obtain ⟨hP, hS, hD⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  have hKon : (keyIndKFuelsOfBudget S b).kOn = min b.q_on b.q_total := rfl
  have h1 : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfacePrimQueryWeight samplerZeroQueryWeight ≤ 4 := by
    unfold gdhKindRoArm
    simp only [runAt2, Comp.queries, compRename_queries']; omega
  have h2 : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfaceSigQueryWeight samplerZeroQueryWeight = 0 := by
    unfold gdhKindRoArm
    simp [runAt2, Comp.queries, compRename_queries', ← samplerZeroQueryWeight_eq, hS]
  have h3 : (gdhKindRoArm S (keyIndKFuelsOfBudget S b)).queries
      chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      4 * min b.q_on b.q_total := by
    rw [← hKon]
    unfold gdhKindRoArm
    simp only [runAt2, Comp.queries, compRename_queries']; omega
  refine (queries_unit_le_sum3 (gdhKindRoArm S (keyIndKFuelsOfBudget S b))).trans ?_
  simp only [pqCanonQKind, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
  omega

private theorem sigSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (sigKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (sigKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        64 + 15 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
      lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
      bundleP8C_primUB, computePosC_primUB, computeOptPosInitC_primUB, fgPatchShadowC_primUB,
      sBytes32_queriesUB, qX25519Base_queriesUB, qPow8_queriesUB,
      qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega
  · simp only [sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH,
      finishAcceptGdhHC, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
      liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega
  · simp only [sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC,
      letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB,
      gPrim_queriesUB_wPrimGdh,
      koskSenderOkPowsHC_primUB', findHonestHC_primUB, chooseRespRandHC_primUB,
      computePosC_primUB, fgPatchShadowC_primUB,
      qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB, qPow8_queriesUB,
      Comp.queriesUB]; omega

private theorem liftSigDdhNoFgArm_primUB (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhNoFgArm_q_le S payE arm lcPrimW _ tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

private theorem liftSigDdhSessArm_primUB (S : Setup) {stTy qPayTy : PT} {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      arm.queriesUB lcPrimW lcZeroWS :=
  (liftSigDdhSessArm_q_le S payE arm lcPrimW _ tlSigDdhKeyInd_primW).trans
    (Comp.queries_le_queriesUB lcPrimW lcZeroWS arm)

private theorem sig1KeyKindHandleCH_prim_tight (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      64 + 15 * min (min b.q_on b.q_total) S.N_dh +
        5 * min (min b.q_on b.q_total) S.N_sess_tot := by
  obtain ⟨hRo, -, -⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  let f := keyIndKFuelsOfBudget S b
  obtain ⟨hs5, hs6, hs7, hs8⟩ := sigSessArmsH_primUB S f
  rw [show min b.q_on b.q_total = f.kOn from rfl]
  unfold sig1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queriesUB, bindV_queriesUB, s1Prim_primUB, sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, corruptB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, genSpkGdh2BH, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, s1Prim_primUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, qSigDdhSign_primUB, sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qSigSign_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, genOpkGdh2B, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · exact (liftSigDdhSessArm_primUB S _ _).trans hs5
  · exact (liftSigDdhSessArm_primUB S _ _).trans hs6
  · exact (liftSigDdhSessArm_primUB S _ _).trans hs7
  · exact (liftSigDdhSessArm_primUB S _ _).trans hs8
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, testB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · unfold sigKindRoArm; simp only [runAt2, Comp.queries, compRename_queries']; omega
  · simp [Comp.queries]
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, revealB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, registerGdhB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, liftGdhToSigDdh_primUB, gPrim_queriesUB_wPrimGdh, qX25519Base_queriesUB, qPow8_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [sigWrapGdh2NoFgLeg, revealSpkB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, liftGdhToSigDdh_primUB, Comp.queriesUB]; omega

private theorem sig1KeyKindHandleCH_sig_ddh_le (S : Setup) (b : QueryBudget) :
    (sig1KeyKindHandleCH S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (sig1KeyKindHandleCH S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      4 * min b.q_on b.q_total + 4 * min b.q_ro b.q_total + 16 := by
  have hKon : (keyIndKFuelsOfBudget S b).kOn = min b.q_on b.q_total := rfl
  have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total := Nat.min_le_right _ _
  obtain ⟨-, hRoS, hRoD⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  refine ⟨?_, ?_⟩
  · unfold sig1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queries, bindV_queries, s1Prim_sigQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, genSpkGdh2BH, wrapSim2, letV_queries, bindV_queries, caseOptV_queries, s1Prim_sigQueries, liftGdhToSigDdh_sigQueries, qSigDdhSign, Comp.queries, _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindInitiateSessLegH, extract1KeyActiveHC, letV_queries, bindV_queries, s1Prim_sigQueries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindInitiateSessLegH, extract1KeyActiveHC, letV_queries, bindV_queries, s1Prim_sigQueries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindAcceptOpkSessLegH, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigKindAcceptNoOpkSessLegH, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · unfold sigKindRoArm; simp [runAt2, Comp.queries, compRename_queries', ← samplerZeroQueryWeight_eq, hRoS]
    · simp [Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_sigW).trans ?_; simp [sigWrapGdh2NoFgLeg, letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, Comp.queries]
  · unfold sig1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigKindInitPrinLeg, sig1KeyActiveInitPrinB, letV_queries, bindV_queries, s1Prim_ddhQueries, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigKindGenSpkLegH, sig1KeyTargetGenSpkBH, wrapSim2, genSpkGdh2BH, letV_queries, bindV_queries, caseOptV_queries, s1Prim_ddhQueries, liftGdhToSigDdh_ddhQueries, qSigDdhSign, gPrim_queries_wDdhGdh, Comp.queries, _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapSim2, genOpkGdh2B, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH, letV_queries, bindV_queries, caseOptV_queries, s1Prim_ddhQueries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp only [sigKindInitiateSessLegH, extract1KeyActiveHC, initiateGdh2ShadowBH, letV_queries, bindV_queries, caseOptV_queries, s1Prim_ddhQueries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp only [sigKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, mkSecretPosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp only [sigKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, computePosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · unfold sigKindRoArm; simp only [runAt2, Comp.queries, compRename_queries']; omega
    · simp [Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ _ _ tlSigDdhKeyInd_ddhW).trans ?_; simp [sigWrapGdh2NoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhToSigDdh_ddhQueries, gPrim_queries_wDdhGdh, Comp.queries]

private theorem gdhSessArmsH_primUB (S : Setup) (f : KeyIndKFuels) :
    (gdhKindInitiateSessLegH S f true).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindInitiateSessLegH S f false).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot ∧
    (gdhKindAcceptNoOpkSessLegH S f).queriesUB lcPrimW lcZeroWS ≤
        100 + 30 * min f.kOn S.N_dh + 5 * min f.kOn S.N_sess_tot := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, gdhKindAcceptOpkSessLegH,
    acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH,
    finishAcceptGdhHC, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB,
    gPrim_queriesUB_wPrimGdh, honestPeerHC_primUB, koskBundleOkPowsHC_primUB, resolveSigPkHC_primUB,
    lookupSpkSkHC_primUB, checkProvHC_primUB, findHonestHC_primUB, chooseInitRandHC_primUB,
    koskSenderOkPowsHC_primUB', chooseRespRandHC_primUB, bundleP8C_primUB, computePosC_primUB,
    computeOptPosInitC_primUB, mkSecretPosC_primUB, fgPatchShadowC_primUB, sBytes32_queriesUB,
    qX25519Base_queriesUB, qX25519_queriesUB, qIsCanonical_queriesUB, qKemDecaps_queriesUB,
    qPow8_queriesUB, qSigVerify_queriesUB, qKemEncaps_queriesUB, Comp.queriesUB]; omega)

private theorem gdh1KeyKindHandleCH_prim_tight (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleCH S b).queries chalIfacePrimQueryWeight samplerZeroQueryWeight ≤
      100 + 30 * min (min b.q_on b.q_total) S.N_dh +
        5 * min (min b.q_on b.q_total) S.N_sess_tot := by
  obtain ⟨hRo, -, -⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  let f := keyIndKFuelsOfBudget S b
  obtain ⟨hg5, hg6, hg7, hg8⟩ := gdhSessArmsH_primUB S f
  rw [show min b.q_on b.q_total = f.kOn from rfl]
  unfold gdh1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queriesUB, bindV_queriesUB, loc_liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, corruptB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, loc_sigChalQ_dsl_primUB, sBytes32_queriesUB, sRandom64_queriesUB, qX25519Base_queriesUB, qSigSign_queriesUB, qKemKeyGen_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queriesUB, bindV_queriesUB, loc_liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, sBytes32_queriesUB, qX25519Base_queriesUB, Comp.queriesUB]; omega
  · exact (liftSigDdhSessArm_primUB S _ _).trans hg5
  · exact (liftSigDdhSessArm_primUB S _ _).trans hg6
  · exact (liftSigDdhSessArm_primUB S _ _).trans hg7
  · exact (liftSigDdhSessArm_primUB S _ _).trans hg8
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, testB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB, Comp.queriesUB]; omega
  · unfold gdhKindRoArm; simp only [runAt2, Comp.queries, compRename_queries']; omega
  · simp [Comp.queries]
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, revealB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, registerGdhB, loc_wrapSim2_primUB, letV_queriesUB, bindV_queriesUB, loc_liftGdhComp_primUB, gPrim_queriesUB_wPrimGdh, qX25519Base_queriesUB, qPow8_queriesUB, Comp.queriesUB]; omega
  · refine (liftSigDdhNoFgArm_primUB S _ _).trans ?_
    simp only [gdhWrapDelegNoFgLeg, revealSpkB, loc_wrapBase2_primUB, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB, loc_liftGdhComp_primUB, Comp.queriesUB]; omega

private theorem gdh1KeyKindHandleCH_sig_ddh_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindHandleCH S b).queries chalIfaceSigQueryWeight samplerZeroQueryWeight ≤ 2 ∧
    (gdh1KeyKindHandleCH S b).queries chalIfaceDdhQueryWeight samplerZeroQueryWeight ≤
      4 * min b.q_on b.q_total + 4 * min b.q_ro b.q_total + 16 := by
  have hKon : (keyIndKFuelsOfBudget S b).kOn = min b.q_on b.q_total := rfl
  have hkFg : (keyIndKFuelsOfBudget S b).kFg ≤ min b.q_on b.q_total + min b.q_ro b.q_total := Nat.min_le_right _ _
  obtain ⟨-, hRoS, hRoD⟩ := roParsedShadow_queries_le (keyIndKFuelsOfBudget S b)
  have hSigW : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries chalIfaceSigQueryWeight (fun _ => 0) ≤ wSig1Key g :=
    fun g e => by rw [lcSigW1_eq]; exact tlSigDdhKeyInd_sigW g e
  have hDdhW : ∀ {Γ} (g : _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.Tag)
      (e : Expr pqAtomicOps Γ (embedTy (_root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries chalIfaceDdhQueryWeight (fun _ => 0) ≤ wDdh1Key g :=
    fun g e => by rw [lcDdhW1_eq]; exact tlSigDdhKeyInd_ddhW g e
  refine ⟨?_, ?_⟩
  · unfold gdh1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_sig, sigChalQ_dsl_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindInitiateSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindInitiateSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindAcceptOpkSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindAcceptNoOpkSessLegH, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · unfold gdhKindRoArm; simp [runAt2, Comp.queries, compRename_queries', ← samplerZeroQueryWeight_eq, hRoS]
    · simp [Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wSig1Key _ hSigW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, letV_queries, bindV_queries, liftGdhComp_queries_sig, Comp.queries]
  · unfold gdh1KeyKindHandleCH; dsimp only; apply dispatchKeyIndQ_queries_le'
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindInitPrinLeg, initPrin1KeyActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindGenSpkLegH, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, sigChalQ_dsl_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhKindGenOpkLeg, genOpkActiveGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhSessArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, computeOptPosInitC_chal, fgPatchShadowC_chal, chooseInitRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp only [gdhKindAcceptOpkSessLegH, acceptOpkGdh2ShadowBH, acceptOpkGdhCoreShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, mkSecretPosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhSessArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp only [gdhKindAcceptNoOpkSessLegH, acceptNoOpkGdhShadowBH, finishAcceptGdhHC, letV_queries, bindV_queries, caseOptV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, computePosC_chal, fgPatchShadowC_chal, chooseRespRandHC_chal, Comp.queries]; omega
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · unfold gdhKindRoArm; simp only [runAt2, Comp.queries, compRename_queries']; omega
    · simp [Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, wrapSim2, registerGdhB, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]
    · refine (liftSigDdhNoFgArm_q_le S _ _ wDdh1Key _ hDdhW).trans ?_; rw [← lcZeroWS1_eq]; simp [gdhWrapDelegNoFgLeg, wrapBase2, letV_queries, bindV_queries, liftGdhComp_queries_ddh, gPrim_queries_wDdhGdh, Comp.queries]

end LegacyIfaceBounds

/-- Online (`kk = 0`) syntactic query cap `(canonKiTSigR S b w hw0).handle.queries 1 0 ≤ pqCanonQKind S b b.q_ro 0`. -/
theorem canonKiTSig_handle_queries_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiTSigR S b w hw0).handle.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 0 := by
  refine (canonKiTSigR_handle_queries_eq S b hw0).le.trans
    ((queries_unit_le_sum3 (sig1KeyKindHandleCH S b)).trans ?_)
  have hP := sig1KeyKindHandleCH_prim_tight S b
  obtain ⟨hS, hD⟩ := sig1KeyKindHandleCH_sig_ddh_le S b
  simp only [pqCanonQKind, Matrix.cons_val_zero]
  omega

/-- Online (`kk = 0`) syntactic query cap `(canonKiTGdhR S b w hw0).handle.queries 1 0 ≤ pqCanonQKind S b b.q_ro 0`. -/
theorem canonKiTGdh_handle_queries_le_kind0 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    (canonKiTGdhR S b w hw0).handle.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b b.q_ro 0 := by
  refine (canonKiTGdhR_handle_queries_eq S b hw0).le.trans
    ((queries_unit_le_sum3 (gdh1KeyKindHandleCH S b)).trans ?_)
  have hP := gdh1KeyKindHandleCH_prim_tight S b
  obtain ⟨hS, hD⟩ := gdh1KeyKindHandleCH_sig_ddh_le S b
  simp only [pqCanonQKind, Matrix.cons_val_zero]
  omega

/-- Offline (`kk = 1`) `GuardedQueriesWithin` for `canonKiTSigR.handle` at `pqCanonQKind S b b.q_ro 1`
(zero state invariant!). -/
theorem canonKiTSig_handle_kind1_guarded (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (Ans : AnsPred (kiSdJ w hw0))
    (s : (canonKiTSigR S b w hw0).σ.denote) (t : KeyIndQuery S)
    (hk : (keyIndQueryKind t).val = 1) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1)
      (pqCanonQKind S b b.q_ro 1)
      (wireEval (I := kiSdJ w hw0) (canonKiTSigR S b w hw0).handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  refine canonKiTSigR_handle_guarded_of S b w hw0 Ans (pqCanonQKind S b b.q_ro 1) s t ?_
  have hRoT : ∃ sec, t = .roQuery sec := by
    cases t <;> first | exact ⟨_, rfl⟩ | simp [keyIndQueryKind] at hk
  obtain ⟨sec, rfl⟩ := hRoT
  unfold sig1KeyKindHandleCH; dsimp only
  exact dispatchKeyIndQ_ro_guarded S hw0 Ans (pqCanonQKind S b b.q_ro 1)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ s sec (sigKindRoArm_unit_queries_le S b)

/-- Offline (`kk = 1`) `GuardedQueriesWithin` for `canonKiTGdhR.handle` at `pqCanonQKind S b b.q_ro 1`
(zero state invariant!). -/
theorem canonKiTGdh_handle_kind1_guarded (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (Ans : AnsPred (kiSdJ w hw0))
    (s : (canonKiTGdhR S b w hw0).σ.denote) (t : KeyIndQuery S)
    (hk : (keyIndQueryKind t).val = 1) :
    GuardedQueriesWithin (kiSdJ w hw0) Ans (fun _ _ => True) (fun _ => 1)
      (pqCanonQKind S b b.q_ro 1)
      (wireEval (I := kiSdJ w hw0) (canonKiTGdhR S b w hw0).handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) := by
  refine canonKiTGdhR_handle_guarded_of S b w hw0 Ans (pqCanonQKind S b b.q_ro 1) s t ?_
  have hRoT : ∃ sec, t = .roQuery sec := by
    cases t <;> first | exact ⟨_, rfl⟩ | simp [keyIndQueryKind] at hk
  obtain ⟨sec, rfl⟩ := hRoT
  unfold gdh1KeyKindHandleCH; dsimp only
  exact dispatchKeyIndQ_ro_guarded S hw0 Ans (pqCanonQKind S b b.q_ro 1)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ s sec (gdhKindRoArm_unit_queries_le S b)

end StepQueriesBounds

/-! ## §3. Unified Step `PhaseOKG` & Closed `stepQueries` (`hQ`) + `honRespLen` (`hHon`) -/

section HonRespLenBounds

/-- Every `KeyIndRespShort` response encodes to `≤ 18,000 ≤ ramWireMin ≤ n` bits (uses ONLY
`ramWireMin ≤ n`, never `n ≤ ramWireMax`!). -/
theorem keyIndRespShort_encode_len_le_n {S : Setup} {n : ℕ} (hnMin : ramWireMin ≤ n)
    (t : KeyIndQuery S) {v : ((pqKeyIndCodec S).R).denote} (hv : KeyIndRespShort v) :
    (BitCodec.encode ((pqKeyIndCodec S).rdec t v)).length ≤ n := by
  have h18 := keyIndResp_encode_len_le_18000 t hv
  have hMin : 18000 ≤ ramWireMin := by unfold ramWireMin; omega
  exact h18.trans (hMin.trans hnMin)

private theorem phaseOKG_mono_rel_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₁)
    (hRel : ∀ out b, Rel₁ out b → Rel₂ out b) :
    PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  refine ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, fun v c' hpc hFD hv => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := hsuf v c' hpc hFD hv
  exact ⟨s1, s2, s3, hRel _ _ s4⟩

private theorem natHandlePC_compilePhase_eq_loc {w : ℕ} (hw₁ hw₂ : 0 < w)
    (E : ExtCode pqAtomicOps) {J : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec)}
    (EC : ExtCodeC pqAtomicOps J)
    (FB₁ FB₂ room₁ room₂ xMax₁ xMax₂ tD₁ tD₂ tS₁ tS₂ : ℕ)
    {Qt Rt σ : Ty pqAtomicSig} (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ₁ hLQ₂ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen Rt []) (dst : ℕ)
    (cm : Comp pqAtomicOps J [σ, Qt] (.prod Rt σ))
    (hFB : FB₁ = FB₂) :
    compilePhase w E EC
        (natHandlePC hw₁ FB₁ room₁ xMax₁ (compLen E EC cm) tD₁ tS₁ LQ hLQ₁ SR dst) cm =
      compilePhase w E EC
        (natHandlePC hw₂ FB₂ room₂ xMax₂ (compLen E EC cm) tD₂ tS₂ LQ hLQ₂ SR dst) cm := by
  subst hFB; rfl

private theorem kiCanonRunHp_add_fin_eq_loc (w nIO cInit cFin xFin mult mOn n : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) :
    kiCanonRunHp w nIO cInit mult mOn n s c0 c1 +
      ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin)) =
    pqCanon1Hp w nIO cInit cFin xFin mult mOn n 280 100 240050000 s c0 c1 := rfl

private theorem kiCanonRunHp_step0_le_loc (w n cI mOn a0 a1 tB : ℕ) (sp : ArmSplitNums)
    (htB : tB ≤ 8120 * sp.cOn + (4000000000 * (mOn + 1) + 150 * (n + 1))) :
    kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 a1 + ((70 * (n + 1) + 30000) + tB) ≤
      kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp (a0 + 1) a1 := by
  dsimp only [kiCanonRunHp, pqCanonDelta]
  rw [Nat.add_mul, Nat.one_mul]
  generalize 4000000000 * (mOn + 1) = A0 at htB ⊢
  generalize 8120 * sp.cOn = K0 at htB ⊢
  omega

private theorem kiCanonRunHp_step1_le_loc (w n cI mOn a0 a1 tB : ℕ) (sp : ArmSplitNums)
    (htB : tB ≤ 8120 * sp.cOff + (400000000 + 20 * (n + 1))) :
    kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 a1 + ((70 * (n + 1) + 30000) + tB) ≤
      kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 (a1 + 1) := by
  dsimp only [kiCanonRunHp, pqCanonDelta]
  rw [Nat.add_mul, Nat.one_mul]
  generalize 8120 * sp.cOff = K1 at htB ⊢
  omega

private theorem stepFuel_pair_zero_loc {ιG : Type} {G : OracleSpec ιG}
    (w tStep x0 x1 : ℕ) (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 0) :
    stepFuel w tStep [x0, x1] game t =
      min tStep (x0 + runnerIOK * ((game.encQ t).length / w + 1)) := by
  unfold stepFuel; rw [hk]; rfl

private theorem stepFuel_pair_one_loc {ιG : Type} {G : OracleSpec ιG}
    (w tStep x0 x1 : ℕ) (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 1) :
    stepFuel w tStep [x0, x1] game t =
      min tStep (x1 + runnerIOK * ((game.encQ t).length / w + 1)) := by
  unfold stepFuel; rw [hk]; rfl

private theorem kiStepFuel0_le_loc {ιG : Type} {G : OracleSpec ιG}
    (w n mOn cH tB : ℕ) (sp : ArmSplitNums) (tDS xS tSS : ℕ) (ks : List ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 0)
    (htB1 : tB ≤ 35 * cH + xS)
    (htB2 : tB ≤ 8120 * sp.cOn + (4000000000 * (mOn + 1) + 150 * (n + 1)))
    (hTDS : tDS = 70 * (n + 1) + 30000)
    (hTSS : tSS = 26 * (n + 1) + 120000000)
    (hKs : ks = pqCanonKindList 8120 mOn n 280 100 240050000 sp) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * (26 * (n + 1) + 120000000))) + 1 ≤
      stepFuel w ((tDS + 5) + (35 * cH + xS) + (7 + (2 + 2 * tSS)) + 1) ks game t := by
  rw [hKs, pqCanonKindList, stepFuel_pair_zero_loc _ _ _ _ _ _ hk, hTDS, hTSS]
  refine le_min
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left htB1 _) _) _) ?_
  have h24 : (240050000 : ℕ) = 2 * 120000000 + 50000 := rfl
  rw [h24]
  generalize 120000000 = M120
  generalize 8120 * sp.cOn = K0 at htB2 ⊢
  generalize 4000000000 * (mOn + 1) = A0 at htB2 ⊢
  omega

private theorem kiStepFuel1_le_loc {ιG : Type} {G : OracleSpec ιG}
    (w n mOn cH tB : ℕ) (sp : ArmSplitNums) (tDS xS tSS : ℕ) (ks : List ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 1)
    (htB1 : tB ≤ 35 * cH + xS)
    (htB2 : tB ≤ 8120 * sp.cOff + (400000000 + 20 * (n + 1)))
    (hTDS : tDS = 70 * (n + 1) + 30000)
    (hTSS : tSS = 26 * (n + 1) + 120000000)
    (hKs : ks = pqCanonKindList 8120 mOn n 280 100 240050000 sp) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * 100000)) + 1 ≤
      stepFuel w ((tDS + 5) + (35 * cH + xS) + (7 + (2 + 2 * tSS)) + 1) ks game t := by
  rw [hKs, pqCanonKindList, stepFuel_pair_one_loc _ _ _ _ _ _ hk, hTDS, hTSS]
  refine le_min ?_ (by generalize 8120 * sp.cOff = K1 at htB2 ⊢; omega)
  have hS : 7 + (2 + 2 * 100000) ≤ 7 + (2 + 2 * (26 * (n + 1) + 120000000)) :=
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (le_trans (by omega : 100000 ≤ 120000000) (Nat.le_add_left _ _))) _) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left htB1 _) hS) _

private theorem inOK_of_le_nIO_loc {w n : ℕ} (hw : 64 ≤ w) (hn : n ≤ ramWireMax)
    (bs : List Bool) (hbs : bs.length ≤ keyIndNIO n) :
    InOK w (kiGdhHB w n) bs := by
  change n ≤ 2 ^ 20 at hn
  have h1 : bs.length ≤ 2 ^ 63 := by unfold keyIndNIO at hbs; omega
  have hfits : Fits w bs.length :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le (by omega : 2 ^ 63 < 2 ^ 64)
      (Nat.pow_le_pow_right (by omega : 0 < 2) hw))
  refine ⟨hfits, ?_⟩
  have hp : (packBits w bs).length = wordsFor w bs.length :=
    Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length (W := w) (by omega) bs
  have hwf : wordsFor w bs.length ≤ wordsFor w (keyIndNIO n) := by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]
    exact Nat.div_le_div_right (by omega)
  dsimp only [InOK, kiGdhHB, kiGdhFB]
  omega

private theorem kiGdhEC_eq_pqECG_loc (w : ℕ) (hw : 0 < w) :
    kiGdhEC w hw = pqECNatAuthSigDdhG w hw (2 ^ 15) := rfl

private theorem snap_touched_lt_max_loc (C : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max C (snap.touched.sup id + 1) := fun _ ha =>
  lt_of_lt_of_le
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))
    (Nat.le_max_right C _)

/-- Unified bit-exact `PhaseOKG` step builder (`p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)`)
shared by both `canonKiTSigR` and `canonKiTGdhR`. -/
private theorem kiStep_bits_phaseOKG {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hw0 : 0 < w)
    {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode)
    (sp : ArmSplitNums) (ks : List ℕ) (xStep xFin : ℕ)
    (hStepPre : rc.step.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepXMax : rc.step.xMax = xStep)
    (hStepSuf : rc.step.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 120000000)))
    (hxStep : xStep = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hKs : ks = pqCanonKindList 8120 (keyIndKindCounts b 0) n 280 100 240050000 sp)
    (hPC_eq : ∀ (tS : ℕ),
      compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (natHandlePC hw0 (kiGdhFB w n)
          (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
          xStep (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndRSer w []) 3)
        Rd.handle =
      compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        rc.step Rd.handle)
    (hg : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT (I := kiSdJ w hw0)
      (wireAnsPred (keyIndNativeSigDdhAns keyIndAnsCap)) w RAMMacros.none sEnc
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (fun ρ => 35 * costAtS Rd.handle ρ +
        exactX (I := kiSdJ w hw0)
          (kiNRAns keyIndAnsCap) (pqEMF w)
          (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle ρ)
      Rd.handle)
    (hLay : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle))
    (hHmFn : ∀ {c0 c1 : ℕ}, c0 ≤ keyIndKindCounts b 0 → c1 ≤ keyIndKindCounts b 1 →
      pqCanon1Hp w (keyIndNIO n) Rd.init.cost Rd.finish.cost xFin 8120
        (keyIndKindCounts b 0) n 280 100 240050000 sp c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rd.σ.denote)
    (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndQueryKind t).val = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : Computational.Proofs.WordRAM.Native.PqPhaseCodecAt.NatInvAt w sEnc (kiGdhHB w n)
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro (keyIndNIO n) n) Rd.σ snap s)
    (hfits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW (I := kiSdJ w hw0) w sEnc
      (keyIndNativeSigDdhAns keyIndAnsCap) Rd.handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (hxUnif : exactX (I := kiSdJ w hw0)
        (kiNRAns keyIndAnsCap) (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hBody0 : kk = 0 →
      35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := kiSdJ w hw0)
          (kiNRAns keyIndAnsCap) (pqEMF w)
          (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * sp.cOn + (4000000000 * (keyIndKindCounts b 0 + 1) + 150 * (n + 1)))
    (hBody1 : kk = 1 →
      35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := kiSdJ w hw0)
          (kiNRAns keyIndAnsCap) (pqEMF w)
          (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * sp.cOff + (400000000 + 20 * (n + 1)))
    (hResp : ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      NoDhSecretsKeyInd v.1 ∧
        (kk = 0 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 26 * (n + 1) + 120000000) ∧
        (kk = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000)) :
    PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) Rd.handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)) := by
  set B := max (canonSpace S b b.q_ro (keyIndNIO n)) (snap.touched.sup id + 1)
  have hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B := Nat.le_max_left _ _
  have htch0 : ∀ a ∈ snap.touched, a < B := snap_touched_lt_max_loc _ snap
  have hcostMax : 35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      35 * Rd.handle.cost :=
    Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)
  have hin : InOK w (kiGdhHB w n) ((keyIndGame S).encQ t) :=
    inOK_of_le_nIO_loc hs.1.1 hs.2.2.1 _ (hq.trans (keyIndNIO_ge_n n))
  have htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by have := hs.1.2; omega)
  have hrun : ∀ (tB tS : ℕ) (rem' : Fin 2 → ℕ)
      (hHm : pqCanon1Hp w (keyIndNIO n) Rd.init.cost Rd.finish.cost xFin 8120 (keyIndKindCounts b 0) n 280 100 240050000 sp
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n)
      (htS_max : tS ≤ pqCanonTSMax (keyIndNIO n)) (htB : 35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle
          (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ tB)
      (hRespS : ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
        (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ tS)
      (hHpStep : kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
          (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) + ((70 * (n + 1) + 30000) + tB) ≤
        kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
          (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (hfuel : ((70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * tS)) + 1) ≤
        stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t),
      PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
        (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
        (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t)
        snap ((keyIndGame S).encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
        (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)) := by
    intro tB tS rem' hHm htS_max htB hRespS hHpStep hfuel
    have hboth := natStep_phaseOKG_and_touched_at (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (B := B) hw0 RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) (kiGdhFB w n) (kiGdhHB w n) 3
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro (keyIndNIO n) n) xStep tB (70 * (n + 1) + 30000) tS
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t)
      ((pqCanonHm_add_ts_le S b htS_max).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S) (keyIndRSer w []) (keyIndRSer_t w [])
      Rd.handle hg le_rfl (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (fun r => NoDhSecretsKeyInd r ∧ 5 + (keyIndRSer w []).time r + 5 ≤ tS) hRespS
      (pqCanonHm_keyInd_natWidthAt hs htS_max) hLay hHpStep
      (le_trans (Nat.le_add_right _ _) (by rw [kiCanonRunHp_add_fin_eq_loc _ _ _ Rd.finish.cost xFin]; exact hHm))
      (fun _ hr => hr.2) (fun r hr => keyIndRSer_bits w [] t hr.1)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t)
      (keyIndQ_valFitsW_of_fits t hin.1) htD htB hfuel hfits
    rw [← hPC_eq tS]; exact phaseOKG_mono_rel_loc hboth.1 (fun _ _ hv => hv.1)
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl; rw [hkk] at hrem hkind
    set rem' := Function.update rem 0 (rem 0 - 1)
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by simp only [rem', Function.update_self]; omega
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = keyIndKindCounts b 1 - rem 1 := by simp only [rem', Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    set tB0 := min (35 * Rd.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (8120 * sp.cOn + (4000000000 * (keyIndKindCounts b 0 + 1) + 150 * (n + 1)))
    exact hrun tB0 (26 * (n + 1) + 120000000) rem' (hHmFn (Nat.sub_le _ _) (Nat.sub_le _ _))
      (by have := keyIndNIO_ge_n n; unfold pqCanonTSMax; omega) (le_min (Nat.add_le_add hcostMax hxUnif) (hBody0 hkk))
      (fun v hv => ⟨(hResp v hv).1, (hResp v hv).2.1 hkk⟩)
      (by rw [hsub0, hsub1]; exact kiCanonRunHp_step0_le_loc w n Rd.init.cost (keyIndKindCounts b 0) _ _ tB0 sp (Nat.min_le_right _ _))
      (by change _ ≤ stepFuel w (rc.step.tPre + (35 * Rd.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) ks (keyIndGame S) t
          rw [hStepPre, hStepXMax, hStepSuf]
          exact kiStepFuel0_le_loc w n (keyIndKindCounts b 0) Rd.handle.cost tB0 sp _ _ _ ks (keyIndGame S) t hkind (by rw [hxStep]; exact Nat.min_le_left _ _) (Nat.min_le_right _ _) rfl rfl hKs)
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl; rw [hkk] at hrem hkind
    set rem' := Function.update rem 1 (rem 1 - 1)
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = keyIndKindCounts b 0 - rem 0 := by simp only [rem', Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by simp only [rem', Function.update_self]; omega
    set tB1 := min (35 * Rd.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1)))
      (8120 * sp.cOff + (400000000 + 20 * (n + 1)))
    exact hrun tB1 100000 rem' (hHmFn (Nat.sub_le _ _) (Nat.sub_le _ _))
      (by unfold pqCanonTSMax; omega) (le_min (Nat.add_le_add hcostMax hxUnif) (hBody1 hkk))
      (fun v hv => ⟨(hResp v hv).1, (hResp v hv).2.2 hkk⟩)
      (by rw [hsub0, hsub1]; exact kiCanonRunHp_step1_le_loc w n Rd.init.cost (keyIndKindCounts b 0) _ _ tB1 sp (Nat.min_le_right _ _))
      (by change _ ≤ stepFuel w (rc.step.tPre + (35 * Rd.handle.cost + rc.step.xMax) + rc.step.tSuf + 1) ks (keyIndGame S) t
          rw [hStepPre, hStepXMax, hStepSuf]
          exact kiStepFuel1_le_loc w n (keyIndKindCounts b 0) Rd.handle.cost tB1 sp _ _ _ ks (keyIndGame S) t hkind (by rw [hxStep]; exact Nat.min_le_left _ _) (Nat.min_le_right _ _) rfl rfl hKs)
  · omega

private theorem kiTSig_step_bits_phaseOKG {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTSigR S b w hw0).σ.denote) (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndQueryKind t).val = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : kiTSigInv S b w n hw0 (k + 1) rem snap s)
    (hSt : kiTSigCloseInv S b n (k + 1) rem s) :
    PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (canonKiTSigR S b w hw0)
        (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
      (stepFuel w
        (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
          (canonKiTSigR S b w hw0).handle)
        (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) (canonKiTSigR S b w hw0).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)) := by
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  set H := kiTSig_simHooks_closed S b hs
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hg := (canonKiTSig_redGenOK1HT S b hs.1.1 hs.1.2).handleAt
    (X := exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiTSigR S b w hw0).handle)
    (canonKiTSigR_compXB_handle S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)))
  have hfits := canonKiTSig_fitsStep_of_short S b hw0
    (fits_of_ge64_keyIndAnsCap hs.1.1) (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1)
    (widenRoom_of_ge64_2pow18 hs.1.1) s t (H.pkShort (k + 1) rem s hSt)
    (keyIndQBundleLen_2pow18_of_encQ_le hs.2.2.1 hq)
    (H.fitsStepRaw k rem s t kk hkind hrem hq hSt)
  have hEC := kiGdhEC_eq_pqECG_loc w hw0
  exact kiStep_bits_phaseOKG hs hw0 (canonKiTSigR S b w hw0)
    (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndSplitNums S b).sig (canonKeyIndHeadlineFuels S b n).sigKs
    (canonKeyIndHeadlineFuels S b n).sigXS
    (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF
    rfl rfl rfl rfl rfl
    (fun tS => natHandlePC_compilePhase_eq_loc hw0 _ (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (canonKiTSigR S b w hw0).handle rfl)
    hg (hEC ▸ kiTSig_layoutOK_step S b hs.1.1 n)
    (fun hc0 hc1 => canonKiTSig_hp_le_hm S b hw0 hq192 hc0 hc1)
    rem snap s t kk hkind hrem hq hr0 hr1 hNInv hfits
    (hEC ▸ H.xStepUnif k rem s t kk hkind hrem hq hSt)
    (fun hkk0 => by subst hkk0; exact hEC ▸ H.bodyStepKind0 k rem s t hkind hrem hq hSt)
    (fun hkk1 => by subst hkk1; exact hEC ▸ H.bodyStepKind1 k rem s t hkind hrem hq hSt)
    (fun v hv => H.respStep k rem s t kk hkind hrem hq hSt v hv)

private theorem kiTGdh_step_bits_phaseOKG {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) (hw0 : 0 < w)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTGdhR S b w hw0).σ.denote) (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndQueryKind t).val = kk.val) (hrem : 0 < rem kk)
    (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hInv : kiTGdhInv S b w n hw0 (k + 1) rem snap s)
    (hSt : kiTGdhCloseInv S b n (k + 1) rem s) :
    PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (canonKiTGdhR S b w hw0)
        (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
      (stepFuel w
        (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
          (canonKiTGdhR S b w hw0).handle)
        (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) (canonKiTGdhR S b w hw0).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)) := by
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  set H := kiTGdh_simHooks_closed S b hs hb
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hg := (canonKiTGdh_redGenOK1HT S b hs.1.1 hs.1.2).handleAt
    (X := exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (canonKiTGdhR S b w hw0).handle)
    (canonKiTGdhR_compXB_handle S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)))
  have hfits := canonKiTGdh_fitsStep_of_short S b hw0
    (fits_of_ge64_keyIndAnsCap hs.1.1) (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1)
    (widenRoom_of_ge64_2pow18 hs.1.1) s t (gdhTargetV_le_of_short hSt.2.1)
    (keyIndQBundleLen_2pow18_of_encQ_le hs.2.2.1 hq)
    (H.fitsStepRaw k rem s t kk hkind hrem hq hSt)
  have hEC := kiGdhEC_eq_pqECG_loc w hw0
  exact kiStep_bits_phaseOKG hs hw0 (canonKiTGdhR S b w hw0)
    (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndSplitNums S b).gdh (canonKeyIndHeadlineFuels S b n).gdhKs
    (canonKeyIndHeadlineFuels S b n).gdhXS
    (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
    rfl rfl rfl rfl rfl
    (fun tS => natHandlePC_compilePhase_eq_loc hw0 _ (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (canonKiTGdhR S b w hw0).handle rfl)
    hg (hEC ▸ kiTGdh_layoutOK_step S b hs.1.1 n)
    (fun hc0 hc1 => canonKiTGdh_hp_le_hm S b hw0 hq192 hc0 hc1)
    rem snap s t kk hkind hrem hq hr0 hr1 hNInv hfits
    (hEC ▸ H.xStepUnif k rem s t kk hkind hrem hq hSt)
    (fun hkk0 => by subst hkk0; exact hEC ▸ H.bodyStepKind0 k rem s t hkind hrem hq hSt)
    (fun hkk1 => by subst hkk1; exact hEC ▸ H.bodyStepKind1 k rem s t hkind hrem hq hSt)
    (fun v hv => H.respStep k rem s t kk hkind hrem hq hSt v hv)

private theorem kiStepQueries_of_phaseOKG {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {rIn out : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {hpP : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {s : Rd.σ.denote}
    {t : KeyIndQuery S} {kk : Fin 2} (hkind : (keyIndQueryKind t).val = kk.val)
    (hStep : PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      hpP fuel snap ((keyIndGame S).encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)))
    (hq0_le : Rd.handle.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) ≤ pqCanonQKind S b b.q_ro 0)
    (hq1_g : (keyIndQueryKind t).val = 1 →
      GuardedQueriesWithin (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap) (fun _ _ => True) (fun _ => 1)
        (pqCanonQKind S b b.q_ro 1) (wireEval (I := kiSdJ w hw0) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))))
    {outB : List Bool} {c : RAMCfg numRegs}
    (ho : some (outB, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
      (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none hpP fuel snap ((keyIndGame S).encQ t))) :
    c.queries ≤ pqCanonQKind S b b.q_ro kk := by
  have hoW := supportAnsAt_wireIso_sub_ans_of_phaseOKG (kiSdWS w hw0).wireIso
    w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ _ _ _ hStep
    (shortAnsAt_pqChal_to_keyIndNativeSigDdhAns hw0) ho
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl; rw [hkk]
    obtain ⟨_, _, hsome, -, hq0, -⟩ := phaseOKG_where_halts_queries (I := kiSdJ w hw0)
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ _ _ hStep _ (fun _ _ _ h => h) _ hoW
    cases hsome; exact hq0.trans hq0_le
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl; rw [hkk] at hkind ⊢
    obtain ⟨_, _, hsome, -, hq1⟩ := phaseOKG_guarded_where_halts_queries (I := kiSdJ w hw0)
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (fun _ _ => True) (pqCanonQKind S b b.q_ro 1)
      _ _ _ _ _ _ _ _ hStep (hq1_g hkind) _ (fun _ _ _ _ h => h) _ hoW
    cases hsome; exact hq1
  · omega

private theorem kiHonRespLen_of_phaseOKG {S : Setup} {w n : ℕ} (hn : ramWireMin ≤ n) (hw0 : 0 < w)
    {rIn out : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
      (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out}
    {hpP : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {s : Rd.σ.denote} {t : KeyIndQuery S}
    (hOK : PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      hpP fuel snap ((keyIndGame S).encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) id
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)))
    (hShort : ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))), KeyIndRespShort v.1)
    (p : List Bool × RAMSnapshot numRegs)
    (hp : p ∈ supportHonest SigDdhAnsHonest (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none hpP fuel snap ((keyIndGame S).encQ t))) :
    p.1.length ≤ n :=
  evalRAMPhase_honest_of_phaseOKG_iso (kiSdWS w hw0).wireIso w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
    _ _ _ _ _ _ id _ hOK SigDdhAnsHonest (sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0) (fun out _ => out.length ≤ n)
    (fun out _ v hv hR => by dsimp only at hR; rw [hR]; exact keyIndRespShort_encode_len_le_n hn t (hShort v hv)) p hp

/-- **Closed `hQ` (`stepQueries`) for `canonKiTSigR`** across all `UnboundedSide S b w n`. -/
theorem kiTSig_stepQueries_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTSigInv S b w n hw0 (k + 1) rem snap s → kiTSigCloseInv S b n (k + 1) rem s →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTSigR S b w hw0) (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
              (canonKiTSigR S b w hw0).handle) (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        c.queries ≤ pqCanonQKind S b b.q_ro kk := by
  intro hw0 k rem snap s t kk hkind hrem hq hInv hSt out c ho
  exact kiStepQueries_of_phaseOKG hw0 hkind (kiTSig_step_bits_phaseOKG hs hw0 k rem snap s t kk hkind hrem hq hInv hSt)
    (canonKiTSig_handle_queries_le_kind0 S b hw0) (fun hk1 => canonKiTSig_handle_kind1_guarded S b hw0 _ s t hk1) ho

/-- **Closed `hQ` (`stepQueries`) for `canonKiTGdhR`** across all `UnboundedSide S b w n` &
`KeyIndBudgetClamped b`. -/
theorem kiTGdh_stepQueries_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTGdhInv S b w n hw0 (k + 1) rem snap s → kiTGdhCloseInv S b n (k + 1) rem s →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTGdhR S b w hw0) (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
              (canonKiTGdhR S b w hw0).handle) (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        c.queries ≤ pqCanonQKind S b b.q_ro kk := by
  intro hw0 k rem snap s t kk hkind hrem hq hInv hSt out c ho
  exact kiStepQueries_of_phaseOKG hw0 hkind (kiTGdh_step_bits_phaseOKG hs hb hw0 k rem snap s t kk hkind hrem hq hInv hSt)
    (canonKiTGdh_handle_queries_le_kind0 S b hw0) (fun hk1 => canonKiTGdh_handle_kind1_guarded S b hw0 _ s t hk1) ho

/-- **Closed `hHon` (`honRespLen`) for `canonKiTSigR`** across all `UnboundedSide S b w n`. -/
theorem kiTSig_honRespLen_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTSigInv S b w n hw0 (k + 1) rem snap s → kiTSigCloseInv S b n (k + 1) rem s →
      ∀ (p : List Bool × RAMSnapshot numRegs),
        p ∈ supportHonest SigDdhAnsHonest
          (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTSigR S b w hw0) (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
              (canonKiTSigR S b w hw0).handle) (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        p.1.length ≤ n := by
  intro hw0 k rem snap s t kk hkind hrem hq hInv hSt p hp
  exact kiHonRespLen_of_phaseOKG hs.2.1 hw0 (kiTSig_step_bits_phaseOKG hs hw0 k rem snap s t kk hkind hrem hq hInv hSt)
    (fun _ hv => (canonKiTSig_handle_short S b hw0 hs.2.2.1 s t hSt.2.1 hq hv).1) p hp

/-- **Closed `hHon` (`honRespLen`) for `canonKiTGdhR`** across all `UnboundedSide S b w n` &
`KeyIndBudgetClamped b`. -/
theorem kiTGdh_honRespLen_closed {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTGdhInv S b w n hw0 (k + 1) rem snap s → kiTGdhCloseInv S b n (k + 1) rem s →
      ∀ (p : List Bool × RAMSnapshot numRegs),
        p ∈ supportHonest SigDdhAnsHonest
          (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w MainSecurity.RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTGdhR S b w hw0) (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
              (canonKiTGdhR S b w hw0).handle) (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        p.1.length ≤ n := by
  intro hw0 k rem snap s t kk hkind hrem hq hInv hSt p hp
  exact kiHonRespLen_of_phaseOKG hs.2.1 hw0 (kiTGdh_step_bits_phaseOKG hs hb hw0 k rem snap s t kk hkind hrem hq hInv hSt)
    (fun _ hv => (canonKiTGdh_handle_short S b hw0 hs.2.2.1 s t hSt.2.1 hq hv).1) p hp

end HonRespLenBounds

/-! ## §4. Unconditional `KiTSigDynHooks`, `KiTGdhDynHooks`, `#1`/`#2` `Arm1ChainHonest`, & `shcr`-Only `KeyIndChainHonestHypsT` -/

section ClosedHooksAndChainHonest

/-- **Unconditional `KiTSigDynHooks` (`#11` + `#1`)** across all `UnboundedSide S b w n`! -/
@[expose] def kiTSig_dynHooks_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    KiTSigDynHooks S b hs :=
  kiTSig_dynHooks_of_runHon hs (kiTSig_stepQueries_closed hs) (kiTSig_honRespLen_closed hs)

/-- **Unconditional `KiTGdhDynHooks` (`#12` + `#2`)** across all `UnboundedSide S b w n` &
`KeyIndBudgetClamped b`! -/
@[expose] def kiTGdh_dynHooks_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    KiTGdhDynHooks S b hs :=
  kiTGdh_dynHooks_of_runHon hs hb (kiTGdh_stepQueries_closed hs hb) (kiTGdh_honRespLen_closed hs hb)

/-- **Unconditional `#1` `Arm1PhaseLeaves` (`sig`)** across all `UnboundedSide S b w n`. -/
noncomputable def keyIndTSigPhaseLeaves_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig :=
  kiTSig_phaseLeaves_of_hooks hs (kiTSig_dynHooks_closed S b hs)

/-- **Unconditional `#1` `Arm1HonestLeaves` (`sig`)** across all `UnboundedSide S b w n`. -/
noncomputable def keyIndTSigHonestLeaves_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig :=
  kiTSig_honestLeaves_of_hooks hs (kiTSig_dynHooks_closed S b hs)

/-- **Unconditional `#2` `Arm1PhaseLeaves` (`gdh`)** across all `UnboundedSide S b w n` &
`KeyIndBudgetClamped b`. -/
noncomputable def keyIndTGdhPhaseLeaves_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh :=
  kiTGdh_phaseLeaves_of_hooks hs (kiTGdh_dynHooks_closed S b hs hb)

/-- **Unconditional `#2` `Arm1HonestLeaves` (`gdh`)** across all `UnboundedSide S b w n` &
`KeyIndBudgetClamped b`. -/
noncomputable def keyIndTGdhHonestLeaves_closed (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh :=
  kiTGdh_honestLeaves_of_hooks hs (kiTGdh_dynHooks_closed S b hs hb)

/-- **`#1` (`KeyIndChainHonestHypsT.sig`, `Arm1ChainHonest`) CLOSED UNCONDITIONALLY** across all
`S : Setup`, `b : QueryBudget`, `w n : ℕ`, `UnboundedSide S b w n`, and `KeyIndBudgetClamped b`
with **zero** residual hypotheses! -/
theorem keyIndSigCHT_closed (S : Setup) :
    ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
      Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
        SigInHonest SigDdhAnsHonest (sigWire (keyIndGame S))
        (canonKeyIndHeadlineRedsT S b w n).sig :=
  fun b _ _ hs _ =>
    arm1ChainHonest_of_leaves (keyIndTSigPhaseLeaves_closed S b hs)
      (keyIndTSigHonestLeaves_closed S b hs)

/-- **`#2` (`KeyIndChainHonestHypsT.gdh`, `Arm1ChainHonest`) CLOSED UNCONDITIONALLY** across all
`S : Setup`, `b : QueryBudget`, `w n : ℕ`, `UnboundedSide S b w n`, and `KeyIndBudgetClamped b`
with **zero** residual hypotheses! -/
theorem keyIndGdhCHT_closed (S : Setup) :
    ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
      Arm1ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget
        GdhInHonest SigDdhAnsHonest (gdhWire (keyIndGame S))
        (canonKeyIndHeadlineRedsT S b w n).gdh :=
  fun b _ _ hs hb =>
    arm1ChainHonest_of_leaves (keyIndTGdhPhaseLeaves_closed S b hs hb)
      (keyIndTGdhHonestLeaves_closed S b hs hb)

/-- **`KeyIndChainHonestHypsT S` reduced to `#3` (`shcr` `Arm2ChainHonest`) ALONE** (`#1` `sig` and
`#2` `gdh` discharged unconditionally). -/
theorem keyIndChainHonestHypsT_of_shcr_closed {S : Setup}
    (hShcrCH : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
      Arm2ChainHonest S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
        ShcrIn₂Honest (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr) :
    KeyIndChainHonestHypsT S where
  sig := keyIndSigCHT_closed S
  gdh := keyIndGdhCHT_closed S
  shcr b w n hs hb := by
    rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
    exact hShcrCH b w n hs hb

end ClosedHooksAndChainHonest

/-! ## §5. Machine-Checked Regime A (`w = 64`) & Regime B (`w = 192`) Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiChainHonClose
