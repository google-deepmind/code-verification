/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (T-arm leaf bundles, phase/honest leaves in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT
-- proof-setup: allow-public-import (`KiTStaticPhaseOK` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase
-- proof-setup: allow-public-import (`canonKiT{Sig,Gdh}_fits*`, `kiCodShortAns` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
-- proof-setup: allow-public-import (`exactX` core helpers)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
-- proof-setup: allow-public-import (`SigStateForgeryShort`, `SigOutShort`, `PqCanonFuels` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigForgery
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels -- proof-setup: allow-public-import
-- proof-setup: allow-public-import (`GdhFinStateShort` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhFinX
-- proof-setup: allow-public-import (`RedGenOK1HT`, `pqCanon1Hp`, `pqCanonHm` in statements)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Form1.PqTagCapSig
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf

/-!
# Pre-Assembled T-Arm `#11` / `#12` & `#1` / `#2` Leaf Wiring (`CanonKiSimLeavesT`, ADV)

Untrusted, proofs only (`Computational/Proofs/`). Pre-assembles the truncating `KeyInd` `sig`
(`canonKiTSigR`, `#11` / `#1`) and `gdh` (`canonKiTGdhR`, `#12` / `#2`) leaf wiring at the frozen
`c1b` budget (`mult = 8120`):
1. Closed T-arm `RedGenOK1HT 35`, `pqCanon1Hp ≤ pqCanonHm`, answer guards, and `init`/`finish`
   static query-count bounds (`≤ pqCanonQFix S b b.q_ro`).
2. Per-kind `KernelSim1` from `Arm1PhaseFacts` (`kernelSim1_of_arm1PhaseFacts`).
3. Minimal hook records (`KiTSig{Sim,Dyn}Hooks`, `KiTGdh{Sim,Dyn}Hooks`), shared `init`/`fin`/
   `step`/`runFacts`/`honestFacts` assembly, and top-level `keyIndSimHoleHypsT_of_simHooks`.
4. Regime B (`w = 192, n = 2 ^ 20, q_total = 2 ^ 30`) satisfiability witness.
-/

public section

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameWireCodec
  OracleRAMTransducer RAMCfg RAMMacros RAMProgram RAMSnapshot RAMWidthOK
  ShortAnsAt TransducerWireSpec WireCodec evalRAMPhase nativeWire packBits ramRunPhase
  ramWireMax runnerIOK stepFuel supportAnsAt wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty pqAtomicOps
  pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery
  Primitives QueryBudget Setup keyIndSpec primSpec sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (gdhWire keyIndGame ramWireMin shcrWire sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindInitC sig1KeyActiveKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bool_len encode_prod_len)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG compileRedB
  compileRedB_tFin compileRedB_tInit phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode blockAt_cast)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs regFp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK fits_mono regC regLen regT)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot)
open Computational.Proofs.WordRAM.Compile.QueryG (aEnc envHead envHead_cons qEnc qSeg1 regQ)
open Computational.Proofs.WordRAM.Compile.QueryGN (codeQueryN qSeg3N)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr runRAMHandleLoop_pure simulateQ_liftImpl
  wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (pqEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (keyIndRSer_t pbPairSer_t pbSer_t
  unitSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (AGuardTagHT PrimOKCOnHT
  QueryCodeOKArgOnHT codeQueryN_haltTouched_at_suf pqAuthSigDdhQuerySer_t
  pqBridge_desFOKNT_of_fits pqBridge_lenGuard_aGuardTagHT pqQuerySer_serFOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.PhaseOKGHalts (phaseOKG_where_halts)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (gdhH_totalCost_le_RAM sigH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.DesSlope (layConst laySlope ndesSlopeTD ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length pbLay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (keyIndQ_ndesSlopeTD_le layW_bool
  layW_keyIndQ layW_pb layW_pbPair natFinishPC natHandlePC natInitPC pbPairSer_tS_100_40M_le)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt
  natDesSerOK_finishVR_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd boolLay bool_layEnc
  bool_layOK keyIndGame_decR_encode keyIndQLay keyIndQLay_noList keyIndQ_layEnc keyIndQ_layOK
  keyIndQ_valFitsW_of_fits keyIndRSer keyIndRSer_bits
  nativeWire_bytesPair_decodeOut nativeWire_bytes_decodeOut nativeWire_unit_decodeOut pbPairLay
  pbPairSer pbPairSer_bits pbPair_layEnc pbPair_layOK pbPqLay pbPq_layEnc pbPq_layOK pbSer
  pbSer_bits pbSer_time_le unitSer unitSer_bits valFitsW_of_noNatList)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthSigDdhQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonAuthSigDdhTag
  CanonWidths QueriesArgIn RedQueriesArgIn ansBridgeReSamp canonAuthPrimR2 decode_encode_of_retract
  pqAuthPrimWireSecW pqAuthSigDdhW_ofQ_toQ pqAuthSigDdhWireSecW queriesArgIn_reSampC
  querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiGdhFinX (GdhFinStateShort
  canonKiTGdhR_finish_exactX_le kiGdhXF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhGsupp (authPullA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (KeyIndSimHoleHypsT
  KiTGdhPhaseFacts KiTSigPhaseFacts canonKeyIndHeadlineRedsT canonKeyIndHeadlineRedsT_of_ge64
  canonKeyIndHeadlineRedsT_shcr_eq keyIndTGdhHonestLeaves keyIndTGdhPhaseLeaves
  keyIndTSigHonestLeaves keyIndTSigPhaseLeaves)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdhNatRCG canonKiTSigNatRCG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTPhase (kiTSig_layoutOK_fin
  kiTSig_layoutOK_init kiTSig_layoutOK_step kiTGdh_layoutOK_fin kiTGdh_layoutOK_init
  kiTGdh_layoutOK_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncC_cost_le
  canonKiTruncQuery canonKiTruncR redOpsB_canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (canonKiTGdh_fitsFin_of_short
  canonKiTGdh_fitsInit_of_short canonKiTGdh_fitsStep_of_short canonKiTSig_fitsFin_of_short
  canonKiTSig_fitsInit_of_short canonKiTSig_fitsStep_of_short fits_of_ge64_keyIndAnsCap
  kiCodShortAns widenRoom_of_ge64_2pow18 widenRoom_of_ge64_keyIndAnsCap_div9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhArgLenBOps (kiArgLenPre sigTargetPk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (KiSigDdhTag NonRootSigDdhTag
  keyIndNativeSigDdhAns_iff_capG primOKCOnG_of_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (phaseOKG_where_halts_queries
  shortAnsAt_wireIso_iff touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles (Arm1HonestFacts Arm1PhaseFacts
  Arm1RunFacts)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE_eval clampFixedVal
  clampFixedVal_of_not_needsClamp clampIn1 clampIn2 clampPhase1 cost_clampPhase1_le needsClamp
  pqSigDdhToAuthR_clampIn1 redOpsB_pqMFOpB_clampIn1 redQueriesIn_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonKeyIndNatFuels
  keyIndNIO_ge_n pqCanonKindList)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm1HonestLeaves Arm1PhaseLeaves
  canonSpace gdhIn_fit sigDdhAnsHonest_shortAnsAt sigIn_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiFinite (kiNRAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (four_mul_two_pow_15 kiGdhEC
  kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiInitFin (canonKiTGdhR_compXB_finish
  canonKiTGdhR_compXB_handle canonKiTGdhR_compXB_init canonKiTSigR_compXB_finish
  canonKiTSigR_compXB_handle canonKiTSigR_compXB_init canonKiTruncC_pqSigDdhToAuthC_queriesIn
  kiGdhInitSum kiSigFinishSum kiSigFinishSum_le_cap kiSigInitSum kiTGdh_exactX_init_le
  kiTSig_exactX_finish_le kiTSig_exactX_init_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigForgery (GdhOutShort SigOutShort
  SigStateForgeryShort canonKiTGdhR_finish_hPG canonKiTSigR_finish_hPG_of_forgeryShort
  gsupp_canonKiTruncReSamp_subset_declLe kiDeclAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiSigReach (pqBaseSampFn_support_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonPhaseLeaf (evalRAMPhase_honest_of_phaseOKG_iso
  supportWhere_iso_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped pqCanonQFix
  pqCanonQKind two_pow_18_le_keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (KeyIndNatFuels keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm
  canonSpace_keyInd_lt_two_pow_w gen_of_asmOps_argOnHT natInit_phaseOKG_and_touched_at
  natStep_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanon1Hp pqCanonDelta pqCanonFB pqCanonHB
  pqCanonHm pqCanonHm_add_ts_le pqCanonHm_keyInd_natWidthAt pqCanonTSMax pqCanonWitnessBudgetB
  pqCanonWitnessSetup pqCanonWitnessSetup_fits32 pqQuerySer_queryCodeOKArgOnG_HT
  q_total_le_two_pow_192_of_ramWidthOK querySerReSamp_t supportAnsAt_wireIso_sub_ans_of_phaseOKG
  touched_lt_of_phaseOKG_wireIso wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le
  nativeAnsAG nativeQueryCodeG pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
  (keyIndQBundleLen_2pow18_of_encQ_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest ShcrIn₁Honest
  SigDdhAnsHonest SigInHonest UnboundedSide keyIndBoundedAdv_advGameBounded keyIndNIO
  pqChalAnsBudget supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthR2 pqSigDdhToAuthC
  pqSigDdhToAuthR)

local instance instKiSdDomCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) :=
  (kiSdWS w hw0).domCodec

local instance instKiSdPairCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((q : (g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) ×
      (wireSpec (kiSdJ w hw0)).Range q) :=
  (kiSdWS w hw0).pairCodec

/-! ## 1. Closed T-Arm `RedGenOK1HT` (`costAtS` + `touched`), `hp ≤ pqCanonHm`, & Answer Guards -/

public section TArmGenAndCeiling

private theorem primOKCOnG_of_iff_HT {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : ℕ} (Sr : PqIfaceQuerySer B w)
    (hSr : Computational.Proofs.WordRAM.Compile.Touched.Queries.PqIfaceQuerySerT Sr)
    {A : AnsPred I} {capG : I.Tag → ℕ} {M : RAMMacros}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Qx : (I.dom g).denote → Prop)
    (hAg : ∀ x y, nativeAnsAG B capG g x y ↔ A g x y)
    (hencQ : ∀ x, qEnc I g x = BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y, aEnc I g' x y = qEnc I g' x ++ layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Qx x → BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (qEnc I g x) = some (⟨g, x⟩, [])) :
    PrimOKCOnHT (O := pqAtomicOps) (wireAnsPred A) Qx w M sEnc A
      ((nativeQueryCodeG Sr hw capG).gQ g) ((nativeQueryCodeG Sr hw capG).lQ g)
      ((nativeQueryCodeG Sr hw capG).rQ g) (fun _ => Comp.query g (.var .zero))
      ((nativeQueryCodeG Sr hw capG).XQ g) := by
  have hOn := primOKCOnG_of_iff (O := pqAtomicOps) (M := M) Sr hw g hcap Qx hAg hencQ hsplit hdec
  refine ⟨hOn.1, fun Δ => ?_⟩
  obtain ⟨time, htb, okOn⟩ := hOn.2 Δ
  refine ⟨fun ρ => (nativeQueryCodeG Sr hw capG).XQ g (envHead ρ),
    fun _ _ => by simp only [envHead_cons]; exact le_rfl, fun p offs dst room o hroom hblk x hxQ ρ' hb => ?_⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hEq, hJ⟩ := okOn p offs dst room o hroom hblk x hxQ ρ' hb
    have hle := htb x ρ'
    exact ⟨F, hEq, hJ.mono (fun _ hc => ⟨FramePre.mono_head hc.1 hle, hc.2⟩)
      (fun _ _ _ _ hp => ⟨Computational.Proofs.WordRAM.Compile.CompileCodec.frameDiscipline_mono hp.1 hle, hp.2⟩) hle⟩
  · simp only [envHead_cons]
    dsimp only [nativeQueryCodeG, PqIfaceQuerySer.nativeQueryCode] at hroom hblk ⊢
    have hBS : BlockAt p (o + 4) (Sr.serCode g (o + 4)) :=
      blockAt_cast _ hblk.left.left.left.left.left.right
        (by simp only [qSeg1, loadSlot, List.length_append, List.length_cons, List.length_nil])
    have hoG : o + 4 + Sr.serLen g + 1 = o + (4 + Sr.serLen g) + 1 := by omega
    have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
    have hBG : BlockAt p (o + (4 + Sr.serLen g) + 1)
        (pqLenGuardBlk (capG g) (o + (4 + Sr.serLen g) + 1)) :=
      blockAt_cast _ hb'.left.left.left.right
        (by simp only [qSeg1, loadSlot, List.length_append, List.length_cons, List.length_nil,
          Sr.serCode_length]; omega)
    have hBD : BlockAt p (o + (4 + Sr.serLen g) + 1 + (5 + 4))
        (B.desCode w hw g (o + (4 + Sr.serLen g) + 1 + (5 + 4))) := by
      rw [show o + (4 + Sr.serLen g) + 1 + (5 + 4) = o + (4 + Sr.serLen g) + 1 + 5 + 4 by omega]
      exact blockAt_cast _ hb'.left.right
        (by simp only [qSeg1, qSeg3N, loadSlot, List.length_append, List.length_cons,
          List.length_nil, Sr.serCode_length, pqLenGuardBlk_length]; omega)
    exact codeQueryN_haltTouched_at_suf (KeepD := (· = regFp)) (wireAnsPred A) hw g
      (Sr.serCode_length g) (pqLenGuardBlk_length (capG g)) (B.desCode_length w hw g)
      serKeepN_regFp_regQ rfl hroom hblk x ρ' _
      (pqQuerySer_serFOKT Sr hSr hw g M p (o + 4) hb hBS)
      (fun n ws ⟨hws, hn⟩ => by
        rw [← hencQ x] at hws hn
        obtain ⟨k, -, he⟩ := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_spec hw (qEnc I g x)
        refine ⟨congrArg List.length hws, hn, [], ?_⟩
        rw [hws, hn, he]; simpa using hdec x hxQ)
      (AGuardTagHT.iff_tag (fun x' y' => hAg x' y')
        (pqBridge_lenGuard_aGuardTagHT B (wireAnsPred A) hsplit hcap hBG
          (fun x' y' hy => (hAg x' y').mpr hy)))
      (pqBridge_desFOKNT_of_fits B hw g M p _ hb hBD)
      (Lsuf := fun _ => capG g)
      (fun y hy => ⟨layEnc sEnc (B.codLay g) y,
        ⟨rfl, fits_mono ((hAg x y).mpr hy) hcap⟩, (hAg x y).mpr hy, hsplit g x y⟩)
      (L := fun z => (BitCodec.encode (B.toQ g z)).length + capG g)
      (tG := fun _ => 4)
      (fun y hy => by rw [hsplit g x y, List.length_append, hencQ x]; exact Nat.add_le_add_left ((hAg x y).mpr hy) _)
      (ndesSlopeTD_mono (B.codLay g) w) le_rfl

theorem canonKiTSigDdh_pqEMFG_redGenOK1HT_keyIndAns {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (W : CanonWidths) (w m : ℕ) (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (h8 : 8 ≤ 4 * m)
    (hcap : Fits w (4 * m))
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW W).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none
      sEnc (keyIndNativeSigDdhAns (4 * m)) (pqEMF w)
      (pqECNatAuthSigDdhG w (by omega) m)
      (reSampR (pqBaseSampFn w (by omega)) (canonKiTruncR W (pqSigDdhToAuthR R))) := by
  let f : SampFn pqAuthSigAndDdhIface := pqBaseSampFn w (by omega)
  let hI : (reSampI pqAuthSigAndDdhIface f).smp = pqSampR w (by omega) := rfl
  let ws := (pqAuthSigDdhWireSecW W).reSamp f
  let _ := ws.domCodec; let _ := ws.pairCodec
  have hO' : redOpsB pqMFOpB (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))) = true := by
    rw [redOpsB_reSampR, redOpsB_canonKiTruncR, redOpsB_pqSigDdhToAuthR]; exact hO
  have hQ : RedQueriesArgIn (I := reSampI pqAuthSigAndDdhIface f)
      (fun g _ => KiSigDdhTag W g) (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R))) :=
    ⟨(queriesArgIn_reSampC f _).mpr (QueriesArgIn.of_queriesIn _ (canonKiTruncC_pqSigDdhToAuthC_queriesIn W R.init)),
     (queriesArgIn_reSampC f _).mpr (QueriesArgIn.of_queriesIn _ (canonKiTruncC_pqSigDdhToAuthC_queriesIn W R.handle)),
     (queriesArgIn_reSampC f _).mpr (QueriesArgIn.of_queriesIn _ (canonKiTruncC_pqSigDdhToAuthC_queriesIn W R.finish))⟩
  have hqc0 := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := RAMMacros.none)
    lawful_primSigDdh_domain (querySerReSamp (pqAuthSigDdhQuerySer (w := w) (by omega)) f)
    (querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t (by omega))) ws
    (fun g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl)
    (fun g _ _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) (by omega)
    (fun g => fits_mono (auSigDdhCapG_le h8 g) hcap)
    (fun g _ => CanonAuthSigDdhTag W g) (fun g x hg => pqAuthSigDdhW_ofQ_toQ W g hg x)
  have hqc : QueryCodeOKArgOnHT (O := pqAtomicOps) (I := reSampI pqAuthSigAndDdhIface f)
      (wireAnsPred (keyIndNativeSigDdhAns (4 * m))) w RAMMacros.none sEnc
      (keyIndNativeSigDdhAns (4 * m)) 35 (fun g _ => KiSigDdhTag W g)
      (nativeQueryCodeG (querySerReSamp (pqAuthSigDdhQuerySer (w := w) (by omega)) f) (by omega)
        (auSigDdhCapG m)) := fun g => by
    by_cases hg : NonRootSigDdhTag g
    · exact (primOKCOnG_of_iff_HT (querySerReSamp (pqAuthSigDdhQuerySer (w := w) (by omega)) f)
        (querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t (by omega)))
        (by omega) g (fits_mono (auSigDdhCapG_le h8 g) hcap) (fun _ => KiSigDdhTag W g)
        (keyIndNativeSigDdhAns_iff_capG h8 g hg)
        (fun x => by show BitCodec.encode (ws.toQ g x) = _; rcases g with _ | (_ | ⟨⟩) <;> rfl)
        (fun g' x y => by
          have hp : BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
              BitCodec.encode (⟨(ansBridgeReSamp pqAuthSigDdhAnsBridge f).toQ g' x,
                (ansBridgeReSamp pqAuthSigDdhAnsBridge f).ansFwd g' x y⟩ : Σ q : _, _) := by
            rcases g' with _ | (_ | ⟨⟩) <;> rfl
          have ht : ws.toQ g' x = (ansBridgeReSamp pqAuthSigDdhAnsBridge f).toQ g' x := by
            rcases g' with _ | (_ | ⟨⟩) <;> rfl
          show BitCodec.encode (⟨ws.toQ g' x, ws.ansFwd g' x y⟩ : Σ q : _, _) =
            BitCodec.encode (ws.toQ g' x) ++ layEnc sEnc ((ansBridgeReSamp pqAuthSigDdhAnsBridge f).codLay g') y
          rw [hp, ht]; exact (ansBridgeReSamp pqAuthSigDdhAnsBridge f).pair_encode_split g' x y)
        (fun x hx => decode_encode_of_retract lawful_primSigDdh_domain ws
          (pqAuthSigDdhW_ofQ_toQ W g hx.1 x))).mono_time (fun _ => Nat.le_add_left _ _)
    · exact ⟨(hqc0 g).1, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _,
        fun _ _ _ _ _ _ _ _ hx => (hg hx.2).elim⟩⟩
  exact gen_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w (by omega) hI) _ concreteCompMapCfmCode
    (fun g _ => KiSigDdhTag W g) (reSampR f (canonKiTruncR W (pqSigDdhToAuthR R)))
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) RAMMacros.none)
    (atomicSampCodeR_ok35HT' _ _ hw64 hI) hqc (concreteCompMapCfmCode_okHT _ le_rfl) hQ
    (redOps_of_redOpsB (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

private theorem canonKiT_redGenOK1HT_gen {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out)
    (hO : redOpsB pqMFOpB R = true) :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w hw0)).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0)) 35 w RAMMacros.none
      sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))) := by
  have h := canonKiTSigDdh_pqEMFG_redGenOK1HT_keyIndAns tightWidths w (2 ^ 15) hw64 hw192
    (by decide) (by rw [four_mul_two_pow_15]; exact fits_of_ge64_keyIndAnsCap hw64)
    (clampIn1 R) (by rw [redOpsB_pqMFOpB_clampIn1]; exact hO)
  rwa [four_mul_two_pow_15] at h

theorem canonKiTSig_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none
      sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTSigR S b w (by omega)) :=
  canonKiT_redGenOK1HT_gen hw64 hw192 (by omega) _ (sigKH_pqMFOpB S b)

theorem canonKiTGdh_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthSigDdhWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none
      sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTGdhR S b w (by omega)) :=
  canonKiT_redGenOK1HT_gen hw64 hw192 (by omega) _ (gdhKH_pqMFOpB S b)

private theorem canonKiT_hp_le_hm_gen {rIn out : Ty pqAtomicSig} (S : Setup) (b : QueryBudget)
    {w n c0 c1 xF : ℕ} (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1)
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (sp : ArmSplitNums)
    (hT : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR R))
    (hInitClamp : (clampPhase1 R.init).cost ≤ R.init.cost + 4000)
    (hFixLe : R.init.cost + R.finish.cost ≤ sp.cFix)
    (hSpLe : sp.cFix + keyIndKindCounts b 0 * sp.cOn + keyIndKindCounts b 1 * sp.cOff ≤
      stepCostBudgetSplitRAM S b b.q_ro)
    (hxF : xF ≤ 1000000000 + 500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) +
      50000000 * keyIndKindCounts b 1 + 60 * ((keyIndKindCounts b 0 + 1) * (n + 1))) :
    pqCanon1Hp w (keyIndNIO n)
      (reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).init.cost
      (reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).finish.cost
      xF 8120 (keyIndKindCounts b 0) n 280 100 240050000 sp c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hTc := by have h1 := redQueriesIn_clampIn1 _ _ hT; rwa [← pqSigDdhToAuthR_clampIn1] at h1
  refine canon1_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) hxF sp ?_ hSpLe
  dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonKiTruncC_cost_le _ hTc.init
  have hf := canonKiTruncC_cost_le _ hT.finish
  dsimp only [canonKiTruncR, CanonComp.mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hi hf ⊢
  omega

theorem canonKiTSig_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon1Hp w (keyIndNIO n) (canonKiTSigR S b w hw0).init.cost
      (canonKiTSigR S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).sig c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hi0 := cost_clampPhase1_le (sigKeyInd1KeyKindAtomicProgH S b).init
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampExprCost,
    _root_.SignalPqxdh.Costed.PB, _root_.ReductionDsl.PB] at hi0
  have c32 : ((32 : PNat) : ℕ) = 32 := rfl; rw [c32] at hi0
  have hSp := (canonKeyIndSplitOK S b).sig
  exact canonKiT_hp_le_hm_gen S b hw0 hq192 hc0 hc1 _ _ (sigKH_toAuth_inRange S b)
    (by omega) hSp.fix_le hSp.split_le (by dsimp only [canonKeyIndNatFuels]; omega)

theorem canonKiTGdh_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon1Hp w (keyIndNIO n) (canonKiTGdhR S b w hw0).init.cost
      (canonKiTGdhR S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000
      (canonKeyIndSplitNums S b).gdh c0 c1 ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hi0 := cost_clampPhase1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b).init
  dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampExprCost,
    _root_.SignalPqxdh.Costed.PB, _root_.ReductionDsl.PB] at hi0
  have c32 : ((32 : PNat) : ℕ) = 32 := rfl; rw [c32] at hi0
  have hSp := (canonKeyIndSplitOK S b).gdh
  exact canonKiT_hp_le_hm_gen S b hw0 hq192 hc0 hc1 _ _ (gdhKH_toAuth_inRange S b)
    (by omega) hSp.fix_le hSp.split_le (by dsimp only [canonKeyIndNatFuels]; omega)

theorem shortAnsAt_pqChal_to_keyIndNativeSigDdhAns {w : ℕ} (hw0 : 0 < w) :
    ∀ g x (a' : (primSpec + sigAndDdhSpec).Range ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩)),
      ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      keyIndNativeSigDdhAns keyIndAnsCap g x ((kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩ a') := by
  set e := (kiSdWS w hw0).wireIso
  intro g x a' hSA
  let y := e.ansBack ⟨g, x⟩ a'
  have hiff : (BitCodec.encode (⟨(kiSdWS w hw0).toQ g x, (kiSdWS w hw0).ansFwd g x y⟩ :
        Σ q : (primSpec + sigAndDdhSpec).Domain, _)).length ≤
      (BitCodec.encode ((kiSdWS w hw0).toQ g x)).length + pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    (shortAnsAt_wireIso_iff e pqChalAnsBudget ⟨g, x⟩ a').mp hSA
  have hp : BitCodec.encode (⟨(kiSdWS w hw0).toQ g x, (kiSdWS w hw0).ansFwd g x y⟩ :
        Σ q : (primSpec + sigAndDdhSpec).Domain, _) =
      BitCodec.encode (⟨(ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).toQ g x,
        (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).ansFwd g x y⟩ :
          Σ q : (primSpec + sigAndDdhSpec).Domain, _) := by rcases g with _ | (_ | ⟨⟩) <;> rfl
  have ht : (kiSdWS w hw0).toQ g x =
      (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).toQ g x := by
    rcases g with _ | (_ | ⟨⟩) <;> rfl
  have hc : (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).codLay g =
      pqAuthSigDdhAnsBridge.codLay g := by rcases g with _ | (_ | ⟨⟩) <;> rfl
  rw [hp, ht, (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).pair_encode_split g x y,
    hc, List.length_append] at hiff
  have hlay : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ pqChalAnsBudget (e.toQ ⟨g, x⟩) :=
    Nat.le_of_add_le_add_left hiff
  rcases g with (t | fm) | (m | ⟨⟩)
  · exact hlay.trans (by
      cases t with
      | sigSign _ | sigVerify _ => rcases x with ⟨_, _, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | x25519 | kemEncaps | kemDecaps => rcases x with ⟨_, _⟩; show 2 ^ 17 ≤ keyIndAnsCap; decide
      | _ => show 2 ^ 17 ≤ keyIndAnsCap; decide)
  · trivial
  · exact hlay.trans (show 2 ^ 17 ≤ keyIndAnsCap by decide)
  · exact hlay.trans (show 2 ^ 17 ≤ keyIndAnsCap by decide)

theorem sigDdhAnsHonest_to_keyIndNativeSigDdhAns {w : ℕ} (hw0 : 0 < w) :
    ∀ g x (a' : (primSpec + sigAndDdhSpec).Range ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩)),
      SigDdhAnsHonest ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      keyIndNativeSigDdhAns keyIndAnsCap g x ((kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩ a') :=
  fun g x a' hH => shortAnsAt_pqChal_to_keyIndNativeSigDdhAns hw0 g x a' (sigDdhAnsHonest_shortAnsAt _ _ hH)

/-! ### Closed Static Query-Count Bounds (`≤ pqCanonQFix S b b.q_ro`) for `init` & `finish` -/

private theorem queries_le_cost_of_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hwq : ∀ g, wq g ≤ I.qCost g) (hws : ∀ s, ws s ≤ I.smp.sCost s) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      c.queries wq ws ≤ c.cost := by
  intro Γ t c
  induction c with
  | ret _ => dsimp only [Comp.queries, Comp.cost]; omega
  | sample s _ => have hs := hws s; dsimp only [Comp.queries, Comp.cost]; omega
  | query g _ => have hg := hwq g; dsimp only [Comp.queries, Comp.cost]; omega
  | bind _ _ ih1 ih2 => dsimp only [Comp.queries, Comp.cost]; omega
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [Comp.queries, Comp.cost]; have := max_le_max ih1 ih2; omega
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
      dsimp only [Comp.queries, Comp.cost]
      have hmul := Nat.mul_le_mul_left n ih; simp only [Nat.mul_add, Nat.mul_one]; omega

private theorem queries_le_cost_sigDdh {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) :
    c.queries (fun _ => 1) (fun _ => 0) ≤ c.cost :=
  queries_le_cost_of_le (fun _ => 1) (fun _ => 0) (fun g => by
    rcases g with t | (m | u)
    · cases t <;> dsimp [pqSigAndDdhIface, _root_.ReductionDsl.PTag.qCost] <;> omega
    · show 1 ≤ 65 + m.val; omega
    · cases u; decide) (fun _ => Nat.zero_le _) c

private theorem queries_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (wq : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (ξ : ∀ {u}, _root_.ReductionDsl.Var Γ u → _root_.ReductionDsl.Var Δ u)
      (c : Comp pqAtomicOps I Γ t),
      (Computational.Proofs.SignalPqxdh.AtomicLift.compRename ξ c).queries wq ws =
        c.queries wq ws := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;>
    simp [Computational.Proofs.SignalPqxdh.AtomicLift.compRename, Comp.queries, *]

private theorem queries_clampPhase1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {rIn out : Ty pqAtomicSig} (c : Comp pqAtomicOps I [rIn] out) :
    (clampPhase1 c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
  unfold clampPhase1; split_ifs
  · dsimp only [Comp.queries]; rw [Nat.zero_add, queries_compRename]
  · rfl

private theorem queries_canonKiTruncC_pqSigDdh (W : CanonWidths) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqSigAndDdhIface Γ t),
      (canonKiTruncC W (pqSigDdhToAuthC c)).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0) := by
  have hmap : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      (canonKiTruncC W c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0) := by
    intro Γ t c; dsimp only [canonKiTruncC]
    induction c with
    | query g e =>
        rcases g with (t | fm) | (m | ⟨⟩)
        · cases t <;> rfl
        · cases fm <;>
            (dsimp only [CanonComp.mapQueryComp, canonKiTruncQuery, CanonComp.canonAuthSigDdhQuery,
                CanonComp.canonAuthPTagQuery];
             try split_ifs with h
             all_goals (try obtain ⟨rfl, rfl⟩ := h); (try subst h); rfl)
        · rfl
        · rfl
    | _ => simp only [CanonComp.mapQueryComp, Comp.queries, *]
  intro Γ t c; rw [hmap]
  induction c with
  | query g e =>
      rcases g with t | (m | u)
      · cases t <;> rfl
      · rfl
      · cases u; rfl
  | _ => simp [pqSigDdhToAuthC, Comp.queries, *]

private theorem queries_reSampC_one_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    (reSampC f c).queries (I := reSampI I f) (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) := by
  induction c <;> simp [reSampC, Comp.queries, *]

private theorem canonKiT_init_fin_queries_le {rIn out : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (sp : ArmSplitNums)
    (hFixLe : R.init.cost + R.finish.cost ≤ sp.cFix)
    (hSpLe : sp.cFix + keyIndKindCounts b 0 * sp.cOn + keyIndKindCounts b 1 * sp.cOff ≤
      stepCostBudgetSplitRAM S b b.q_ro)
    (htot : R.totalCost b.q_total ≤ stepCostBudgetRAM S b) :
    (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).init.queries
        (I := kiSdJ w hw) (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro ∧
    (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).finish.queries
        (I := kiSdJ w hw) (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro := by
  have hFixS : R.init.cost + R.finish.cost ≤ stepCostBudgetSplitRAM S b b.q_ro :=
    le_trans hFixLe (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hSpLe))
  have hFixU : R.init.cost + R.finish.cost ≤ stepCostBudgetRAM S b := by
    unfold CostedReduction.totalCost at htot; omega
  have hMin : R.init.cost + R.finish.cost ≤ pqCanonQFix S b b.q_ro := le_min hFixU hFixS
  have hqi : (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).init.queries
        (I := kiSdJ w hw) (fun _ => 1) (fun _ => 0) = R.init.queries (fun _ => 1) (fun _ => 0) := by
    change (reSampC (pqBaseSampFn w hw) (canonKiTruncC tightWidths (pqSigDdhToAuthC (clampPhase1 R.init)))).queries
      (fun _ => 1) (fun _ => 0) = _
    rw [queries_reSampC_one_zero, queries_canonKiTruncC_pqSigDdh, queries_clampPhase1]
  have hqf : (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))).finish.queries
        (I := kiSdJ w hw) (fun _ => 1) (fun _ => 0) = R.finish.queries (fun _ => 1) (fun _ => 0) := by
    change (reSampC (pqBaseSampFn w hw) (canonKiTruncC tightWidths (pqSigDdhToAuthC R.finish))).queries
      (fun _ => 1) (fun _ => 0) = _
    rw [queries_reSampC_one_zero, queries_canonKiTruncC_pqSigDdh]
  have hci := queries_le_cost_sigDdh R.init
  have hcf := queries_le_cost_sigDdh R.finish
  exact ⟨by rw [hqi]; omega, by rw [hqf]; omega⟩

end TArmGenAndCeiling

/-! ## 2. Generic Per-Kind `KernelSim1` from `Arm1PhaseFacts` -/

public section PerKindKernelSim

private def isGameKind {ι : Type} {G : OracleSpec ι} (game : GameWireCodec G) (kk : Fin 2) :
    ℕ ⊕ G.Domain → Bool
  | .inl _ => false
  | .inr t => decide (game.kind t = kk.val)

private theorem runRAMHandleLoop_coup_byKind {ιG ιW : Type} {G' : OracleSpec ιG}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {aOut' σ ιD : Type} {D : OracleSpec ιD} {r : ℕ}
    (w : ℕ) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G'.Domain → ℕ)
    (game : GameWireCodec G') (hK2 : ∀ t, game.kind t < 2)
    (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W))))
    (Q_in : G'.Domain → Prop) (InvR : ℕ → (Fin 2 → ℕ) → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ k rem t (kk : Fin 2) snap s, game.kind t = kk.val → 0 < rem kk → Q_in t →
      InvR (k + 1) rem snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvR k (Function.update rem kk (rem kk - 1)) p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP (tStep t) snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot r) (s : σ),
      IsQueryBoundP oa (fun q => q.isRight = true) k →
      (∀ kk : Fin 2, IsQueryBoundP oa (fun q => isGameKind game kk q = true) (rem kk)) →
      AllGameQueries Q_in oa → InvR k rem snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) =>
          p.1 = q.1 ∧ ∃ k' rem', InvR k' rem' p.2 q.2)
        (simulateQ gd (_root_.MainSecurity.runRAMHandleLoop (W_chal := W) w M handleP tStep game
          cAOut oa k snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro k rem snap s _ _ _ hI
    simp only [runRAMHandleLoop_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, k, rem, hI⟩
  | query_bind q mx ih =>
    intro k rem snap s hb hrem hG hI
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hb
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [runRAMHandleLoop_inl]; simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab
        refine ih a k rem snap s (by simpa using hb.2 a) (fun kk => ?_) (hG a) hI
        have hk := hrem kk; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk
        simpa [isGameKind] using hk.2 a
    · obtain ⟨k', rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by simp at hb; omega⟩
      let kk : Fin 2 := ⟨game.kind t, hK2 t⟩
      have hkk_eq : game.kind t = kk.val := rfl
      have hk_rem := hrem kk; rw [OracleComp.isQueryBoundP_query_bind_iff] at hk_rem
      have hpos : 0 < rem kk := by simpa [isGameKind, hkk_eq] using hk_rem.1
      rw [runRAMHandleLoop_inr]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep k' rem t kk snap s hkk_eq hpos hG.1 hI).bind fun p q hpq => ?_
      rw [hpq.1]
      refine ih q.1 k' (Function.update rem kk (rem kk - 1)) p.2 q.2
        (by simpa using hb.2 q.1) (fun j => ?_) (hG.2 q.1) hpq.2
      have hj := hrem j; rw [OracleComp.isQueryBoundP_query_bind_iff] at hj
      by_cases hjk : j = kk
      · subst hjk; simp only [Function.update_self]; simpa [isGameKind, hkk_eq] using hj.2 q.1
      · simp only [Function.update_of_ne hjk]
        have hneq : game.kind t ≠ j.val := fun he => hjk (Fin.ext he.symm)
        simpa [isGameKind, hneq] using hj.2 q.1

private theorem kernelSim1_of_arm1PhaseFacts {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    (hK2 : ∀ t : G.Domain, wire.game.kind t < 2)
    {b : QueryBudget} {w n nIO : ℕ} {counts : Fin 2 → ℕ}
    {B : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {rc : RedCode} {ks : List ℕ}
    (P : letI := (ws.reSamp f).domCodec
      letI := (ws.reSamp f).pairCodec
      Arm1PhaseFacts b w n nIO counts wire (wireBridgeT (reSampI I f)) B enc Ans E EC
        (reSampR f Rd) rc ks)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hx : (wire.cIn.encode x).length ≤ nIO)
    (hcAOut : ∀ c₀ : Bool, (wire.cAOut.encode c₀).length ≤ n)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) b.q_total)
    (hKind : ∀ kk : Fin 2, IsQueryBoundP oa (fun q => isGameKind wire.game kk q = true) (counts kk))
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa) :
    KernelSim1 ws f Ans Rd wire
      (withKindFuels (compileRedB B w E EC (reSampR f Rd) rc) ks) w b.q_total oa x := by
  let J := reSampI I f
  let AnsJ : AnsPred J := Ans
  letI := (ws.reSamp f).domCodec; letI := (ws.reSamp f).pairCodec
  let R' := reSampR f Rd
  let P_tr := withKindFuels (compileRedB B w E EC R' rc) ks
  let wB := wire.withBridge (wireBridgeT J)
  let gd := liftImpl (implA J AnsJ)
  have hAns : AnswersIn (implA J AnsJ) AnsJ := answersIn_implA AnsJ
  suffices hK : simulateQ gd (P_tr.evalKernel w RAMMacros.none wB (fun _ => oa) x b.q_total) =
      simulateQ gd (wireRedR R' (fun _ => oa) x) by
    show simulateQ (implA J AnsJ) _ = simulateQ (implA J AnsJ) _
    rw [simulateQ_liftImpl, simulateQ_liftImpl] at hK
    exact optionT_lift_inj wB.cOut.defaultVal hK
  apply Coup.eq
  simp only [OracleRAMTransducer.evalKernel, wireRedR, wireRed, simulateQ_bind, simulateQ_pure]
  have hinitC0 := phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ P_tr.initP P_tr.tInit
    (RAMSnapshot.empty numRegs) (wB.cIn.encode x) R'.init (.cons x .nil) id _ (P.init x hx) (implA J AnsJ) hAns
  have hinitCR : Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : Unit × R'.σ.denote) =>
        wB.cAIn.decodeOut p.1 = q.1 ∧ P.Inv b.q_total counts p.2 q.2 ∧ P.Reach b.q_total counts q.2)
      (simulateQ gd (evalRAMPhase (spec := wireSpec J) w RAMMacros.none P_tr.initP P_tr.tInit
        (RAMSnapshot.empty numRegs) (wB.cIn.encode x)))
      (simulateQ gd (wireEval R'.init (.cons x .nil))) := by
    have h1 := coup_restrict_map (implA J AnsJ) AnsJ hAns _ _ id
      (fun q : Unit × R'.σ.denote => P.Reach b.q_total counts q.2) (P.reachInit x hx) hinitC0
    rw [id_map] at h1; exact h1.mono fun _ _ ⟨hpq, hR0⟩ => ⟨hpq.1, hpq.2, hR0⟩
  refine hinitCR.bind fun p₀ q₀ hpq₀ => ?_
  have hloop := runRAMHandleLoop_coup_byKind (D := _) w RAMMacros.none P_tr.handleP
    (stepFuel w P_tr.tStep P_tr.tStepK wB.game) wB.game hK2 wB.cAOut gd (wireHandlerImpl R'.handle)
    (fun t => (wB.game.encQ t).length ≤ n) (fun k rem snap s => P.Inv k rem snap s ∧ P.Reach k rem s)
    (fun _ => rfl)
    (fun k rem t kk snap s hkind hpos hlen ⟨hInv, hRch⟩ => by
      have hs0 := phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ P_tr.handleP
        (stepFuel w P_tr.tStep P_tr.tStepK wB.game t) snap (wB.game.encQ t) R'.handle
        (.cons s (.cons (Cd.qenc t) .nil)) id _
        (P.step k rem snap s t kk hkind hpos hlen hInv hRch) (implA J AnsJ) hAns
      have hs1 := coup_restrict_map (implA J AnsJ) AnsJ hAns _ _ id
        (fun v : Cd.R.denote × R'.σ.denote => P.Reach k (Function.update rem kk (rem kk - 1)) v.2)
        (P.reachStep k rem s t kk hkind hpos hlen hRch) hs0
      rw [id_map] at hs1; dsimp only [wireHandlerImpl]
      change Coup _ _ (simulateQ gd ((fun v => (Cd.rdec t v.1, v.2)) <$>
        wireEval R'.handle (.cons s (.cons (Cd.qenc t) .nil))))
      rw [← id_map (simulateQ gd (evalRAMPhase (spec := wireSpec J) w RAMMacros.none P_tr.handleP
        (stepFuel w P_tr.tStep P_tr.tStepK wB.game t) snap (wB.game.encQ t))), simulateQ_map]
      exact hs1.map fun _ _ ⟨⟨hdecR, hInv'⟩, hR'⟩ => ⟨hdecR, hInv', hR'⟩)
    oa b.q_total counts p₀.2 q₀.2 hQ hKind hFit ⟨hpq₀.2.1, hpq₀.2.2⟩
  refine hloop.bind fun p₁ q₁ hpq₁ => ?_
  rw [← hpq₁.1]; obtain ⟨k', rem', hInvF, hRchF⟩ := hpq₁.2
  have hfinC := phaseOKG_coup (I := J) w RAMMacros.none enc AnsJ P_tr.finishP P_tr.tFin
    p₁.2 (wB.cAOut.encode p₁.1) R'.finish (.cons q₁.2 (.cons p₁.1 .nil)) id _
    (P.fin k' rem' p₁.2 q₁.2 p₁.1 (hcAOut p₁.1) hInvF hRchF) (implA J AnsJ) hAns
  rw [id_map] at hfinC
  rw [← bind_pure (simulateQ gd (wireEval R'.finish (.cons q₁.2 (.cons p₁.1 .nil))))]
  exact hfinC.bind fun _ _ h => Coup.pure h

private theorem allGameQueries_of_fit {ι : Type} {G : OracleSpec ι} [BitCodec G.Domain]
    {n : ℕ} {α : Type} {oa : OracleComp (unifSpec + G) α} (h : AllGameQueriesFit n oa) :
    AllGameQueries (fun t : G.Domain => (BitCodec.encode t).length ≤ n) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind q mx ih =>
    simp only [AllGameQueriesFit, AllGameQueries, construct_query_bind] at h ⊢
    rcases q with _ | _
    · exact fun u => ih u (h u)
    · exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem kiT_kernelSim1_of_phaseFacts {S : Setup} {b : QueryBudget} {w n : ℕ}
    {rIn out : Ty pqAtomicSig}
    (hs : UnboundedSide S b w n) (hw0 : 0 < w)
    (Rd : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote)
    (hgame : wire.game = keyIndGame S) (hcAOut : wire.cAOut = nativeWire false)
    {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts (J := kiSdJ w hw0) b w n (keyIndNIO n) (keyIndKindCounts b) wire
        (wireBridgeT (kiSdJ w hw0)) 35 sEnc
        (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (reSampR (pqBaseSampFn w hw0) Rd) rc ks)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (x : rIn.denote) (hx : (wire.cIn.encode x).length ≤ keyIndNIO n) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw0)
      (keyIndNativeSigDdhAns keyIndAnsCap) Rd wire
      (withKindFuels (compileRedB 35 w (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (reSampR (pqBaseSampFn w hw0) Rd) rc) ks)
      w b.q_total A.1.run x := by
  obtain ⟨hTot, hKind, -⟩ := keyIndBoundedAdv_advGameBounded A hFit
  have hn1 : 1 ≤ n := by have := hs.2.1; unfold ramWireMin at this; omega
  exact kernelSim1_of_arm1PhaseFacts (pqAuthSigDdhWireSecW tightWidths)
    (pqBaseSampFn w hw0) (keyIndNativeSigDdhAns keyIndAnsCap) Rd wire
    (fun t => by rw [hgame]; exact (keyIndQueryKind t).isLt) P A.1.run x hx
    (fun c₀ => by rw [hcAOut]; change (BitCodec.encode c₀).length ≤ n; rw [encode_bool_len]; exact hn1)
    hTot (fun kk => by rw [hgame]; exact hKind kk) (by rw [hgame]; exact allGameQueries_of_fit hFit)

end PerKindKernelSim

/-! ## 3. Pre-Assembled `#11` (`canonKiTSigR`) & `#12` (`canonKiTGdhR`) Phase, Run, Honest, & Sim-Hole Wiring -/

public section PreAssembledArms

private theorem phaseOKG_mono_rel {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₁) (hRel : ∀ out b, Rel₁ out b → Rel₂ out b) :
    PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  exact ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, fun v c' hpc hFD hv =>
      let ⟨s1, s2, s3, s4⟩ := hsuf v c' hpc hFD hv; ⟨s1, s2, s3, hRel _ _ s4⟩⟩

private theorem phaseOKG_and_touched_congr {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred J}
    {p₁ p₂ : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O J Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hp : p₁ = p₂) (hRel : ∀ out b, Rel₁ out b → Rel₂ out b)
    (h : PhaseOKG (I := J) w M enc A p₁ fuel snap bs cm ρ m Rel₁ ∧
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred A) (ramRunPhase (spec := wireSpec J) w M p₁ fuel snap bs) →
        ∀ a ∈ c_end.touched, a < B) :
    PhaseOKG (I := J) w M enc A p₂ fuel snap bs cm ρ m Rel₂ ∧
      ∀ {out : List Bool} {c_end : RAMCfg numRegs},
        some (out, c_end) ∈ supportWhere (wireAnsPred A) (ramRunPhase (spec := wireSpec J) w M p₂ fuel snap bs) →
        ∀ a ∈ c_end.touched, a < B := by
  subst hp; exact ⟨phaseOKG_mono_rel h.1 hRel, h.2⟩

private theorem natInitPC_compilePhase_eq {w : ℕ} (hw₁ hw₂ : 0 < w)
    (E : ExtCode pqAtomicOps) {J : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec)}
    (EC : ExtCodeC pqAtomicOps J) (FB₁ FB₂ HB₁ HB₂ room₁ room₂ xMax₁ xMax₂ tD₁ tD₂ tS₁ tS₂ : ℕ)
    {Xt At σ : Ty pqAtomicSig} (LX : Computational.Proofs.WordRAM.Native.Layout.Lay Xt)
    (hLX₁ hLX₂ : Computational.Proofs.WordRAM.Native.Des.LayW w LX)
    (SA : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen At []) (dst : ℕ)
    (cm : Comp pqAtomicOps J [Xt] (.prod At σ)) (hFB : FB₁ = FB₂) (hHB : HB₁ = HB₂) :
    compilePhase w E EC (natInitPC hw₁ FB₁ HB₁ room₁ xMax₁ (compLen E EC cm) tD₁ tS₁ LX hLX₁ SA dst) cm =
      compilePhase w E EC (natInitPC hw₂ FB₂ HB₂ room₂ xMax₂ (compLen E EC cm) tD₂ tS₂ LX hLX₂ SA dst) cm := by
  subst hFB; subst hHB; rfl

private theorem natHandlePC_compilePhase_eq {w : ℕ} (hw₁ hw₂ : 0 < w)
    (E : ExtCode pqAtomicOps) {J : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec)}
    (EC : ExtCodeC pqAtomicOps J) (FB₁ FB₂ room₁ room₂ xMax₁ xMax₂ tD₁ tD₂ tS₁ tS₂ : ℕ)
    {Qt Rt σ : Ty pqAtomicSig} (LQ : Computational.Proofs.WordRAM.Native.Layout.Lay Qt)
    (hLQ₁ hLQ₂ : Computational.Proofs.WordRAM.Native.Des.LayW w LQ)
    (SR : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen Rt []) (dst : ℕ)
    (cm : Comp pqAtomicOps J [σ, Qt] (.prod Rt σ)) (hFB : FB₁ = FB₂) :
    compilePhase w E EC (natHandlePC hw₁ FB₁ room₁ xMax₁ (compLen E EC cm) tD₁ tS₁ LQ hLQ₁ SR dst) cm =
      compilePhase w E EC (natHandlePC hw₂ FB₂ room₂ xMax₂ (compLen E EC cm) tD₂ tS₂ LQ hLQ₂ SR dst) cm := by
  subst hFB; rfl

private theorem natFinishPC_compilePhase_eq {w : ℕ} (hw₁ hw₂ : 0 < w)
    (E : ExtCode pqAtomicOps) {J : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec)}
    (EC : ExtCodeC pqAtomicOps J) (FB₁ FB₂ room₁ room₂ xMax₁ xMax₂ tD₁ tD₂ tS₁ tS₂ : ℕ)
    {Bt Ot σ : Ty pqAtomicSig} (LB : Computational.Proofs.WordRAM.Native.Layout.Lay Bt)
    (hLB₁ hLB₂ : Computational.Proofs.WordRAM.Native.Des.LayW w LB)
    (SO : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen Ot []) (dst : ℕ)
    (cm : Comp pqAtomicOps J [σ, Bt] Ot) (hFB : FB₁ = FB₂) :
    compilePhase w E EC (natFinishPC hw₁ FB₁ room₁ xMax₁ (compLen E EC cm) tD₁ tS₁ LB hLB₁ SO dst) cm =
      compilePhase w E EC (natFinishPC hw₂ FB₂ room₂ xMax₂ (compLen E EC cm) tD₂ tS₂ LB hLB₂ SO dst) cm := by
  subst hFB; rfl

/-- Running pre-finish heap pointer after `c0` kind-0 steps and `c1` kind-1 steps. -/
@[expose] def kiCanonRunHp (w nIO cInit mult mOn n : ℕ) (s : ArmSplitNums) (c0 c1 : ℕ) : ℕ :=
  pqCanonHB w nIO + ((70 * (nIO + 1) + 30000) + (35 * cInit + 1000000000)) +
    c0 * pqCanonDelta mult mOn n 280 100 240050000 s 0 +
    c1 * pqCanonDelta mult mOn n 280 100 240050000 s 1

private theorem kiCanonRunHp_add_fin_eq (w nIO cInit cFin xFin mult mOn n : ℕ)
    (s : ArmSplitNums) (c0 c1 : ℕ) :
    kiCanonRunHp w nIO cInit mult mOn n s c0 c1 + ((70 * (nIO + 1) + 30000) + (35 * cFin + xFin)) =
    pqCanon1Hp w nIO cInit cFin xFin mult mOn n 280 100 240050000 s c0 c1 := rfl

private theorem kiCanonRunHp_init_le (w n cI mOn : ℕ) (sp : ArmSplitNums) (k0 k1 : ℕ) :
    kiGdhHB w n + ((70 * (keyIndNIO n + 1) + 30000) + (35 * cI + 1000000000)) ≤
      kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp (k0 - k0) (k1 - k1) := by
  have hHB : kiGdhHB w n = pqCanonHB w (keyIndNIO n) := rfl
  rw [Nat.sub_self, Nat.sub_self, kiCanonRunHp, hHB, Nat.zero_mul, Nat.zero_mul]
  exact le_trans (Nat.le_add_right _ 0) (Nat.le_add_right _ 0)

private theorem kiCanonRunHp_step0_le (w n cI mOn a0 a1 tB : ℕ) (sp : ArmSplitNums)
    (htB : tB ≤ 8120 * sp.cOn + (4000000000 * (mOn + 1) + 150 * (n + 1))) :
    kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 a1 + ((70 * (n + 1) + 30000) + tB) ≤
      kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp (a0 + 1) a1 := by
  dsimp only [kiCanonRunHp, pqCanonDelta]; rw [Nat.add_mul, Nat.one_mul]
  generalize 4000000000 * (mOn + 1) = A0 at htB ⊢; generalize 8120 * sp.cOn = K0 at htB ⊢; omega

private theorem kiCanonRunHp_step1_le (w n cI mOn a0 a1 tB : ℕ) (sp : ArmSplitNums)
    (htB : tB ≤ 8120 * sp.cOff + (400000000 + 20 * (n + 1))) :
    kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 a1 + ((70 * (n + 1) + 30000) + tB) ≤
      kiCanonRunHp w (keyIndNIO n) cI 8120 mOn n sp a0 (a1 + 1) := by
  dsimp only [kiCanonRunHp, pqCanonDelta]; rw [Nat.add_mul, Nat.one_mul]
  generalize 8120 * sp.cOff = K1 at htB ⊢; omega

private theorem stepFuel_pair_zero {ιG : Type} {G : OracleSpec ιG}
    (w tStep x0 x1 : ℕ) (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 0) :
    stepFuel w tStep [x0, x1] game t = min tStep (x0 + runnerIOK * ((game.encQ t).length / w + 1)) := by
  unfold stepFuel; rw [hk]; rfl

private theorem stepFuel_pair_one {ιG : Type} {G : OracleSpec ιG}
    (w tStep x0 x1 : ℕ) (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 1) :
    stepFuel w tStep [x0, x1] game t = min tStep (x1 + runnerIOK * ((game.encQ t).length / w + 1)) := by
  unfold stepFuel; rw [hk]; rfl

private theorem kiStepFuel0_b2 (n tB K0 A0 ioR : ℕ) (htB : tB ≤ K0 + (A0 + 150 * (n + 1))) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * (26 * (n + 1) + 120000000))) + 1 ≤
      (K0 + A0 + 280 * (n + 1) + 240050000) + ioR := by omega

private theorem kiStepFuel1_b2 (n tB K1 ioR : ℕ) (htB : tB ≤ K1 + (400000000 + 20 * (n + 1))) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * 100000)) + 1 ≤
      (K1 + 400000000 + 100 * (n + 1) + 400000) + ioR := by omega

private theorem kiStepFuel0_le {ιG : Type} {G : OracleSpec ιG}
    (w n mOn cH tB : ℕ) (sp : ArmSplitNums) (tDS xS tSS : ℕ) (ks : List ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 0)
    (htB1 : tB ≤ 35 * cH + xS)
    (htB2 : tB ≤ 8120 * sp.cOn + (4000000000 * (mOn + 1) + 150 * (n + 1)))
    (hTDS : tDS = 70 * (n + 1) + 30000) (hTSS : tSS = 26 * (n + 1) + 120000000)
    (hKs : ks = pqCanonKindList 8120 mOn n 280 100 240050000 sp) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * (26 * (n + 1) + 120000000))) + 1 ≤
      stepFuel w ((tDS + 5) + (35 * cH + xS) + (7 + (2 + 2 * tSS)) + 1) ks game t := by
  rw [hKs, pqCanonKindList, stepFuel_pair_zero _ _ _ _ _ _ hk, hTDS, hTSS]
  exact le_min (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left htB1 _) _) _)
    (kiStepFuel0_b2 n tB _ _ _ htB2)

private theorem kiStepFuel1_le {ιG : Type} {G : OracleSpec ιG}
    (w n mOn cH tB : ℕ) (sp : ArmSplitNums) (tDS xS tSS : ℕ) (ks : List ℕ)
    (game : GameWireCodec G) (t : G.Domain) (hk : game.kind t = 1)
    (htB1 : tB ≤ 35 * cH + xS) (htB2 : tB ≤ 8120 * sp.cOff + (400000000 + 20 * (n + 1)))
    (hTDS : tDS = 70 * (n + 1) + 30000) (hTSS : tSS = 26 * (n + 1) + 120000000)
    (hKs : ks = pqCanonKindList 8120 mOn n 280 100 240050000 sp) :
    (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * 100000)) + 1 ≤
      stepFuel w ((tDS + 5) + (35 * cH + xS) + (7 + (2 + 2 * tSS)) + 1) ks game t := by
  rw [hKs, pqCanonKindList, stepFuel_pair_one _ _ _ _ _ _ hk, hTDS, hTSS]
  refine le_min ?_ (kiStepFuel1_b2 n tB _ _ htB2)
  have hS : 7 + (2 + 2 * 100000) ≤ 7 + (2 + 2 * (26 * (n + 1) + 120000000)) :=
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left 2
      (le_trans (by decide : 100000 ≤ 120000000) (Nat.le_add_left _ _))) _) _
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left htB1 _) hS) _

/-- Kind-indexed `NatInvAt` snapshot invariant for `canonKiTSigR` (#11). -/
@[expose] def kiTSigInv (S : Setup) (b : QueryBudget) (w n : ℕ) (hw0 : 0 < w)
    (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTSigR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (kiGdhHB w n)
    (kiCanonRunHp w (keyIndNIO n) (canonKiTSigR S b w hw0).init.cost 8120
      (keyIndKindCounts b 0) n (canonKeyIndSplitNums S b).sig
      (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiTSigR S b w hw0).σ snap s

/-- Kind-indexed `NatInvAt` snapshot invariant for `canonKiTGdhR` (#12). -/
@[expose] def kiTGdhInv (S : Setup) (b : QueryBudget) (w n : ℕ) (hw0 : 0 < w)
    (_k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTGdhR S b w hw0).σ.denote) : Prop :=
  rem 0 ≤ keyIndKindCounts b 0 ∧ rem 1 ≤ keyIndKindCounts b 1 ∧
  NatInvAt w sEnc (kiGdhHB w n)
    (kiCanonRunHp w (keyIndNIO n) (canonKiTGdhR S b w hw0).init.cost 8120
      (keyIndKindCounts b 0) n (canonKeyIndSplitNums S b).gdh
      (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) (canonKiTGdhR S b w hw0).σ snap s

private theorem inOK_of_le_nIO {w n : ℕ} (hw : 64 ≤ w) (hn : n ≤ ramWireMax)
    (bs : List Bool) (hbs : bs.length ≤ keyIndNIO n) : InOK w (kiGdhHB w n) bs := by
  change n ≤ 2 ^ 20 at hn
  have h1 : bs.length ≤ 2 ^ 63 := by unfold keyIndNIO at hbs; omega
  refine ⟨lt_of_le_of_lt h1 (lt_of_lt_of_le (by decide : 2 ^ 63 < 2 ^ 64)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw)), ?_⟩
  have hp := Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length (W := w) (by omega) bs
  have hwf : wordsFor w bs.length ≤ wordsFor w (keyIndNIO n) := by
    have hw0 : w ≠ 0 := by omega
    simp only [wordsFor, hw0, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
  dsimp only [InOK, kiGdhHB, kiGdhFB]; omega

private theorem pbPqLay32_ndesSlopeTD_le {w n : ℕ} (hw192 : w ≤ 192) (L : ℕ)
    (hL : L ≤ keyIndNIO n) : ndesSlopeTD (pbPqLay 32) w L ≤ 70 * (keyIndNIO n + 1) + 30000 := by
  simp only [ndesSlopeTD, pbPqLay]
  have hs : laySlope (pbLay (ℓ := 0) (Pt := Empty) 32) = 65 := rfl
  have hc : layConst (pbLay (ℓ := 0) (Pt := Empty) 32) = 147 := rfl
  rw [hs, hc]; omega

private theorem pbPairLay32_ndesSlopeTD_le {w n : ℕ} (hw192 : w ≤ 192) (L : ℕ)
    (hL : L ≤ keyIndNIO n) : ndesSlopeTD (pbPairLay 32 32) w L ≤ 70 * (keyIndNIO n + 1) + 30000 := by
  simp only [ndesSlopeTD, pbPairLay, pbPqLay, laySlope, layConst]
  have hs : laySlope (pbLay (ℓ := 0) (Pt := Empty) 32) = 65 := rfl
  have hc : layConst (pbLay (ℓ := 0) (Pt := Empty) 32) = 147 := rfl
  have hm : max 65 65 = 65 := rfl
  rw [hs, hc, hm]; omega

private theorem boolLay_ndesSlopeTD_le {w n : ℕ} (hw192 : w ≤ 192) :
    ndesSlopeTD boolLay w 1 ≤ 70 * (keyIndNIO n + 1) + 30000 := by
  simp only [ndesSlopeTD, boolLay, laySlope, layConst]; omega

private theorem kiGdhEC_eq_pqECG (w : ℕ) (hw : 0 < w) : kiGdhEC w hw = pqECNatAuthSigDdhG w hw (2 ^ 15) := rfl

private theorem gsupp_reSampR_init_kiSdJ_hw {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    {w : ℕ} {hwJ hwR hw₂ : 0 < w} (A : AnsPred pqAuthSigAndDdhIface) (x : rIn.denote)
    (P : (Ty.prod aIn R0.σ).denote → Prop)
    (hAll : ∀ v ∈ gsupp (kiSdJ w hw₂) A (wireEval (reSampR (pqBaseSampFn w hw₂) R0).init (.cons x .nil)), P v) :
    ∀ v ∈ gsupp (kiSdJ w hwJ) A (wireEval (reSampR (pqBaseSampFn w hwR) R0).init (.cons x .nil)), P v := by
  cases Subsingleton.elim hwJ hw₂; cases Subsingleton.elim hwR hwJ; exact hAll

private theorem gsupp_reSampR_handle_kiSdJ_hw {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    {w : ℕ} {hwJ hwR hw₂ : 0 < w} (A : AnsPred pqAuthSigAndDdhIface) (s : R0.σ.denote) (q : Cd.Q.denote)
    (P : (Ty.prod Cd.R R0.σ).denote → Prop)
    (hAll : ∀ v ∈ gsupp (kiSdJ w hw₂) A (wireEval (reSampR (pqBaseSampFn w hw₂) R0).handle (.cons s (.cons q .nil))), P v) :
    ∀ v ∈ gsupp (kiSdJ w hwJ) A (wireEval (reSampR (pqBaseSampFn w hwR) R0).handle (.cons s (.cons q .nil))), P v := by
  cases Subsingleton.elim hwJ hw₂; cases Subsingleton.elim hwR hwJ; exact hAll

private theorem gsupp_kiSdJ_hw {w : ℕ} {hwJ hwR hw₂ : 0 < w}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : ∀ hw : 0 < w, Comp pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) Γ t)
    (A : AnsPred pqAuthSigAndDdhIface) (ρ : Env Γ) (P : t.denote → Prop)
    (hAll : ∀ v ∈ gsupp (kiSdJ w hw₂) A (wireEval (c hw₂) ρ), P v) :
    ∀ v ∈ gsupp (kiSdJ w hwJ) A (wireEval (c hwR) ρ), P v := by
  cases Subsingleton.elim hwJ hw₂; cases Subsingleton.elim hwR hwJ; exact hAll

private theorem snap_touched_lt_max (C : ℕ) (snap : RAMSnapshot numRegs) :
    ∀ a ∈ snap.touched, a < max C (snap.touched.sup id + 1) :=
  fun _ ha => lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)) (Nat.le_max_right _ _)

private theorem mem_supportWhere_iso_of_supportAnsAt {ιT ιW : Type} {T : OracleSpec ιT}
    {W : OracleSpec ιW} (I : Iface pqAtomicSig T)
    (cDom : BitCodec (Σ g : I.Tag, (I.dom g).denote))
    (cPair : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q))
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : @WireIso _ _ (wireSpec I) W cDom cPair _ _)
    {w : ℕ} {M : RAMMacros} {p : RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {ansW : W.Domain → ℕ}
    {o : Option (List Bool × RAMCfg numRegs)}
    (ho : o ∈ supportAnsAt (spec := W) ansW (ramRunPhase (spec := W) w M p fuel snap bs)) :
    o ∈ supportWhere (fun q a => ∃ a', MainSecurity.ShortAnsAt W ansW (e.toQ q) a' ∧ e.ansBack q a' = a)
      (@ramRunPhase _ (wireSpec I) cDom cPair _ w M p fuel snap bs) := by
  letI := cDom; letI := cPair
  rw [supportAnsAt_eq_supportWhere, ramRunPhase_transport e] at ho
  exact supportWhere_iso_subset e _ _ ho

private theorem enc_decR_eq_of_eq_encode (S : Setup) (t : KeyIndQuery S) (out : List Bool)
    (r : SignalPqxdh.KeyIndResponse) (h : out = BitCodec.encode r) :
    out = BitCodec.encode ((keyIndGame S).decR t out) := by
  rw [h, keyIndGame_decR_encode S t r]

private theorem decode_cOut_pbPair (S : Setup) (w : ℕ) (out : List Bool) (v : Bytes × Bytes)
    (h : out = (pbPairSer w 1569 64 []).bits v) :
    (sigWire (keyIndGame S)).cOut.decode out = some (v, []) := by
  rw [h, pbPairSer_bits]; change BitCodec.decode (BitCodec.encode v) = some (v, [])
  rw [← List.append_nil (BitCodec.encode v)]
  exact (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_prod
    Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_bytes
    Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_bytes) v []

private theorem decode_cOut_pb32 (S : Setup) (w : ℕ) (out : List Bool) (v : Bytes)
    (h : out = (pbSer w 32 []).bits v) :
    (gdhWire (keyIndGame S)).cOut.decode out = some (v, []) := by
  rw [h, pbSer_bits]; change BitCodec.decode (BitCodec.encode v) = some (v, [])
  rw [← List.append_nil (BitCodec.encode v)]
  exact Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_bytes v []

private theorem phaseFuel_eq {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {J : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    (B : ℕ) (pc : PhaseCode) (cm : Comp O J Γ t) :
    phaseFuel B pc cm = pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1 := rfl

private theorem canonKiTSigNatRCG_init_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).init.tPre = 1 + (F.sigTDI + 5) := rfl
private theorem canonKiTSigNatRCG_init_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).init.xMax = F.sigXI := rfl
private theorem canonKiTSigNatRCG_init_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).init.tSuf = 7 + (2 + 2 * F.sigTSI) := rfl
private theorem canonKiTSigNatRCG_step_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).step.tPre = F.sigTDS + 5 := rfl
private theorem canonKiTSigNatRCG_step_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).step.xMax = F.sigXS := rfl
private theorem canonKiTSigNatRCG_step_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).step.tSuf = 7 + (2 + 2 * F.sigTSS) := rfl
private theorem canonKiTSigNatRCG_fin_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).fin.tPre = F.sigTDF + 5 := rfl
private theorem canonKiTSigNatRCG_fin_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).fin.xMax = F.sigXF := rfl
private theorem canonKiTSigNatRCG_fin_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTSigNatRCG S b hw n F).fin.tSuf = 3 + (2 + 2 * F.sigTSF) := rfl
private theorem canonKiTGdhNatRCG_init_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).init.tPre = 1 + (F.gdhTDI + 5) := rfl
private theorem canonKiTGdhNatRCG_init_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).init.xMax = F.gdhXI := rfl
private theorem canonKiTGdhNatRCG_init_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).init.tSuf = 7 + (2 + 2 * F.gdhTSI) := rfl
private theorem canonKiTGdhNatRCG_step_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).step.tPre = F.gdhTDS + 5 := rfl
private theorem canonKiTGdhNatRCG_step_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).step.xMax = F.gdhXS := rfl
private theorem canonKiTGdhNatRCG_step_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).step.tSuf = 7 + (2 + 2 * F.gdhTSS) := rfl
private theorem canonKiTGdhNatRCG_fin_tPre (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).fin.tPre = F.gdhTDF + 5 := rfl
private theorem canonKiTGdhNatRCG_fin_xMax (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).fin.xMax = F.gdhXF := rfl
private theorem canonKiTGdhNatRCG_fin_tSuf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) (F : KeyIndNatFuels) :
    (canonKiTGdhNatRCG S b hw n F).fin.tSuf = 3 + (2 + 2 * F.gdhTSF) := rfl

private theorem kiTSig_exactX_init_nIO_le (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hn : n ≤ ramWireMax) {pk : Bytes} (hpk : (BitCodec.encode pk).length ≤ keyIndNIO n) :
    exactX (I := kiSdJ w (by omega)) (kiNRAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTSigR S b w (by omega)).init (.cons pk .nil) ≤
      1000000000 := by
  refine (kiGdhEC_eq_pqECG w (by omega) ▸ kiTSig_exactX_init_le S b w hw64 keyIndAnsCap pk).trans ?_
  rw [bytes_encode_length] at hpk
  have hsum : kiSigInitSum ≤ 1000000 := by decide
  change n ≤ 2 ^ 20 at hn; unfold keyIndNIO at hpk; omega

private theorem kiTGdh_exactX_init_nIO_le (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hn : n ≤ ramWireMax) {uv : Bytes × Bytes}
    (huv : (BitCodec.encode uv).length ≤ keyIndNIO n) :
    exactX (I := kiSdJ w (by omega)) (kiNRAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTGdhR S b w (by omega)).init (.cons uv .nil) ≤
      1000000000 := by
  rcases uv with ⟨U, V⟩
  refine (kiGdhEC_eq_pqECG w (by omega) ▸ kiTGdh_exactX_init_le S b w hw64 keyIndAnsCap U V).trans ?_
  rw [encode_prod_len, bytes_encode_length, bytes_encode_length] at huv; dsimp only at huv
  have hsum : kiGdhInitSum ≤ 1000000 := by decide
  change n ≤ 2 ^ 20 at hn; unfold keyIndNIO at huv; omega

private abbrev KiTPhaseAndTouched {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiSdJ w hw0) Γ t) (ρ : Env Γ)
    (Rel : List Bool × RAMSnapshot numRegs → t.denote → Prop) (B : ℕ) : Prop :=
  PhaseOKG (I := kiSdJ w hw0) w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) p fuel snap bs cm ρ id Rel ∧
  ∀ {out : List Bool} {c_end : RAMCfg numRegs},
    some (out, c_end) ∈ supportWhere (wireAnsPred (keyIndNativeSigDdhAns keyIndAnsCap))
      (ramRunPhase (spec := wireSpec (kiSdJ w hw0)) w RAMMacros.none p fuel snap bs) →
    ∀ a ∈ c_end.touched, a < B

private theorem natFin_phaseOKG_bits_and_touched_at
    {J : Iface pqAtomicSig (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec)}
    [cDom : BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [cPair : BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
    {B w : ℕ} (hw : 0 < w) (Ans : AnsPred J) (E : ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps J) (FB HB dst room hp_cur Hm xMax tB tD tS fuel : ℕ)
    (hB : Hm + tS ≤ B) {σ Bt Ot : Ty pqAtomicSig}
    (LB : Computational.Proofs.WordRAM.Native.Layout.Lay Bt)
    (hLB : Computational.Proofs.WordRAM.Native.Des.LayW w LB)
    (hnB : Computational.Proofs.WordRAM.Native.DesSlope.NoListLay LB = true)
    (SO : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen Ot [])
    (hSO : Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT SO)
    (cm : Comp pqAtomicOps J [σ, Bt] Ot) {F : Env [σ, Bt] → ℕ}
    (hg : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT (wireAnsPred Ans) w
      RAMMacros.none sEnc Ans (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) F cm)
    (hreq : compReq E EC cm ≤ room) (Pser : Ot.denote → Prop) {s : σ.denote} {b : Bt.denote}
    (hPG : ∀ v ∈ gsupp J Ans (wireEval cm (.cons s (.cons b .nil))), Pser v)
    (hW : NatWidthAt w Hm tS) (hL : LayoutOK FB HB dst room) (hΔ : hp_cur + (tD + tB) ≤ Hm)
    (htS : ∀ o, Pser o → 5 + SO.time o + 5 ≤ tS) (snap : RAMSnapshot numRegs)
    (hsnap_tch : ∀ a ∈ snap.touched, a < B) (hinv : NatInvAt w sEnc HB hp_cur Hm σ snap s)
    (bs : List Bool) (hin : InOK w HB bs) (hbEnc : bs = layEnc sEnc LB b)
    (hbOK : Computational.Proofs.WordRAM.Native.Layout.LayOK sEnc LB b)
    (hbFit : ValFitsW w sEnc Bt b) (htD : ndesSlopeTD LB w bs.length ≤ tD)
    (htB : F (.cons s (.cons b .nil)) ≤ tB)
    (hfuel : (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tPre + tB +
      (natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst).tSuf + 1 ≤ fuel)
    (hfits : compFitsW w sEnc Ans cm (.cons s (.cons b .nil))) :
    let pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
    PhaseOKG w RAMMacros.none sEnc Ans (compilePhase w E EC pc cm) fuel snap bs cm
      (.cons s (.cons b .nil)) id (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => p.1 = SO.bits o) ∧
    (∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (wireAnsPred Ans)
        (ramRunPhase (spec := wireSpec J) w RAMMacros.none (compilePhase w E EC pc cm) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B) := by
  set pc := natFinishPC hw FB room xMax (compLen E EC cm) tD tS LB hLB SO dst
  have hlB : (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm :=
    hg.toGenOKCF.1 _ _ _
  have hds := desSerOKG_of_V
    (natDesSerOK_finishVR_at hw RAMMacros.none sEnc FB HB dst room hp_cur Hm xMax
      (compLen E EC cm) tB tD tS LB hLB hnB SO _ hlB (fun bs' o => bs' = SO.bits o) Pser _ hPG hW
      hL hΔ htS (fun _ _ => rfl) snap s hinv bs hin hbEnc hbOK hbFit htD)
  refine ⟨phaseOKG_of_genOKCF hg.toGenOKCF pc hreq snap bs (.cons s (.cons b .nil)) htB hfuel id _ hds hfits, ?_⟩
  intro out c_end; obtain ⟨-, time, htb, okHT⟩ := hg
  exact Computational.Proofs.WordRAM.Compile.Touched.NatInvAt.natFinishPC_touched_where_at
    (wireAnsPred Ans) hw RAMMacros.none sEnc Ans FB HB dst room hp_cur Hm xMax (compLen E EC cm)
    tB tD tS hB LB hLB hnB SO hSO _ hlB cm Pser hPG hW hL hΔ htS snap hsnap_tch hinv bs hin hbEnc
    hbOK hbFit htD ((htb _).trans htB) hfits
    (okHT _ pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)) fuel

/-! ### Minimal Dynamic Hook Structures for `#11` (`canonKiTSigR`) and `#12` (`canonKiTGdhR`) -/

/-- Pure `#11` simulation hooks (`KiTSigSimHooks`) for `canonKiTSigR`. -/
structure KiTSigSimHooks (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n) where
  StateInv : ℕ → (Fin 2 → ℕ) → sig1KeyActiveKindStTy.denote → Prop
  stateInit :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ (pk : (PB 32).denote), ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n →
      ∀ (v : (Ty.prod .unit (canonKiTSigR S b w hw0).σ).denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTSigR S b w hw0).init (.cons pk .nil)) →
        StateInv b.q_total (keyIndKindCounts b) v.2
  stateStep :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      ∀ (v : (Ty.prod (pqKeyIndCodec S).R (canonKiTSigR S b w hw0).σ).denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        StateInv k (Function.update rem kk (rem kk - 1)) v.2
  fgShort : ∀ k rem s, StateInv k rem s → SigStateForgeryShort s
  pkShort : ∀ k rem s, StateInv k rem s → (sigTargetPk (S := S) (b := b) s).length ≤ kiArgLenPre
  fitsInitRaw : ∀ pk, ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n →
    compFitsW w sEnc kiCodShortAns (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b)).init (.cons pk .nil)
  fitsStepRaw : ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
    (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
    StateInv (k + 1) rem s →
    compFitsW w sEnc kiCodShortAns (sigKeyInd1KeyKindAtomicProgH S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
  fitsFinRaw : ∀ k rem s (c₀ : Bool), StateInv k rem s →
    compFitsW w sEnc kiCodShortAns (sigKeyInd1KeyKindAtomicProgH S b).finish (.cons s (.cons c₀ .nil))
  xStepUnif :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
        (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        4000000000 * (b.q_total + 1) + 150 * (n + 1)
  bodyStepKind0 :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S),
      (keyIndQueryKind t).val = 0 → 0 < rem 0 → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      35 * costAtS (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
          (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        8120 * (canonKeyIndSplitNums S b).sig.cOn +
          (4000000000 * (keyIndKindCounts b 0 + 1) + 150 * (n + 1))
  bodyStepKind1 :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S),
      (keyIndQueryKind t).val = 1 → 0 < rem 1 → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      35 * costAtS (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
          (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        8120 * (canonKeyIndSplitNums S b).sig.cOff + (400000000 + 20 * (n + 1))
  respStep :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      ∀ (v : (pqKeyIndCodec S).R.denote × sig1KeyActiveKindStTy.denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTSigR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        NoDhSecretsKeyInd v.1 ∧
          (kk = 0 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 26 * (n + 1) + 120000000) ∧
          (kk = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000)

/-- Combined `#11` + `#1` dynamic hooks (`KiTSigDynHooks`). -/
structure KiTSigDynHooks (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    extends KiTSigSimHooks S b hs where
  stepQueries :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTSigInv S b w n hw0 (k + 1) rem snap s → StateInv (k + 1) rem s →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTSigR S b w hw0)
              (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w
              (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                (canonKiTSigR S b w hw0).handle)
              (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        c.queries ≤ pqCanonQKind S b b.q_ro kk
  honRespLen :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTSigInv S b w n hw0 (k + 1) rem snap s → StateInv (k + 1) rem s →
      ∀ (p : List Bool × RAMSnapshot numRegs),
        p ∈ supportHonest SigDdhAnsHonest
          (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTSigR S b w hw0)
              (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w
              (phaseFuel 35 (canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                (canonKiTSigR S b w hw0).handle)
              (canonKeyIndHeadlineFuels S b n).sigKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        p.1.length ≤ n

/-- Pure `#12` simulation hooks (`KiTGdhSimHooks`) for `canonKiTGdhR`. -/
structure KiTGdhSimHooks (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n) where
  StateInv : ℕ → (Fin 2 → ℕ) → gdh1KeyActiveKindStateTy.denote → Prop
  stateInit :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ (uv : (Ty.prod (PB 32) (PB 32)).denote),
      ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n →
      ∀ (v : (Ty.prod .unit (canonKiTGdhR S b w hw0).σ).denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTGdhR S b w hw0).init (.cons uv .nil)) →
        StateInv b.q_total (keyIndKindCounts b) v.2
  finShort : ∀ k rem s, StateInv k rem s → GdhFinStateShort s
  stateStep :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      ∀ (v : (Ty.prod (pqKeyIndCodec S).R (canonKiTGdhR S b w hw0).σ).denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        StateInv k (Function.update rem kk (rem kk - 1)) v.2
  fitsInitRaw : ∀ uv, ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n →
    compFitsW w sEnc kiCodShortAns (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b)).init (.cons uv .nil)
  fitsStepRaw : ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
    (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
    StateInv (k + 1) rem s →
    compFitsW w sEnc kiCodShortAns (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
  fitsFinRaw : ∀ k rem s (c₀ : Bool), StateInv k rem s →
    compFitsW w sEnc kiCodShortAns (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish (.cons s (.cons c₀ .nil))
  xStepUnif :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
        (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
        (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        4000000000 * (b.q_total + 1) + 150 * (n + 1)
  bodyStepKind0 :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S),
      (keyIndQueryKind t).val = 0 → 0 < rem 0 → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      35 * costAtS (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
          (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        8120 * (canonKeyIndSplitNums S b).gdh.cOn +
          (4000000000 * (keyIndKindCounts b 0 + 1) + 150 * (n + 1))
  bodyStepKind1 :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S),
      (keyIndQueryKind t).val = 1 → 0 < rem 1 → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      35 * costAtS (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw0))
          (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0)
          (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
        8120 * (canonKeyIndSplitNums S b).gdh.cOff + (400000000 + 20 * (n + 1))
  respStep :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      StateInv (k + 1) rem s →
      ∀ (v : (pqKeyIndCodec S).R.denote × gdh1KeyActiveKindStateTy.denote),
        v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval (canonKiTGdhR S b w hw0).handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        NoDhSecretsKeyInd v.1 ∧
          (kk = 0 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 26 * (n + 1) + 120000000) ∧
          (kk = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000)

/-- Combined `#12` + `#2` dynamic hooks (`KiTGdhDynHooks`). -/
structure KiTGdhDynHooks (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    extends KiTGdhSimHooks S b hs where
  stepQueries :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTGdhInv S b w n hw0 (k + 1) rem snap s → StateInv (k + 1) rem s →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTGdhR S b w hw0)
              (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w
              (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                (canonKiTGdhR S b w hw0).handle)
              (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        c.queries ≤ pqCanonQKind S b b.q_ro kk
  honRespLen :
    let hw0 : 0 < w := by have := hs.1.1; omega
    ∀ k rem snap s (t : KeyIndQuery S) (kk : Fin 2),
      (keyIndQueryKind t).val = kk.val → 0 < rem kk → ((keyIndGame S).encQ t).length ≤ n →
      kiTGdhInv S b w n hw0 (k + 1) rem snap s → StateInv (k + 1) rem s →
      ∀ (p : List Bool × RAMSnapshot numRegs),
        p ∈ supportHonest SigDdhAnsHonest
          (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
              (canonKiTGdhR S b w hw0)
              (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))).handleP
            (stepFuel w
              (phaseFuel 35 (canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).step
                (canonKiTGdhR S b w hw0).handle)
              (canonKeyIndHeadlineFuels S b n).gdhKs (keyIndGame S) t)
            snap ((keyIndGame S).encQ t)) →
        p.1.length ≤ n

/-! ### Shared Generic `init` / `fin` / `step` / `runFacts` / `honestFacts` Builders (`#11` & `#12`) -/

section SharedKiTAssembly

variable {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedSide S b w n) (hw0 : 0 < w)
include hs

private theorem kiT_init_both_gen {inTy outTy : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) inTy .unit .bool outTy}
    {cIn : WireCodec inTy.denote} {rc : RedCode} {sp : ArmSplitNums} {xF : ℕ}
    {lay : Computational.Proofs.WordRAM.Native.Layout.Lay inTy}
    (hlayW : Computational.Proofs.WordRAM.Native.Des.LayW w lay)
    (hlayNo : Computational.Proofs.WordRAM.Native.DesSlope.NoListLay lay = true)
    (hlayNoNat : Computational.Proofs.WordRAM.Native.PqPhaseLaySer.NoNatListLay lay = true)
    (hGen : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT (I := kiSdJ w hw0)
      (wireAnsPred (I := kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap))
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compileComp w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
      (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
      (fun ρ => 35 * Rd.init.cost + exactX (I := kiSdJ w hw0)
        (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init ρ) Rd.init)
    (hLayOK : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init))
    (hHm : kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp 0 0 +
      ((70 * (keyIndNIO n + 1) + 30000) + (35 * Rd.finish.cost + xF)) ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n)
    (hRcPre : rc.init.tPre = 1 + ((70 * (keyIndNIO n + 1) + 30000) + 5))
    (hRcX : rc.init.xMax = 1000000000) (hRcSuf : rc.init.tSuf = 7 + (2 + 2 * 10000))
    (hPhaseEq : compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.init Rd.init =
      compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (natInitPC hw0 (kiGdhFB w n) (kiGdhHB w n) (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
          1000000000 (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
          (70 * (keyIndNIO n + 1) + 30000) 10000 lay hlayW (unitSer w []) 3) Rd.init)
    (x : inTy.denote) (hxLen : (cIn.encode x).length ≤ keyIndNIO n)
    (hEncEq : cIn.encode x = layEnc sEnc lay x)
    (hLayOKx : Computational.Proofs.WordRAM.Native.Layout.LayOK sEnc lay x)
    (hND : ndesSlopeTD lay w (cIn.encode x).length ≤ 70 * (keyIndNIO n + 1) + 30000)
    (hExact : exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init (.cons x .nil) ≤ 1000000000)
    (hFits : compFitsW (I := kiSdJ w hw0) w sEnc (keyIndNativeSigDdhAns keyIndAnsCap) Rd.init (.cons x .nil))
    (decAIn : List Bool → Unit) (hAIn : ∀ bs : List Bool, decAIn bs = (nativeWire ()).decodeOut bs) :
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).initP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tInit
      (RAMSnapshot.empty numRegs) (cIn.encode x) Rd.init (.cons x .nil : Env [inTy])
      (fun p q => decAIn p.1 = q.1 ∧ keyIndKindCounts b 0 ≤ keyIndKindCounts b 0 ∧
        keyIndKindCounts b 1 ≤ keyIndKindCounts b 1 ∧
        NatInvAt w sEnc (kiGdhHB w n)
          (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
            (keyIndKindCounts b 0 - keyIndKindCounts b 0) (keyIndKindCounts b 1 - keyIndKindCounts b 1))
          (pqCanonHm S b b.q_ro (keyIndNIO n) n) Rd.σ p.2 q.2)
      (canonSpace S b b.q_ro (keyIndNIO n)) := by
  have hp_sub : kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
      (keyIndKindCounts b 0 - keyIndKindCounts b 0) (keyIndKindCounts b 1 - keyIndKindCounts b 1) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
    simp only [Nat.sub_self]; exact le_trans (Nat.le_add_right _ _) (by omega)
  have hin := inOK_of_le_nIO hs.1.1 hs.2.2.1 (cIn.encode x) hxLen
  have hboth := natInit_phaseOKG_and_touched_at (I := kiSdJ w hw0) (B := canonSpace S b b.q_ro (keyIndNIO n))
    hw0 RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
    (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.init)
    (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
      (keyIndKindCounts b 0 - keyIndKindCounts b 0) (keyIndKindCounts b 1 - keyIndKindCounts b 1))
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) 1000000000 (35 * Rd.init.cost + 1000000000)
    (70 * (keyIndNIO n + 1) + 30000) 10000
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tInit
    (pqCanonHm_add_ts_le S b (by unfold pqCanonTSMax; omega))
    lay hlayW hlayNo (unitSer w []) (unitSer_t w []) Rd.init hGen le_rfl (nativeWire ()).decodeOut
    (pqCanonHm_keyInd_natWidthAt hs (by unfold pqCanonTSMax; omega)) hLayOK
    (kiCanonRunHp_init_le w n Rd.init.cost (keyIndKindCounts b 0) sp _ _) hp_sub
    (cIn.encode x) hin hEncEq hLayOKx
    (valFitsW_of_noNatList sEnc lay hlayNoNat x (by rw [← hEncEq]; exact hin.1)) hND
    (fun _ => by simp [unitSer, Computational.Proofs.WordRAM.Native.PqQuerySer.flatSer,
      Computational.Proofs.WordRAM.Native.SerI.nserUnit])
    (fun _ => by simp only [unitSer_bits, nativeWire_unit_decodeOut])
    (Nat.add_le_add_left hExact (35 * Rd.init.cost))
    (by rw [compileRedB_tInit, hRcPre, hRcX, hRcSuf]; rfl) hFits
  exact phaseOKG_and_touched_congr hPhaseEq.symm
    (fun p _ hv => ⟨(hAIn p.1).trans hv.1, le_rfl, le_rfl, hv.2⟩) hboth

private theorem kiT_fin_bits_both_gen {inTy outTy : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) inTy .unit .bool outTy}
    {rc : RedCode} {sp : ArmSplitNums} {xF tDF tSF : ℕ}
    {ser : Computational.Proofs.WordRAM.Native.SerI.NSerI w sEnc regLen outTy []}
    (hSerT : Computational.Proofs.WordRAM.Compile.Touched.Native.NSerIT ser)
    (hGen : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT (I := kiSdJ w hw0)
      (wireAnsPred (I := kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap))
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compileComp w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish)
      (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish)
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish)
      (fun ρ => 35 * Rd.finish.cost + exactX (I := kiSdJ w hw0)
        (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish ρ) Rd.finish)
    (hLayOK : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish))
    (hTS : tSF ≤ pqCanonTSMax (keyIndNIO n)) (rem : Fin 2 → ℕ)
    (hHm : kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) +
        (tDF + (35 * Rd.finish.cost + xF)) ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n)
    (hRcPre : rc.fin.tPre = tDF + 5) (hRcX : rc.fin.xMax = xF) (hRcSuf : rc.fin.tSuf = 3 + (2 + 2 * tSF))
    (hPhaseEq : compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.fin Rd.finish =
      compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (natFinishPC hw0 (kiGdhFB w n) (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish)
          xF (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish)
          tDF tSF boolLay (layW_bool w) ser 3) Rd.finish)
    (OutP : outTy.denote → Prop) (s : Rd.σ.denote) (c₀ : Bool)
    (hOutP : ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval Rd.finish (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool])), OutP v)
    (hSerTime : ∀ o, OutP o → 5 + ser.time o + 5 ≤ tSF)
    (hTD : ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ tDF)
    (hExact : exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w)
      (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool]) ≤ xF)
    (hFits : compFitsW (I := kiSdJ w hw0) w sEnc (keyIndNativeSigDdhAns keyIndAnsCap) Rd.finish
      (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool]))
    (snap : RAMSnapshot numRegs)
    (hNInv : NatInvAt w sEnc (kiGdhHB w n)
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro (keyIndNIO n) n) Rd.σ snap s)
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).finishP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tFin
      snap (BitCodec.encode c₀) Rd.finish (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool])
      (fun p o => p.1 = ser.bits o) B := by
  have hin : InOK w (kiGdhHB w n) (BitCodec.encode c₀) :=
    inOK_of_le_nIO hs.1.1 hs.2.2.1 _ (by rw [encode_bool_len]; have := two_pow_18_le_keyIndNIO n; omega)
  have hboth := natFin_phaseOKG_bits_and_touched_at (J := kiSdJ w hw0)
    (cDom := (kiSdWS w hw0).domCodec) (cPair := (kiSdWS w hw0).pairCodec) (B := B)
    hw0 (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
    (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.finish) _
    (pqCanonHm S b b.q_ro (keyIndNIO n) n) xF (35 * Rd.finish.cost + xF) tDF tSF
    (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tFin
    ((pqCanonHm_add_ts_le S b hTS).trans hB) boolLay (layW_bool w) rfl ser hSerT Rd.finish hGen le_rfl
    OutP hOutP (pqCanonHm_keyInd_natWidthAt hs hTS) hLayOK hHm hSerTime snap htch0 hNInv
    (BitCodec.encode c₀) hin (bool_layEnc c₀).symm (bool_layOK c₀)
    (valFitsW_of_noNatList sEnc boolLay rfl c₀ (by rw [bool_layEnc]; exact hin.1))
    hTD (Nat.add_le_add_left hExact (35 * Rd.finish.cost))
    (by rw [compileRedB_tFin, hRcPre, hRcX, hRcSuf]; rfl) hFits
  exact phaseOKG_and_touched_congr hPhaseEq.symm (fun _ _ h => h) hboth

private theorem kiT_step_bits_both_gen {inTy outTy : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) inTy .unit .bool outTy}
    {rc : RedCode} {sp : ArmSplitNums} {xS xF : ℕ} {ks : List ℕ}
    (hGen : Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.GenOKCFHT (I := kiSdJ w hw0)
      (wireAnsPred (I := kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap))
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap)
      (compileComp w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (fun ρ => 35 * costAtS Rd.handle ρ + exactX (I := kiSdJ w hw0)
        (kiNRAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle ρ) Rd.handle)
    (hLayOK : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle))
    (hHm : ∀ m0 m1, m0 ≤ keyIndKindCounts b 0 → m1 ≤ keyIndKindCounts b 1 →
      kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp m0 m1 +
        ((70 * (keyIndNIO n + 1) + 30000) + (35 * Rd.finish.cost + xF)) ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n)
    (hPhaseEq : ∀ tS, compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle =
      compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
        (natHandlePC hw0 (kiGdhFB w n) (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
          xS (compLen (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
          (70 * (n + 1) + 30000) tS (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndRSer w []) 3) Rd.handle)
    (hStepPre : rc.step.tPre = (70 * (n + 1) + 30000) + 5)
    (hStepX : rc.step.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hStepSuf : rc.step.tSuf = 7 + (2 + 2 * (26 * (n + 1) + 120000000)))
    (hKsEq : ks = pqCanonKindList 8120 (keyIndKindCounts b 0) n 280 100 240050000 sp)
    (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs) (s : Rd.σ.denote) (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : (keyIndGame S).kind t = kk.val) (hrem : 0 < rem kk) (hq : ((keyIndGame S).encQ t).length ≤ n)
    (hr0 : rem 0 ≤ keyIndKindCounts b 0) (hr1 : rem 1 ≤ keyIndKindCounts b 1)
    (hNInv : NatInvAt w sEnc (kiGdhHB w n)
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (pqCanonHm S b b.q_ro (keyIndNIO n) n) Rd.σ snap s)
    (hFits : compFitsW (I := kiSdJ w hw0) w sEnc (keyIndNativeSigDdhAns keyIndAnsCap) Rd.handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))
    (hUnif : exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0) Rd.handle
      (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ 4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (hBody0 : kk = 0 → 35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0) Rd.handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * sp.cOn + (4000000000 * (keyIndKindCounts b 0 + 1) + 150 * (n + 1)))
    (hBody1 : kk = 1 → 35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
      exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w) (kiGdhEC w hw0) Rd.handle
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤
      8120 * sp.cOff + (400000000 + 20 * (n + 1)))
    (hResp : ∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
      (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      NoDhSecretsKeyInd v.1 ∧
      (kk = 0 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 26 * (n + 1) + 120000000) ∧
      (kk = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100000))
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    KiTPhaseAndTouched hw0
      (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
        Function.update rem kk (rem kk - 1) 0 ≤ keyIndKindCounts b 0 ∧
        Function.update rem kk (rem kk - 1) 1 ≤ keyIndKindCounts b 1 ∧
        NatInvAt w sEnc (kiGdhHB w n)
          (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
            (keyIndKindCounts b 0 - Function.update rem kk (rem kk - 1) 0)
            (keyIndKindCounts b 1 - Function.update rem kk (rem kk - 1) 1))
          (pqCanonHm S b b.q_ro (keyIndNIO n) n) Rd.σ p.2 v.2) B := by
  have hcostMax : 35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ 35 * Rd.handle.cost :=
    Nat.mul_le_mul_left 35 (costAtS_le_cost _ _)
  have hin : InOK w (kiGdhHB w n) ((keyIndGame S).encQ t) :=
    inOK_of_le_nIO hs.1.1 hs.2.2.1 _ (hq.trans (keyIndNIO_ge_n n))
  have htD : ndesSlopeTD (keyIndQLay S) w ((keyIndGame S).encQ t).length ≤ 70 * (n + 1) + 30000 :=
    (keyIndQ_ndesSlopeTD_le S t hq).trans (by have := hs.1.2; omega)
  set rem' := Function.update rem kk (rem kk - 1)
  suffices h : ∃ tB tS, tS ≤ pqCanonTSMax (keyIndNIO n) ∧
      rem' 0 ≤ keyIndKindCounts b 0 ∧ rem' 1 ≤ keyIndKindCounts b 1 ∧
      35 * costAtS Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) +
        exactX (I := kiSdJ w hw0) (kiNRAns keyIndAnsCap) (pqEMF w)
          (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) ≤ tB ∧
      (70 * (n + 1) + 30000 + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤
        stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t ∧
      (∀ v ∈ gsupp (kiSdJ w hw0) (keyIndNativeSigDdhAns keyIndAnsCap)
          (wireEval Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ tS) ∧
      kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
          (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1) + ((70 * (n + 1) + 30000) + tB) ≤
        kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
          (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1) by
    obtain ⟨tB, tS, hTS, hr0', hr1', htB, hfuel, hR, hHpStep⟩ := h
    have hboth := natStep_phaseOKG_and_touched_at (I := kiSdJ w hw0) (B := B) hw0 RAMMacros.none sEnc
      (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))
      (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd.handle)
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem 0) (keyIndKindCounts b 1 - rem 1))
      (kiCanonRunHp w (keyIndNIO n) Rd.init.cost 8120 (keyIndKindCounts b 0) n sp
        (keyIndKindCounts b 0 - rem' 0) (keyIndKindCounts b 1 - rem' 1))
      (pqCanonHm S b b.q_ro (keyIndNIO n) n) xS tB (70 * (n + 1) + 30000) tS
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks (keyIndGame S) t)
      ((pqCanonHm_add_ts_le S b hTS).trans hB)
      (keyIndQLay S) (layW_keyIndQ S hs.1.1) (keyIndQLay_noList S)
      (keyIndRSer w []) (keyIndRSer_t w []) Rd.handle hGen le_rfl
      (fun r => BitCodec.encode ((pqKeyIndCodec S).rdec t r)) id
      (fun r => NoDhSecretsKeyInd r ∧ 5 + (keyIndRSer w []).time r + 5 ≤ tS) hR
      (pqCanonHm_keyInd_natWidthAt hs hTS) hLayOK hHpStep
      (le_trans (Nat.le_add_right _ _) (hHm _ _ (Nat.sub_le _ _) (Nat.sub_le _ _)))
      (fun _ hr => hr.2) (fun r hr => keyIndRSer_bits w [] t hr.1)
      snap htch0 hNInv ((keyIndGame S).encQ t) hin (keyIndQ_layEnc S t) (keyIndQ_layOK S t)
      (keyIndQ_valFitsW_of_fits t hin.1) htD htB hfuel hFits
    exact phaseOKG_and_touched_congr (hPhaseEq tS).symm (fun _ _ hv => ⟨hv.1, hr0', hr1', hv.2⟩) hboth
  rw [kiGdhEC_eq_pqECG] at hUnif hBody0 hBody1
  rcases kk with ⟨_ | _ | kk_n, hkk_lt⟩
  · have hkk : (⟨0, hkk_lt⟩ : Fin 2) = 0 := rfl; rw [hkk] at hrem
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by simp only [rem', hkk, Function.update_self]; omega
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by
      simp only [rem', hkk, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact hr1
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = (keyIndKindCounts b 0 - rem 0) + 1 := by
      simp only [rem', hkk, Function.update_self]; omega
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = keyIndKindCounts b 1 - rem 1 := by
      simp only [rem', hkk, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    refine ⟨_, 26 * (n + 1) + 120000000, by have := keyIndNIO_ge_n n; unfold pqCanonTSMax; omega, hr0', hr1',
      le_min (Nat.add_le_add hcostMax hUnif) (hBody0 hkk), ?_, fun v hv => ⟨(hResp v hv).1, (hResp v hv).2.1 hkk⟩,
      by rw [hsub0, hsub1]; exact kiCanonRunHp_step0_le w n Rd.init.cost _ _ _ _ sp (Nat.min_le_right _ _)⟩
    rw [phaseFuel_eq, hStepPre, hStepX, hStepSuf]
    exact kiStepFuel0_le w n (keyIndKindCounts b 0) _ _ sp _ _ _ _ (keyIndGame S) t hkind
      (Nat.min_le_left _ _) (Nat.min_le_right _ _) rfl rfl hKsEq
  · have hkk : (⟨1, hkk_lt⟩ : Fin 2) = 1 := rfl; rw [hkk] at hrem
    have hr0' : rem' 0 ≤ keyIndKindCounts b 0 := by
      simp only [rem', hkk, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]; exact hr0
    have hr1' : rem' 1 ≤ keyIndKindCounts b 1 := by simp only [rem', hkk, Function.update_self]; omega
    have hsub0 : keyIndKindCounts b 0 - rem' 0 = keyIndKindCounts b 0 - rem 0 := by
      simp only [rem', hkk, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : keyIndKindCounts b 1 - rem' 1 = (keyIndKindCounts b 1 - rem 1) + 1 := by
      simp only [rem', hkk, Function.update_self]; omega
    refine ⟨_, 100000, by unfold pqCanonTSMax; omega, hr0', hr1',
      le_min (Nat.add_le_add hcostMax hUnif) (hBody1 hkk), ?_, fun v hv => ⟨(hResp v hv).1, (hResp v hv).2.2 hkk⟩,
      by rw [hsub0, hsub1]; exact kiCanonRunHp_step1_le w n Rd.init.cost _ _ _ _ sp (Nat.min_le_right _ _)⟩
    rw [phaseFuel_eq, hStepPre, hStepX, hStepSuf]
    exact kiStepFuel1_le w n (keyIndKindCounts b 0) _ _ sp _ _ _ _ (keyIndGame S) t hkind
      (Nat.min_le_left _ _) (Nat.min_le_right _ _) rfl rfl hKsEq
  · omega

omit hs in
private theorem kiT_runFacts_gen {inTy outTy : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) inTy .unit .bool outTy}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) inTy.denote Unit Bool outTy.denote}
    {rc : RedCode} {ks : List ℕ}
    (P : Arm1PhaseFacts (J := kiSdJ w hw0) b w n (keyIndNIO n) (keyIndKindCounts b) wire
        (wireBridgeT (kiSdJ w hw0)) 35 sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc ks)
    (hgame : wire.game = keyIndGame S) (hcAIn : wire.cAIn = nativeWire ())
    (hqI : Rd.init.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro)
    (hqF : Rd.finish.queries (I := kiSdJ w hw0) (fun _ => 1) (fun _ => 0) ≤ pqCanonQFix S b b.q_ro)
    (hInitBoth : ∀ x, (wire.cIn.encode x).length ≤ keyIndNIO n →
      KiTPhaseAndTouched hw0
        (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).initP
        (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tInit
        (RAMSnapshot.empty numRegs) (wire.cIn.encode x) Rd.init (.cons x .nil)
        (fun p q => (wire.withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
          P.Inv b.q_total (keyIndKindCounts b) p.2 q.2)
        (canonSpace S b b.q_ro (keyIndNIO n)))
    (hStepBoth : ∀ k rem snap s t kk, wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b b.q_ro (keyIndNIO n)) →
      KiTPhaseAndTouched hw0
        (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
        (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks wire.game t)
        snap (wire.game.encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
        (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          P.Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        (canonSpace S b b.q_ro (keyIndNIO n)))
    (hStepQ : ∀ k rem snap s t kk, wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      ∀ {out : List Bool} {c : RAMCfg numRegs},
        some (out, c) ∈ supportAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget
          (ramRunPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
            (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).handleP
            (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)) →
        c.queries ≤ pqCanonQKind S b b.q_ro kk)
    (outBits : outTy.denote → List Bool)
    (hDecOut : ∀ out v, out = outBits v → wire.cOut.decode out = some (v, []))
    (hFinBoth : ∀ k rem snap s c₀, P.Inv k rem snap s → P.Reach k rem s →
      (∀ a ∈ snap.touched, a < canonSpace S b b.q_ro (keyIndNIO n)) →
      KiTPhaseAndTouched hw0
        (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).finishP
        (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tFin
        snap (wire.cAOut.encode c₀) Rd.finish (.cons s (.cons c₀ .nil))
        (fun p o => p.1 = outBits o) (canonSpace S b b.q_ro (keyIndNIO n))) :
    Arm1RunFacts S P b.q_ro (pqCanonQFix S b b.q_ro) (pqCanonQKind S b b.q_ro)
      (pqCanonQFix S b b.q_ro) pqChalAnsBudget (kiSdWS w hw0).wireIso := by
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  set e := (kiSdWS w hw0).wireIso
  have hSA := shortAnsAt_pqChal_to_keyIndNativeSigDdhAns hw0
  refine ⟨hSA, ?_, ?_, ?_⟩
  · intro x hx o ho out c hoc; subst hoc
    have hboth := hInitBoth x hx
    obtain ⟨_, _, hsome, -, hq, -, -, -⟩ := phaseOKG_where_halts_queries (I := kiSdJ w hw0)
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ _ _ hboth.1 _
      (fun g x _ ⟨a', h1, h2⟩ => h2 ▸ hSA g x a' h1) _
      (mem_supportWhere_iso_of_supportAnsAt (kiSdJ w hw0) (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec e ho)
    cases hsome
    have ht := touched_lt_of_phaseOKG_wireIso e hboth.1 hSA hboth.2 ho
    exact ⟨hq.trans hqI, touched_card_le_of_lt ht le_rfl, ht, (), out, by rw [hcAIn]; rfl⟩
  · intro k rem snap s t kk hkind hrem hq hInv hReach hT o ho out c hoc; subst hoc
    have hboth := hStepBoth k rem snap s t kk hkind hrem hq hInv hReach hT
    have hoW := supportAnsAt_wireIso_sub_ans_of_phaseOKG e w RAMMacros.none sEnc _ _ _ _ _ _ _ _ _ _ hboth.1 hSA ho
    obtain ⟨_, _, hsome, -, _, -, -, hrel⟩ := phaseOKG_where_halts (I := kiSdJ w hw0)
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ _ _ hboth.1 _ (fun _ _ _ h => h) _ hoW
    cases hsome
    have ht := hboth.2 hoW
    refine ⟨hStepQ k rem snap s t kk hkind hrem hq hInv hReach ho, touched_card_le_of_lt ht le_rfl, ht, ?_⟩
    rw [hgame]; exact enc_decR_eq_of_eq_encode S t out _ hrel.1
  · intro k rem snap s c₀ _ hInv hReach hT o ho out c hoc; subst hoc
    have hboth := hFinBoth k rem snap s c₀ hInv hReach hT
    obtain ⟨_, _, hsome, -, hq, v, -, -, hrel⟩ := phaseOKG_where_halts_queries (I := kiSdJ w hw0)
      w RAMMacros.none sEnc (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ _ _ hboth.1 _
      (fun g x _ ⟨a', h1, h2⟩ => h2 ▸ hSA g x a' h1) _
      (mem_supportWhere_iso_of_supportAnsAt (kiSdJ w hw0) (kiSdWS w hw0).domCodec (kiSdWS w hw0).pairCodec e ho)
    cases hsome
    have ht := touched_lt_of_phaseOKG_wireIso e hboth.1 hSA hboth.2 ho
    exact ⟨hq.trans hqF, touched_card_le_of_lt ht le_rfl, ht, v, [], hDecOut out v hrel⟩

omit hs in
private theorem kiT_honestFacts_gen {inTy outTy : Ty pqAtomicSig}
    {Rd : CostedReduction pqAtomicOps (kiSdJ w hw0) (keyIndSpec S) (pqKeyIndCodec S) inTy .unit .bool outTy}
    {wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (SignalPqxdh.PrimBaseSpec + sigAndDdhSpec) inTy.denote Unit Bool outTy.denote}
    {rc : RedCode} {ks : List ℕ} {InHon : inTy.denote → Prop}
    (P : Arm1PhaseFacts (J := kiSdJ w hw0) b w n (keyIndNIO n) (keyIndKindCounts b) wire
        (wireBridgeT (kiSdJ w hw0)) 35 sEnc (keyIndNativeSigDdhAns keyIndAnsCap) (pqEMF w)
        (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc ks)
    (hgame : wire.game = keyIndGame S)
    (hInFit : ∀ x, InHon x → (wire.cIn.encode x).length ≤ keyIndNIO n)
    (hStepBoth : ∀ k rem snap s t kk, wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      KiTPhaseAndTouched hw0
        (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
        (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks wire.game t)
        snap (wire.game.encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
        (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
          P.Inv k (Function.update rem kk (rem kk - 1)) p.2 v.2)
        (max (canonSpace S b b.q_ro (keyIndNIO n)) (snap.touched.sup id + 1)))
    (hHonLen : ∀ k rem snap s t kk, wire.game.kind t = kk.val → 0 < rem kk →
      (wire.game.encQ t).length ≤ n → P.Inv (k + 1) rem snap s → P.Reach (k + 1) rem s →
      ∀ p ∈ supportHonest SigDdhAnsHonest
        (evalRAMPhase (spec := primSpec + sigAndDdhSpec) w RAMMacros.none
          (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).handleP
          (stepFuel w (phaseFuel 35 rc.step Rd.handle) ks wire.game t) snap (wire.game.encQ t)),
        p.1.length ≤ n) :
    Arm1HonestFacts P InHon SigDdhAnsHonest (kiSdWS w hw0).wireIso := by
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  set e := (kiSdWS w hw0).wireIso
  have hHA := sigDdhAnsHonest_to_keyIndNativeSigDdhAns hw0
  refine ⟨hInFit, hHA, fun k rem snap s t kk hkind hrem hq hInv hReach p hp => ⟨?_, hHonLen k rem snap s t kk hkind hrem hq hInv hReach p hp⟩⟩
  have hboth := hStepBoth k rem snap s t kk hkind hrem hq hInv hReach
  exact evalRAMPhase_honest_of_phaseOKG_iso e w RAMMacros.none sEnc
    (keyIndNativeSigDdhAns keyIndAnsCap) _ _ _ _ _ _ id _ hboth.1 SigDdhAnsHonest hHA
    (fun out _ => out = BitCodec.encode (wire.game.decR t out))
    (fun out _ _ _ hR => by rw [hgame]; exact enc_decR_eq_of_eq_encode S t out _ hR.1) p hp

end SharedKiTAssembly

/-! ### Assembling `KiTSigPhaseFacts`, `Arm1RunFacts`, and `Arm1HonestFacts` (`#11` & `#1`) -/

public section SigAssembly

variable {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedSide S b w n)

private theorem kiTSig_init_both (H : KiTSigSimHooks S b hs) (pk : Bytes)
    (hpk : ((sigWire (keyIndGame S)).cIn.encode pk).length ≤ keyIndNIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTSigR S b w hw0
    let rc := canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).initP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tInit
      (RAMSnapshot.empty numRegs) ((sigWire (keyIndGame S)).cIn.encode pk) Rd.init (.cons pk .nil : Env [PB 32])
      (fun p q => ((sigWire (keyIndGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
        kiTSigInv S b w n hw0 b.q_total (keyIndKindCounts b) p.2 q.2)
      (canonSpace S b b.q_ro (keyIndNIO n)) := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hHm := canonKiTSig_hp_le_hm S b (n := n) hw0 hq192 (Nat.zero_le _) (Nat.zero_le _)
  exact kiT_init_both_gen hs hw0 (Rd := canonKiTSigR S b w hw0) (cIn := (sigWire (keyIndGame S)).cIn)
    (rc := canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))
    (sp := (canonKeyIndSplitNums S b).sig) (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF)
    (lay := pbPqLay 32) (layW_pb (by have := hs.1.1; omega) 32) rfl rfl
    ((canonKiTSig_redGenOK1HT S b hs.1.1 hs.1.2).init
      (canonKiTSigR_compXB_init S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTSig_layoutOK_init S b hs.1.1 n)
    (by rw [kiCanonRunHp_add_fin_eq]; exact hHm)
    (canonKiTSigNatRCG_init_tPre S b hs.1.1 n _) (canonKiTSigNatRCG_init_xMax S b hs.1.1 n _)
    (canonKiTSigNatRCG_init_tSuf S b hs.1.1 n _)
    (natInitPC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl).symm
    pk hpk (pbPq_layEnc 32 pk).symm (pbPq_layOK 32 pk) (pbPqLay32_ndesSlopeTD_le hs.1.2 _ hpk)
    (kiTSig_exactX_init_nIO_le S b hs.1.1 hs.2.2.1 hpk)
    (canonKiTSig_fitsInit_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) pk (H.fitsInitRaw pk hpk))
    ((sigWire (keyIndGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut (fun _ => rfl)

private theorem kiTSig_fin_bits_both (H : KiTSigSimHooks S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTSigR S b w (by have := hs.1.1; omega)).σ.denote) (c₀ : Bool)
    (hInv : kiTSigInv S b w n (by have := hs.1.1; omega) k rem snap s) (hSt : H.StateInv k rem s)
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTSigR S b w hw0
    let rc := canonKiTSigNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).finishP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tFin
      snap ((sigWire (keyIndGame S)).cAOut.encode c₀) Rd.finish (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool])
      (fun p o => p.1 = (pbPairSer w 1569 64 []).bits o) B := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hHm := canonKiTSig_hp_le_hm S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2)
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  set F := canonKeyIndHeadlineFuels S b n
  exact kiT_fin_bits_both_gen hs hw0 (Rd := canonKiTSigR S b w hw0)
    (rc := canonKiTSigNatRCG S b hs.1.1 n F) (sp := (canonKeyIndSplitNums S b).sig)
    (xF := F.sigXF) (tDF := F.sigTDF) (tSF := F.sigTSF)
    (ser := pbPairSer w 1569 64 []) (pbPairSer_t w 1569 64 [])
    ((canonKiTSig_redGenOK1HT S b hs.1.1 hs.1.2).finish
      (canonKiTSigR_compXB_finish S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTSig_layoutOK_fin S b hs.1.1 n)
    (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega) rem
    (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; rwa [kiCanonRunHp_add_fin_eq])
    (canonKiTSigNatRCG_fin_tPre S b hs.1.1 n F) (canonKiTSigNatRCG_fin_xMax S b hs.1.1 n F)
    (canonKiTSigNatRCG_fin_tSuf S b hs.1.1 n F)
    (natFinishPC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).symm
    SigOutShort s c₀
    (fun _ hv => canonKiTSigR_finish_hPG_of_forgeryShort S b hw0 (keyIndNativeSigDdhAns keyIndAnsCap) s c₀
      (H.fgShort k rem s hSt) hv)
    (fun o ho => by
      have hlen : (BitCodec.encode o).length ≤ keyIndNIO n := by
        rw [encode_prod_len, bytes_encode_length, bytes_encode_length]
        have h1 := ho.1; have h2 := ho.2; have := two_pow_18_le_keyIndNIO n; omega
      have hpb := pbPairSer_tS_100_40M_le w (keyIndNIO n) 1569 64 o (hlen.trans (Nat.le_add_right _ _))
      exact hpb.1.trans hpb.2)
    (by show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
        rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le hs.1.2)
    ((kiGdhEC_eq_pqECG w hw0 ▸ kiTSig_exactX_finish_le S b w hs.1.1 keyIndAnsCap _).trans
      (kiSigFinishSum_le_cap.trans (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; exact Nat.le_add_right _ _)))
    (canonKiTSig_fitsFin_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) s c₀ (H.fitsFinRaw k rem s c₀ hSt))
    snap hNInv hB htch0

private theorem kiTSig_step_bits_both (H : KiTSigSimHooks S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTSigR S b w (by have := hs.1.1; omega)).σ.denote) (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : ((sigWire (keyIndGame S)).game.kind t) = kk.val)
    (hrem : 0 < rem kk) (hq : ((sigWire (keyIndGame S)).game.encQ t).length ≤ n)
    (hInv : kiTSigInv S b w n (by have := hs.1.1; omega) (k + 1) rem snap s) (hSt : H.StateInv (k + 1) rem s)
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTSigR S b w hw0
    let F := canonKeyIndHeadlineFuels S b n
    let rc := canonKiTSigNatRCG S b hs.1.1 n F
    KiTPhaseAndTouched hw0
      (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) F.sigKs (sigWire (keyIndGame S)).game t)
      snap ((sigWire (keyIndGame S)).game.encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
        kiTSigInv S b w n hw0 k (Function.update rem kk (rem kk - 1)) p.2 v.2) B := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  set F := canonKeyIndHeadlineFuels S b n
  exact kiT_step_bits_both_gen hs hw0 (Rd := canonKiTSigR S b w hw0)
    (rc := canonKiTSigNatRCG S b hs.1.1 n F) (sp := (canonKeyIndSplitNums S b).sig)
    (xS := F.sigXS) (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF) (ks := F.sigKs)
    ((canonKiTSig_redGenOK1HT S b hs.1.1 hs.1.2).handleAt
      (canonKiTSigR_compXB_handle S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTSig_layoutOK_step S b hs.1.1 n)
    (fun m0 m1 hm0 hm1 => by rw [kiCanonRunHp_add_fin_eq]; exact canonKiTSig_hp_le_hm S b (n := n) hw0 hq192 hm0 hm1)
    (fun _ => (natHandlePC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).symm)
    (canonKiTSigNatRCG_step_tPre S b hs.1.1 n F) (canonKiTSigNatRCG_step_xMax S b hs.1.1 n F)
    (canonKiTSigNatRCG_step_tSuf S b hs.1.1 n F) rfl
    rem snap s t kk hkind hrem hq hr0 hr1 hNInv
    (canonKiTSig_fitsStep_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) s t
      (H.pkShort (k + 1) rem s hSt) (keyIndQBundleLen_2pow18_of_encQ_le hs.2.2.1 hq)
      (H.fitsStepRaw k rem s t kk hkind hrem hq hSt))
    (H.xStepUnif k rem s t kk hkind hrem hq hSt)
    (fun h0 => by subst h0; exact H.bodyStepKind0 k rem s t hkind hrem hq hSt)
    (fun h1 => by subst h1; exact H.bodyStepKind1 k rem s t hkind hrem hq hSt)
    (fun v hv => H.respStep k rem s t kk hkind hrem hq hSt v hv) hB htch0

noncomputable def kiTSig_phaseFacts_of_simHooks (H : KiTSigSimHooks S b hs) :
    KiTSigPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap) :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  { Inv := kiTSigInv S b w n hw0
    Reach := H.StateInv
    init := fun pk hpk => And.left (kiTSig_init_both hs H pk hpk)
    reachInit := fun pk hpk => gsupp_reSampR_init_kiSdJ_hw
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (keyIndNativeSigDdhAns keyIndAnsCap) pk (fun v => H.StateInv b.q_total (keyIndKindCounts b) v.2)
      (H.stateInit pk hpk)
    step := fun k rem snap s t kk hkind hrem hq hInv hSt =>
      phaseOKG_mono_rel (And.left (kiTSig_step_bits_both hs H k rem snap s t kk hkind hrem hq hInv hSt
        (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)))
        (fun _ _ ⟨he, hi⟩ => ⟨by rw [he]; exact keyIndGame_decR_encode S t _, hi⟩)
    reachStep := fun k rem s t kk hkind hrem hq hSt => gsupp_reSampR_handle_kiSdJ_hw
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (keyIndNativeSigDdhAns keyIndAnsCap) s ((pqKeyIndCodec S).qenc t)
      (fun v => H.StateInv k (Function.update rem kk (rem kk - 1)) v.2) (H.stateStep k rem s t kk hkind hrem hq hSt)
    fin := fun k rem snap s c₀ _ hInv hSt =>
      phaseOKG_mono_rel (And.left (kiTSig_fin_bits_both hs H k rem snap s c₀ hInv hSt
        (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)))
        (fun _ o he => by rw [he, pbPairSer_bits]; exact nativeWire_bytesPair_decodeOut _ _) }

theorem kiTSig_kernelSim1_of_simHooks (H : KiTSigSimHooks S b hs)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (pk : Bytes) (hpk : SigInHonest pk) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig w b.q_total A.1.run pk := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact kiT_kernelSim1_of_phaseFacts hs (by have := hs.1.1; omega)
    (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
    (sigWire (keyIndGame S)) rfl rfl
    (kiTSig_phaseFacts_of_simHooks hs H) A hFit pk (sigIn_fit (keyIndGame S) n pk hpk)

noncomputable def kiTSig_phaseLeaves_of_hooks (H : KiTSigDynHooks S b hs) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  let hSp := (canonKeyIndSplitOK S b).sig
  let hq := canonKiT_init_fin_queries_le S b hw0 _ _ hSp.fix_le hSp.split_le (sigH_totalCost_le_RAM S b)
  keyIndTSigPhaseLeaves S b hs.1.1 n (kiTSig_phaseFacts_of_simHooks hs H.toKiTSigSimHooks)
    (kiT_runFacts_gen hw0 (kiTSig_phaseFacts_of_simHooks hs H.toKiTSigSimHooks) rfl rfl hq.1 hq.2
      (fun pk hpk => kiTSig_init_both hs H.toKiTSigSimHooks pk hpk)
      (fun k rem snap s t kk hkind hrem hq' hInv hSt hT =>
        kiTSig_step_bits_both hs H.toKiTSigSimHooks k rem snap s t kk hkind hrem hq' hInv hSt le_rfl hT)
      (fun k rem snap s t kk hkind hrem hq' hInv hSt => H.stepQueries k rem snap s t kk hkind hrem hq' hInv hSt)
      (pbPairSer w 1569 64 []).bits (decode_cOut_pbPair S w)
      (fun k rem snap s c₀ hInv hSt hT => kiTSig_fin_bits_both hs H.toKiTSigSimHooks k rem snap s c₀ hInv hSt le_rfl hT))

noncomputable def kiTSig_honestLeaves_of_hooks (H : KiTSigDynHooks S b hs) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) SigInHonest SigDdhAnsHonest
      (sigWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).sig :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  keyIndTSigHonestLeaves S b hs.1.1 n (kiTSig_phaseFacts_of_simHooks hs H.toKiTSigSimHooks)
    (kiT_honestFacts_gen hw0 (kiTSig_phaseFacts_of_simHooks hs H.toKiTSigSimHooks) rfl
      (sigIn_fit (keyIndGame S) n)
      (fun k rem snap s t kk hkind hrem hq hInv hSt =>
        kiTSig_step_bits_both hs H.toKiTSigSimHooks k rem snap s t kk hkind hrem hq hInv hSt
          (Nat.le_max_left _ _) (snap_touched_lt_max _ snap))
      (fun k rem snap s t kk hkind hrem hq hInv hSt => H.honRespLen k rem snap s t kk hkind hrem hq hInv hSt))

end SigAssembly

/-! ### Assembling `KiTGdhPhaseFacts`, `Arm1RunFacts`, and `Arm1HonestFacts` (`#12` & `#2`) -/

public section GdhAssembly

variable {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedSide S b w n)

private theorem kiTGdh_init_both (H : KiTGdhSimHooks S b hs) (uv : Bytes × Bytes)
    (huv : ((gdhWire (keyIndGame S)).cIn.encode uv).length ≤ keyIndNIO n) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTGdhR S b w hw0
    let rc := canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).initP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tInit
      (RAMSnapshot.empty numRegs) ((gdhWire (keyIndGame S)).cIn.encode uv) Rd.init
      (.cons uv .nil : Env [.prod (PB 32) (PB 32)])
      (fun p q => ((gdhWire (keyIndGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut p.1 = q.1 ∧
        kiTGdhInv S b w n hw0 b.q_total (keyIndKindCounts b) p.2 q.2)
      (canonSpace S b b.q_ro (keyIndNIO n)) := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  have hHm := canonKiTGdh_hp_le_hm S b (n := n) hw0 hq192 (Nat.zero_le _) (Nat.zero_le _)
  exact kiT_init_both_gen hs hw0 (Rd := canonKiTGdhR S b w hw0) (cIn := (gdhWire (keyIndGame S)).cIn)
    (rc := canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n))
    (sp := (canonKeyIndSplitNums S b).gdh) (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF)
    (lay := pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl rfl
    ((canonKiTGdh_redGenOK1HT S b hs.1.1 hs.1.2).init
      (canonKiTGdhR_compXB_init S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTGdh_layoutOK_init S b hs.1.1 n)
    (by rw [kiCanonRunHp_add_fin_eq]; exact hHm)
    (canonKiTGdhNatRCG_init_tPre S b hs.1.1 n _) (canonKiTGdhNatRCG_init_xMax S b hs.1.1 n _)
    (canonKiTGdhNatRCG_init_tSuf S b hs.1.1 n _)
    (natInitPC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl).symm
    uv huv (pbPair_layEnc 32 32 uv).symm (pbPair_layOK 32 32 uv) (pbPairLay32_ndesSlopeTD_le hs.1.2 _ huv)
    (kiTGdh_exactX_init_nIO_le S b hs.1.1 hs.2.2.1 huv)
    (canonKiTGdh_fitsInit_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) uv (H.fitsInitRaw uv huv))
    ((gdhWire (keyIndGame S)).withBridge (wireBridgeT (kiSdJ w hw0))).cAIn.decodeOut (fun _ => rfl)

private theorem kiTGdh_fin_bits_both (H : KiTGdhSimHooks S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTGdhR S b w (by have := hs.1.1; omega)).σ.denote) (c₀ : Bool)
    (hInv : kiTGdhInv S b w n (by have := hs.1.1; omega) k rem snap s)
    (hSt : H.StateInv k rem s)
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTGdhR S b w hw0
    let rc := canonKiTGdhNatRCG S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)
    KiTPhaseAndTouched hw0
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).finishP
      (compileRedB 35 w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) Rd rc).tFin
      snap ((gdhWire (keyIndGame S)).cAOut.encode c₀) Rd.finish (.cons s (.cons c₀ .nil) : Env [Rd.σ, .bool])
      (fun p o => p.1 = (pbSer w 32 []).bits o) B := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hHm := canonKiTGdh_hp_le_hm S b (n := n) hw0 (q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2)
    (Nat.sub_le (keyIndKindCounts b 0) (rem 0)) (Nat.sub_le (keyIndKindCounts b 1) (rem 1))
  set F := canonKeyIndHeadlineFuels S b n
  exact kiT_fin_bits_both_gen hs hw0 (Rd := canonKiTGdhR S b w hw0)
    (rc := canonKiTGdhNatRCG S b hs.1.1 n F) (sp := (canonKeyIndSplitNums S b).gdh)
    (xF := F.gdhXF) (tDF := F.gdhTDF) (tSF := F.gdhTSF)
    (ser := pbSer w 32 []) (pbSer_t w 32 [])
    ((canonKiTGdh_redGenOK1HT S b hs.1.1 hs.1.2).finish
      (canonKiTGdhR_compXB_finish S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTGdh_layoutOK_fin S b hs.1.1 n)
    (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels, pqCanonTSMax]; omega) rem
    (by dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; rwa [kiCanonRunHp_add_fin_eq])
    (canonKiTGdhNatRCG_fin_tPre S b hs.1.1 n F) (canonKiTGdhNatRCG_fin_xMax S b hs.1.1 n F)
    (canonKiTGdhNatRCG_fin_tSuf S b hs.1.1 n F)
    (natFinishPC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).symm
    GdhOutShort s c₀ (canonKiTGdhR_finish_hPG S b hw0 (keyIndNativeSigDdhAns keyIndAnsCap) s c₀)
    (fun o ho => by
      have ht := pbSer_time_le w 32 o; have hl := bytes_encode_length o
      have h32 : o.length ≤ 32 := ho
      dsimp only [F, canonKeyIndHeadlineFuels, canonKeyIndNatFuels]; omega)
    (by show ndesSlopeTD boolLay w (BitCodec.encode c₀).length ≤ _
        rw [encode_bool_len]; exact boolLay_ndesSlopeTD_le hs.1.2)
    (kiGdhEC_eq_pqECG w hw0 ▸ canonKiTGdhR_finish_exactX_le hs.1.1 hs.1.2 S b s c₀ (H.finShort k rem s hSt))
    (canonKiTGdh_fitsFin_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) s c₀
      (H.fitsFinRaw k rem s c₀ hSt))
    snap hNInv hB htch0

private theorem kiTGdh_step_bits_both (H : KiTGdhSimHooks S b hs)
    (k : ℕ) (rem : Fin 2 → ℕ) (snap : RAMSnapshot numRegs)
    (s : (canonKiTGdhR S b w (by have := hs.1.1; omega)).σ.denote) (t : KeyIndQuery S) (kk : Fin 2)
    (hkind : ((gdhWire (keyIndGame S)).game.kind t) = kk.val)
    (hrem : 0 < rem kk) (hq : ((gdhWire (keyIndGame S)).game.encQ t).length ≤ n)
    (hInv : kiTGdhInv S b w n (by have := hs.1.1; omega) (k + 1) rem snap s)
    (hSt : H.StateInv (k + 1) rem s)
    {B : ℕ} (hB : canonSpace S b b.q_ro (keyIndNIO n) ≤ B) (htch0 : ∀ a ∈ snap.touched, a < B) :
    let hw0 : 0 < w := by have := hs.1.1; omega
    let Rd := canonKiTGdhR S b w hw0
    let F := canonKeyIndHeadlineFuels S b n
    let rc := canonKiTGdhNatRCG S b hs.1.1 n F
    KiTPhaseAndTouched hw0
      (compilePhase w (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15)) rc.step Rd.handle)
      (stepFuel w (phaseFuel 35 rc.step Rd.handle) F.gdhKs (gdhWire (keyIndGame S)).game t)
      snap ((gdhWire (keyIndGame S)).game.encQ t) Rd.handle (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
      (fun p v => p.1 = BitCodec.encode ((pqKeyIndCodec S).rdec t v.1) ∧
        kiTGdhInv S b w n hw0 k (Function.update rem kk (rem kk - 1)) p.2 v.2) B := by
  have hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec; letI := (kiSdWS w hw0).pairCodec
  obtain ⟨hr0, hr1, hNInv⟩ := hInv
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hs.1 hs.2.2.2.2
  set F := canonKeyIndHeadlineFuels S b n
  exact kiT_step_bits_both_gen hs hw0 (Rd := canonKiTGdhR S b w hw0)
    (rc := canonKiTGdhNatRCG S b hs.1.1 n F) (sp := (canonKeyIndSplitNums S b).gdh)
    (xS := F.gdhXS) (xF := (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF) (ks := F.gdhKs)
    ((canonKiTGdh_redGenOK1HT S b hs.1.1 hs.1.2).handleAt
      (canonKiTGdhR_compXB_handle S b w hw0 keyIndAnsCap (pqEMF w) (pqECNatAuthSigDdhG w hw0 (2 ^ 15))))
    (kiGdhEC_eq_pqECG w hw0 ▸ kiTGdh_layoutOK_step S b hs.1.1 n)
    (fun m0 m1 hm0 hm1 => by rw [kiCanonRunHp_add_fin_eq]; exact canonKiTGdh_hp_le_hm S b (n := n) hw0 hq192 hm0 hm1)
    (fun _ => (natHandlePC_compilePhase_eq hw0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl).symm)
    (canonKiTGdhNatRCG_step_tPre S b hs.1.1 n F) (canonKiTGdhNatRCG_step_xMax S b hs.1.1 n F)
    (canonKiTGdhNatRCG_step_tSuf S b hs.1.1 n F) rfl
    rem snap s t kk hkind hrem hq hr0 hr1 hNInv
    (canonKiTGdh_fitsStep_of_short S b hw0 (fits_of_ge64_keyIndAnsCap hs.1.1)
      (widenRoom_of_ge64_keyIndAnsCap_div9 hs.1.1) (widenRoom_of_ge64_2pow18 hs.1.1) s t
      ((H.finShort (k + 1) rem s hSt).1.2.1.trans (by decide : 32 ≤ kiArgLenPre))
      (keyIndQBundleLen_2pow18_of_encQ_le hs.2.2.1 hq)
      (H.fitsStepRaw k rem s t kk hkind hrem hq hSt))
    (H.xStepUnif k rem s t kk hkind hrem hq hSt)
    (fun h0 => by subst h0; exact H.bodyStepKind0 k rem s t hkind hrem hq hSt)
    (fun h1 => by subst h1; exact H.bodyStepKind1 k rem s t hkind hrem hq hSt)
    (fun v hv => H.respStep k rem s t kk hkind hrem hq hSt v hv) hB htch0

noncomputable def kiTGdh_phaseFacts_of_simHooks (H : KiTGdhSimHooks S b hs) :
    KiTGdhPhaseFacts S b hs.1.1 n sEnc (keyIndNativeSigDdhAns keyIndAnsCap) :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  letI := (kiSdWS w hw0).domCodec
  letI := (kiSdWS w hw0).pairCodec
  { Inv := kiTGdhInv S b w n hw0
    Reach := H.StateInv
    init := fun uv huv => And.left (kiTGdh_init_both hs H uv huv)
    reachInit := fun uv huv v hv =>
      gsupp_reSampR_init_kiSdJ_hw
        (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (keyIndNativeSigDdhAns keyIndAnsCap) uv
        (fun v => H.StateInv b.q_total (keyIndKindCounts b) v.2) (H.stateInit uv huv) v hv
    step := fun k rem snap s t kk hkind hrem hq hInv hSt =>
      phaseOKG_mono_rel (And.left (kiTGdh_step_bits_both hs H k rem snap s t kk hkind hrem hq hInv hSt
        (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)))
        (fun _ _ ⟨he, hi⟩ => ⟨by rw [he]; exact keyIndGame_decR_encode S t _, hi⟩)
    reachStep := fun k rem s t kk hkind hrem hq hSt v hv =>
      gsupp_reSampR_handle_kiSdJ_hw
        (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
        (keyIndNativeSigDdhAns keyIndAnsCap) s ((pqKeyIndCodec S).qenc t)
        (fun v => H.StateInv k (Function.update rem kk (rem kk - 1)) v.2)
        (H.stateStep k rem s t kk hkind hrem hq hSt) v hv
    fin := fun k rem snap s c₀ _ hInv hSt =>
      phaseOKG_mono_rel (And.left (kiTGdh_fin_bits_both hs H k rem snap s c₀ hInv hSt
        (Nat.le_max_left _ _) (snap_touched_lt_max _ snap)))
        (fun _ o he => by rw [he, pbSer_bits]; exact nativeWire_bytes_decodeOut _ _) }

theorem kiTGdh_kernelSim1_of_simHooks (H : KiTGdhSimHooks S b hs)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run)
    (U V : Bytes) (hUV : GdhInHonest (U, V)) :
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hs.1.1; omega))
      (keyIndNativeSigDdhAns keyIndAnsCap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh w b.q_total A.1.run (U, V) := by
  rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]
  exact kiT_kernelSim1_of_phaseFacts hs (by have := hs.1.1; omega)
    (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
    (gdhWire (keyIndGame S)) rfl rfl
    (kiTGdh_phaseFacts_of_simHooks hs H) A hFit (U, V) (gdhIn_fit (keyIndGame S) n (U, V) hUV)

noncomputable def kiTGdh_phaseLeaves_of_hooks (H : KiTGdhDynHooks S b hs) :
    Arm1PhaseLeaves S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) pqChalAnsBudget
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  let hSp := (canonKeyIndSplitOK S b).gdh
  let hq := canonKiT_init_fin_queries_le S b hw0 _ _ hSp.fix_le hSp.split_le (gdhH_totalCost_le_RAM S b)
  keyIndTGdhPhaseLeaves S b hs.1.1 n (kiTGdh_phaseFacts_of_simHooks hs H.toKiTGdhSimHooks)
    (kiT_runFacts_gen hw0 (kiTGdh_phaseFacts_of_simHooks hs H.toKiTGdhSimHooks) rfl rfl hq.1 hq.2
      (fun uv huv => kiTGdh_init_both hs H.toKiTGdhSimHooks uv huv)
      (fun k rem snap s t kk hkind hrem hq' hInv hReach hT =>
        kiTGdh_step_bits_both hs H.toKiTGdhSimHooks k rem snap s t kk hkind hrem hq' hInv hReach le_rfl hT)
      (fun k rem snap s t kk hkind hrem hq' hInv hReach =>
        H.stepQueries k rem snap s t kk hkind hrem hq' hInv hReach)
      (pbSer w 32 []).bits (decode_cOut_pb32 S w)
      (fun k rem snap s c₀ hInv hReach hT =>
        kiTGdh_fin_bits_both hs H.toKiTGdhSimHooks k rem snap s c₀ hInv hReach le_rfl hT))

noncomputable def kiTGdh_honestLeaves_of_hooks (H : KiTGdhDynHooks S b hs) :
    Arm1HonestLeaves b w n (keyIndKindCounts b) GdhInHonest SigDdhAnsHonest
      (gdhWire (keyIndGame S)) (canonKeyIndHeadlineRedsT S b w n).gdh :=
  let hw0 : 0 < w := by have := hs.1.1; omega
  keyIndTGdhHonestLeaves S b hs.1.1 n (kiTGdh_phaseFacts_of_simHooks hs H.toKiTGdhSimHooks)
    (kiT_honestFacts_gen hw0 (kiTGdh_phaseFacts_of_simHooks hs H.toKiTGdhSimHooks) rfl
      (gdhIn_fit (keyIndGame S) n)
      (fun k rem snap s t kk hkind hrem hq hInv hReach =>
        kiTGdh_step_bits_both hs H.toKiTGdhSimHooks k rem snap s t kk hkind hrem hq hInv hReach
          (Nat.le_max_left _ _) (snap_touched_lt_max _ snap))
      (fun k rem snap s t kk hkind hrem hq hInv hReach =>
        H.honRespLen k rem snap s t kk hkind hrem hq hInv hReach))

end GdhAssembly

/-! ### Top-Level Real-Slot Headline Constructor (`#11`, `#12`, `#13`) -/

theorem keyIndSimHoleHypsT_of_simHooks {S : Setup}
    (hsig : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b → KiTSigSimHooks S b hs)
    (hgdh : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b → KiTGdhSimHooks S b hs)
    (hshcr : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
      ∀ (A : BoundedAdv (KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
      ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
      ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
        KernelSim2 (pqAuthPrimWireSecW tightWidths)
          (pqBaseSampFn w (by have := hs.1.1; omega))
          (keyIndNativePrimAns keyIndAnsCap)
          (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
          (shcrYOK P) (shcrWire (keyIndGame S))
          (canonKeyIndHeadlineReds S b w n).shcr w b.q_total A.1.run (pk, sk)) :
    KeyIndSimHoleHypsT S where
  kernel_sim b w n hs hb A hFit :=
    { sig_kernel := fun pk hpk => kiTSig_kernelSim1_of_simHooks hs (hsig b w n hs hb) A hFit pk hpk
      gdh_kernel := fun U V hUV => kiTGdh_kernelSim1_of_simHooks hs (hgdh b w n hs hb) A hFit U V hUV
      shcr_kernel := fun pk sk hps P hP => by
        rw [canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n]
        exact hshcr b w n hs hb A hFit pk sk hps P hP }

end PreAssembledArms

/-! ## 4. Machine-Checked Regime B (`w = 192`) Witness -/

public section RegimeSatisfiabilityWitnesses

theorem pqCanonWitnessBudgetB_clamped : KeyIndBudgetClamped pqCanonWitnessBudgetB :=
  ⟨by decide, by decide⟩

theorem canonKiSimLeavesT_witness_regimeB_w192_n20_q30 :
    let S := pqCanonWitnessSetup
    let b := pqCanonWitnessBudgetB
    let w := 192
    let n := 2 ^ 20
    UnboundedSide S b w n ∧ KeyIndBudgetClamped b ∧
    canonSpace S b b.q_ro (keyIndNIO n) < 2 ^ w ∧
    NatWidthAt w (pqCanonHm S b b.q_ro (keyIndNIO n) n) (pqCanonTSMax (keyIndNIO n)) ∧
    pqCanon1Hp w (keyIndNIO n) (canonKiTSigR S b w (by decide)).init.cost
      (canonKiTSigR S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000 (canonKeyIndSplitNums S b).sig (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n ∧
    pqCanon1Hp w (keyIndNIO n) (canonKiTGdhR S b w (by decide)).init.cost
      (canonKiTGdhR S b w (by decide)).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF
      8120 (keyIndKindCounts b 0) n 280 100 240050000 (canonKeyIndSplitNums S b).gdh (2 ^ 16) (2 ^ 30) ≤
      pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  dsimp only
  have hKI : UnboundedSide pqCanonWitnessSetup pqCanonWitnessBudgetB 192 (2 ^ 20) := by
    refine ⟨⟨by decide, by decide⟩, by decide, by decide, pqCanonWitnessSetup_fits32, ?_⟩
    unfold RAMWidthOK; decide
  have hq192 : pqCanonWitnessBudgetB.q_total ≤ 2 ^ 192 := by decide
  exact ⟨hKI, pqCanonWitnessBudgetB_clamped,
    canonSpace_keyInd_lt_two_pow_w hKI, pqCanonHm_keyInd_natWidthAt hKI le_rfl,
    canonKiTSig_hp_le_hm pqCanonWitnessSetup pqCanonWitnessBudgetB (w := 192) (n := 2 ^ 20) (by decide) hq192 (by decide) (by decide),
    canonKiTGdh_hp_le_hm pqCanonWitnessSetup pqCanonWitnessBudgetB (w := 192) (n := 2 ^ 20) (by decide) hq192 (by decide) (by decide)⟩

end RegimeSatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSimLeavesT
