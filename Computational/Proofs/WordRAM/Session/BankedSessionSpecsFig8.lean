/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, and sess* budgets appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8XS appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signature
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported signatures
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.CryptoGames.SM.Theorem1
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynSessionSlices
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore
import Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDom
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Unconditional Banked Session `SessAdv1Spec` Closers for `#22` Slice `s3` (`Session/BankedSessionSpecsFig8`)

**Not trusted.** Proves `BankedSessionSpecs.SessAdv1Spec` unconditionally for all **10 / 10**
dynamic `Fig8` reductions (`#40–#49`) of `dynSessionRAMRedsTight`, built over `AutoSessBankedCore`,
`AutoSessBankedStage34`, and `BankedSessionSpecsFig8Core`.

LEAVES: `#22`, `#67` (`TCH-2` Session `s3` `#40–#49`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8G Fig8RAMReds FsG PrngG PtPrfG SessPrimArgs advWire fsQ
  gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum restrictAnsAt stepFuel supportAnsAt)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (BV256 Comp CostedReduction Env Expr FSAEADTag GameCodec Iface Ops SMTag Sig Ty
  atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface extractPtPrfBaseIface fig8CtT fig8SmCodec
  fig8SmIface fsaeadHeaderIface lpubT prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8

open Computational.Proofs.ReductionDsl.MacroLift (dummyRed guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.Bundles (compileSmAtomic fig8RedsInst smPureAuxBundle
  smSampMacro)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InvN)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec SplitQWithin StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  ecEq_clampOKOn_exprOn ramPhaseHaltsStepAt_mono_post)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (clamped_sess_hQOutSem_of_desSer
  desSerOKG_mono_gsupp fsAnsA₀_to_A_clamp noChalInLoops_of_loopQueriesIn
  reSamp_liftFig8_phase_queries_wGame redLoopQueriesIn_isNonChalTag sessAllPrimCap_le_sessOpAnsCap
  sessChalQDomWhere shortAnsAt_opCap_nonChal stageQBufOKWhere_of_sessChalQDomWhere
  transport_transducer_progs unclamped_sess_hQOutSem)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (fsAnsA₀_eq_on_nonChal fsAnsA₀_opCap
  fsClampFn fsClampFn_eq_on_nonChal fsSessQueryCode_opCap_canonClamp isNonChalTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessFig8AnsCap sessFig8AnsCap_pos sessFig8QPred
  sessFsAnsCap sessFsAnsCap_pos sessFsQPred sessPhaseTimeK sessPhaseTimeStd sessQueryMaxCka
  sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core (compileDynFig8Red_progs_eq_xS
  dynFig8_cka_phases_closed dynFig8_f8_phases_closed dynFig8_fs_phases_closed
  dynFig8_prng_phases_closed fig8RMatch_pair_encode_and_len fig8_desSerOKG_3phases
  fig8_wPrimExtra_sum_le)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8ChallSim_redOps
  dynFig8PrivRedB dynFig8PrivRedB_redOps dynFig8RedCKAAuth dynFig8RedCKAAuth_redOps
  dynFig8RedCKAPriv dynFig8RedCKAPriv_redOps dynFig8RedCKAPrivU dynFig8RedCKAPrivU_redOps
  dynFig8RedFSPriv dynFig8RedFSPriv_redOps dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_redOps
  dynFig8RedPRNGAuth dynFig8RedPRNGAuth_redOps dynFig8RedPRNGPriv dynFig8RedPRNGPriv_redOps
  dynFig8SingleRed dynPureAuxBind dynPureAuxInit valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8CompiledReds
  dynFig8Dst dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair dynSinglePair_challSim
  dynSinglePair_privRedB)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (clamped_fig8_redFSAuth_redOps)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileRedB_reSampR fig8ToSessOps
  liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles (dynRedFSAuth_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (RedLoopQueriesIn
  dynFig8ChallSim_re_loopQueriesIn dynFig8PrivRedB_re_loopQueriesIn
  dynFig8RedFSAuth_re_loopQueriesIn dynFig8RedFSPrivCoin_re_loopQueriesIn
  dynFig8RedFSPriv_re_loopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgets (Fig8TransducerCodeCaps
  dynFig8ChallSim_codeCaps dynFig8PrivRedB_codeCaps dynFig8RedCKAAuth_codeCaps
  dynFig8RedCKAPrivU_codeCaps dynFig8RedCKAPriv_codeCaps dynFig8RedFSAuth_codeCaps
  dynFig8RedFSPrivCoin_codeCaps dynFig8RedFSPriv_codeCaps dynFig8RedPRNGAuth_codeCaps
  dynFig8RedPRNGPriv_codeCaps)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (Fig8SyntacticQueryPkg
  dynFig8ChallSim_lifted_phaseLe dynFig8ChallSim_queryPkg dynFig8PrivRedB_lifted_phaseLe
  dynFig8PrivRedB_queryPkg dynFig8RedCKAAuth_lifted_phaseLe dynFig8RedCKAAuth_queryPkg
  dynFig8RedCKAPrivU_lifted_phaseLe dynFig8RedCKAPrivU_queryPkg dynFig8RedCKAPriv_lifted_phaseLe
  dynFig8RedCKAPriv_queryPkg dynFig8RedFSAuth_lifted_phaseLe dynFig8RedFSAuth_queryPkg
  dynFig8RedFSPrivCoin_lifted_phaseLe dynFig8RedFSPrivCoin_queryPkg dynFig8RedFSPriv_lifted_phaseLe
  dynFig8RedFSPriv_queryPkg dynFig8RedPRNGAuth_lifted_phaseLe dynFig8RedPRNGAuth_queryPkg
  dynFig8RedPRNGPriv_lifted_phaseLe dynFig8RedPRNGPriv_queryPkg dynFig8_semanticQOut_clamped
  fig8SrcCap_le_linear fig8XSTight fig8XSTight_le_dynFig8XS q_lt_two_pow_192_of_hq32
  wFig8Game wFig8Prim)
open Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles (dynChallSim_natCodecHolesRB_tight
  dynPrivRedB_natCodecHolesRB_tight dynRedCKAAuth_natCodecHolesRB dynRedCKAPrivU_natCodecHolesRB
  dynRedCKAPriv_natCodecHolesRB dynRedFSPrivCoin_natCodecHolesRB dynRedFSPriv_natCodecHolesRB
  dynRedPRNGAuth_natCodecHolesRB dynRedPRNGPriv_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomCore (dynChallSim_tightExtra
  dynPrivRedB_tightExtra dynRedCKAAuth_tightExtra dynRedCKAPrivU_tightExtra
  dynRedCKAPriv_tightExtra dynRedPRNGAuth_tightExtra dynRedPRNGPriv_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (DynFig8TightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFs (dynRedFSPrivCoin_tightExtra
  dynRedFSPriv_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomFsAuth (dynRedFSAuth_tightExtra)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split
  compileExpr_sessPureExtCode_ok fig8UnliftedOpB fsG_sigma_split prngG_sigma_split
  reSampEC_sessBaseExtCodeC_eq reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps
  sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (PhaseLe fig8SrcCap)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB fig8QC
  fig8XF fig8XI fig8XS fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimFsQinClamp (fig8QinOf_valFitsW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fig8OfQ
  fig8SmWireBij fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fsAnsCap fits_fsCapNat
  fits_outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  cka_chalAns_opCap cka_range_bits_le_2048 fig8ChalAnsA_opCap fig8RedGenOK1_fs_opCap
  fits_sessOpAnsCap fsChalAnsA_opCap fsSessQueryCode_opCap_okOn prngChalAnsA_opCap
  prng_chalAns_opCap prng_range_bits_le_2048 sessAnsPred_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 (shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB nativeRC)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Shared `SessPrimArgs` Shorthands, Predicates, Fuel-Sum, & Syntactic `qGame ≤ q` Bridges -/

section Fig8Helpers

variable {ℓ w n n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt]

private abbrev f8BaseI (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  sessBaseIface ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I

private abbrev f8ReFn (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  sessReSampFn ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0

private abbrev f8JRe (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  reSampI (f8BaseI P I) (f8ReFn P I hw0)

private abbrev f8Red (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) :=
  CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
    (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool

private abbrev f8RRe (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (R : f8Red P I) :=
  reSampR (f8ReFn P I hw0)
    (liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (fig8ToSessOps P.K P.decT R))

private abbrev f8Comp (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (f8BaseI P I)) (R : f8Red P I) (xS : ℕ) :=
  compileDynFig8Red P.C P.K P.Dh P.encPt P.encT P.decT P.lam I w hw0 n q qc R xS

private abbrev F8PhaseCore {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (ansG_out : W.Domain → ℕ) (w : ℕ) {r : ℕ} (p : RAMProgram r) (t : ℕ) (qs : PhaseQSpec)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w p t qs.qTotal (bankSz w)
    (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
    post snap bs ∧
  StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out p t qs snap bs

private abbrev F8PhaseTriple {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut : W.Domain → Prop) (w : ℕ) {r : ℕ}
    (p : RAMProgram r) (t : ℕ) (qs : PhaseQSpec)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w p t qs.qTotal (bankSz w)
    (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
    post snap bs ∧
  RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut)
    p t (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap bs ∧
  StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out p t qs snap bs

private abbrev F8HandlePost (ansIn : (Fig8G Pt ℓ).Domain → ℕ) {r : ℕ}
    (Invx : ℕ → RAMSnapshot r → Prop) (fuel : ℕ)
    (gq : (Fig8G Pt ℓ).Domain) (outBits : List Bool) (snap' : RAMSnapshot r) : Prop :=
  outBits.length ≤ ansIn gq ∧
  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ : Σ q', (Fig8G Pt ℓ).Range q') =
    BitCodec.encode gq ++ outBits ∧ True ∧ Invx fuel snap'

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sessFig8QPred_to_defs {t : (Fig8G Pt ℓ).Domain} (h : sessFig8QPred ℓ n t) :
    Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n t := by rcases t with (((_ | _) | _) | _) | _ <;> exact h

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sessFig8QPred_of_defs {t : (Fig8G Pt ℓ).Domain} (h : Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n t) :
    sessFig8QPred ℓ n t := by rcases t with (((_ | _) | _) | _) | _ <;> exact h

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem sessFsQPred_of_defs {t : (FsG Pt ℓ).Domain} (h : Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n t) :
    sessFsQPred ℓ n t := by rcases t with ((((_ | _) | _) | _) | _) | _ <;> exact h

omit [BitCodec Pt] [Inhabited Pt] in
private theorem sessChalQDomWhere_of_defs {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {P : SessPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    {qPred₁ qPred₂ : W.Domain → Prop} (hImp : ∀ wq, qPred₁ wq → qPred₂ wq)
    (g : (f8BaseI P I).Tag) (x : ((f8BaseI P I).dom g).denote)
    (h : Fig8DynTightOutAndQDomDefs.sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt)
      (encT := P.encT) (decT := P.decT) (lam := P.lam) hI n_out qPred₁ g x) :
    sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
      (decT := P.decT) (lam := P.lam) hI n_out qPred₂ g x := by
  rcases g with _ | (_ | g₀) <;> [trivial; trivial; exact ⟨h.1, hImp _ h.2⟩]

omit [Inhabited Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem sessFig8QPred_to_fig8QinOf (hWin : RAMWordWindow w) {t : (Fig8G Pt ℓ).Domain}
    (ht : sessFig8QPred ℓ n t) : fig8QinOf Pt ℓ w n t := by
  obtain ⟨hFit, _, hNat60⟩ := ht
  have hpow : 2 ^ 60 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (le_trans (by decide : 60 ≤ 64) hWin.1)
  have hLpub : ∀ pub, Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
      (lpubT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.lpubV pub) := by rintro ⟨_, _, _, _ | _⟩ <;> exact ⟨trivial, trivial, trivial, trivial⟩
  have hOptBV : ∀ r : Option (BitVec 256), Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
      (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) r := by rintro (_ | _) <;> exact trivial
  have hCt : ∀ (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt), c.1.1 < 2 ^ w → c.2.1 < 2 ^ w →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w (fig8CtT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fig8CtV c) := by
    rintro ⟨⟨_, _ | _⟩, _, _⟩ h1 h2 <;> exact ⟨⟨h1, trivial⟩, h2, ⟨trivial, trivial⟩, trivial⟩
  refine ⟨?_, by rcases t with (((_ | _) | _) | _) | _ <;> exact hFit⟩
  rcases t with (((⟨_, ⟨pub, _⟩, r⟩ | ⟨_, ⟨pub0, _⟩, ⟨pub1, _⟩, r⟩) | ⟨_, c⟩) | ⟨_, c⟩) | _
  · exact ⟨trivial, ⟨hLpub pub, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, ⟨hLpub pub0, trivial⟩, ⟨hLpub pub1, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact trivial

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] in
private theorem fig8AnsCap_le_sessFig8AnsCap (t : (Fig8G Pt ℓ).Domain) :
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 ≤ sessFig8AnsCap ℓ q n t := by rcases t with (((_ | _) | _) | _) | _ <;> exact le_rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] in
private theorem sessFig8AnsCap_toQ_le (g₀ : SMTag) (x' : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    sessFig8AnsCap ℓ q n ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀ := by cases g₀ <;> exact le_rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] in
private theorem sessFsAnsCap_toQ_le (g₀ : FSAEADTag) (x' : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    sessFsAnsCap ℓ q n ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n g₀ := by cases g₀ <;> exact le_rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem isQueryBoundP_to_f8Class {X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool}
    (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    (qbClasses Pt ℓ n q).f8 X := hX.of_imp (by rintro (_ | _) h <;> [cases h; rfl])

/-- Unified `700`/`930` `sessPhaseTimeK` fuel-sum bound for `compileDynFig8Red`. -/
private theorem compileDynFig8Red_time_le_sessPhaseTimeK {kSlope xS cMul cAdd : ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (P : SessPrimArgs ℓ Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (f8BaseI P I)) (R₀ : f8Red P I)
    (hMul : cMul ≤ 480) (hAdd : cAdd ≤ 1000)
    (hxS : xS ≤ (kSlope - 330) * n_red + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)) (hkLo : 700 ≤ kSlope)
    (hPhase : PhaseLe (f8RRe P I (pos_of_ramWordWindow hWin) R₀) (cMul * fig8SrcCap q + cAdd)) :
    let T := f8Comp P I (pos_of_ramWordWindow hWin) n_red q qc R₀ xS
    T.tInit + q * T.tStep + T.tFin ≤ sessPhaseTimeK kSlope ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  intro T
  obtain ⟨hcI, hcS, hcF⟩ := hPhase
  have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)
  have htd : fig8StepTD ℓ w n_red ≤ 134 * n_red + 2 ^ 32 := by
    dsimp only [fig8StepTD, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]; omega
  have hts : fig8StepTS ℓ w n_red q ≤ 192 * n_red + 3776 * 2 ^ 28 * (q + 2) + 2 ^ 38 := by
    unfold fig8StepTS
    have hm := Nat.mul_le_mul (show 2 * (9 * w + 160) ≤ 3776 by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hℓ.le) (2 ^ 28 * (q + 2)))
    have h1 : 3776 * (48 * 10 ^ 6 + 2 ^ 28 * (q + 2)) = 3776 * 48 * 10 ^ 6 + 3776 * 2 ^ 28 * (q + 2) := by ring
    have h2 : 96 * (48 * ℓ + 2 ^ 26) + 2048 ≤ 96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048 := by linarith
    have h3 : 3776 * 48 * 10 ^ 6 + (96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048) ≤ 2 ^ 38 := by norm_num
    linarith
  let f := f8ReFn P I (pos_of_ramWordWindow hWin)
  let RL := liftSessBaseRed ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I (fig8ToSessOps P.K P.decT R₀)
  dsimp only [f8RRe, reSampR] at hcI hcS hcF
  rw [cost_reSampC f RL.init] at hcI; rw [cost_reSampC f RL.handle] at hcS; rw [cost_reSampC f RL.finish] at hcF
  have hC : cMul * fig8SrcCap q + cAdd ≤ 480 * (29000000 * (q + 2)) + 1000 :=
    Nat.add_le_add (Nat.mul_le_mul hMul hcap) hAdd
  have hstep_le : T.tStep ≤ kSlope * n_red + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + xS) + (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    have hkn : (kSlope - 330) * n_red + 330 * n_red = kSlope * n_red := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hqm : q * T.tStep ≤ kSlope * (q * n_red) + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) + 2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hinit_le : T.tInit ≤ 326 * n_red + (16800 * 29000000 + 2 ^ 32 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) + (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XI, fig8XI]; omega
  have hfin_le : T.tFin ≤ 326 * n_red + (16800 * 29000000 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 39 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) + (3 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XF, fig8XF]; omega
  dsimp only [sessPhaseTimeK]
  have hsq : (q + 3) ^ 2 = q * q + 6 * q + 9 := by ring
  have hnr : kSlope * (q + 1) * (n_red + 1) = kSlope * (q * n_red) + kSlope * n_red + kSlope * q + kSlope := by ring
  have h652 : 652 * n_red ≤ kSlope * n_red := Nat.mul_le_mul_right n_red (by omega)
  rw [hsq, hnr]; omega

private theorem sessPhaseTimeK_930_le_std (ℓ q qF c_map n_red : ℕ) :
    sessPhaseTimeK 930 ℓ q qF c_map n_red ≤ sessPhaseTimeStd ℓ q qF c_map n_red := by
  unfold sessPhaseTimeK sessPhaseTimeStd
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right (n_red + 1) (Nat.mul_le_mul_right (qF + 1) (by decide : 930 ≤ 1024))) _) 1024

private theorem cost480_le_fig8PhaseCostCap (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    480 * fig8SrcCap q + 1000 ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q := by
  have hcap := fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)
  unfold Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap
  exact (show 480 * fig8SrcCap q + 1000 ≤ (480 * 29000000 + 1000) * (q + 2) by omega).trans
    (Nat.mul_le_mul_right (q + 2) (by decide))

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynSinglePair_queries_eq_local {ιW : Type} {W : OracleSpec ιW}
    {P : SessPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) :
    (dynFig8SingleRed R_def).init.queries (fun _ => 1) (fun _ => 0) = R_id.init.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).handle.queries (fun _ => 1) (fun _ => 0) = R_id.handle.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).finish.queries (fun _ => 1) (fun _ => 0) = R_id.finish.queries (fun _ => 1) (fun _ => 0) := by
  cases hp with
  | splitTail _ tail _ _ =>
      refine ⟨?_, rfl, rfl⟩
      dsimp only [dynFig8SingleRed, dynPureAuxInit, dynPureAuxBind]; simp only [Comp.queries, zero_add]
      exact comp_renameM_queries_eq _ _ tail _
  | dummyRet _ _ _ _ =>
      refine ⟨?_, rfl, rfl⟩
      change (Comp.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
        Comp (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit)).queries (fun _ => 1) (fun _ => 0) = 0
      simp [Comp.queries]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem compileSmAtomic_totalQueries_le (P : SessPrimArgs ℓ Pt) (idOf : Party → IdentityKey)
    (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileSmAtomic ℓ Pt P.C P.Dh P.encPt P.encT idOf P.lam R).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b := by
  unfold compileSmAtomic guardRed; split_ifs
  · refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
    · intro s; cases s <;> simp [smPureAuxBundle, smSampMacro, Comp.queries]
    · intro g; cases g <;> simp [Comp.queries]
  · simp [dummyRed, CostedReduction.totalQueries, Comp.queries]

omit [Inhabited Pt] in
private theorem dynSinglePair_qGame_total_le_q (hw0 : 0 < w) (P : SessPrimArgs ℓ Pt) (q : ℕ)
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair defaultIdKey defaultIdKey R_def R_id)
    (hq : R_id.totalQueries (fun _ => 1) (fun _ => 0) q ≤ q) :
    let R_re := f8RRe P (fig8SmIface ℓ Pt) hw0 (dynFig8SingleRed R_def)
    let wG := wFig8Game (Fig8G Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt)
    let J_re := f8JRe P (fig8SmIface ℓ Pt) hw0
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.init +
      q * Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle +
      Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish ≤ q := by
  intro R_re wG J_re
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := P.K) (decT := P.decT) hw0 (dynFig8SingleRed R_def)
  have hdyn := dynSinglePair_queries_eq_local (P := P) hp
  dsimp only [CostedReduction.totalQueries] at hq
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hre.1.trans hdyn.1) (congrArg (q * ·) (hre.2.1.trans hdyn.2.1))) (hre.2.2.trans hdyn.2.2)).trans_le hq

omit [BitCodec Pt] [Inhabited Pt] in
private theorem dynFig8RedFSAuth_redOps_noInh (P : SessPrimArgs ℓ Pt) (stage la : Bool) (j : ℕ)
    (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSAuth (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t) :=
  redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt P.C P.Dh P.encPt P.encT P.lam)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2)
    defaultIdKey defaultIdKey
    (R := dynFig8RedFSAuthExt (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t)
    (Eq.mp (congrArg (RedOps (fun o => fig8UnliftedOpB o = true))
      (dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam P.K defaultIdKey defaultIdKey P.decT
        qep q stage la j tL t).symm)
      (clamped_fig8_redFSAuth_redOps ℓ P.C P.K defaultIdKey defaultIdKey P.Dh P.encPt P.encT P.decT P.lam qep q
        stage la j tL t))

/-! ## §2. Thin `hQOutSem` & `ansG_out` Transport Helpers -/

private theorem supportAnsAt_eq_of_shortAnsAt_iff {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {ans₁ ans₂ : spec.Domain → ℕ}
    (hIff : ∀ q (a : spec.Range q), ShortAnsAt spec ans₁ q a ↔ ShortAnsAt spec ans₂ q a)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) :
    supportAnsAt (spec := spec) ans₁ oa = supportAnsAt (spec := spec) ans₂ oa := by
  unfold supportAnsAt
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q mx ih =>
      rcases q with u | gq
      · ext z; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, support_bind, Set.mem_iUnion, ih]; exact Iff.rfl
      · ext z; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, support_bind, Set.mem_iUnion]
        exact ⟨fun ⟨⟨a, ha⟩, _, hz⟩ => ⟨⟨a, (hIff gq a).1 ha⟩, by simp, (ih a) ▸ hz⟩,
          fun ⟨⟨a, ha⟩, _, hz⟩ => ⟨⟨a, (hIff gq a).2 ha⟩, by simp, (ih a).symm ▸ hz⟩⟩

private theorem phase_ansG_out_iff {ιP ιG : Type} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ans₁ ans₂ : G_out.Domain → ℕ}
    (hIff : ∀ gq (a : G_out.Range gq), ShortAnsAt G_out ans₁ gq a ↔ ShortAnsAt G_out ans₂ gq a)
    {r w : ℕ} {p : RAMProgram r} {T Q S : ℕ} {bPrim : Prim.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post : List Bool → RAMSnapshot r → Prop} {qBufOK : ℕ → List Bool → Prop} {qs : PhaseQSpec}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₁) memOK post snap bs ∧
      RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₁) snap bs ∧
      StagePhaseQBound Prim G_out w bPrim ans₁ p T qs snap bs) :
    RAMPhaseHaltsStepAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₂) memOK post snap bs ∧
      RAMPhaseCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₂) snap bs ∧
      StagePhaseQBound Prim G_out w bPrim ans₂ p T qs snap bs := by
  have hSumIff : ∀ q (a : (Prim + G_out).Range q),
      ShortAnsAt (Prim + G_out) (ansBudgetSum bPrim ans₁) q a ↔
      ShortAnsAt (Prim + G_out) (ansBudgetSum bPrim ans₂) q a := by
    rintro (pq | gq) a
    · exact (shortAnsAt_sum_inl_iff Prim G_out bPrim ans₁ pq a).trans (shortAnsAt_sum_inl_iff Prim G_out bPrim ans₂ pq a).symm
    · exact (shortAnsAt_sum_inr_iff Prim G_out bPrim ans₁ gq a).trans ((hIff gq a).trans (shortAnsAt_sum_inr_iff Prim G_out bPrim ans₂ gq a).symm)
  let rec goHalt {fuel : ℕ} {c : RAMCfg r}
      (hr : MainSecurity.ramRunHaltsAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₁) memOK post fuel c) :
      MainSecurity.ramRunHaltsAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₂) memOK post fuel c :=
    match fuel with
    | 0 => hr
    | _ + 1 => ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun st hst => by
        rw [← supportAnsAt_eq_of_shortAnsAt_iff hSumIff] at hst
        have h6 := hr.2.2.2.2.2 st hst; cases st with | next _ => exact goHalt h6 | _ => exact h6⟩
  let rec goCanon {fuel : ℕ} {c : RAMCfg r}
      (hc : MainSecurity.ramCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₁) fuel c) :
      MainSecurity.ramCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₂) fuel c :=
    match fuel with
    | 0 => trivial
    | _ + 1 => ⟨hc.1, fun st hst => by
        rw [← supportAnsAt_eq_of_shortAnsAt_iff hSumIff] at hst
        have h2 := hc.2 st hst; cases st with | next _ => exact goCanon h2 | _ => trivial⟩
  have goSplit : ∀ {α : Type} (oa : OracleComp (unifSpec + (Prim + G_out)) α) {qP wE qG : ℕ},
      SplitQWithin w bPrim ans₁ qs.bPrimWords (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ans₁)) oa) qP wE qG →
      SplitQWithin w bPrim ans₂ qs.bPrimWords (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ans₂)) oa) qP wE qG := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; trivial
    | query_bind q mx ih =>
        intro qP wE qG hs; rcases q with u | (pq | gq)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, SplitQWithin] at hs ⊢; exact fun u' => ih u' (hs u')
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, SplitQWithin] at hs ⊢
          exact ⟨hs.1, hs.2.1, fun a => ih a.1 (hs.2.2 ⟨a.1, (hSumIff (.inl pq) a.1).2 a.2⟩)⟩
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, SplitQWithin] at hs ⊢
          exact ⟨hs.1, fun a => ih a.1 (hs.2 ⟨a.1, (hSumIff (.inr gq) a.1).2 a.2⟩)⟩
  obtain ⟨⟨c₀, hL, hR⟩, hC, hS⟩ := h
  exact ⟨⟨c₀, hL, goHalt hR⟩, fun c hLc => goCanon (hC c hLc), goSplit _ hS⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem cka_shortAnsAt_iff (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (gq : (CkaG Pt).Domain) (a : (CkaG Pt).Range gq) :
    ShortAnsAt (CkaG Pt) (fun _ => ckaPrngAnsCap) gq a ↔ ShortAnsAt (CkaG Pt) ckaAnsBudget gq a := by
  unfold ShortAnsAt; rw [ckaG_sigma_split, List.length_append]
  have := cka_range_bits_le_2048 hPtLe gq a; dsimp only [ckaPrngAnsCap, ckaAnsBudget] at *; omega

omit [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem prng_shortAnsAt_iff (gq : (PrngG Pt).Domain) (a : (PrngG Pt).Range gq) :
    ShortAnsAt (PrngG Pt) (fun _ => ckaPrngAnsCap) gq a ↔ ShortAnsAt (PrngG Pt) prngAnsBudget gq a := by
  unfold ShortAnsAt; rw [prngG_sigma_split, List.length_append]
  have := prng_range_bits_le_2048 gq a; dsimp only [ckaPrngAnsCap, prngAnsBudget] at *; omega

private abbrev Fig8QSpec (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    {Γ t} (cm : Comp (atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam) (f8JRe P I_chal hw0) Γ t)
    (xE : ℕ) : PhaseQSpec :=
  { qPrim := Comp.queries (I := f8JRe P I_chal hw0) (wFig8Prim W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal) (fun _ => 0) cm
    qGame := Comp.queries (I := f8JRe P I_chal hw0) (wFig8Game W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal) (fun _ => 0) cm
    bPrimWords := 512, wPrimExtra := xE / 1024 }

private abbrev Fig8Nat6 {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt) {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (wb : WireBij W I_chal) (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin))) (n_red q xS_run : ℕ) (R_dyn : f8Red P I_chal) : Prop :=
  ∀ idA idB : IdentityKey,
    let hw0 := pos_of_ramWordWindow hWin
    let f := f8ReFn P I_chal hw0; let J_re := f8JRe P I_chal hw0
    let BR := sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 wb
    let E := sessPureExtCode ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc); let R_re := f8RRe P I_chal hw0 R_dyn
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
        E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
        (dynFig8XI ℓ q) xS_run fig8XF (fig8Delta ℓ w n_red q)
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
      (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS_run) ∧
      (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))

private abbrev Fig8Phases3 {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (w n_red q r : ℕ) (initP handleP finishP : RAMProgram r) (tI tS tF : ℕ)
    (QI QS QF : PhaseQSpec) (x : (IdentityKey × IdentityKey) × Unit) : Prop :=
  ∃ Invx : ℕ → RAMSnapshot r → Prop,
    F8PhaseTriple (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w initP tI QI
      (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
      (RAMSnapshot.empty r) (BitCodec.encode x) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx (fuel + 1) snap →
      ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
        F8PhaseTriple (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w handleP tS QS
          (F8HandlePost (sessFig8AnsCap ℓ q n_red) Invx fuel gq) snap (BitCodec.encode gq)) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx fuel snap → ∀ b : Bool,
      F8PhaseTriple (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w finishP tF QF (fun _ _ => True) snap [b])

private abbrev Fig8PhasesClosedH {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (P : SessPrimArgs ℓ Pt) {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (wb : WireBij W I_chal) (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin)))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut : W.Domain → Prop) (n_red q xS_run : ℕ) (R_dyn : f8Red P I_chal) : Prop :=
  let hw0 := pos_of_ramWordWindow hWin
  let f := f8ReFn P I_chal hw0; let J_re := f8JRe P I_chal hw0
  let BR := sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 wb
  letI := BR.domCodec
  let E := sessPureExtCode ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc); let R_re := f8RRe P I_chal hw0 R_dyn
  let T_run := f8Comp P I_chal hw0 n_red q qc R_dyn xS_run
  ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop),
    (∀ (g : J_re.Tag) x', Q_dom g x' → stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
      (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
    Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.init) →
    Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.handle) →
    Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red) dynFig8Dst
      (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.finish) →
    R_re.init.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
    R_re.handle.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
    R_re.finish.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
    ∀ (Reach : ℕ → R_re.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI) (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
      (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
      (_ : ∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS_run)
      (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
      (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
    (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
    (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1 ∧
        ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
          sessFig8AnsCap ℓ q n_red t ∧ True ∧ Reach k v.2) →
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
    (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
    (∀ k s b, k ≤ q → Reach k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
    Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
    (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
      Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
    (∀ k s b, k ≤ q → Reach k s →
      Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
        (wireEval R_re.finish (.cons s (.cons b .nil)))) →
    Fig8Phases3 (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w n_red q
      T_run.r T_run.initP T_run.handleP T_run.finishP T_run.tInit T_run.tStep T_run.tFin
      (Fig8QSpec P hw0 R_re.init (dynFig8XI ℓ q)) (Fig8QSpec P hw0 R_re.handle xS_run) (Fig8QSpec P hw0 R_re.finish dynFig8XF) x

private theorem clamped_fig8_fs_hQOutSem {qOut : ℕ}
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (P : SessPrimArgs ℓ Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} (hPrim : primImpl = P.impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n_red g₀)
    (R_dyn : f8Red P (fsaeadHeaderIface ℓ Pt)) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn))
    (hPhaseLe : PhaseLe (f8RRe P (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn) (480 * fig8SrcCap q + 1000))
    (hNat6 : Fig8Nat6 hWin P (fsaeadHeaderWireBij ℓ Pt)
      (fsQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (pos_of_ramWordWindow hWin) n_red q)
      (fsChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat) n_red q (dynFig8XS ℓ n_red q) R_dyn)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps P.K P.decT R_dyn).eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true) qOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n_red q
    let T := f8Comp P (fsaeadHeaderIface ℓ Pt) hw0 n_red q qc R_dyn (dynFig8XS ℓ n_red q)
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, BankedSessionSpecs.AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red) (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := FsG Pt ℓ) ansG_out)
            (simulateQ (simPrimAdv primImpl (FsG Pt ℓ))
              (T.evalKernel w RAMMacros.none (advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  intro hw0 qc T
  let f := f8ReFn P (fsaeadHeaderIface ℓ Pt) hw0
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
  refine clamped_sess_hQOutSem_of_desSer hWin P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fsaeadHeaderWireBij ℓ Pt)
    (fsaeadHeader_fwdU ℓ Pt) qc hPrim R_dyn cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
    (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
    (fig8QinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red)
    (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) T ?_ ?_ hEvalQOut
  · change compileRedB 35 w _ _ _ _ = _
    exact (compileRedB_reSampR f 35 w _ _ _ _).symm.trans (congrArg _ (nativeRC_reSampR f _ _ _ _ _ _ _ _ _ _).symm)
  · intro idA idB
    let J_re := f8JRe P (fsaeadHeaderIface ℓ Pt) hw0
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let _ := BR.domCodec; let _ := BR.pairCodec; let e := WireIso.ofBij BR
    let E := sessPureExtCode ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let Ans : AnsPred J_re := fsChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
    let A₀ : AnsPred J_re := fsAnsA₀_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
    let clFn := fsClampFn (ℓ := ℓ) (Pt := Pt) (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 fsCapNat
    have hPt := (ptBitsOf_spec hPtF).2; have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
    have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fsCapNat hWin
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ := hNat6 idA idB
    have hRB := hNat.toRB (by decide) (by have := hWin.2; omega); obtain ⟨XI, hXI, hXI_le⟩ := hNat.xInit
    have hGen := fig8RedGenOK1_fs_opCap (K := P.K) (decT := P.decT) hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R_dyn hOps
    have hROps := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R_dyn
    have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam) Γ' t') he' =>
      compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega) RAMMacros.none e' he'
    have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
      (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
    have hqcOK := fsSessQueryCode_opCap_okOn (ℓ := ℓ) (Pt := Pt) (B := 35) (C := P.C) (K := P.K) (Dh := P.Dh)
      (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none
    have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (Pt := Pt) (B := 35) (C := P.C) (K := P.K) (Dh := P.Dh)
      (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
    have hEC_eq := reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
    have hEqNC : ∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y') := fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
    have hIdNC : ∀ g x' y', isNonChalTag g → clFn g x' y' = y' := fsClampFn_eq_on_nonChal hw0
    have hNonChal := shortAnsAt_opCap_nonChal (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT)
      (decT := P.decT) (lam := P.lam) hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) hbPrim_le ansG_out
    obtain ⟨hcI, hcS, hcF⟩ := hPhaseLe.mono (cost480_le_fig8PhaseCostCap hq32)
    obtain ⟨hDSGI, hStepB, hFinB⟩ := fig8_desSerOKG_3phases hWin hPtF hℓ hW (fsaeadHeaderWireBij ℓ Pt) qc Ans R_dyn
      (dynFig8XS ℓ n_red q) le_rfl hGen ((idA, idB), ()) (fig8QinOf Pt ℓ w n_red)
      (fig8QinOf_hQin (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red))
      hNat.layInit hNat.layStep hNat.layFin hcI hcS hcF Reach_dyn XI hXI XS hXS XF hXF hOutM
    have mkCl := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)} {c : Comp (atomicSessionOps ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam) J_re Γ' t'} {X : Env Γ' → ℕ}
        (hX : CompXB Ans E EC_re c X) hOp hFl hNC =>
      ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl hX hOp hFl (noChalInLoops_of_loopQueriesIn hNC)
    refine ⟨Ans, A₀, clFn, Reach_dyn, XI, XS, XF, hIdNC, ?_, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      mkCl hXI hROps.1 hQFlat.init hNoChal.1, mkCl hXS hROps.2.1 hQFlat.handle hNoChal.2.1, mkCl hXF hROps.2.2 hQFlat.finish hNoChal.2.2,
      hXI_le, hRB.fitsInit, hRB.reachInit, hDSGI,
      fun k t snap s hk ht hinv hR => ⟨hXS_le k t s hk ht hR, hFitsS k t s hk ht hR, hRB.reachStep k s hk hR t ht,
        desSerOKG_mono_gsupp (hStepB k hk snap s hinv hR t ht) fun p v hv ⟨hout, hinv'⟩ =>
          let ⟨hm, hbnd⟩ := hOutM k t s hk ht hR v hv
          ⟨(fig8RMatch_pair_encode_and_len hLaw t v.1 p.1 hout hm hbnd).2.2, hinv'⟩⟩,
      fun k snap s b hk hinv hR => ⟨hXF_le k s b hk hR, hFitsF k s b hk hR, hFinB k hk snap s hinv b⟩⟩
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) e
        (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (fsAnsCap ℓ q n_red g₀) (hansG_hi g₀) x' y' hS

/-! ## §3. Unified Opaque-`R_dyn` `SessAdv1Spec` Assemblers -/

private theorem compileDynFig8Red_sessAdv1Spec_core {qOut xS_run xS_comp : ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal) (qc : QueryCode (f8BaseI P I_chal))
    (Ans : AnsPred (f8JRe P I_chal (pos_of_ramWordWindow hWin))) (ansG_out : W.Domain → ℕ) (n_out : ℕ)
    (qPredOut qPredOutD : W.Domain → Prop) (hPredImp : ∀ wq, qPredOutD wq → qPredOut wq)
    (tBound : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hxS_lo : xS_run ≤ xS_comp) (hxS_hi : xS_run ≤ dynFig8XS ℓ n_red q) (R_dyn : f8Red P I_chal)
    (hCaps : Fig8TransducerCodeCaps (f8Comp P I_chal (pos_of_ramWordWindow hWin) n_red q qc R_dyn xS_comp))
    (hTimeSum :
      let T_run := f8Comp P I_chal (pos_of_ramWordWindow hWin) n_red q qc R_dyn xS_run
      T_run.tInit + q * T_run.tStep + T_run.tFin ≤ tBound)
    (hPhaseLe : PhaseLe (f8RRe P I_chal (pos_of_ramWordWindow hWin) R_dyn) (480 * fig8SrcCap q + 1000))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal qep q R_dyn)
    (hNatAll : Fig8Nat6 hWin P wb qc Ans n_red q xS_run R_dyn)
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam wb Ans
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) n_out qPredOutD R_dyn)
    (hPhasesClosed : Fig8PhasesClosedH hWin P wb qc Ans ansG_out n_out qPredOut n_red q xS_run R_dyn)
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin
      let R_re := f8RRe P I_chal hw0 R_dyn
      let T := f8Comp P I_chal hw0 n_red q qc R_dyn xS_comp
      let T_run := f8Comp P I_chal hw0 n_red q qc R_dyn xS_run
      (∀ (Inv : (IdentityKey × IdentityKey) × Unit → ℕ → RAMSnapshot T.r → Prop),
        (∀ x : (IdentityKey × IdentityKey) × Unit,
          F8PhaseCore (ℓ := ℓ) (Pt := Pt) W ansG_out w T.initP T_run.tInit (Fig8QSpec P hw0 R_re.init (dynFig8XI ℓ q))
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x q snap₀)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
          (∀ fuel snap, Inv x (fuel + 1) snap → ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
            F8PhaseCore (ℓ := ℓ) (Pt := Pt) W ansG_out w T.handleP T_run.tStep (Fig8QSpec P hw0 R_re.handle xS_run)
              (F8HandlePost (sessFig8AnsCap ℓ q n_red) (Inv x) fuel gq) snap (BitCodec.encode gq)) ∧
          (∀ fuel snap, Inv x fuel snap → ∀ b : Bool,
            F8PhaseCore (ℓ := ℓ) (Pt := Pt) W ansG_out w T.finishP T_run.tFin (Fig8QSpec P hw0 R_re.finish dynFig8XF)
              (fun _ _ => True) snap [b])) →
        (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) pq a) →
        ∀ (A : Unit → OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
          (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
          (∀ a, BankedSessionSpecs.AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red) (A a)) →
          ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
            IsQueryBoundP (simulateQ (restrictAnsAt (spec := W) ansG_out)
                (simulateQ (simPrimAdv primImpl W)
                  (T.evalKernel w RAMMacros.none (advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) dIn ()) A x q)))
              (fun qy => qy.isRight = true) qOut)) :
    let T := f8Comp P I_chal (pos_of_ramWordWindow hWin) n_red q qc R_dyn xS_comp
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) W (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ansG_out n_out ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q qOut (ratchetCostBudgetN q (qep + 1)) tBound primImpl T
      (sessFig8QPred ℓ n_red) qPredOut (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro T
  let hw0 := pos_of_ramWordWindow hWin
  let T_run := f8Comp P I_chal hw0 n_red q qc R_dyn xS_run
  obtain ⟨⟨_, _, _, hMk1, hMk2⟩, hFuelsFn⟩ := compileDynFig8Red_progs_eq_xS P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 n_red q qc R_dyn xS_run xS_comp
  obtain ⟨htI_le, htS_le, htF_le⟩ := hFuelsFn hxS_lo
  let R_re := f8RRe P I_chal hw0 R_dyn
  let Q_init := Fig8QSpec P hw0 R_re.init (dynFig8XI ℓ q)
  let Q_step := Fig8QSpec P hw0 R_re.handle xS_run
  let Q_fin := Fig8QSpec P hw0 R_re.finish dynFig8XF
  have hPhasesAll : ∀ x : (IdentityKey × IdentityKey) × Unit,
      Fig8Phases3 (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w n_red q
        T.r T.initP T.handleP T.finishP T_run.tInit T_run.tStep T_run.tFin Q_init Q_step Q_fin x := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ := hNatAll idA idB
    obtain ⟨ReachExtra, hQD_I, hRE_I, hExtraS, hQD_F⟩ := (hTightAll idA idB).exists_extra
    let BR := sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 wb
    have hRB := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.toRB (by decide) (by have := hWin.2; omega)
    obtain ⟨XI, hXI, hXI_le⟩ := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.xInit
    have hLayI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layInit
    have hLayS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layStep
    have hLayF := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layFin
    obtain ⟨hcI, hcS, hcF⟩ := hPhaseLe.mono (cost480_le_fig8PhaseCostCap hq32)
    have hReachI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachInit
    have hReachS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachStep
    have hFitsI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.fitsInit
    exact transport_transducer_progs
      (fun r initP handleP finishP => Fig8Phases3 (ℓ := ℓ) (Pt := Pt) W ansG_out n_out qPredOut w n_red q
        r initP handleP finishP T_run.tInit T_run.tStep T_run.tFin Q_init Q_step Q_fin ((idA, idB), ()))
      hMk1 hMk2
      (hPhasesClosed ((idA, idB), ())
        (Fig8DynTightOutAndQDomDefs.sessChalQDomWhere (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam) wb n_out qPredOutD)
        (fun g x' hqd => stageQBufOKWhere_of_sessChalQDomWhere hw0 wb qPredOut g x' (sessChalQDomWhere_of_defs wb n_out hPredImp g x' hqd))
        hLayI hLayS hLayF hcI hcS hcF
        (fun k s => Reach_dyn k s ∧ ValFitsW w (aEnc ℓ Pt) R_re.σ s ∧ ReachExtra k s)
        XI hXI hXI_le XS hXS (fun k t s hk ht hR => hXS_le k t s hk (sessFig8QPred_to_fig8QinOf hWin ht) hR.1)
        XF hXF (fun k s b hk hR => hXF_le k s b hk hR.1)
        (fun v hv => ⟨hReachI v hv, (compFitsW_val w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil)
          ⟨⟨valFitsW_idsT (by have := hWin.1; omega) idA idB, trivial⟩, trivial⟩ hFitsI v hv).2, hRE_I v hv⟩)
        (fun k t s hk ht hR v hv => by
          have hqIn := sessFig8QPred_to_fig8QinOf hWin ht
          obtain ⟨hm, hbnd⟩ := hOutM k t s hk hqIn hR.1 v hv
          have hvFit := compFitsW_val w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            ⟨hR.2.1, fig8QinOf_valFitsW hWin hℓ hW t hqIn, trivial⟩ (hFitsS k t s hk hqIn hR.1) v hv
          obtain ⟨hRE', hbits⟩ := (hExtraS k hk t hqIn (sessFig8QPred_to_defs ht) s hR.2.1 hR.2.2).2 v hv hvFit hm hbnd
          exact ⟨hm, hbnd, hbits.trans (fig8AnsCap_le_sessFig8AnsCap t), trivial, hReachS k s hk hR.1 t hqIn v hv, hvFit.2, hRE'⟩)
        hFitsI (fun k t s hk ht hR => hFitsS k t s hk (sessFig8QPred_to_fig8QinOf hWin ht) hR.1)
        (fun k s b hk hR => hFitsF k s b hk hR.1) hQD_I
        (fun k t s hk ht hR => (hExtraS k hk t (sessFig8QPred_to_fig8QinOf hWin ht) (sessFig8QPred_to_defs ht) s hR.2.1 hR.2.2).1)
        (fun k s b hk hR => hQD_F k hk s hR.2.1 hR.2.2 b))
  choose Inv hInvSpec using hPhasesAll
  exact
    { hr_lo := hCaps.r_bounds.1, hr_hi := hCaps.r_bounds.2, hProgBits := hCaps.descBits_le, hProgLen := hCaps.progLen_le
      hQOutSem := hQOut Inv fun x =>
        ⟨⟨(hInvSpec x).1.1, (hInvSpec x).1.2.2⟩,
         fun fuel snap hI gq hqP => ⟨((hInvSpec x).2.1 fuel snap hI gq hqP).1, ((hInvSpec x).2.1 fuel snap hI gq hqP).2.2⟩,
         fun fuel snap hI b => ⟨((hInvSpec x).2.2 fuel snap hI b).1, ((hInvSpec x).2.2 fuel snap hI b).2.2⟩⟩
      hPhases :=
        ⟨T_run.tInit, T_run.tStep, T_run.tFin, Q_init, Q_step, Q_fin, Inv,
          htI_le, fun _ _ _ => htS_le, htF_le, hTimeSum, hQPkg.qPrim_le,
          hQPkg.qGame_init_le.trans (by decide), hQPkg.qGame_step_le,
          by dsimp only [Q_fin]; rw [hQPkg.qGame_fin_eq]; decide,
          le_rfl, le_rfl, le_rfl, fig8_wPrimExtra_sum_le hℓ hxS_hi,
          fun x _ => ⟨(hInvSpec x).1, fun fuel snap hI gq hqP _ => (hInvSpec x).2.1 fuel snap hI gq hqP, (hInvSpec x).2.2⟩⟩ }

private theorem compileDynFig8Red_f8_sessAdv1Spec {xSFig8 : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hxS_lo : fig8XSTight ℓ n_red q ≤ xSFig8) (R_dyn : f8Red P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt))
    (hCaps : Fig8TransducerCodeCaps (f8Comp P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin) n_red q
      (fig8QC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (pos_of_ramWordWindow hWin) n_red q) R_dyn xSFig8))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn))
    (hPhaseLe : PhaseLe (f8RRe P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn) (20 * fig8SrcCap q + 260))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) (Fig8G Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt) qep q R_dyn)
    (hQGameLeQ :
      let R_re := f8RRe P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn
      let wG := wFig8Game (Fig8G Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt)
      let J_re := f8JRe P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) (pos_of_ramWordWindow hWin)
      Comp.queries (I := J_re) wG (fun _ => 0) R_re.init + q * Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle +
        Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish ≤ q)
    (hNatAll : Fig8Nat6 hWin P (fig8SmWireBij ℓ Pt)
      (fig8QC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (pos_of_ramWordWindow hWin) n_red q)
      (fig8ChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red) fig8CapNat) n_red q (fig8XSTight ℓ n_red q) R_dyn)
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam (fig8SmWireBij ℓ Pt)
        (fig8ChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
          w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red) fig8CapNat)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
        (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8 ℓ n_red)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fig8QC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n_red q
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ) (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (f8Comp P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) hw0 n_red q qc R_dyn xSFig8)
      (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  obtain ⟨_, hFuelsFn⟩ := compileDynFig8Red_progs_eq_xS P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fig8SmIface ℓ Pt) w hw0 n_red q qc R_dyn (fig8XSTight ℓ n_red q) xSFig8
  obtain ⟨htI_le, htS_le, htF_le⟩ := hFuelsFn hxS_lo
  exact compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW P (fig8SmWireBij ℓ Pt) qc _
    (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red)
    (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) (fun _ => sessFig8QPred_of_defs) _ primImpl hxS_lo
    (fig8XSTight_le_dynFig8XS ℓ n_red q) R_dyn hCaps
    (compileDynFig8Red_time_le_sessPhaseTimeK hWin hℓ hq32 P (fig8SmIface ℓ Pt) qc R_dyn
      (by decide) (by decide) (by dsimp only [fig8XSTight]; omega) le_rfl hPhaseLe)
    (hPhaseLe.mono (by omega)) hQPkg hNatAll hTightAll
    (fun x Q_dom hqBuf => dynFig8_f8_phases_closed hWin hLaw hPtF hℓ hq32 hW P.C P.K P.Dh P.encPt P.encT P.decT P.lam R_dyn hOps
      (fig8XSTight_le_dynFig8XS ℓ n_red q) (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (sessFig8AnsCap_pos ℓ q n_red) (sessFig8AnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red)) hNoChal x (sessFig8QPred ℓ n_red)
      (fun _ _ => True) Q_dom _ (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf)
    (fun Inv hInv => sessAdv1Spec_hQOutSem_of_qGame_le (ansG_in := sessFig8AnsCap ℓ q n_red) (ansPredIn := fun _ _ => True)
      (Inv := Inv) htI_le (fun _ _ _ => htS_le) htF_le hQGameLeQ fun x _ =>
        ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) (hInv x).1.1, (hInv x).1.2⟩,
         fun fuel snap hI gq hqP _ => (hInv x).2.1 fuel snap hI gq hqP, (hInv x).2.2⟩)

private theorem compileDynFig8Red_unclamped_sessAdv1Spec {qOut : ℕ}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (P : SessPrimArgs ℓ Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (f8BaseI P I_chal))
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (hChalAns : ∀ g₀ x' (v : W.Range (wb.toQ g₀ x')),
      sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        wb (sessOpAnsCap ℓ) capChal (.inr (.inr g₀)) x' (wb.ansBack g₀ x' v))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ)
    (hAnsIff : ∀ gq (a : W.Range gq), ShortAnsAt W (fun _ => ckaPrngAnsCap) gq a ↔ ShortAnsAt W ansG_out gq a)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} (hPrim : primImpl = P.impl) (R_dyn : f8Red P I_chal)
    (hCaps : Fig8TransducerCodeCaps (f8Comp P I_chal (pos_of_ramWordWindow hWin) n_red q qc R_dyn (dynFig8XS ℓ n_red q)))
    (hPhaseLe : PhaseLe (f8RRe P I_chal (pos_of_ramWordWindow hWin) R_dyn) (20 * fig8SrcCap q + 260))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal qep q R_dyn)
    (hNatAll : Fig8Nat6 hWin P wb qc
      (sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        wb (sessOpAnsCap ℓ) capChal) n_red q (dynFig8XS ℓ n_red q) R_dyn)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps P.K P.decT R_dyn).eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true) qOut)
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam wb
        (sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
          wb (sessOpAnsCap ℓ) capChal) (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) n_out (fun _ => True) R_dyn)
    (hPhasesCkaPrng : Fig8PhasesClosedH hWin P wb qc
      (sessAnsPred_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        wb (sessOpAnsCap ℓ) capChal) (fun _ => ckaPrngAnsCap) n_out (fun _ => True) n_red q (dynFig8XS ℓ n_red q) R_dyn) :
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) W (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ansG_out n_out ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q qOut (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (f8Comp P I_chal (pos_of_ramWordWindow hWin) n_red q qc R_dyn (dynFig8XS ℓ n_red q))
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := f8ReFn P I_chal hw0
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red) (fig8StepTS ℓ w n_red q)
  refine compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW P wb qc _
    ansG_out n_out (fun _ => True) (fun _ => True) (fun _ h => h) _ primImpl le_rfl le_rfl R_dyn hCaps
    ((compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) (cMul := 20) (cAdd := 260) hWin hℓ hq32 P I_chal qc R_dyn
      (by decide) (by decide) (by dsimp only [dynFig8XS, fig8XS]; omega) (by decide) hPhaseLe).trans
      (sessPhaseTimeK_930_le_std ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red))
    (hPhaseLe.mono (by omega)) hQPkg hNatAll hTightAll ?_ (fun _ _ => ?_)
  · intro x Q_dom hqBuf hLI hLS hLF hcI hcS hcF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
      hRI hRS hFI hFS hFF hQDI hQDS hQDF
    obtain ⟨Invx, hI0, hS0, hF0⟩ := hPhasesCkaPrng x Q_dom hqBuf hLI hLS hLF hcI hcS hcF Reach
      XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hRI hRS hFI hFS hFF hQDI hQDS hQDF
    exact ⟨Invx, phase_ansG_out_iff hAnsIff hI0,
      fun fuel snap hI gq hqP => phase_ansG_out_iff hAnsIff (hS0 fuel snap hI gq hqP),
      fun fuel snap hI b => phase_ansG_out_iff hAnsIff (hF0 fuel snap hI b)⟩
  · refine unclamped_sess_hQOutSem hWin hPtF P.C P.K P.Dh P.encPt P.encT P.decT P.lam wb hFwdU qc capChal hChalAns hPrim R_dyn cc
      (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF
      (fig8QinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red)
      (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) _ ?_
      (fun idA idB => by
        obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ := hNatAll idA idB
        let BR := sessReSampWireBij ℓ Pt W P.C P.K P.Dh P.encPt P.encT P.decT P.lam I_chal w hw0 wb
        let _ := BR.domCodec; let _ := BR.pairCodec
        exact ⟨_, Reach_dyn, hNat.toRB (by decide) (by have := hWin.2; omega)⟩)
      hEvalQOut
    change compileRedB 35 w _ _ _ _ = _
    exact (compileRedB_reSampR f 35 w _ _ _ _).symm.trans (congrArg _ (nativeRC_reSampR f _ _ _ _ _ _ _ _ _ _).symm)

private theorem compileDynFig8Red_fs_sessAdv1Spec
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (P : SessPrimArgs ℓ Pt) {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp} (hPrim : primImpl = P.impl)
    (R_dyn : f8Red P (fsaeadHeaderIface ℓ Pt))
    (hCaps : Fig8TransducerCodeCaps (f8Comp P (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) n_red q
      (fsQC P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (pos_of_ramWordWindow hWin) n_red q) R_dyn (dynFig8XS ℓ n_red q)))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag (f8RRe P (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn))
    (hPhaseLe : PhaseLe (f8RRe P (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin) R_dyn) (480 * fig8SrcCap q + 1000))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) (FsG Pt ℓ) P.C P.K P.Dh P.encPt P.encT P.decT P.lam (fsaeadHeaderIface ℓ Pt) qep q R_dyn)
    (hNatAll : Fig8Nat6 hWin P (fsaeadHeaderWireBij ℓ Pt)
      (fsQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w (pos_of_ramWordWindow hWin) n_red q)
      (fsChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
        w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat) n_red q (dynFig8XS ℓ n_red q) R_dyn)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps P.K P.decT R_dyn).eval (fun _ => X) ((idA, idB), ())) (fun qy => qy.isRight = true) (fsQ q))
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin P.C P.K idA idB P.Dh P.encPt P.encT P.decT P.lam (fsaeadHeaderWireBij ℓ Pt)
        (fsChalAnsA_opCap (C := P.C) (K := P.K) (Dh := P.Dh) (encPt := P.encPt) (encT := P.encT) (decT := P.decT) (lam := P.lam)
          w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
        (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxFs ℓ n_red)
        (Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n_red q
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ) (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1)) (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (f8Comp P (fsaeadHeaderIface ℓ Pt) hw0 n_red q qc R_dyn (dynFig8XS ℓ n_red q))
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  exact compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW P (fsaeadHeaderWireBij ℓ Pt) qc _
    (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)
    (Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n_red) (fun _ => sessFsQPred_of_defs) _ primImpl le_rfl le_rfl R_dyn hCaps
    (compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) hWin hℓ hq32 P (fsaeadHeaderIface ℓ Pt) qc R_dyn
      (by decide) (by decide) (by dsimp only [dynFig8XS, fig8XS]; omega) (by decide) hPhaseLe)
    hPhaseLe hQPkg hNatAll hTightAll
    (fun x Q_dom hqBuf => dynFig8_fs_phases_closed hWin hLaw hPtF hℓ hq32 hW P.C P.K P.Dh P.encPt P.encT P.decT P.lam R_dyn hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (sessFsAnsCap_pos ℓ q n_red) (sessFsAnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red)) hNoChal x (sessFig8QPred ℓ n_red)
      (fun _ _ => True) Q_dom _ (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf)
    (fun _ _ => clamped_fig8_fs_hQOutSem hWin hLaw hPtF hℓ hq32 hW P hPrim
      (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1) (sessFsAnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red))
      R_dyn hOps hNoChal hPhaseLe hNatAll hEvalQOut)

private theorem dynFig8_fields_eq (P : SessPrimArgs ℓ Pt) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam
      (extractPtPrfBaseIface ℓ Pt)) (xS : ℕ) :
    let F := (dynSessionRAMRedsTight ℓ Pt P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xS).fig8
    let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n q
    let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0
    let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0
    let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) P.C P.K P.Dh P.encPt P.encT P.decT P.lam w hw0 n q
    F.challSim = f8Comp P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) hw0 n q qcF8 (dynFig8ChallSim (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q) xS ∧
    (∀ i, F.privRedB i = f8Comp P (W := Fig8G Pt ℓ) (fig8SmIface ℓ Pt) hw0 n q qcF8 (dynFig8PrivRedB (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i) xS) ∧
    (∀ tL, F.redCKAAuth tL = f8Comp P (ckaTargetIface ℓ Pt) hw0 n q qcCka (dynFig8RedCKAAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL) xS) ∧
    (∀ tL t, F.redPRNGAuth tL t = f8Comp P (prngTargetIface ℓ Pt) hw0 n q qcPrng (dynFig8RedPRNGAuth (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL t) xS) ∧
    (∀ stage la j tL t, F.redFSAuth stage la j tL t = f8Comp P (fsaeadHeaderIface ℓ Pt) hw0 n q qcFs (dynFig8RedFSAuth (Pt := Pt) ℓ P.C P.Dh P.encPt P.encT P.lam qep q stage la j tL t) xS) ∧
    (∀ tL i, F.redCKAPriv tL i = f8Comp P (ckaTargetIface ℓ Pt) hw0 n q qcCka (dynFig8RedCKAPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i) xS) ∧
    (∀ tL i, F.redCKAPrivU tL i = f8Comp P (ckaTargetIface ℓ Pt) hw0 n q qcCka (dynFig8RedCKAPrivU (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i) xS) ∧
    (∀ tL i, F.redPRNGPriv tL i = f8Comp P (prngTargetIface ℓ Pt) hw0 n q qcPrng (dynFig8RedPRNGPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q tL i) xS) ∧
    (∀ i, F.redFSPriv i = f8Comp P (fsaeadHeaderIface ℓ Pt) hw0 n q qcFs (dynFig8RedFSPriv (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i) xS) ∧
    (∀ i, F.redFSPrivCoin i = f8Comp P (fsaeadHeaderIface ℓ Pt) hw0 n q qcFs (dynFig8RedFSPrivCoin (Pt := Pt) ℓ P.C P.K P.Dh P.encPt P.encT P.decT P.lam qep q i) xS) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Fig8Helpers

/-! ## §4. `SessionFig8PhaseSpecs` Bundle & All `10 / 10` Slice `s3` Closers -/

/-- Complete `10 / 10` Slice `s3` (`Fig8RAMReds`, `#40–#49`) phase-specification record matching
`BankedSessionSpecs.SessionRedsPhaseSpecs` verbatim. -/
structure SessionFig8PhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (F : Fig8RAMReds)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  challSim :
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl F.challSim
      (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True) bPrim
  privRedB : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.privRedB i)
      (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True) bPrim
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redCKAAuth tL)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (PrngG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redPRNGAuth tL t)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
      tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
      j ≤ q →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redFSAuth stage la j tL t)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redCKAPriv tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (CkaG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 * q) (q + 2)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redCKAPrivU tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (PrngG Pt)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2)))
      (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redPRNGPriv tL i)
      (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim
  redFSPriv : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redFSPriv i)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim
  redFSPrivCoin : ∀ i < qep + 2,
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (F.redFSPrivCoin i)
      (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True) bPrim

attribute [local irreducible]
  dynSessionRAMRedsTight
  dynFig8CompiledReds
  dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight
  compileDynFig8Red
  dynFig8ChallSim
  dynFig8PrivRedB
  dynFig8RedCKAAuth
  dynFig8RedCKAPriv
  dynFig8RedCKAPrivU
  dynFig8RedPRNGAuth
  dynFig8RedPRNGPriv
  dynFig8RedFSAuthExt
  Computational.Proofs.WordRAM.Session.DynIdBase.elimDynComp
  dynFig8RedFSPriv
  dynFig8RedFSPrivCoin

/-- **All `10 / 10` Slice `s3` (`#40–#49`) unconditional `SessionFig8PhaseSpecs`** on
`(dynSessionRAMRedsTight …).fig8`. -/
theorem dynSessionRAMRedsTight_fig8_phaseSpecs {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl := by rfl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams (dynFig8XS ℓ n_red q)
    SessionFig8PhaseSpecs ℓ Pt w n_red qep q primImpl D.fig8
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro D
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  have hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hFlds := dynFig8_fields_eq P hw0 n_red qep q hop2PrgParams hop2PrfParams (dynFig8XS ℓ n_red q)
  dsimp only [P, f8Comp] at hFlds
  have hSem := fun idA idB => dynFig8_semanticQOut_clamped (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
    (decT := decT) (lam := lam) (qep := qep) (q := q) n_red idA idB
  have hNCh : ∀ {ιW : Type} {W : OracleSpec ιW} {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)}
      (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal).Tag),
      (∀ g₀, g ≠ .inr (.inr g₀)) → isNonChalTag g := by
    rintro _ _ _ (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg _ rfl
  have hCkaPhases := fun (R₀ : f8Red P (ckaTargetIface ℓ Pt)) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) x Q_dom hqBuf =>
    dynFig8_cka_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam R₀ hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (ansG_in := sessFig8AnsCap ℓ q n_red) (ansG_out := fun _ => ckaPrngAnsCap)
      (fun _ => by dsimp [ckaPrngAnsCap]; decide) (fun _ => le_rfl) x (sessFig8QPred ℓ n_red) (fun _ _ => True) Q_dom
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (CkaG Pt) sessQueryMaxCka (fun _ => True))
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf
  have hPrngPhases := fun (R₀ : f8Red P (prngTargetIface ℓ Pt)) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) x Q_dom hqBuf =>
    dynFig8_prng_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam R₀ hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (ansG_in := sessFig8AnsCap ℓ q n_red) (ansG_out := fun _ => ckaPrngAnsCap)
      (fun _ => by dsimp [ckaPrngAnsCap]; decide) (fun _ => le_rfl) x (sessFig8QPred ℓ n_red) (fun _ _ => True) Q_dom
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PrngG Pt) sessQueryMaxPrng (fun _ => True))
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf
  have mkF8 := fun R₀ => compileDynFig8Red_f8_sessAdv1Spec (qep := qep) hWin hℓ hq32 hW hLaw hPtF P primImpl (fig8XSTight_le_dynFig8XS ℓ n_red q) R₀
  have mkCka := fun R₀ hCaps hPL hQP hNat hEval hTight hOps =>
    compileDynFig8Red_unclamped_sessAdv1Spec (qep := qep) (qOut := min (2 * q) (q + 2)) hWin hℓ hq32 hW hPtF P
      (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ _ (fun g₀ x' v => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' v)
      ckaAnsBudget sessQueryMaxCka (cka_shortAnsAt_iff hPtLe) hPrim R₀ hCaps hPL hQP hNat hEval hTight (hCkaPhases R₀ hOps)
  have mkPrng := fun {qOut : ℕ} R₀ hCaps hPL hQP hNat hEval hTight hOps =>
    compileDynFig8Red_unclamped_sessAdv1Spec (qep := qep) (qOut := qOut) hWin hℓ hq32 hW hPtF P
      (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ _ (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
      prngAnsBudget sessQueryMaxPrng prng_shortAnsAt_iff hPrim R₀ hCaps hPL hQP hNat hEval hTight (hPrngPhases R₀ hOps)
  have mkFs := fun R₀ => compileDynFig8Red_fs_sessAdv1Spec (qep := qep) hWin hℓ hq32 hW hLaw hPtF P hPrim R₀
  dsimp only [P, f8BaseI, f8ReFn, f8JRe, f8Red, f8RRe, f8Comp] at mkF8 mkCka mkPrng mkFs
  refine
    { challSim := by
        rw [hFlds.1]
        exact mkF8 _ (dynFig8ChallSim_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam _)
          (dynFig8ChallSim_redOps ℓ C K Dh encPt encT decT lam qep q)
          (redLoopQueriesIn_isNonChalTag (fun g hg => hNCh g (fun _ h => hg (h ▸ rfl)))
            (dynFig8ChallSim_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q _))
          (dynFig8ChallSim_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q)
          (dynFig8ChallSim_queryPkg hw0 C K Dh encPt encT decT lam qep q)
          (by unfold dynFig8ChallSim
              exact dynSinglePair_qGame_total_le_q hw0 P q (dynSinglePair_challSim (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
                (by rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
                    split_ifs <;> rw [v1SessionRedsHaltedRaw_eq] <;> dsimp only [clampSessionCostedReductions, clampFig8CostedReds, fig8RedsInst] <;>
                      exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.challSimProg_totalQueries])))
          (fun idA idB => dynChallSim_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam)
          (fun idA idB => dynChallSim_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam)
      privRedB := fun i hi => by
        rw [hFlds.2.1 i]
        exact mkF8 _ (dynFig8PrivRedB_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8PrivRedB_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag (fun g hg => hNCh g (fun _ h => hg (h ▸ rfl)))
            (dynFig8PrivRedB_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          (dynFig8PrivRedB_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i (Nat.lt_succ_of_lt hi))
          (dynFig8PrivRedB_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (by unfold dynFig8PrivRedB
              exact dynSinglePair_qGame_total_le_q hw0 P q (dynSinglePair_privRedB (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)
                (by rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily; split_ifs
                    · rw [v1SessionRedsHaltedRaw_eq]; exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.privRedBProg_totalQueries])
                    · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]; split_ifs
                      · exact compileSmAtomic_totalQueries_le P _ _ (by rw [CryptoGames.SM.privRedBProg_totalQueries])
                      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]))
          (fun idA idB => dynPrivRedB_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
          (fun idA idB => dynPrivRedB_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
      redCKAAuth := fun tL htL => by
        rw [hFlds.2.2.1 tL]
        exact mkCka _ (dynFig8RedCKAAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam tL htL _)
          (dynFig8RedCKAAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL htL)
          (dynFig8RedCKAAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q tL htL)
          (fun idA idB => dynRedCKAAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL)
          (fun idA idB X hX => (hSem idA idB).redCKAAuth tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAAuth_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL)
          (dynFig8RedCKAAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL)
      redPRNGAuth := fun tL t htL ht => by
        rw [hFlds.2.2.2.1 tL t]
        exact mkPrng _ (dynFig8RedPRNGAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam tL htL t ht _)
          (dynFig8RedPRNGAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL htL t (Finset.mem_Ico.1 ht).2)
          (dynFig8RedPRNGAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q tL htL t ht)
          (fun idA idB => dynRedPRNGAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL t ht)
          (fun idA idB X hX => (hSem idA idB).redPRNGAuth tL htL t ht X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedPRNGAuth_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL t ht)
          (dynFig8RedPRNGAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL t)
      redFSAuth := fun stage la j tL t htL ht hj_le => by
        have hj : j < q + 1 := Nat.lt_succ_of_le hj_le; rw [hFlds.2.2.2.2.1 stage la j tL t]
        exact mkFs _ (dynFig8RedFSAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam stage la j hj tL htL t ht _)
          (dynFig8RedFSAuth_redOps_noInh (qep := qep) (q := q) P stage la j tL t)
          (redLoopQueriesIn_isNonChalTag (fun g hg => hNCh g (fun _ h => hg (h ▸ rfl)))
            (dynFig8RedFSAuth_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j tL t _))
          (dynFig8RedFSAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q stage la j tL t htL)
          (dynFig8RedFSAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q stage la j hj tL htL t ht)
          (fun idA idB => dynRedFSAuth_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL t ht j hj stage la)
          (fun idA idB X hX => (hSem idA idB).redFSAuth tL htL t ht j hj stage la X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedFSAuth_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT decT lam stage la j tL t htL ht hj)
      redCKAPriv := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.1 tL i]
        exact mkCka _ (dynFig8RedCKAPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedCKAPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedCKAPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedCKAPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (fun idA idB X hX => (hSem idA idB).redCKAPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAPriv_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (dynFig8RedCKAPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i)
      redCKAPrivU := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.2.1 tL i]
        exact mkCka _ (dynFig8RedCKAPrivU_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedCKAPrivU_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedCKAPrivU_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedCKAPrivU_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (fun idA idB X hX => (hSem idA idB).redCKAPrivU i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAPrivU_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (dynFig8RedCKAPrivU_redOps ℓ C K Dh encPt encT decT lam qep q tL i)
      redPRNGPriv := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.2.2.1 tL i]
        exact mkPrng _ (dynFig8RedPRNGPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedPRNGPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedPRNGPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedPRNGPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (fun idA idB X hX => (hSem idA idB).redPRNGPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedPRNGPriv_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi tL htL)
          (dynFig8RedPRNGPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i)
      redFSPriv := fun i hi => by
        rw [hFlds.2.2.2.2.2.2.2.2.1 i]
        exact mkFs _ (dynFig8RedFSPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8RedFSPriv_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag (fun g hg => hNCh g (fun _ h => hg (h ▸ rfl)))
            (dynFig8RedFSPriv_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          ((dynFig8RedFSPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i (Nat.lt_succ_of_lt hi)).mono (by omega))
          (dynFig8RedFSPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (fun idA idB => dynRedFSPriv_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
          (fun idA idB X hX => (hSem idA idB).redFSPriv i hi X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => by
            rw [show dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i =
              dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPriv i) by unfold dynFig8RedFSPriv; rfl]
            exact dynRedFSPriv_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT decT lam i hi)
      redFSPrivCoin := fun i hi => by
        rw [hFlds.2.2.2.2.2.2.2.2.2 i]
        exact mkFs _ (dynFig8RedFSPrivCoin_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8RedFSPrivCoin_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag (fun g hg => hNCh g (fun _ h => hg (h ▸ rfl)))
            (dynFig8RedFSPrivCoin_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          ((dynFig8RedFSPrivCoin_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i (Nat.lt_succ_of_lt hi)).mono (by omega))
          (dynFig8RedFSPrivCoin_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (fun idA idB => dynRedFSPrivCoin_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam i hi)
          (fun idA idB X hX => (hSem idA idB).redFSPrivCoin i hi X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => by
            rw [show dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i =
              dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) by unfold dynFig8RedFSPrivCoin; rfl]
            exact dynRedFSPrivCoin_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT decT lam i hi) }

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8
