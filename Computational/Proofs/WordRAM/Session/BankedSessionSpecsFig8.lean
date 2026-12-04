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

/-! ## §1. Predicate, Answer-Cap, Fuel-Sum, & Syntactic `#40/#41` `qGame ≤ q` Bridges -/

private theorem sessFig8QPred_to_defs {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    {t : (Fig8G Pt ℓ).Domain} (h : sessFig8QPred ℓ n t) :
    Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n t := by
  rcases t with (((_ | _) | _) | _) | _ <;> exact h

private theorem sessFig8QPred_of_defs {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    {t : (Fig8G Pt ℓ).Domain} (h : Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n t) :
    sessFig8QPred ℓ n t := by
  rcases t with (((_ | _) | _) | _) | _ <;> exact h

private theorem sessFsQPred_of_defs {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    {t : (FsG Pt ℓ).Domain} (h : Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n t) :
    sessFsQPred ℓ n t := by
  rcases t with ((((_ | _) | _) | _) | _) | _ <;> exact h

private theorem sessChalQDomWhere_of_defs {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    {qPred₁ qPred₂ : W.Domain → Prop} (hImp : ∀ wq, qPred₁ wq → qPred₂ wq)
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote)
    (h : Fig8DynTightOutAndQDomDefs.sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hI n_out qPred₁ g x) :
    sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out qPred₂ g x := by
  rcases g with _ | (_ | g₀)
  · trivial
  · trivial
  · exact ⟨h.1, hImp _ h.2⟩

private theorem sessFig8QPred_to_fig8QinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) {t : (Fig8G Pt ℓ).Domain} (ht : sessFig8QPred ℓ n t) :
    fig8QinOf Pt ℓ w n t := by
  obtain ⟨hFit, _, hNat60⟩ := ht
  have hpow : 2 ^ 60 ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (le_trans (by decide : 60 ≤ 64) hWin.1)
  have hLpub : ∀ pub, Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
      (lpubT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.lpubV pub) := by
    rintro ⟨_, _, _, _ | _⟩ <;> exact ⟨trivial, trivial, trivial, trivial⟩
  have hOptBV : ∀ r : Option (BitVec 256),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
        (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) r := by rintro (_ | _) <;> exact trivial
  have hCt : ∀ (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt),
      c.1.1 < 2 ^ w → c.2.1 < 2 ^ w →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit w
        (fig8CtT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fig8CtV c) := by
    rintro ⟨⟨_, _ | _⟩, _, _⟩ h1 h2 <;> exact ⟨⟨h1, trivial⟩, h2, ⟨trivial, trivial⟩, trivial⟩
  refine ⟨?_, by rcases t with (((_ | _) | _) | _) | _ <;> exact hFit⟩
  rcases t with (((⟨_, ⟨pub, _⟩, r⟩ | ⟨_, ⟨pub0, _⟩, ⟨pub1, _⟩, r⟩) | ⟨_, c⟩) | ⟨_, c⟩) | _
  · exact ⟨trivial, ⟨hLpub pub, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, ⟨hLpub pub0, trivial⟩, ⟨hLpub pub1, trivial⟩, hOptBV r⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact ⟨trivial, hCt c (lt_of_lt_of_le hNat60.1 hpow) (lt_of_lt_of_le hNat60.2 hpow)⟩
  · exact trivial

private theorem fig8AnsCap_le_sessFig8AnsCap {ℓ q n : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (t : (Fig8G Pt ℓ).Domain) :
    fig8AnsCap ℓ q n (fig8OfQ ℓ Pt t).1 ≤ sessFig8AnsCap ℓ q n t := by
  rcases t with (((_ | _) | _) | _) | _ <;> exact le_rfl

private theorem sessFig8AnsCap_toQ_le {ℓ q n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (g₀ : SMTag) (x' : ((fig8SmIface ℓ Pt).dom g₀).denote) :
    sessFig8AnsCap ℓ q n ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀ := by
  cases g₀ <;> exact le_rfl

private theorem sessFsAnsCap_toQ_le {ℓ q n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (g₀ : FSAEADTag)
    (x' : ((fsaeadHeaderIface ℓ Pt).dom g₀).denote) :
    sessFsAnsCap ℓ q n ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n g₀ := by
  have hFsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  cases g₀
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · dsimp only [fsaeadHeaderWireBij, Computational.Proofs.WordRAM.Session.Fig8WireBij.fsHdrToQ,
      sessFsAnsCap, fsAnsCap]
    have := Nat.mul_le_mul_left (2 ^ 25) (Nat.add_le_add_right hFsQ 1); omega
  · exact le_rfl
  · exact le_rfl

private theorem isQueryBoundP_to_f8Class {ℓ n q : ℕ} {Pt : Type} [DecidableEq Pt]
    {X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool}
    (hX : IsQueryBoundP X (fun qy => qy.isRight = true) q) :
    (qbClasses Pt ℓ n q).f8 X :=
  hX.of_imp (by rintro (_ | _) h <;> [cases h; rfl])

/-- Unified `700`/`930` `sessPhaseTimeK` fuel-sum bound for `compileDynFig8Red`. -/
private theorem compileDynFig8Red_time_le_sessPhaseTimeK {ℓ w n_red qep q kSlope xS cMul cAdd : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hMul : cMul ≤ 480) (hAdd : cAdd ≤ 1000)
    (hxS : xS ≤ (kSlope - 330) * n_red + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2))
    (hkLo : 700 ≤ kSlope)
    (hPhase :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))) (cMul * fig8SrcCap q + cAdd)) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ xS
    T.tInit + q * T.tStep + T.tFin ≤
      sessPhaseTimeK kSlope ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  intro hw0 T
  obtain ⟨hcI, hcS, hcF⟩ := hPhase
  have hw192 : w ≤ 192 := hWin.2
  have hcap := fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)
  have htd : fig8StepTD ℓ w n_red ≤ 134 * n_red + 2 ^ 32 := by
    dsimp only [fig8StepTD, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]; omega
  have hts : fig8StepTS ℓ w n_red q ≤ 192 * n_red + 3776 * 2 ^ 28 * (q + 2) + 2 ^ 38 := by
    unfold fig8StepTS
    have hw' : 2 * (9 * w + 160) ≤ 3776 := by omega
    have hm := Nat.mul_le_mul hw'
      (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hℓ.le) (2 ^ 28 * (q + 2)))
    have h1 : 3776 * (48 * 10 ^ 6 + 2 ^ 28 * (q + 2)) =
        3776 * 48 * 10 ^ 6 + 3776 * 2 ^ 28 * (q + 2) := by ring
    have h2 : 96 * (48 * ℓ + 2 ^ 26) + 2048 ≤ 96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048 := by linarith
    have h3 : 3776 * 48 * 10 ^ 6 + (96 * (48 * 10 ^ 6 + 2 ^ 26) + 2048) ≤ 2 ^ 38 := by norm_num
    linarith
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  dsimp only [reSampR] at hcI hcS hcF
  rw [cost_reSampC f RL.init] at hcI
  rw [cost_reSampC f RL.handle] at hcS
  rw [cost_reSampC f RL.finish] at hcF
  have hC : cMul * fig8SrcCap q + cAdd ≤ 480 * (29000000 * (q + 2)) + 1000 :=
    Nat.add_le_add (Nat.mul_le_mul hMul hcap) hAdd
  have hI_le : 35 * RL.init.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hS_le : 35 * RL.handle.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hF_le : 35 * RL.finish.cost ≤ 16800 * (29000000 * (q + 2)) + 35000 := by omega
  have hstep_le : T.tStep ≤
      kSlope * n_red + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.handle.cost + xS) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    have hkn : (kSlope - 330) * n_red + 330 * n_red = kSlope * n_red := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hqm : q * T.tStep ≤
      kSlope * (q * n_red) + (16800 * 29000000 + 2 ^ 42 + 3776 * 2 ^ 28) * (q * q + 2 * q) +
        2 ^ 41 * q :=
    (Nat.mul_le_mul_left q hstep_le).trans (by ring_nf; exact le_rfl)
  have hinit_le : T.tInit ≤
      326 * n_red + (16800 * 29000000 + 2 ^ 32 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 41 := by
    change (1 + (fig8StepTD ℓ w n_red + 5)) + (35 * RL.init.cost + dynFig8XI ℓ q) +
        (7 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XI, fig8XI]; omega
  have hfin_le : T.tFin ≤
      326 * n_red + (16800 * 29000000 + 3776 * 2 ^ 28) * (q + 2) + 2 ^ 39 := by
    change (fig8StepTD ℓ w n_red + 5) + (35 * RL.finish.cost + dynFig8XF) +
        (3 + (2 + fig8StepTS ℓ w n_red q)) + 1 ≤ _
    dsimp only [dynFig8XF, fig8XF]; omega
  dsimp only [sessPhaseTimeK]
  have hsq : (q + 3) ^ 2 = q * q + 6 * q + 9 := by ring
  have hnr : kSlope * (q + 1) * (n_red + 1) =
      kSlope * (q * n_red) + kSlope * n_red + kSlope * q + kSlope := by ring
  have h652 : 652 * n_red ≤ kSlope * n_red := Nat.mul_le_mul_right n_red (by omega)
  rw [hsq, hnr]; omega

private theorem sessPhaseTimeK_930_le_std (ℓ q qF c_map n_red : ℕ) :
    sessPhaseTimeK 930 ℓ q qF c_map n_red ≤ sessPhaseTimeStd ℓ q qF c_map n_red := by
  unfold sessPhaseTimeK sessPhaseTimeStd
  have hm := Nat.mul_le_mul_right (n_red + 1)
    (Nat.mul_le_mul_right (qF + 1) (by decide : 930 ≤ 1024))
  exact Nat.add_le_add_right (Nat.add_le_add_left hm _) 1024

private theorem cost480_le_fig8PhaseCostCap {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    480 * fig8SrcCap q + 1000 ≤
      Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q := by
  have hcap := fig8SrcCap_le_linear (q_lt_two_pow_192_of_hq32 hq32)
  unfold Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap
  exact (show 480 * fig8SrcCap q + 1000 ≤ (480 * 29000000 + 1000) * (q + 2) by omega).trans
    (Nat.mul_le_mul_right (q + 2) (by decide))

private theorem dynSinglePair_queries_eq_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {idA idB : IdentityKey}
    {R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hp : DynSinglePair idA idB R_def R_id) :
    (dynFig8SingleRed R_def).init.queries (fun _ => 1) (fun _ => 0) =
      R_id.init.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).handle.queries (fun _ => 1) (fun _ => 0) =
      R_id.handle.queries (fun _ => 1) (fun _ => 0) ∧
    (dynFig8SingleRed R_def).finish.queries (fun _ => 1) (fun _ => 0) =
      R_id.finish.queries (fun _ => 1) (fun _ => 0) := by
  cases hp with
  | splitTail σ tail hdl fin =>
      refine ⟨?_, rfl, rfl⟩
      dsimp only [dynFig8SingleRed, dynPureAuxInit, dynPureAuxBind]
      simp only [Comp.queries, zero_add]
      exact comp_renameM_queries_eq _ _ tail _
  | dummyRet hdl fin _ _ =>
      refine ⟨?_, rfl, rfl⟩
      change (Comp.bind (.ret (.snd .v0)) (.ret (.pair .unit .unit)) :
        Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
          [dynInTy .unit] (.prod .unit .unit)).queries (fun _ => 1) (fun _ => 0) = 0
      simp [Comp.queries]

private theorem compileSmAtomic_totalQueries_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (R) {qRun b : ℕ} (hR : R.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ b) :
    (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤
      b := by
  unfold compileSmAtomic guardRed
  split_ifs
  · refine (compilePureAuxRed_totalQueries_le _ _ R _ _ _ _ ?_ ?_ qRun).trans hR
    · intro s; cases s <;> simp [smPureAuxBundle, smSampMacro, Comp.queries]
    · intro g; cases g <;> simp [Comp.queries]
  · simp [dummyRed, CostedReduction.totalQueries, Comp.queries]

private theorem dynChallSim_qGame_total_le_q {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)
      (fig8ToSessOps K decT (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)))
    let wG := wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)) f
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.init +
      q * Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle +
      Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish ≤ q := by
  intro f R_re wG J_re
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := K) (decT := decT) hw0 (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
  have hdyn := dynSinglePair_queries_eq_local
    (dynSinglePair_challSim (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
  have hq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam qep q).fig8.challSim.totalQueries (fun _ => 1) (fun _ => 0) q ≤ q := by
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
    split_ifs <;> rw [v1SessionRedsHaltedRaw_eq] <;>
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, fig8RedsInst] <;>
      exact compileSmAtomic_totalQueries_le C Dh encPt encT _ lam _
        (by rw [CryptoGames.SM.challSimProg_totalQueries])
  dsimp only [CostedReduction.totalQueries] at hq
  have h1 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.init = _ := hre.1.trans hdyn.1
  have h2 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle = _ := hre.2.1.trans hdyn.2.1
  have h3 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish = _ := hre.2.2.trans hdyn.2.2
  rw [h1, h2, h3]; exact hq

private theorem dynPrivRedB_qGame_total_le_q {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q i : ℕ) :
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)
      (fig8ToSessOps K decT (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)))
    let wG := wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)) f
    Comp.queries (I := J_re) wG (fun _ => 0) R_re.init +
      q * Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle +
      Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish ≤ q := by
  intro f R_re wG J_re
  have hre := reSamp_liftFig8_phase_queries_wGame (W := Fig8G Pt ℓ) (I := fig8SmIface ℓ Pt)
    (K := K) (decT := decT) hw0 (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i)
  have hdyn := dynSinglePair_queries_eq_local
    (dynSinglePair_privRedB (ℓ := ℓ) C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q i)
  have hq : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT
      decT lam qep q).fig8.privRedB i).totalQueries (fun _ => 1) (fun _ => 0) q ≤ q := by
    rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
    split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]
      exact compileSmAtomic_totalQueries_le C Dh encPt encT _ lam _
        (by rw [CryptoGames.SM.privRedBProg_totalQueries])
    · rw [v1SessionRedsHaltedRaw_eq]
      dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
      split_ifs
      · exact compileSmAtomic_totalQueries_le C Dh encPt encT _ lam _
          (by rw [CryptoGames.SM.privRedBProg_totalQueries])
      · simp [dummyFig8SmRed, CostedReduction.totalQueries, Comp.queries]
  dsimp only [CostedReduction.totalQueries] at hq
  have h1 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.init = _ := hre.1.trans hdyn.1
  have h2 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle = _ := hre.2.1.trans hdyn.2.1
  have h3 : Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish = _ := hre.2.2.trans hdyn.2.2
  rw [h1, h2, h3]; exact hq

private theorem dynFig8RedFSAuth_redOps_noInh {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedOps (fun o => fig8UnliftedOpB o = true)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) :=
  redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2)
    defaultIdKey defaultIdKey
    (R := dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
    (Eq.mp (congrArg (RedOps (fun o => fig8UnliftedOpB o = true))
      (dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT
        qep q stage la j tL t).symm)
      (clamped_fig8_redFSAuth_redOps ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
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
      · ext z; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, support_bind,
          Set.mem_iUnion, ih]; exact Iff.rfl
      · ext z; simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind, support_bind,
          Set.mem_iUnion]
        constructor
        · rintro ⟨⟨a, ha⟩, _, hz⟩
          exact ⟨⟨a, (hIff gq a).1 ha⟩, by simp, (ih a) ▸ hz⟩
        · rintro ⟨⟨a, ha⟩, _, hz⟩
          exact ⟨⟨a, (hIff gq a).2 ha⟩, by simp, (ih a).symm ▸ hz⟩

private theorem phase_ansG_out_iff {ιP ιG : Type} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)]
    [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    {ans₁ ans₂ : G_out.Domain → ℕ}
    (hIff : ∀ gq (a : G_out.Range gq), ShortAnsAt G_out ans₁ gq a ↔ ShortAnsAt G_out ans₂ gq a)
    {r w : ℕ} {p : RAMProgram r} {T Q S : ℕ}
    {bPrim : Prim.Domain → ℕ} {memOK : Finset ℕ → Prop}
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
    · exact (shortAnsAt_sum_inl_iff Prim G_out bPrim ans₁ pq a).trans
        (shortAnsAt_sum_inl_iff Prim G_out bPrim ans₂ pq a).symm
    · exact (shortAnsAt_sum_inr_iff Prim G_out bPrim ans₁ gq a).trans
        ((hIff gq a).trans (shortAnsAt_sum_inr_iff Prim G_out bPrim ans₂ gq a).symm)
  let rec goHalt {fuel : ℕ} {c : RAMCfg r}
      (hr : MainSecurity.ramRunHaltsAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₁) memOK
        post fuel c) :
      MainSecurity.ramRunHaltsAt (Prim + G_out) w p T Q S (ansBudgetSum bPrim ans₂) memOK
        post fuel c :=
    match fuel with
    | 0 => hr
    | _ + 1 =>
      ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, fun st hst => by
        rw [← supportAnsAt_eq_of_shortAnsAt_iff hSumIff] at hst
        have h6 := hr.2.2.2.2.2 st hst
        cases st with
        | fault => exact h6 | next _ => exact goHalt h6 | halt _ _ => exact h6⟩
  let rec goCanon {fuel : ℕ} {c : RAMCfg r}
      (hc : MainSecurity.ramCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₁)
        fuel c) :
      MainSecurity.ramCanonQueriesWhere (Prim + G_out) w qBufOK p T (ansBudgetSum bPrim ans₂)
        fuel c :=
    match fuel with
    | 0 => trivial
    | _ + 1 =>
      ⟨hc.1, fun st hst => by
        rw [← supportAnsAt_eq_of_shortAnsAt_iff hSumIff] at hst
        have h2 := hc.2 st hst
        cases st with
        | next _ => exact goCanon h2 | fault => trivial | halt _ _ => trivial⟩
  have goSplit : ∀ {α : Type} (oa : OracleComp (unifSpec + (Prim + G_out)) α) {qP wE qG : ℕ},
      SplitQWithin w bPrim ans₁ qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ans₁)) oa) qP wE qG →
      SplitQWithin w bPrim ans₂ qs.bPrimWords
        (simulateQ (restrictAnsAt (spec := Prim + G_out) (ansBudgetSum bPrim ans₂)) oa) qP wE qG := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; trivial
    | query_bind q mx ih =>
        intro qP wE qG hs
        rcases q with u | (pq | gq)
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, SplitQWithin] at hs ⊢
          exact fun u' => ih u' (hs u')
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
            bind_assoc, Function.comp_def, pure_bind, SplitQWithin] at hs ⊢
          exact ⟨hs.1, hs.2.1, fun a => ih a.1 (hs.2.2 ⟨a.1, (hSumIff (.inl pq) a.1).2 a.2⟩)⟩
        · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsAt, map_eq_bind_pure_comp,
            bind_assoc, Function.comp_def, pure_bind, SplitQWithin] at hs ⊢
          exact ⟨hs.1, fun a => ih a.1 (hs.2 ⟨a.1, (hSumIff (.inr gq) a.1).2 a.2⟩)⟩
  obtain ⟨⟨c₀, hL, hR⟩, hC, hS⟩ := h
  exact ⟨⟨c₀, hL, goHalt hR⟩, fun c hLc => goCanon (hC c hLc), goSplit _ hS⟩

private theorem cka_shortAnsAt_iff {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (gq : (CkaG Pt).Domain) (a : (CkaG Pt).Range gq) :
    ShortAnsAt (CkaG Pt) (fun _ => ckaPrngAnsCap) gq a ↔ ShortAnsAt (CkaG Pt) ckaAnsBudget gq a := by
  unfold ShortAnsAt; rw [ckaG_sigma_split, List.length_append]
  have := cka_range_bits_le_2048 hPtLe gq a; dsimp only [ckaPrngAnsCap, ckaAnsBudget] at *; omega

private theorem prng_shortAnsAt_iff {Pt : Type} [BitCodec Pt]
    (gq : (PrngG Pt).Domain) (a : (PrngG Pt).Range gq) :
    ShortAnsAt (PrngG Pt) (fun _ => ckaPrngAnsCap) gq a ↔
      ShortAnsAt (PrngG Pt) prngAnsBudget gq a := by
  unfold ShortAnsAt; rw [prngG_sigma_split, List.length_append]
  have := prng_range_bits_le_2048 gq a; dsimp only [ckaPrngAnsCap, prngAnsBudget] at *; omega

private theorem clamped_fig8_fs_hQOutSem {ℓ w n_red qep q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n_red g₀)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      RedLoopQueriesIn isNonChalTag
        (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))))
    (hPhaseLe :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))) (480 * fig8SrcCap q + 1000))
    (hNat6 : ∀ (idA idB : IdentityKey),
      let hw0 := pos_of_ramWordWindow hWin
      let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
        (fig8StepTS ℓ w n_red q)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
      ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
          E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
          (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → fig8QinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
            Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → fig8QinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ dynFig8XS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
        (∀ k tq s, k < q → fig8QinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      n_red q qc R_dyn (dynFig8XS ℓ n_red q)
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, BankedSessionSpecs.AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red)
        (sessFig8QPred ℓ n_red) (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := FsG Pt ℓ) ansG_out)
            (simulateQ (simPrimAdv primImpl (FsG Pt ℓ))
              (T.evalKernel w RAMMacros.none
                (advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  intro hw0 qc T
  let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
    (fig8StepTS ℓ w n_red q)
  refine clamped_sess_hQOutSem_of_desSer hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt)
    (fsaeadHeader_fwdU ℓ Pt) qc hPrim R_dyn cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
    (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
    (fig8QinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red) (sessFig8QPred ℓ n_red)
    (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) T ?_ ?_ hEvalQOut
  · change compileRedB 35 w _ _ _ _ = _
    exact (compileRedB_reSampR f 35 w _ _ _ _).symm.trans
      (congrArg _ (nativeRC_reSampR f _ _ _ _ _ _ _ _ _ _).symm)
  · intro idA idB
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let _ := BR.domCodec; let _ := BR.pairCodec
    let e := WireIso.ofBij BR
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
    let A₀ : AnsPred J_re := fsAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
    let clFn := fsClampFn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 fsCapNat
    have hPt := (ptBitsOf_spec hPtF).2
    have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
    have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW
    have hcapNat := fits_fsCapNat hWin
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ :=
      hNat6 idA idB
    have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
    obtain ⟨XI, hXI, hXI_le⟩ := hNat.xInit
    have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re :=
      fig8RedGenOK1_fs_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R_dyn hOps
    have hROps := reSamp_liftFig8_redOps f hOps
    have hQFlat := reSamp_liftFig8_queriesIn_flat f R_dyn
    have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t')
        he' => compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide)
          (by have := hWin.2; omega) RAMMacros.none e' he'
    have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
    have hqcOK := fsSessQueryCode_opCap_okOn (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag
      hcapNat hLaw hPt RAMMacros.none
    have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K)
      (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hw0 hcapOp hcapTag hcapNat hLaw hPt
    have hEC_eq := reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
    have hEqNC : ∀ (g : J_re.Tag) (x' : (J_re.dom g).denote) (y' : (J_re.cod g).denote),
        isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y') :=
      fsAnsA₀_eq_on_nonChal (ℓ := ℓ) (w := w) (capNat := fsCapNat) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n_red)
    have hIdNC : ∀ (g : J_re.Tag) (x' : (J_re.dom g).denote) (y' : (J_re.cod g).denote),
        isNonChalTag g → clFn g x' y' = y' :=
      fsClampFn_eq_on_nonChal (ℓ := ℓ) (capNat := fsCapNat) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0
    have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
      hbPrim_le ansG_out
    obtain ⟨hcI, hcS, hcF⟩ := hPhaseLe.mono (cost480_le_fig8PhaseCostCap hq32)
    obtain ⟨hDSGI, hStepB, hFinB⟩ := fig8_desSerOKG_3phases hWin hPtF hℓ hW
      (fsaeadHeaderWireBij ℓ Pt) qc Ans R_dyn (dynFig8XS ℓ n_red q) le_rfl hGen ((idA, idB), ())
      (fig8QinOf Pt ℓ w n_red) (fig8QinOf_hQin (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red))
      hNat.layInit hNat.layStep hNat.layFin hcI hcS hcF Reach_dyn XI hXI XS hXS XF hXF hOutM
    refine ⟨Ans, A₀, clFn, Reach_dyn, XI, XS, XF, hIdNC, ?_, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl
        hXI hROps.1 hQFlat.init (noChalInLoops_of_loopQueriesIn hNoChal.1),
      ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl
        hXS hROps.2.1 hQFlat.handle (noChalInLoops_of_loopQueriesIn hNoChal.2.1),
      ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl
        hXF hROps.2.2 hQFlat.finish (noChalInLoops_of_loopQueriesIn hNoChal.2.2),
      hXI_le, hRB.fitsInit, hRB.reachInit, hDSGI,
      fun k t snap s hk ht hinv hR =>
        ⟨hXS_le k t s hk ht hR, hFitsS k t s hk ht hR, hRB.reachStep k s hk hR t ht,
         desSerOKG_mono_gsupp (hStepB k hk snap s hinv hR t ht) fun p v hv ⟨hout, hinv'⟩ =>
           let ⟨hm, hbnd⟩ := hOutM k t s hk ht hR v hv
           ⟨(fig8RMatch_pair_encode_and_len hLaw t v.1 p.1 hout hm hbnd).2.2, hinv'⟩⟩,
      fun k snap s b hk hinv hR =>
        ⟨hXF_le k s b hk hR, hFitsF k s b hk hR, hFinB k hk snap s hinv b⟩⟩
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) e
        (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (fsAnsCap ℓ q n_red g₀) (hansG_hi g₀) x' y' hS

/-! ## §3. Unified Opaque-`R_dyn` `SessAdv1Spec` Assemblers -/

/-- Polymorphic phase-packaging helper turning `NatCodecHolesRB` + `DynFig8TightExtra` + a 3-phase
closer into `SessAdv1Spec` for any challenger `W` (`Fig8G`, `CkaG`, `PrngG`, `FsG`). -/
private theorem compileDynFig8Red_sessAdv1Spec_core {ℓ w n_red qep q qOut xS_run xS_comp : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin))))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ)
    (qPredOut qPredOutD : W.Domain → Prop) (hPredImp : ∀ wq, qPredOutD wq → qPredOut wq)
    (tBound : ℕ) (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hxS_lo : xS_run ≤ xS_comp) (hxS_hi : xS_run ≤ dynFig8XS ℓ n_red q)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hCaps : Fig8TransducerCodeCaps
      (compileDynFig8Red C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin) n_red q
        qc R_dyn xS_comp))
    (hTimeSum :
      let T_run := compileDynFig8Red C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
        n_red q qc R_dyn xS_run
      T_run.tInit + q * T_run.tStep + T_run.tFin ≤ tBound)
    (hPhaseLe :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
      PhaseLe (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))) (480 * fig8SrcCap q + 1000))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) W C K Dh encPt encT decT lam I_chal
      qep q R_dyn)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
        (fig8StepTS ℓ w n_red q)
      ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
          E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
          (dynFig8XI ℓ q) xS_run fig8XF (fig8Delta ℓ w n_red q)
          ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS_run) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K idA idB Dh encPt encT
        decT lam wb Ans (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) n_out qPredOutD R_dyn)
    (hPhasesClosed :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      letI := BR.domCodec
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let T_run := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_run
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := xS_run / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
      ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
        (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop),
        (∀ (g : J_re.Tag) x', Q_dom g x' →
          stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.init) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.handle) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.finish) →
        R_re.init.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        R_re.handle.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        R_re.finish.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
          (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS_run)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1 ∧
          ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
            v.1).length ≤ sessFig8AnsCap ℓ q n_red t ∧ True ∧ Reach k v.2) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → Reach k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
        Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
          (wireEval R_re.init (.cons x .nil)) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
        (∀ k s b, k ≤ q → Reach k s →
          Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
            (wireEval R_re.finish (.cons s (.cons b .nil)))) →
        ∃ Invx : ℕ → RAMSnapshot T_run.r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.initP T_run.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty T_run.r) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.initP T_run.tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (RAMSnapshot.empty T_run.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T_run.initP T_run.tInit Q_init (RAMSnapshot.empty T_run.r) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T_run.r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8AnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.handleP T_run.tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                T_run.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T_run.r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.finishP T_run.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.finishP T_run.tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T_run.finishP T_run.tFin Q_fin snap [b]))
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_comp
      let T_run := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_run
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := xS_run / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
      (∀ (Inv : (IdentityKey × IdentityKey) × Unit → ℕ → RAMSnapshot T.r → Prop),
        (∀ x : (IdentityKey × IdentityKey) × Unit,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T_run.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x q snap₀)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T.initP T_run.tInit Q_init (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
          (∀ fuel snap, Inv x (fuel + 1) snap →
            ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8AnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Inv x fuel snap')
                snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                T.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ fuel snap, Inv x fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T_run.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T.finishP T_run.tFin Q_fin snap [b])) →
        (∀ pq a, a ∈ support (primImpl pq) →
          ShortAnsAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) pq a) →
        ∀ (A : Unit → OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
          (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
          (∀ a, BankedSessionSpecs.AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red)
            (sessFig8QPred ℓ n_red) (A a)) →
          ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := W) ansG_out)
                (simulateQ (simPrimAdv primImpl W)
                  (T.evalKernel w RAMMacros.none
                    (advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) dIn ()) A x q)))
              (fun qy => qy.isRight = true) qOut)) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_comp
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) W (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ansG_out n_out ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q qOut (ratchetCostBudgetN q (qep + 1)) tBound primImpl T
      (sessFig8QPred ℓ n_red) qPredOut (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 T
  let T_run := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_run
  obtain ⟨⟨iP, hP, fP, hMk1, hMk2⟩, hFuelsFn⟩ :=
    compileDynFig8Red_progs_eq_xS C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn xS_run
      xS_comp
  obtain ⟨htI_le, htS_le, htF_le⟩ := hFuelsFn hxS_lo
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
    (fig8ToSessOps K decT R_dyn))
  let Q_init : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.init
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.init
      bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
  let Q_step : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.handle
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.handle
      bPrimWords := 512, wPrimExtra := xS_run / 1024 }
  let Q_fin : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.finish
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.finish
      bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
  have hPhasesAll : ∀ x : (IdentityKey × IdentityKey) × Unit,
      ∃ Invx : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T_run.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
          (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
          (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.initP T_run.tInit
          (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
          T.initP T_run.tInit Q_init (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T_run.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ sessFig8AnsCap ℓ q n_red gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                True ∧ Invx fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.handleP T_run.tStep
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx fuel snap → ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T_run.tFin Q_fin.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.finishP T_run.tFin
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T.finishP T_run.tFin Q_fin snap [b]) := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ :=
      hNatAll idA idB
    obtain ⟨ReachExtra, hQD_I, hRE_I, hExtraS, hQD_F⟩ := (hTightAll idA idB).exists_extra
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    have hRB := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.toRB (by decide) (by have := hWin.2; omega)
    have hXInit := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.xInit
    obtain ⟨XI, hXI, hXI_le⟩ := hXInit
    have hLayI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layInit
    have hLayS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layStep
    have hLayF := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layFin
    obtain ⟨hcI, hcS, hcF⟩ := hPhaseLe.mono (cost480_le_fig8PhaseCostCap hq32)
    have hReachI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachInit
    have hReachS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachStep
    have hFitsI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.fitsInit
    exact transport_transducer_progs
      (fun r initP handleP finishP =>
        ∃ Invx : ℕ → RAMSnapshot r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w initP T_run.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ())) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) initP T_run.tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ())) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            initP T_run.tInit Q_init (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ()))) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8AnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) handleP T_run.tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w finishP T_run.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) finishP T_run.tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              finishP T_run.tFin Q_fin snap [b]))
      hMk1 hMk2
      (hPhasesClosed ((idA, idB), ())
        (Fig8DynTightOutAndQDomDefs.sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) wb n_out qPredOutD)
        (fun g x' hqd => stageQBufOKWhere_of_sessChalQDomWhere hw0 wb qPredOut g x'
          (sessChalQDomWhere_of_defs wb n_out hPredImp g x' hqd))
        hLayI hLayS hLayF hcI hcS hcF
        (fun k s => Reach_dyn k s ∧ ValFitsW w (aEnc ℓ Pt) R_re.σ s ∧ ReachExtra k s)
        XI hXI hXI_le XS hXS
        (fun k t s hk ht hR => hXS_le k t s hk (sessFig8QPred_to_fig8QinOf hWin ht) hR.1)
        XF hXF (fun k s b hk hR => hXF_le k s b hk hR.1)
        (fun v hv => ⟨hReachI v hv,
          (compFitsW_val w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil)
            ⟨⟨valFitsW_idsT (by have := hWin.1; omega) idA idB, trivial⟩, trivial⟩ hFitsI v hv).2,
          hRE_I v hv⟩)
        (fun k t s hk ht hR v hv => by
          have hqIn := sessFig8QPred_to_fig8QinOf hWin ht
          obtain ⟨hm, hbnd⟩ := hOutM k t s hk hqIn hR.1 v hv
          have hvFit := compFitsW_val w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            ⟨hR.2.1, fig8QinOf_valFitsW hWin hℓ hW t hqIn, trivial⟩ (hFitsS k t s hk hqIn hR.1) v hv
          obtain ⟨hRE', hbits⟩ := (hExtraS k hk t hqIn (sessFig8QPred_to_defs ht) s hR.2.1
            hR.2.2).2 v hv hvFit hm hbnd
          exact ⟨hm, hbnd, hbits.trans (fig8AnsCap_le_sessFig8AnsCap t), trivial,
            hReachS k s hk hR.1 t hqIn v hv, hvFit.2, hRE'⟩)
        hFitsI
        (fun k t s hk ht hR => hFitsS k t s hk (sessFig8QPred_to_fig8QinOf hWin ht) hR.1)
        (fun k s b hk hR => hFitsF k s b hk hR.1)
        hQD_I
        (fun k t s hk ht hR => (hExtraS k hk t (sessFig8QPred_to_fig8QinOf hWin ht)
          (sessFig8QPred_to_defs ht) s hR.2.1 hR.2.2).1)
        (fun k s b hk hR => hQD_F k hk s hR.2.1 hR.2.2 b))
  choose Inv hInvSpec using hPhasesAll
  refine
    { hr_lo := hCaps.r_bounds.1
      hr_hi := hCaps.r_bounds.2
      hProgBits := hCaps.descBits_le
      hProgLen := hCaps.progLen_le
      hQOutSem := hQOut Inv fun x =>
        ⟨⟨(hInvSpec x).1.1, (hInvSpec x).1.2.2⟩,
         fun fuel snap hI gq hqP => ⟨((hInvSpec x).2.1 fuel snap hI gq hqP).1,
           ((hInvSpec x).2.1 fuel snap hI gq hqP).2.2⟩,
         fun fuel snap hI b => ⟨((hInvSpec x).2.2 fuel snap hI b).1,
           ((hInvSpec x).2.2 fuel snap hI b).2.2⟩⟩
      hPhases :=
        ⟨T_run.tInit, T_run.tStep, T_run.tFin, Q_init, Q_step, Q_fin, Inv,
          htI_le, fun _ _ _ => htS_le, htF_le, hTimeSum, hQPkg.qPrim_le,
          hQPkg.qGame_init_le.trans (by decide), hQPkg.qGame_step_le,
          by dsimp only [Q_fin]; rw [hQPkg.qGame_fin_eq]; decide,
          le_rfl, le_rfl, le_rfl, fig8_wPrimExtra_sum_le hℓ hxS_hi,
          fun x _ => ⟨(hInvSpec x).1, fun fuel snap hI gq hqP _ => (hInvSpec x).2.1 fuel snap hI gq hqP,
            (hInvSpec x).2.2⟩⟩ }

private theorem compileDynFig8Red_f8_sessAdv1Spec {ℓ w n_red qep q xSFig8 : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp) (hxS_lo : fig8XSTight ℓ n_red q ≤ xSFig8)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : Fig8TransducerCodeCaps
      (compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w (pos_of_ramWordWindow hWin)
        n_red q (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q) R_dyn xSFig8))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag
      (reSampR (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
          (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))))
    (hPhaseLe : PhaseLe
      (reSampR (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
          (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))) (20 * fig8SrcCap q + 260))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) (Fig8G Pt ℓ) C K Dh encPt encT decT
      lam (fig8SmIface ℓ Pt) qep q R_dyn)
    (hQGameLeQ :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let wG := wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)) f
      Comp.queries (I := J_re) wG (fun _ => 0) R_re.init +
        q * Comp.queries (I := J_re) wG (fun _ => 0) R_re.handle +
        Comp.queries (I := J_re) wG (fun _ => 0) R_re.finish ≤ q)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qc := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
      let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        w hw0 (fig8SmWireBij ℓ Pt)
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
        (fig8StepTS ℓ w n_red q)
      let Ans : AnsPred J_re := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red)
        fig8CapNat
      ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
          E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
          (dynFig8XI ℓ q) (fig8XSTight ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
          ((advWire ℓ Pt (Fig8G Pt ℓ) (gameOf (Fig8G Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ fig8XSTight ℓ n_red q) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K idA idB Dh encPt encT
        decT lam (fig8SmWireBij ℓ Pt)
        (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n_red) fig8CapNat)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
        (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8 ℓ n_red)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n_red q qc
      R_dyn xSFig8
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (Fig8G Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl T (sessFig8QPred ℓ n_red) (sessFig8QPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc T
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  obtain ⟨_, hFuelsFn⟩ := compileDynFig8Red_progs_eq_xS C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
    w hw0 n_red q qc R_dyn (fig8XSTight ℓ n_red q) xSFig8
  obtain ⟨htI_le, htS_le, htF_le⟩ := hFuelsFn hxS_lo
  exact compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW C K Dh encPt encT decT lam
    (fig8SmWireBij ℓ Pt) qc _ (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
    (sessFig8QPred ℓ n_red) (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
    (fun _ => sessFig8QPred_of_defs) _ primImpl hxS_lo (fig8XSTight_le_dynFig8XS ℓ n_red q)
    R_dyn hCaps
    (compileDynFig8Red_time_le_sessPhaseTimeK hWin hℓ hq32 C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) qc R_dyn (by decide) (by decide) (by dsimp only [fig8XSTight]; omega)
      le_rfl hPhaseLe)
    (hPhaseLe.mono (by omega)) hQPkg hNatAll hTightAll
    (fun x Q_dom hqBuf => dynFig8_f8_phases_closed hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT
      lam R_dyn hOps (fig8XSTight_le_dynFig8XS ℓ n_red q)
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (sessFig8AnsCap_pos ℓ q n_red) (sessFig8AnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red))
      hNoChal x (sessFig8QPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf)
    (fun Inv hInv => sessAdv1Spec_hQOutSem_of_qGame_le
      (ansG_in := sessFig8AnsCap ℓ q n_red) (ansPredIn := fun _ _ => True) (Inv := Inv)
      htI_le (fun _ _ _ => htS_le) htF_le hQGameLeQ fun x _ =>
        ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) (hInv x).1.1, (hInv x).1.2⟩,
         fun fuel snap hI gq hqP _ => (hInv x).2.1 fuel snap hI gq hqP, (hInv x).2.2⟩)

private theorem compileDynFig8Red_unclamped_sessAdv1Spec {ℓ w n_red qep q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (hFwdU : ∀ u, I_chal.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (hChalAns : ∀ g₀ x' (v : W.Range (wb.toQ g₀ x')),
      sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal (.inr (.inr g₀)) x'
        (wb.ansBack g₀ x' v))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ)
    (hAnsIff : ∀ gq (a : W.Range gq),
      ShortAnsAt W (fun _ => ckaPrngAnsCap) gq a ↔ ShortAnsAt W ansG_out gq a)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hCaps : Fig8TransducerCodeCaps
      (compileDynFig8Red C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin) n_red q
        qc R_dyn (dynFig8XS ℓ n_red q)))
    (hPhaseLe : PhaseLe
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn)))
      (20 * fig8SrcCap q + 260))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) W C K Dh encPt encT decT lam I_chal
      qep q R_dyn)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
        (fig8StepTS ℓ w n_red q)
      let Ans : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
      ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
          E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
          (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
          ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut)
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K idA idB Dh encPt encT
        decT lam wb
        (sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red) n_out (fun _ => True) R_dyn)
    (hPhasesCkaPrng :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      letI := BR.domCodec
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let Ans : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
      let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn
        (dynFig8XS ℓ n_red q)
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := dynFig8XS ℓ n_red q / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
            (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
      ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
        (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop),
        (∀ (g : J_re.Tag) x', Q_dom g x' →
          stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out (fun _ => True)
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.init) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.handle) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (dynFig8FB ℓ n_red) (dynFig8HB ℓ n_red)
          dynFig8Dst (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.finish) →
        R_re.init.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        R_re.handle.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        R_re.finish.cost ≤ Computational.Proofs.WordRAM.Session.Fig8RedParamsInst.fig8PhaseCostCap q →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
          (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n_red q)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1 ∧
          ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
            v.1).length ≤ sessFig8AnsCap ℓ q n_red t ∧ True ∧ Reach k v.2) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → Reach k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
        Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
          (wireEval R_re.init (.cons x .nil)) →
        (∀ k t s, k < q → sessFig8QPred ℓ n_red t → Reach (k + 1) s →
          Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
        (∀ k s b, k ≤ q → Reach k s →
          Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
            (wireEval R_re.finish (.cons s (.cons b .nil)))) →
        ∃ Invx : ℕ → RAMSnapshot T.r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap))
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out (fun _ => True)) T.initP T.tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap))
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1)
            (fun _ => ckaPrngAnsCap) T.initP T.tInit Q_init
            (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8G Pt ℓ).Domain, sessFig8QPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap))
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8AnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out (fun _ => True)) T.handleP T.tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap)) snap
                (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1)
                (fun _ => ckaPrngAnsCap) T.handleP T.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap))
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out (fun _ => True)) T.finishP T.tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) (fun _ => ckaPrngAnsCap)) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1)
              (fun _ => ckaPrngAnsCap) T.finishP T.tFin Q_fin snap [b])) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn
      (dynFig8XS ℓ n_red q)
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) W (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ansG_out n_out ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q qOut (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl T (sessFig8QPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 T
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
    (fig8StepTS ℓ w n_red q)
  refine compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW C K Dh encPt encT decT lam wb qc _
    ansG_out n_out (fun _ => True) (fun _ => True) (fun _ h => h) _ primImpl le_rfl le_rfl
    R_dyn hCaps
    ((compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) (cMul := 20) (cAdd := 260) hWin hℓ
      hq32 C K Dh encPt encT decT lam I_chal qc R_dyn (by decide) (by decide)
      (by dsimp only [dynFig8XS, fig8XS]; omega) (by decide) hPhaseLe).trans
      (sessPhaseTimeK_930_le_std ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red))
    (hPhaseLe.mono (by omega)) hQPkg hNatAll hTightAll ?_ (fun _ _ => ?_)
  · dsimp only
    intro x Q_dom hqBuf hLI hLS hLF hcI hcS hcF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
      hRI hRS hFI hFS hFF hQDI hQDS hQDF
    obtain ⟨Invx, hI0, hS0, hF0⟩ := hPhasesCkaPrng x Q_dom hqBuf hLI hLS hLF hcI hcS hcF Reach
      XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hRI hRS hFI hFS hFF hQDI hQDS hQDF
    exact ⟨Invx, phase_ansG_out_iff hAnsIff hI0,
      fun fuel snap hI gq hqP => phase_ansG_out_iff hAnsIff (hS0 fuel snap hI gq hqP),
      fun fuel snap hI b => phase_ansG_out_iff hAnsIff (hF0 fuel snap hI b)⟩
  · refine unclamped_sess_hQOutSem hWin hPtF C K Dh encPt encT decT lam wb hFwdU qc capChal
      hChalAns hPrim R_dyn cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst (dynFig8XI ℓ q)
      (dynFig8XS ℓ n_red q) fig8XF (fig8QinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8QPred ℓ n_red) (fun _ ht => sessFig8QPred_to_fig8QinOf hWin ht) T ?_
      (fun idA idB => by
        obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ := hNatAll idA idB
        let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
        let _ := BR.domCodec; let _ := BR.pairCodec
        exact ⟨_, Reach_dyn, hNat.toRB (by decide) (by have := hWin.2; omega)⟩)
      hEvalQOut
    change compileRedB 35 w _ _ _ _ = _
    exact (compileRedB_reSampR f 35 w _ _ _ _).symm.trans
      (congrArg _ (nativeRC_reSampR f _ _ _ _ _ _ _ _ _ _).symm)

private theorem compileDynFig8Red_fs_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : Fig8TransducerCodeCaps
      (compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n_red q
        (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red q)
        R_dyn (dynFig8XS ℓ n_red q)))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag
      (reSampR (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
          (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))))
    (hPhaseLe : PhaseLe
      (reSampR (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
          (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))) (480 * fig8SrcCap q + 1000))
    (hQPkg : Fig8SyntacticQueryPkg (pos_of_ramWordWindow hWin) (FsG Pt ℓ) C K Dh encPt encT decT
      lam (fsaeadHeaderIface ℓ Pt) qep q R_dyn)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n_red)
        (fig8StepTS ℓ w n_red q)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
      ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n_red)
          E EC_re R_re cc (fig8FB ℓ n_red) (dynFig8HB ℓ n_red) fig8Dst
          (dynFig8XI ℓ q) (dynFig8XS ℓ n_red q) fig8XF (fig8Delta ℓ w n_red q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
            Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
        (∀ k t s, k < q → fig8QinOf Pt ℓ w n_red t → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8G Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) (fsQ q))
    (hTightAll : ∀ idA idB : IdentityKey,
      DynFig8TightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K idA idB Dh encPt encT
        decT lam (fsaeadHeaderWireBij ℓ Pt)
        (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
        (Fig8DynTightOutAndQDomDefs.sessFig8QPred ℓ n_red)
        (Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxFs ℓ n_red)
        (Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n_red q
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q qc
      R_dyn (dynFig8XS ℓ n_red q)
    SessAdv1Spec ℓ Pt (Fig8G Pt ℓ) (FsG Pt ℓ)
      (sessFig8AnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 930 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl T (sessFig8QPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc T
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  exact compileDynFig8Red_sessAdv1Spec_core hWin hℓ hq32 hW C K Dh encPt encT decT lam
    (fsaeadHeaderWireBij ℓ Pt) qc _ (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
    (sessFsQPred ℓ n_red) (Fig8DynTightOutAndQDomDefs.sessFsQPred ℓ n_red)
    (fun _ => sessFsQPred_of_defs) _ primImpl le_rfl le_rfl R_dyn hCaps
    (compileDynFig8Red_time_le_sessPhaseTimeK (kSlope := 930) hWin hℓ hq32 C K Dh encPt encT decT
      lam (fsaeadHeaderIface ℓ Pt) qc R_dyn (by decide) (by decide)
      (by dsimp only [dynFig8XS, fig8XS]; omega) (by decide) hPhaseLe)
    hPhaseLe hQPkg hNatAll hTightAll
    (fun x Q_dom hqBuf => dynFig8_fs_phases_closed hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT
      lam R_dyn hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (sessFsAnsCap_pos ℓ q n_red) (sessFsAnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red))
      hNoChal x (sessFig8QPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf)
    (fun _ _ => clamped_fig8_fs_hQOutSem hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam hPrim
      (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (sessFsAnsCap_toQ_le (ℓ := ℓ) (q := q) (n := n_red))
      R_dyn hOps hNoChal hPhaseLe hNatAll hEvalQOut)

/-! ## §4. `SessionFig8PhaseSpecs` Bundle & All `10 / 10` Slice `s3` Closers -/

private theorem dynFig8_fields_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)) (xS : ℕ) :
    let F := (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xS).fig8
    let qcF8 := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    F.challSim = compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qcF8
        (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) xS ∧
    (∀ i, F.privRedB i = compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q
        qcF8 (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) ∧
    (∀ tL, F.redCKAAuth tL = compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0 n q qcCka (dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL) xS) ∧
    (∀ tL t, F.redPRNGAuth tL t = compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0 n q qcPrng
        (dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t) xS) ∧
    (∀ stage la j tL t, F.redFSAuth stage la j tL t = compileDynFig8Red C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
        (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) xS) ∧
    (∀ tL i, F.redCKAPriv tL i = compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0 n q qcCka (dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) ∧
    (∀ tL i, F.redCKAPrivU tL i = compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0 n q qcCka (dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) ∧
    (∀ tL i, F.redPRNGPriv tL i = compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0 n q qcPrng
        (dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i) xS) ∧
    (∀ i, F.redFSPriv i = compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w hw0 n q qcFs (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) ∧
    (∀ i, F.redFSPrivCoin i = compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w hw0 n q qcFs (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) xS) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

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
  have hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hFlds := dynFig8_fields_eq C K Dh encPt encT decT lam w hw0 n_red qep q
    hop2PrgParams hop2PrfParams (dynFig8XS ℓ n_red q)
  have hCkaPhases := fun (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
      x Q_dom hqBuf =>
    dynFig8_cka_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam R₀ hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (ansG_in := sessFig8AnsCap ℓ q n_red) (ansG_out := fun _ => ckaPrngAnsCap)
      (fun _ => by dsimp [ckaPrngAnsCap]; decide) (fun _ => le_rfl) x (sessFig8QPred ℓ n_red)
      (fun _ _ => True) Q_dom
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (CkaG Pt) sessQueryMaxCka (fun _ => True))
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf
  have hPrngPhases := fun (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool) (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
      x Q_dom hqBuf =>
    dynFig8_prng_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam R₀ hOps le_rfl
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe) (fun pq => sessAllPrimCap_le_sessOpAnsCap ℓ pq.1)
      (ansG_in := sessFig8AnsCap ℓ q n_red) (ansG_out := fun _ => ckaPrngAnsCap)
      (fun _ => by dsimp [ckaPrngAnsCap]; decide) (fun _ => le_rfl) x (sessFig8QPred ℓ n_red)
      (fun _ _ => True) Q_dom
      (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PrngG Pt) sessQueryMaxPrng (fun _ => True))
      (fun _ ht => fig8QinOf_hQin _ (sessFig8QPred_to_fig8QinOf hWin ht)) hqBuf
  refine
    { challSim := by
        rw [hFlds.1]
        exact compileDynFig8Red_f8_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
          primImpl (fig8XSTight_le_dynFig8XS ℓ n_red q) _
          (dynFig8ChallSim_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam _)
          (dynFig8ChallSim_redOps ℓ C K Dh encPt encT decT lam qep q)
          (redLoopQueriesIn_isNonChalTag
            (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
            (dynFig8ChallSim_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q _))
          (dynFig8ChallSim_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q)
          (dynFig8ChallSim_queryPkg hw0 C K Dh encPt encT decT lam qep q)
          (dynChallSim_qGame_total_le_q hw0 C K Dh encPt encT decT lam qep q)
          (fun idA idB => dynChallSim_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB
            Dh encPt encT decT lam)
          (fun idA idB => dynChallSim_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam)
      privRedB := fun i hi => by
        rw [hFlds.2.1 i]
        exact compileDynFig8Red_f8_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
          primImpl (fig8XSTight_le_dynFig8XS ℓ n_red q) _
          (dynFig8PrivRedB_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8PrivRedB_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag
            (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
            (dynFig8PrivRedB_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          (dynFig8PrivRedB_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i (Nat.lt_succ_of_lt hi))
          (dynFig8PrivRedB_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (dynPrivRedB_qGame_total_le_q hw0 C K Dh encPt encT decT lam qep q i)
          (fun idA idB => dynPrivRedB_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB
            Dh encPt encT decT lam i hi)
          (fun idA idB => dynPrivRedB_tightExtra hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam i hi)
      redCKAAuth := fun tL htL => by
        rw [hFlds.2.2.1 tL]
        exact compileDynFig8Red_unclamped_sessAdv1Spec hWin hℓ hq32 hW hPtF C K Dh encPt encT decT
          lam (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ _
          (fun g₀ x' v => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' v)
          ckaAnsBudget sessQueryMaxCka (cka_shortAnsAt_iff hPtLe) hPrim _
          (dynFig8RedCKAAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam tL htL _)
          (dynFig8RedCKAAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL htL)
          (dynFig8RedCKAAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q tL htL)
          (fun idA idB => dynRedCKAAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam tL htL)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redCKAAuth tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAAuth_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT
            decT lam tL htL)
          (hCkaPhases _ (dynFig8RedCKAAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL))
      redPRNGAuth := fun tL t htL ht => by
        rw [hFlds.2.2.2.1 tL t]
        exact compileDynFig8Red_unclamped_sessAdv1Spec hWin hℓ hq32 hW hPtF C K Dh encPt encT decT
          lam (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ _
          (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
          prngAnsBudget sessQueryMaxPrng prng_shortAnsAt_iff hPrim _
          (dynFig8RedPRNGAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam tL htL t ht _)
          (dynFig8RedPRNGAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL htL t
            (Finset.mem_Ico.1 ht).2)
          (dynFig8RedPRNGAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q tL htL t ht)
          (fun idA idB => dynRedPRNGAuth_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam tL htL t ht)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redPRNGAuth tL htL t ht X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedPRNGAuth_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT
            decT lam tL htL t ht)
          (hPrngPhases _ (dynFig8RedPRNGAuth_redOps ℓ C K Dh encPt encT decT lam qep q tL t))
      redFSAuth := fun stage la j tL t htL ht hj_le => by
        have hj : j < q + 1 := Nat.lt_succ_of_le hj_le
        rw [hFlds.2.2.2.2.1 stage la j tL t]
        exact compileDynFig8Red_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
          hPrim _
          (dynFig8RedFSAuth_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam stage la j hj tL
            htL t ht _)
          (dynFig8RedFSAuth_redOps_noInh C K Dh encPt encT decT lam stage la j tL t)
          (redLoopQueriesIn_isNonChalTag
            (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
            (dynFig8RedFSAuth_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j
              tL t _))
          (dynFig8RedFSAuth_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q stage la j tL t htL)
          (dynFig8RedFSAuth_queryPkg hw0 C K Dh encPt encT decT lam qep q stage la j hj tL htL t ht)
          (fun idA idB => dynRedFSAuth_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh
            encPt encT decT lam tL htL t ht j hj stage la)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redFSAuth tL htL t ht j hj stage la X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedFSAuth_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt
            encT decT lam stage la j tL t htL ht hj)
      redCKAPriv := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.1 tL i]
        exact compileDynFig8Red_unclamped_sessAdv1Spec hWin hℓ hq32 hW hPtF C K Dh encPt encT decT
          lam (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ _
          (fun g₀ x' v => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' v)
          ckaAnsBudget sessQueryMaxCka (cka_shortAnsAt_iff hPtLe) hPrim _
          (dynFig8RedCKAPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedCKAPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i
            (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedCKAPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedCKAPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam i hi tL htL)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redCKAPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAPriv_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT
            decT lam i hi tL htL)
          (hCkaPhases _ (dynFig8RedCKAPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i))
      redCKAPrivU := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.2.1 tL i]
        exact compileDynFig8Red_unclamped_sessAdv1Spec hWin hℓ hq32 hW hPtF C K Dh encPt encT decT
          lam (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) _ _
          (fun g₀ x' v => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' v)
          ckaAnsBudget sessQueryMaxCka (cka_shortAnsAt_iff hPtLe) hPrim _
          (dynFig8RedCKAPrivU_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedCKAPrivU_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i
            (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedCKAPrivU_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedCKAPrivU_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam i hi tL htL)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redCKAPrivU i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedCKAPrivU_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT
            decT lam i hi tL htL)
          (hCkaPhases _ (dynFig8RedCKAPrivU_redOps ℓ C K Dh encPt encT decT lam qep q tL i))
      redPRNGPriv := fun tL i hi htL => by
        rw [hFlds.2.2.2.2.2.2.2.1 tL i]
        exact compileDynFig8Red_unclamped_sessAdv1Spec hWin hℓ hq32 hW hPtF C K Dh encPt encT decT
          lam (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) _ _
          (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
          prngAnsBudget sessQueryMaxPrng prng_shortAnsAt_iff hPrim _
          (dynFig8RedPRNGPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi tL htL _)
          (dynFig8RedPRNGPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q tL i
            (Nat.lt_succ_of_lt hi) htL)
          (dynFig8RedPRNGPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q tL i hi htL)
          (fun idA idB => dynRedPRNGPriv_natCodecHolesRB hWin hℓ hW hLaw hPtF C K idA idB Dh encPt
            encT decT lam i hi tL htL)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redPRNGPriv i hi tL htL X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => dynRedPRNGPriv_tightExtra hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT
            decT lam i hi tL htL)
          (hPrngPhases _ (dynFig8RedPRNGPriv_redOps ℓ C K Dh encPt encT decT lam qep q tL i))
      redFSPriv := fun i hi => by
        rw [hFlds.2.2.2.2.2.2.2.2.1 i]
        exact compileDynFig8Red_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
          hPrim _
          (dynFig8RedFSPriv_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8RedFSPriv_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag
            (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
            (dynFig8RedFSPriv_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          ((dynFig8RedFSPriv_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i
            (Nat.lt_succ_of_lt hi)).mono (by omega))
          (dynFig8RedFSPriv_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (fun idA idB => dynRedFSPriv_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh
            encPt encT decT lam i hi)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redFSPriv i hi X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => by
            have hEq : dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i =
                dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey
                  defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPriv i) := by
              unfold dynFig8RedFSPriv; rfl
            rw [hEq]
            exact dynRedFSPriv_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT decT
              lam i hi)
      redFSPrivCoin := fun i hi => by
        rw [hFlds.2.2.2.2.2.2.2.2.2 i]
        exact compileDynFig8Red_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
          hPrim _
          (dynFig8RedFSPrivCoin_codeCaps hWin hℓ hW hPt512 C K Dh encPt encT decT lam i hi _)
          (dynFig8RedFSPrivCoin_redOps ℓ C K Dh encPt encT decT lam qep q i)
          (redLoopQueriesIn_isNonChalTag
            (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
            (dynFig8RedFSPrivCoin_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q i _))
          ((dynFig8RedFSPrivCoin_lifted_phaseLe hw0 C K Dh encPt encT decT lam qep q i
            (Nat.lt_succ_of_lt hi)).mono (by omega))
          (dynFig8RedFSPrivCoin_queryPkg hw0 C K Dh encPt encT decT lam qep q i hi)
          (fun idA idB => dynRedFSPrivCoin_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh
            encPt encT decT lam i hi)
          (fun idA idB X hX => (dynFig8_semanticQOut_clamped (C := C) (K := K) (Dh := Dh)
            (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)
            n_red idA idB).redFSPrivCoin i hi X (isQueryBoundP_to_f8Class hX))
          (fun idA idB => by
            have hEq : dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i =
                dynFig8SingleRed ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey
                  defaultIdKey Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i) := by
              unfold dynFig8RedFSPrivCoin; rfl
            rw [hEq]
            exact dynRedFSPrivCoin_tightExtra hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT
              decT lam i hi) }

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8
