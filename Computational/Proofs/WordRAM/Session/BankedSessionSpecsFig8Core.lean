/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import WireBij appears in exported fig8_desSerOKG_3phases signature
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import CompXB, compLen, and compReq appear in exported fig8_desSerOKG_3phases signature
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import DesSerOKG and RedGenOK1 appear in exported fig8_desSerOKG_3phases signature
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode appears in exported fig8_desSerOKG_3phases signature
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import InvN and LayoutOK appear in exported fig8_desSerOKG_3phases signature
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import stageQBufOK, sessChalQDom, and opCap canon/clamp predicates appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, and sessAllPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import compileDynFig8Red and mkDynFig8RedParams appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops -- proof-setup: allow-public-import RedLoopQueriesIn appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore -- proof-setup: allow-public-import Fig8SyntacticQueryPkg, wFig8Prim, and wFig8Game appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 -- proof-setup: allow-public-import RAMPhaseRawHaltsAt and Fig8ROutBound appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared 3-Phase Closers for `#22` Session Slice `s3` (`Session/BankedSessionSpecsFig8Core`)

**Not trusted.** Reduction-agnostic core bridges for all 10 dynamic `Fig8` reductions in `#22` `s3`
(`D.fig8.*`), built over `AutoSessBankedCore` and `AutoSessBankedStage34`:

1. **`§1` Program `xS`-independence, `Fig8G` output round-trip, & `wPrimExtra` / bank-ceiling bounds**.
2. **`§2` Polymorphic `fig8_desSerOKG_3phases` & unclamped (`CkaG` / `PrngG`) 3-phase closers**.
3. **`§3` Polymorphic clamped (`FsG` / `Fig8G`) 3-phase closers**.

LEAVES: `#22` (`TCH-2` Session `s3`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty atomicFig8Ops
  atomicSessionOps atomicSig ckaTargetIface fig8SmCodec fig8SmIface fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG RedGenOK1 compileRedB
  desSerOKG_of_desSerOK phaseOKG_of_genOKC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr gsupp numRegs regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8G_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true comp_queries_le_add
  desSerOKG_clamped_rawHalts_wireIso ecEq_canonOn_exprOn ecEq_clampOKOn_exprOn
  ecEq_wCost_of_compXB_div mkTransducer_progs_eq ramPhaseHaltsStepAt_eq_prog
  ramPhaseHaltsStepAt_mono_post ramPhaseRawHaltsAt_eq_prog shortAnsNonemptyAt_optRange
  shortAnsNonemptyAt_sum stagePhaseQBound_of_desSerOKG_clamped_wireIso
  stagePhaseQBound_of_phaseOKG_wireIso wCost_mono_rem)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (fig8AnsA₀_to_A_clamp
  fig8SmRTSer_bits_arm0_eq fsAnsA₀_to_A_clamp mul_1024_wtStageExtra_le_opCap_XQ
  noChalInLoops_of_loopQueriesIn sessOpOfBaseTag_ansB_le shortAnsAt_opCap_nonChal wtStage_toQ_le)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (ckaSessQueryCode_opCap_canonOn
  f8SessQueryCode_opCap_canonClamp fig8AnsA₀_eq_on_nonChal fig8AnsA₀_opCap fig8ClampFn
  fig8ClampFn_eq_on_nonChal fsAnsA₀_eq_on_nonChal fsAnsA₀_opCap fsClampFn fsClampFn_eq_on_nonChal
  fsSessQueryCode_opCap_canonClamp isNonChalTag prngSessQueryCode_opCap_canonOn)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (QueryCodeClampOKOn)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynFig8Red dynFig8Dst
  dynFig8FB dynFig8HB dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS mkDynFig8RedParams)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  fig8ToSessOps liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (RedLoopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (wFig8Game wFig8Prim)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split
  compileExpr_sessPureExtCode_ok fig8G_sigma_split fig8UnliftedOpB fsG_sigma_split
  prngG_sigma_split reSampEC_sessBaseExtCodeC_eq reSampQC reSamp_liftFig8_queriesIn_flat
  reSamp_liftFig8_redOps sessBaseExtCodeC sessFlatTag sessPureExtCode sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmR_decR_eq_rdec
  fig8SmRTSer fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none
  nativeWire_decodeOut_eq)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8PhaseCostCap
  fig8QC fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB fig8_hQMaxFit fig8_hWidth fig8_hΔ fsQC
  prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat
  fits_fsAnsCap fits_fsCapNat fits_outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  f8SessQueryCode_opCap_okOn fig8ChalAnsA_opCap fig8RedGenOK1_cka_opCap fig8RedGenOK1_f8_opCap
  fig8RedGenOK1_fs_opCap fig8RedGenOK1_prng_opCap fits_ckaPrngAnsCap fits_sessOpAnsCap
  fsChalAnsA_opCap fsSessQueryCode_opCap_okOn mkSessQueryCodeOfChal_opCap prngChalAnsA_opCap
  sessAnsPred_opCap sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (sessionRAMTimeMax_four_mul_lt_bankSize)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 (RAMPhaseRawHaltsAt
  desSerOKG_nativeRC_finish_34 desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34
  dynFig8SmCodecCode_ccEq fig8InitDesSpec_dynInUnit fig8SmCodecCode_step_desOKT65
  fig8SmRSerCode_serNatOKPT_outBound fig8SmSer_bool_serNatOKPT fig8SmSer_unit_serNatOKPT
  inOK_of_len_le_34 phaseDesCode_bool_desOKT ramPhaseRawHaltsAt_of_phaseOKG_wireIso
  shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (fig8Slice_phases_haltStep_of_ext)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
  (ckaSessExtCodeC_extOKCHaltOn_closed f8SessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed prngSessExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SpkExtCode (blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser nativeRC)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Transducer Program Independence, `Fig8G` Output Round-Trip, & Budget Bounds -/

private theorem compileRedB_nativeRC_xS_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS₁ xS₂ xF : ℕ) :
    let rc₁ := nativeRC E EC R cc FB HB dst xI xS₁ xF
    let rc₂ := nativeRC E EC R cc FB HB dst xI xS₂ xF
    let T₁ := compileRedB B w E EC R rc₁
    let T₂ := compileRedB B w E EC R rc₂
    (∃ (initP handleP finishP : RAMProgram numRegs),
      T₁ = mkTransducer initP handleP finishP T₁.tInit T₁.tStep T₁.tFin ∧
      T₂ = mkTransducer initP handleP finishP T₂.tInit T₂.tStep T₂.tFin) ∧
    (xS₁ ≤ xS₂ → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) := by
  intro rc₁ rc₂ T₁ T₂
  refine ⟨⟨compilePhase w E EC rc₁.init R.init, compilePhase w E EC rc₁.step R.handle,
      compilePhase w E EC rc₁.fin R.finish, rfl, ?_⟩, fun hxS => ⟨le_rfl, ?_, le_rfl⟩⟩
  · dsimp only [T₂, rc₁, rc₂, compileRedB, mkTransducer, nativeRC,
      Computational.Proofs.WordRAM.Session.SpkExtCode.initPCN,
      Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN,
      Computational.Proofs.WordRAM.Session.SpkExtCode.finishPCN, compilePhase, phaseProg]
  · dsimp only [T₁, T₂, rc₁, rc₂, compileRedB, mkTransducer, nativeRC,
      Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN, phaseFuel]
    omega

theorem compileDynFig8Red_progs_eq_xS {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) (xS₁ xS₂ : ℕ) :
    let T₁ := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS₁
    let T₂ := compileDynFig8Red C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS₂
    (∃ (initP handleP finishP : RAMProgram numRegs),
      T₁ = mkTransducer initP handleP finishP T₁.tInit T₁.tStep T₁.tFin ∧
      T₂ = mkTransducer initP handleP finishP T₂.tInit T₂.tStep T₂.tFin) ∧
    (xS₁ ≤ xS₂ → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) :=
  compileRedB_nativeRC_xS_eq 35 w _ _ _ _ _ _ _ _ xS₁ xS₂ _

theorem fig8RMatch_pair_encode_and_len {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hLaw : LawfulBitCodec Pt) (t : (Fig8G Pt ℓ).Domain) (r : (fig8SmCodec ℓ Pt).R.denote)
    (outBits : List Bool) (hout : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
    (hm : Fig8RMatch t r) (hbnd : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r) :
    outBits.length ≤ 2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) + 2 ^ 26 ∧
    BitCodec.encode (⟨t, (gameOf (Fig8G Pt ℓ)).decR t outBits⟩ : Σ q', (Fig8G Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits ∧
    (gameOf (Fig8G Pt ℓ)).decR t outBits = (fig8SmCodec ℓ Pt).rdec t r := by
  subst hout
  have hdec := fig8SmR_decR_eq_rdec hLaw w t r hm
  refine ⟨hbnd.bits_length_le.trans (by omega), ?_, hdec⟩
  rw [fig8G_sigma_split t _, hdec]; congr 1
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]; rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · change _ = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none))
    rw [show (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inl none)) = [false] from rfl]
    rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · change _ = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none))
    rw [show (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr (.inr none)) = [false] from rfl]
    rcases t with (((_ | _) | _) | _) | _ <;> rfl
  · rcases t with (((_ | _) | _) | _) | _ <;> rcases r with ct? | (rr? | st?)
    all_goals first
      | exact hm'.elim
      | exact (fig8SmRTSer_bits_arm0_eq w ct?).symm
      | exact (fig8SmRTSer_bits_arm1 w rr?).symm
      | exact (fig8SmRTSer_bits_arm2 w st?).symm

theorem fig8_wPrimExtra_sum_le {ℓ n_red qep q xS : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hxS : xS ≤ dynFig8XS ℓ n_red q) :
    dynFig8XI ℓ q / 1024 + q * (xS / 1024) + dynFig8XF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN; rw [hJumps]; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hXI : dynFig8XI ℓ q / 1024 ≤ 1024000000 + 4194304 * (q + 2) := by
    dsimp only [dynFig8XI, fig8XI]; norm_num; omega
  have hXS : xS / 1024 ≤ n_red + 1024000000 + 4294967296 * (q + 2) := by
    dsimp only [dynFig8XS, fig8XS] at hxS; norm_num at hxS; omega
  have hXF : dynFig8XF / 1024 = 32768 := by decide
  have hqXS : q * (xS / 1024) ≤ q * (n_red + 1024000000 + 4294967296 * (q + 2)) :=
    Nat.mul_le_mul_left q hXS
  nlinarith

private theorem fig8BankCeiling_le_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hSzEq : Computational.Proofs.WordRAM.Session.SessionTouchedClose.sessionBankSize w =
      bankSz w := rfl
  rw [hSzEq] at hBank
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN; rw [hJumps]; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hTimeGe : 65536 * (102400000 * (q + 3) ^ 2) + 1024 * (q + 3) * (n + 1) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hCeil : Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤
      4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, dynFig8HB, Fig8RedParamsInst.fig8HB, Fig8RedParamsInst.fig8FB, fig8Delta,
      Fig8RedParamsInst.fig8TD, fig8StepTD, fig8PhaseCostCap, fig8XS, fig8StepTS, sessQueryMaxF8]
    have hℓQ : ℓ * (q + 2) ≤ 10 ^ 6 * (q + 2) := Nat.mul_le_mul_right _ hℓ.le
    have hwQ : w * (q + 2) ≤ 192 * (q + 2) := Nat.mul_le_mul_right _ hw192
    have hwℓ : w * ℓ ≤ 192 * 10 ^ 6 := Nat.mul_le_mul hw192 hℓ.le
    nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n,
      Nat.zero_le ℓ, Nat.zero_le (q * ℓ), Nat.zero_le (w * q)]
  exact hCeil.trans (Nat.le_of_lt hBank)

private theorem compileDynFig8Red_eq_reSamp {ℓ w n q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hw0 : 0 < w) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let rc_re := nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF
    compileDynFig8Red (W := W) C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS =
      compileRedB 35 w E EC_re R_re rc_re := by
  intro f E EC_re RL R_re cc rc_re
  let EC := sessBaseExtCodeC w hw0 qc
  let rc := nativeRC E EC RL cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
  change compileRedB 35 w E EC RL rc = compileRedB 35 w E EC_re R_re rc_re
  exact (congrArg (compileRedB 35 w E EC RL)
    (nativeRC_reSampR f E EC RL cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF).symm).trans
    (compileRedB_reSampR f 35 w E EC RL rc_re).symm

private theorem compileFig8Adv_progs_eq_reSamp {ℓ w n q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [∀ t, Inhabited (W t)] (hw0 : 0 < w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let rc_re := nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF
    let T := compileRedB 35 w E EC_re R_re rc_re
    let p_red := mkDynFig8RedParams (W := W) C K Dh encPt encT decT lam I w hw0 n q qc R₀ xS
    @Eq (RAMProgram numRegs) (compileFig8Adv (W := W) w p_red R₀).initP T.initP ∧
    @Eq (RAMProgram numRegs) (compileFig8Adv (W := W) w p_red R₀).handleP T.handleP ∧
    @Eq (RAMProgram numRegs) (compileFig8Adv (W := W) w p_red R₀).finishP T.finishP := by
  intro f E EC_re RL R_re cc rc_re T p_red
  exact mkTransducer_progs_eq
    (compileDynFig8Red_eq_reSamp (W := W) hw0 C K Dh encPt encT decT lam I qc R₀)

private theorem mul_1024_wtStageExtra_le_qc_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap hI w hw0 (sessOpAnsCap ℓ) chalQC)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    ∀ (g : J_re.Tag),
      sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (I := I) g = true →
      ∀ (x : (J_re.dom g).denote),
        1024 * BankedSessionPhaseQ.wtStageExtra (G := W) w bPrim 512 (BR.toQ g x) ≤
          (reSampQC f qc).XQ g x := by
  rcases hqc with ⟨chalQC, rfl⟩
  exact mul_1024_wtStageExtra_le_opCap_XQ hw64 hw0 hI chalQC hbPrim

/-! ## §2. Polymorphic `DesSerOKG` Bundle & Unclamped (`CkaG` / `PrngG`) 3-Phase Closers -/

theorem fig8_desSerOKG_3phases {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (xS : ℕ) (hxS : xS ≤ dynFig8XS ℓ n q) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hBij
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let rc_re := nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF
    let AnsJ : AnsPred J_re := Ans
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB AnsJ E EC_re R_re.init XI)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB AnsJ E EC_re R_re.handle XS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB AnsJ E EC_re R_re.finish XF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re AnsJ
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) →
      DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) AnsJ rc_re.init
        (compilePhase w E EC_re rc_re.init R_re.init)
        (compLen E EC_re R_re.init) (35 * R_re.init.cost + dynFig8XI ℓ q)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_re.init (.cons x .nil)
        id (fun p z => (() = z.1) ∧
          InvN w (aEnc ℓ Pt) (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q R_re.σ q p.2 z.2) ∧
      (∀ (k : ℕ) (_ : k < q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
        InvN w (aEnc ℓ Pt) (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q R_re.σ (k + 1) snap s →
        Reach (k + 1) s →
        ∀ (t : (Fig8G Pt ℓ).Domain), Q_in t →
          DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) AnsJ rc_re.step
            (compilePhase w E EC_re rc_re.step R_re.handle)
            (compLen E EC_re R_re.handle) (35 * R_re.handle.cost + xS) snap
            (BitCodec.encode t) R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
            id (fun p v => p.1 = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1 ∧
              InvN w (aEnc ℓ Pt) (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q R_re.σ k p.2 v.2)) ∧
      (∀ (k : ℕ) (_ : k ≤ q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
        InvN w (aEnc ℓ Pt) (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q R_re.σ k snap s →
        ∀ (b : Bool),
          DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) AnsJ rc_re.fin
            (compilePhase w E EC_re rc_re.fin R_re.finish)
            (compLen E EC_re R_re.finish) (35 * R_re.finish.cost + dynFig8XF) snap
            (BitCodec.encode b) R_re.finish (.cons s (.cons b .nil)) id
            (fun p o => (nativeWire false).decodeOut p.1 = o)) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re cc rc_re AnsJ hGen x Q_in hQin hLI hLS hLF hcI hcS hcF
    Reach XI hXI XS hXS XF hXF hOutM2
  have hPt := (ptBitsOf_spec hPtF).2
  let tD := fig8StepTD ℓ w n; let tS := fig8StepTS ℓ w n q
  let FB := dynFig8FB ℓ n; let HB := dynFig8HB ℓ n; let dst := dynFig8Dst
  let xI := dynFig8XI ℓ q; let xF := dynFig8XF; let Δ := fig8Delta ℓ w n q
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hWH := fig8_hWidth hWin hℓ hW
  obtain ⟨hΔI, hΔS_max, hΔF⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hcI hcS hcF
  have hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ := by
    dsimp only [tD, Δ, Fig8RedParamsInst.fig8TD, dynFig8XS] at hxS hΔS_max ⊢; omega
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by dsimp only [tD, fig8StepTD, sessQueryMaxF8]; omega)
  have hFit512 : Fits w 512 :=
    lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  have hInI : InOK w HB (BitCodec.encode x) :=
    inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512
      (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
  have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
    (compilePhase w E EC_re rc_re.init R_re.init) 1 HB
    (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
  have hlI := (hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)
  have hSerIHB := (fig8SmSer_unit_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re) hw0
    (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
    (P := fun _ => True) (Extra := fun _ => True)
    (Nat.le_trans (by decide) (fig8TS_ge_142 ℓ w n q))
    (blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI)).toSerNatOKP
  have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
    dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
    (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH hLI hΔI hDesI.1
    hSerIHB (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
  refine ⟨desSerOKG_of_desSerOK (Ans := AnsJ) (cm := R_re.init) hDSI, ?_, ?_⟩
  · intro k hk snap s hinv hR t ht
    obtain ⟨_, htLen⟩ := hQin t ht
    have hInS : InOK w HB (BitCodec.encode t) :=
      inOK_of_len_le_34 hw0 htLen hQMaxFit
        (by have := fig8_hLayHB ℓ n; dsimp only [HB, dynFig8HB]; omega)
    have hDesS : DesOK (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle) 0 (cc.desLen (fig8SmCodec ℓ Pt).Q)
        HB cc.tD (fig8SmCodec ℓ Pt).Q
        (fun bs' vR => ∃ t' : (Fig8G Pt ℓ).Domain,
          Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (fig8SmCodec ℓ Pt).qenc t') :=
      (fig8SmCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E EC_re rc_re.step R_re.handle) 0 HB cc.tD cc.tS Q_in
        (fun t' ht' => by
          obtain ⟨hnf', hl'⟩ := hQin t' ht'
          refine ⟨hnf', fits_mono hl' hQMaxFit, ?_⟩
          dsimp only [cc, dynFig8SmCodecCode, tD, fig8StepTD]
          have hm := Nat.mul_le_mul_left 67 hl'; omega)
        (by dsimp only [cc, dynFig8SmCodecCode, tD, fig8StepTD]; omega)
        (blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
    have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)
    have hSerSHB := (fig8SmRSerCode_serNatOKPT_outBound (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
      hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
      (P := fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      (Extra := fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (fig8SmCodec ℓ Pt).Q
        ((fig8SmCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
      (fun _ h => h.2) le_rfl
      (blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS)).toSerNatOKP
    exact desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS _
      (fun r => (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r) id
      (fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      (fun bs' r => bs' = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
      hWH hLS hΔS hDesS k hk snap s hinv (BitCodec.encode t)
      ((fig8SmCodec ℓ Pt).qenc t) hInS ⟨t, ht, rfl, rfl⟩
      (hOutM2 k t s hk ht hR) hSerSHB (fun _ _ _ hbs' => hbs')
  · intro k hk snap s hinv b
    have hInF : InOK w HB (BitCodec.encode b) :=
      inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) (fits_one hw0)
        (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
    have hDesF := (phaseDesCode_bool_desOKT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re) hw0 hPt
      RAMMacros.none (compilePhase w E EC_re rc_re.fin R_re.finish) 0 HB cc.tD
      (by dsimp only [cc, dynFig8SmCodecCode, tD, fig8StepTD]; omega)
      (blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
    have hlF := (hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)
    have hSerFHB := (fig8SmSer_bool_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re) hw0
      (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
      (P := fun _ => True) (Extra := fun _ => True) (fig8TS_ge_142 ℓ w n q)
      (blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF)).toSerNatOKP
    exact desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH hLF hΔF hDesF k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)

private theorem fig8G_domain_encode_inj {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) {gq t : (Fig8G Pt ℓ).Domain}
    (heq : BitCodec.encode t = BitCodec.encode gq) : gq = t := by
  have hL := lawful_fig8G_domain Pt ℓ hLaw
  have h1 := hL gq []; have h2 := hL t []
  rw [List.append_nil] at h1 h2; rw [heq, h1] at h2
  exact congrArg Prod.fst (Option.some.inj h2)

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmQDesCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRSerCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost
  sessPureExtCode

/-- Polymorphic unclamped 3-phase closer over an abstract challenger `W` (`CkaG` / `PrngG`). -/
private theorem dynFig8_unclamped_phases_core {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
        BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    (hDflt : ∀ gq : W.Domain, ∃ a : W.Range gq,
      ((OracleRangeCodec.codec (G := W) gq).encode a).length ≤ 1)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (hqcXQ : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb w
      (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC)
    (capChal : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) (hansG_hi : ∀ gq, ansG_out gq ≤ capChal) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let Ans : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ)
      (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb capChal (.inr (.inr g₀)) x y)
    let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n q qc R₀ xS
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
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
          (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
          (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re →
    (∀ (P_can : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop)
       (Q_dom' : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK' : ℕ → List Bool → Prop),
      (∀ (g : J_re.Tag) x', Q_dom' g x' →
        qBufOK' (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        P_can Q_dom' qBufOK' w (aEnc ℓ Pt) Ans 35
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc)) →
    (∀ (P_ht : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop),
      (∀ g x' y' o, sessOpOfBaseTag g = some o → P_ht ⟨g, x'⟩ y' →
        sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ o) g x' y') →
      (∀ g₀ x' y', P_ht ⟨.inr (.inr g₀), x'⟩ y' →
        sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) wb capChal (.inr (.inr g₀)) x' y') →
      ExtOKCHaltOn P_ht
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g = true)
        w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re) →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop)
      (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
        ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      ∃ Inv : ℕ → RAMSnapshot numRegs → Prop,
        (RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.initP T.tInit
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
            RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.handleP T.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.handleP T.tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.handleP T.tStep
              Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.finishP T.tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.finishP T.tFin
              Q_fin snap [b]) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re RL R_re Ans T Q_init Q_step Q_fin hGen hqcCanFn hEC_htFn
    x Q_in ansPredIn Q_dom qBufOK hQin hqBuf hLI hLS hLF hcI hcS hcF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hReachI hOutM hFitsI hFitsS hFitsF hQfI hQfS hQfF
  have hPt := (ptBitsOf_spec hPtF).2
  let e := WireIso.ofBij BR; let ansW := ansBudgetSum bPrim ansG_out
  let tD := fig8StepTD ℓ w n; let tS := fig8StepTS ℓ w n q
  let FB := dynFig8FB ℓ n; let HB := dynFig8HB ℓ n; let dst := dynFig8Dst
  let xI := dynFig8XI ℓ q; let xF := dynFig8XF; let Δ := fig8Delta ℓ w n q
  let B_ceil := Hmax HB Δ q + tS
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hWH := fig8_hWidth hWin hℓ hW
  have hBank := fig8BankCeiling_le_bankSz hWin hℓ hW
  obtain ⟨hΔI, hΔS_max, hΔF⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hcI hcS hcF
  have hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ := by
    dsimp only [tD, Δ, Fig8RedParamsInst.fig8TD, dynFig8XS] at hxS hΔS_max ⊢; omega
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by dsimp only [tD, fig8StepTD, sessQueryMaxF8]; omega)
  have hNE := shortAnsNonemptyAt_sum hbPrim_ne (shortAnsNonemptyAt_optRange hSplit hDflt hansG_lo)
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb hbPrim_le ansG_out
  have hCapChal_ans : ∀ g₀ x', ansW (e.toQ ⟨.inr (.inr g₀), x'⟩) ≤ capChal :=
    fun g₀ x' => hansG_hi (wb.toQ g₀ x')
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hSplit wb hbPrim_le ansG_out
  have hPA : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → Ans g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW (.inr (.inr g₀)) capChal
        (hCapChal_ans g₀) x' y' hS
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  have hTeq : T = compileRedB 35 w E EC_re R_re rc_re :=
    compileDynFig8Red_eq_reSamp (W := W) hw0 C K Dh encPt encT decT lam I_chal qc R₀
  have ⟨hInitEq, hStepEq, hFinEq⟩ :
      @Eq (RAMProgram numRegs) T.initP (compileRedB 35 w E EC_re R_re rc_re).initP ∧
      @Eq (RAMProgram numRegs) T.handleP (compileRedB 35 w E EC_re R_re rc_re).handleP ∧
      @Eq (RAMProgram numRegs) T.finishP (compileRedB 35 w E EC_re R_re rc_re).finishP :=
    mkTransducer_progs_eq hTeq
  have htInitEq : T.tInit = rc_re.init.tPre + (35 * R_re.init.cost + xI) + rc_re.init.tSuf + 1 := by
    rw [hTeq]; rfl
  have htStepEq : T.tStep = rc_re.step.tPre + (35 * R_re.handle.cost + xS) + rc_re.step.tSuf + 1 := by
    rw [hTeq]; rfl
  have htFinEq : T.tFin = rc_re.fin.tPre + (35 * R_re.finish.cost + xF) + rc_re.fin.tSuf + 1 := by
    rw [hTeq]; rfl
  have hROps := reSamp_liftFig8_redOps f hOps
  have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega)
      RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hqcCan := hqcCanFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK hqBuf
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hCanI := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXI hROps.1 hQFlat.init
  have hCanS := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXS hROps.2.1 hQFlat.handle
  have hCanF := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXF hROps.2.2 hQFlat.finish
  have hXQ1024 := mul_1024_wtStageExtra_le_qc_XQ hWin.1 hw0 wb qc hqcXQ hbPrim_le
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb
  obtain ⟨hDSGI, hStepBundle, hFinBundle⟩ := fig8_desSerOKG_3phases hWin hPtF hℓ hW wb qc Ans R₀ xS
    hxS hGen x Q_in hQin hLI hLS hLF hcI hcS hcF Reach XI hXI XS hXS XF hXF
    (fun k t s hk ht hR v hv => ⟨(hOutM k t s hk ht hR v hv).1, (hOutM k t s hk ht hR v hv).2.1⟩)
  have hPhaseOKI : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans
      (compilePhase w E EC_re rc_re.init R_re.init) T.tInit (RAMSnapshot.empty numRegs)
      (BitCodec.encode x) R_re.init (.cons x .nil) id
      (fun p z => (() = z.1) ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q p.2 z.2) :=
    htInitEq ▸ phaseOKG_of_genOKC (hGen.init hXI) rc_re.init le_rfl (RAMSnapshot.empty numRegs)
      (BitCodec.encode x) (.cons x .nil) hXI_le id _ hDSGI hFitsI
  have hRawI : RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.initP T.tInit
      Q_init.qTotal ansW
      (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
    rw [hInitEq]
    exact ramPhaseRawHaltsAt_of_phaseOKG_wireIso e w RAMMacros.none (aEnc ℓ Pt) Ans _ T.tInit
      Q_init.qTotal ansW _ _ R_re.init (.cons x .nil) id _ _ hPhaseOKI hPA
      (comp_queries_le_add hWtSum R_re.init)
      (fun _ snap v _ hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hReachI v hv⟩)
  have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.handleP T.tStep
          Q_step.qTotal ansW
          (fun outBits snap' => ∃ s',
            (∀ gq, bs = BitCodec.encode gq → Q_in gq →
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits)) ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s'))
          snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨t, ht, hbs⟩; subst hbs; rw [hStepEq]
    have hDSS := hStepBundle k hk snap s hinv hR t ht
    have hPOKS : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans
        (compilePhase w E EC_re rc_re.step R_re.handle) T.tStep snap (BitCodec.encode t)
        R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) id _ :=
      htStepEq ▸ phaseOKG_of_genOKC (hGen.handle hXS) rc_re.step le_rfl snap (BitCodec.encode t)
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) (hXS_le k t s hk ht hR) id _ hDSS
        (hFitsS k t s hk ht hR)
    refine ramPhaseRawHaltsAt_of_phaseOKG_wireIso e w RAMMacros.none (aEnc ℓ Pt) Ans _ T.tStep
      Q_step.qTotal ansW _ _ R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
      id _ _ hPOKS hPA (comp_queries_le_add hWtSum R_re.handle) ?_
    intro outBits snap' v _ hv ⟨hout, hinv'⟩
    obtain ⟨hm, hbnd, hbitsLe, hansP, hR'⟩ := hOutM k t s hk ht hR v hv
    refine ⟨v.2, fun gq hgq _ => ?_, hinv', hR'⟩
    have hqEq := fig8G_domain_encode_inj hLaw hgq; subst hqEq
    have hout' : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1 := hout
    obtain ⟨_, hpair, hdec⟩ := fig8RMatch_pair_encode_and_len hLaw gq v.1 outBits hout' hm hbnd
    exact ⟨hout' ▸ hbitsLe, hpair, hdec ▸ hansP⟩
  have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.finishP T.tFin
          Q_fin.qTotal ansW (fun _ _ => True) snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨b, hbs⟩; subst hbs; rw [hFinEq]
    have hDSF := hFinBundle k hk snap s hinv b
    have hPOKF : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans
        (compilePhase w E EC_re rc_re.fin R_re.finish) T.tFin snap (BitCodec.encode b)
        R_re.finish (.cons s (.cons b .nil)) id _ :=
      htFinEq ▸ phaseOKG_of_genOKC (hGen.finish hXF) rc_re.fin le_rfl snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) (hXF_le k s b hk hR) id _ hDSF (hFitsF k s b hk hR)
    exact ramPhaseRawHaltsAt_of_phaseOKG_wireIso e w RAMMacros.none (aEnc ℓ Pt) Ans _ T.tFin
      Q_fin.qTotal ansW _ _ R_re.finish (.cons s (.cons b .nil)) id _ _ hPOKF hPA
      (comp_queries_le_add hWtSum R_re.finish) (fun _ _ _ _ _ _ => trivial)
  have hEC_ht := hEC_htFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
    (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW g
      (sessOpAnsCap ℓ o) (fun z => hCapOp_ans g z o ho) x' y' hS)
    (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW (.inr (.inr g₀))
      capChal (hCapChal_ans g₀) x' y' hS)
  obtain ⟨hHaltI, hHaltS, hHaltF⟩ :=
    fig8Slice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
      (tD := tD) (tS := tS) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
      (Δ := Δ) (B := B_ceil) (bankSize := bankSz w)
      hWin hLaw hPt wb cc (dynFig8SmCodecCode_ccEq hw0) hrIn qc R₀ hOps x Q_in
      hQin hQMaxFit le_rfl (fig8TS_ge_142 ℓ w n q) le_rfl
      (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
      (fig8_hLayHB ℓ n) le_rfl hBank hWH Ans e ansW hNE hEC_ht
      hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
      (fun k t s hk ht hR v hv => ⟨(hOutM k t s hk ht hR v hv).1, (hOutM k t s hk ht hR v hv).2.1⟩)
      hFitsI hFitsS hFitsF hRawI hRawS hRawF
  let InvT := fun k snap s =>
    (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B_ceil
  refine ⟨fun k snap => k ≤ q ∧ ∃ s, InvT k snap s, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI
  · rw [hInitEq]
    exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
      rc_re.init R_re.init hCanI le_rfl (35 * R_re.init.cost + xI) T.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ hFitsI hQfI hDSGI
  · rw [hInitEq]
    exact stagePhaseQBound_of_phaseOKG_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans (fun _ _ => True)
      _ T.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_re.init (.cons x .nil)
      id _ hPhaseOKI (fun g x' y' _ hS => hPA g x' y' hS) (compQFit_true Ans R_re.init _)
      _ _ hWtP hWtG (xI / 1024)
      (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXI
        hQFlat.init (.cons x .nil)) (Nat.div_le_div_right hXI_le))
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ gq hq_in
    have hk : fuel < q := by omega
    have hDSS := hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in
    have hPOKS : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans
        (compilePhase w E EC_re rc_re.step R_re.handle) T.tStep snap (BitCodec.encode gq)
        R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil)) id _ :=
      htStepEq ▸ phaseOKG_of_genOKC (hGen.handle hXS) rc_re.step le_rfl snap (BitCodec.encode gq)
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil))
        (hXS_le fuel gq s hk hq_in hInvT.1.2) id _ hDSS (hFitsS fuel gq s hk hq_in hInvT.1.2)
    refine ⟨ramPhaseHaltsStepAt_mono_post
        (fun _ _ ⟨s', hp, hI'⟩ =>
          let ⟨h1, h2, h3⟩ := hp gq rfl hq_in; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
        (hHaltS hk hInvT ⟨gq, hq_in, rfl⟩), ?_, ?_⟩
    · rw [hStepEq]
      exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
        rc_re.step R_re.handle hCanS le_rfl (35 * R_re.handle.cost + xS) T.tStep
        snap (BitCodec.encode gq) (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil))
        (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
        (hFitsS fuel gq s hk hq_in hInvT.1.2) (hQfS fuel gq s hk hq_in hInvT.1.2) hDSS
    · rw [hStepEq]
      exact stagePhaseQBound_of_phaseOKG_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans
        (fun _ _ => True) _ T.tStep snap (BitCodec.encode gq) R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil)) id _ hPOKS
        (fun g x' y' _ hS => hPA g x' y' hS) (compQFit_true Ans R_re.handle _)
        _ _ hWtP hWtG (xS / 1024)
        (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXS
          hQFlat.handle _) (Nat.div_le_div_right (hXS_le fuel gq s hk hq_in hInvT.1.2)))
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ b
    have hDSF := hFinBundle fuel hfuel snap s hInvT.1.1 b
    have hPOKF : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) Ans
        (compilePhase w E EC_re rc_re.fin R_re.finish) T.tFin snap (BitCodec.encode b)
        R_re.finish (.cons s (.cons b .nil)) id _ :=
      htFinEq ▸ phaseOKG_of_genOKC (hGen.finish hXF) rc_re.fin le_rfl snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) (hXF_le fuel s b hfuel hInvT.1.2) id _ hDSF
        (hFitsF fuel s b hfuel hInvT.1.2)
    refine ⟨hHaltF hfuel hInvT ⟨b, rfl⟩, ?_, ?_⟩
    · rw [hFinEq]
      exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
        rc_re.fin R_re.finish hCanF le_rfl (35 * R_re.finish.cost + xF) T.tFin
        snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) (hQfF fuel s b hfuel hInvT.1.2) hDSF
    · rw [hFinEq]
      exact stagePhaseQBound_of_phaseOKG_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans
        (fun _ _ => True) _ T.tFin snap (BitCodec.encode b) R_re.finish (.cons s (.cons b .nil))
        id _ hPOKF (fun g x' y' _ hS => hPA g x' y' hS) (compQFit_true Ans R_re.finish _)
        _ _ hWtP hWtG (xF / 1024)
        (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXF
          hQFlat.finish _) (Nat.div_le_div_right (hXF_le fuel s b hfuel hInvT.1.2)))

theorem dynFig8_cka_phases_closed {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : (CkaG Pt).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) (hansG_hi : ∀ gq, ansG_out gq ≤ ckaPrngAnsCap) :
    let dPrim : BitCodec (sessPrimSpec ℓ Pt).Domain := inferInstance
    let pPrim : BitCodec (Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') := inferInstance
    let dOut : BitCodec (CkaG Pt).Domain := inferInstance
    let pOut : BitCodec (Σ q' : (CkaG Pt).Domain, (CkaG Pt).Range q') := inferInstance
    let pIn : BitCodec (Σ q' : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q') := inferInstance
    let dChal : BitCodec (sessPrimSpec ℓ Pt + CkaG Pt).Domain := inferInstance
    let pChal : BitCodec (Σ q' : (sessPrimSpec ℓ Pt + CkaG Pt).Domain,
      (sessPrimSpec ℓ Pt + CkaG Pt).Range q') := inferInstance
    let hw0 := pos_of_ramWordWindow hWin
    let qc := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 (ckaWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    letI := dPrim; letI := pPrim; letI := dOut; letI := pOut; letI := pIn
    letI := dChal; letI := pChal
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let Ans : AnsPred J_re :=
      ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    let T := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q qc R₀ xS
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wFig8Game (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wFig8Game (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game (CkaG Pt) C K Dh encPt encT decT lam
          (ckaTargetIface ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop)
      (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
        ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + CkaG Pt) w T.initP T.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + CkaG Pt) w qBufOK T.initP T.tInit
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (CkaG Pt) w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + CkaG Pt) w T.handleP T.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + CkaG Pt) w qBufOK T.handleP T.tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (CkaG Pt) w bPrim ansG_out T.handleP T.tStep
              Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + CkaG Pt) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + CkaG Pt) w qBufOK T.finishP T.tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (CkaG Pt) w bPrim ansG_out T.finishP T.tFin
              Q_fin snap [b]) := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapChal := fits_ckaPrngAnsCap hWin.1
  let hw0 := pos_of_ramWordWindow hWin
  exact dynFig8_unclamped_phases_core ckaG_sigma_split
    (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;>
      exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaQC C K Dh encPt encT decT lam w hw0) ⟨_, rfl⟩ ckaPrngAnsCap R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fig8RedGenOK1_cka_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq => ckaSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal
      hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 => ckaSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt
      RAMMacros.none _ P_ht h1 h2)

theorem dynFig8_prng_phases_closed {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : (PrngG Pt).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) (hansG_hi : ∀ gq, ansG_out gq ≤ ckaPrngAnsCap) :
    let dPrim : BitCodec (sessPrimSpec ℓ Pt).Domain := inferInstance
    let pPrim : BitCodec (Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') := inferInstance
    let dOut : BitCodec (PrngG Pt).Domain := inferInstance
    let pOut : BitCodec (Σ q' : (PrngG Pt).Domain, (PrngG Pt).Range q') := inferInstance
    let pIn : BitCodec (Σ q' : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q') := inferInstance
    let dChal : BitCodec (sessPrimSpec ℓ Pt + PrngG Pt).Domain := inferInstance
    let pChal : BitCodec (Σ q' : (sessPrimSpec ℓ Pt + PrngG Pt).Domain,
      (sessPrimSpec ℓ Pt + PrngG Pt).Range q') := inferInstance
    let hw0 := pos_of_ramWordWindow hWin
    let qc := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    letI := dPrim; letI := pPrim; letI := dOut; letI := pOut; letI := pIn
    letI := dChal; letI := pChal
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let Ans : AnsPred J_re :=
      prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
    let T := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q qc R₀ xS
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wFig8Game (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wFig8Game (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop)
      (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
        ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PrngG Pt) w T.initP T.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PrngG Pt) w qBufOK T.initP T.tInit
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (PrngG Pt) w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PrngG Pt) w T.handleP T.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PrngG Pt) w qBufOK T.handleP T.tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (PrngG Pt) w bPrim ansG_out T.handleP T.tStep
              Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PrngG Pt) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PrngG Pt) w qBufOK T.finishP T.tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (PrngG Pt) w bPrim ansG_out T.finishP T.tFin
              Q_fin snap [b]) := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapChal := fits_ckaPrngAnsCap hWin.1
  let hw0 := pos_of_ramWordWindow hWin
  exact dynFig8_unclamped_phases_core prngG_sigma_split
    (fun gq => by rcases gq with ((_ | _) | _) | _ <;>
      exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngQC C K Dh encPt encT decT lam w hw0) ⟨_, rfl⟩ ckaPrngAnsCap R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fig8RedGenOK1_prng_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq => prngSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal
      hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 => prngSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt
      RAMMacros.none _ P_ht h1 h2)

/-! ## §3. Polymorphic Clamped (`FsG` / `Fig8G`) 3-Phase Closers -/

private theorem dynFig8_clamped_phases_core {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W] [∀ t, Inhabited (W t)]
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
        BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    (hDflt : ∀ gq : W.Domain, ∃ a : W.Range gq,
      ((OracleRangeCodec.codec (G := W) gq).encode a).length ≤ 1)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (hqcXQ : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb w
      (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC)
    (capTag : I_chal.Tag → ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out (wb.toQ g₀ x') ≤ capTag g₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n q qc R₀ xS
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
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
          (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
          (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    let A₀ : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ)
      (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (capTag g₀) (.inr (.inr g₀)) x y)
    ∀ (Ans : AnsPred J_re)
      (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
      (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) →
      (∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) →
      (∀ g x' y', isNonChalTag g → clFn g x' y' = y') →
      RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re →
      QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        w RAMMacros.none (aEnc ℓ Pt) Ans 35
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) →
      QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        A₀ clFn w (aEnc ℓ Pt) Ans 35
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) →
      (∀ (P_can : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop)
         (Q_dom' : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK' : ℕ → List Bool → Prop),
        (∀ (g : J_re.Tag) x', Q_dom' g x' →
          qBufOK' (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
        QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          P_can Q_dom' qBufOK' w (aEnc ℓ Pt) Ans 35
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc)) →
      (∀ (P_ht : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop),
        (∀ g x' y' o, sessOpOfBaseTag g = some o → P_ht ⟨g, x'⟩ y' →
          sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ o) g x' y') →
        (∀ g₀ x' y', P_ht ⟨.inr (.inr g₀), x'⟩ y' →
          sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) wb (capTag g₀) (.inr (.inr g₀)) x' y') →
        ExtOKCHaltOn P_ht
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g = true)
          w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re) →
      RedLoopQueriesIn isNonChalTag R_re →
      ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
        (Q_in : (Fig8G Pt ℓ).Domain → Prop)
        (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
        (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
        (∀ t, Q_in t →
          natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
          (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
        (∀ (g : J_re.Tag) x', Q_dom g x' →
          qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
        LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
        LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
        LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
        R_re.init.cost ≤ fig8PhaseCostCap q →
        R_re.handle.cost ≤ fig8PhaseCostCap q →
        R_re.finish.cost ≤ fig8PhaseCostCap q →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
          (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
          ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → Reach k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
        WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          WireQDom J_re Ans Q_dom
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
        (∀ k s b, k ≤ q → Reach k s →
          WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
        ∃ Inv : ℕ → RAMSnapshot numRegs → Prop,
          (RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
            (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.initP T.tInit
            (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
           StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.initP T.tInit Q_init
            (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv (fuel + 1) snap →
            ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
              RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.handleP T.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ ansG_in gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.handleP T.tStep
                (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.handleP T.tStep
                Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv fuel snap →
            ∀ b : Bool,
              RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
                (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
                (fun _ _ => True) snap [b] ∧
              RAMPhaseCanonQueriesWhere (r := numRegs) (sessPrimSpec ℓ Pt + W) w qBufOK T.finishP T.tFin
                (ansBudgetSum bPrim ansG_out) snap [b] ∧
              StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.finishP T.tFin
                Q_fin snap [b]) := by
  intro hw0 f J_re BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re RL R_re T Q_init Q_step Q_fin A₀ Ans clFn
    hA_clamp hEqAns hIdNonChal hGen hqcOK hqcClamp hqcCanFn hEC_htFn hNoChal
    x Q_in ansPredIn Q_dom qBufOK hQin hqBuf hLI hLS hLF hcI hcS hcF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hReachI hOutM hFitsI hFitsS hFitsF hQfI hQfS hQfF
  have hPt := (ptBitsOf_spec hPtF).2
  let e := WireIso.ofBij BR; let ansW := ansBudgetSum bPrim ansG_out
  let tD := fig8StepTD ℓ w n; let tS := fig8StepTS ℓ w n q
  let FB := dynFig8FB ℓ n; let HB := dynFig8HB ℓ n; let dst := dynFig8Dst
  let xI := dynFig8XI ℓ q; let xF := dynFig8XF; let Δ := fig8Delta ℓ w n q
  let B_ceil := Hmax HB Δ q + tS
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hWH := fig8_hWidth hWin hℓ hW
  have hBank := fig8BankCeiling_le_bankSz hWin hℓ hW
  obtain ⟨hΔI, hΔS_max, hΔF⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hcI hcS hcF
  have hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ := by
    dsimp only [tD, Δ, Fig8RedParamsInst.fig8TD, dynFig8XS] at hxS hΔS_max ⊢; omega
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by dsimp only [tD, fig8StepTD, sessQueryMaxF8]; omega)
  have hNE := shortAnsNonemptyAt_sum hbPrim_ne (shortAnsNonemptyAt_optRange hSplit hDflt hansG_lo)
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb hbPrim_le ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hSplit wb hbPrim_le ansG_out
  have hPA₀ : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → A₀ g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW (.inr (.inr g₀)) (capTag g₀)
        (hansG_hi g₀) x' y' hS
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  have hTeq : T = compileRedB 35 w E EC_re R_re rc_re :=
    compileDynFig8Red_eq_reSamp (W := W) hw0 C K Dh encPt encT decT lam I_chal qc R₀
  have ⟨hInitEq, hStepEq, hFinEq⟩ :
      @Eq (RAMProgram numRegs) T.initP (compileRedB 35 w E EC_re R_re rc_re).initP ∧
      @Eq (RAMProgram numRegs) T.handleP (compileRedB 35 w E EC_re R_re rc_re).handleP ∧
      @Eq (RAMProgram numRegs) T.finishP (compileRedB 35 w E EC_re R_re rc_re).finishP :=
    mkTransducer_progs_eq hTeq
  have htInitEq : T.tInit = rc_re.init.tPre + (35 * R_re.init.cost + xI) + rc_re.init.tSuf + 1 := by
    rw [hTeq]; rfl
  have htStepEq : T.tStep = rc_re.step.tPre + (35 * R_re.handle.cost + xS) + rc_re.step.tSuf + 1 := by
    rw [hTeq]; rfl
  have htFinEq : T.tFin = rc_re.fin.tPre + (35 * R_re.finish.cost + xF) + rc_re.fin.tSuf + 1 := by
    rw [hTeq]; rfl
  have hROps := reSamp_liftFig8_redOps f hOps
  have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega)
      RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hqcCan := hqcCanFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK hqBuf
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hCanI := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXI hROps.1 hQFlat.init
  have hCanS := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXS hROps.2.1 hQFlat.handle
  have hCanF := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXF hROps.2.2 hQFlat.finish
  have hClampI := ecEq_clampOKOn_exprOn hEqAns hIdNonChal E EC_re _ _ hEC_eq hExpr hSampOK
    hqcOK hqcClamp le_rfl hXI hROps.1 hQFlat.init (noChalInLoops_of_loopQueriesIn hNoChal.1)
  have hClampS := ecEq_clampOKOn_exprOn hEqAns hIdNonChal E EC_re _ _ hEC_eq hExpr hSampOK
    hqcOK hqcClamp le_rfl hXS hROps.2.1 hQFlat.handle (noChalInLoops_of_loopQueriesIn hNoChal.2.1)
  have hClampF := ecEq_clampOKOn_exprOn hEqAns hIdNonChal E EC_re _ _ hEC_eq hExpr hSampOK
    hqcOK hqcClamp le_rfl hXF hROps.2.2 hQFlat.finish (noChalInLoops_of_loopQueriesIn hNoChal.2.2)
  have hXQ1024 := mul_1024_wtStageExtra_le_qc_XQ hWin.1 hw0 wb qc hqcXQ hbPrim_le
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb
  obtain ⟨hDSGI, hStepBundle, hFinBundle⟩ := fig8_desSerOKG_3phases hWin hPtF hℓ hW wb qc Ans R₀ xS
    hxS hGen x Q_in hQin hLI hLS hLF hcI hcS hcF Reach XI hXI XS hXS XF hXF
    (fun k t s hk ht hR v hv => ⟨(hOutM k t s hk ht hR v hv).1, (hOutM k t s hk ht hR v hv).2.1⟩)
  have hRawI : RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.initP T.tInit
      Q_init.qTotal ansW
      (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) := by
    rw [hInitEq]
    exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.init R_re.init hClampI le_rfl (35 * R_re.init.cost + xI) T.tInit Q_init.qTotal
      htInitEq.symm.le ansW (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ _ hFitsI hDSGI
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.init _) (comp_queries_le_add hWtSum R_re.init)
      (fun _ snap v hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hReachI v hv⟩)
  have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : (Fig8G Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.handleP T.tStep
          Q_step.qTotal ansW
          (fun outBits snap' => ∃ s',
            (∀ gq, bs = BitCodec.encode gq → Q_in gq →
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits)) ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s'))
          snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨t, ht, hbs⟩; subst hbs; rw [hStepEq]
    refine desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.step R_re.handle hClampS le_rfl (35 * R_re.handle.cost + xS) T.tStep Q_step.qTotal
      htStepEq.symm.le ansW snap (BitCodec.encode t) (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))
      (Nat.add_le_add_left (hXS_le k t s hk ht hR) _) id _ _ (hFitsS k t s hk ht hR)
      (hStepBundle k hk snap s hinv hR t ht)
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.handle _) (comp_queries_le_add hWtSum R_re.handle) ?_
    intro outBits snap' v hv ⟨hout, hinv'⟩
    obtain ⟨hm, hbnd, hbitsLe, hansP, hR'⟩ := hOutM k t s hk ht hR v hv
    refine ⟨v.2, fun gq hgq _ => ?_, hinv', hR'⟩
    have hqEq := fig8G_domain_encode_inj hLaw hgq; subst hqEq
    have hout' : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1 := hout
    obtain ⟨_, hpair, hdec⟩ := fig8RMatch_pair_encode_and_len hLaw gq v.1 outBits hout' hm hbnd
    exact ⟨hout' ▸ hbitsLe, hpair, hdec ▸ hansP⟩
  have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none T.finishP T.tFin
          Q_fin.qTotal ansW (fun _ _ => True) snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨b, hbs⟩; subst hbs; rw [hFinEq]
    exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.fin R_re.finish hClampF le_rfl (35 * R_re.finish.cost + xF) T.tFin Q_fin.qTotal
      htFinEq.symm.le ansW snap (BitCodec.encode b) (.cons s (.cons b .nil))
      (Nat.add_le_add_left (hXF_le k s b hk hR) _) id _ _ (hFitsF k s b hk hR)
      (hFinBundle k hk snap s hinv b)
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.finish _) (comp_queries_le_add hWtSum R_re.finish)
      (fun _ _ _ _ _ => trivial)
  have hEC_ht := hEC_htFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
    (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW g
      (sessOpAnsCap ℓ o) (fun z => hCapOp_ans g z o ho) x' y' hS)
    (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW (.inr (.inr g₀))
      (capTag g₀) (hansG_hi g₀) x' y' hS)
  obtain ⟨hHaltI, hHaltS, hHaltF⟩ :=
    fig8Slice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
      (tD := tD) (tS := tS) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
      (Δ := Δ) (B := B_ceil) (bankSize := bankSz w)
      hWin hLaw hPt wb cc (dynFig8SmCodecCode_ccEq hw0) hrIn qc R₀ hOps x Q_in
      hQin hQMaxFit le_rfl (fig8TS_ge_142 ℓ w n q) le_rfl
      (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
      (fig8_hLayHB ℓ n) le_rfl hBank hWH Ans e ansW hNE hEC_ht
      hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
      (fun k t s hk ht hR v hv => ⟨(hOutM k t s hk ht hR v hv).1, (hOutM k t s hk ht hR v hv).2.1⟩)
      hFitsI hFitsS hFitsF hRawI hRawS hRawF
  let InvT := fun k snap s =>
    (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B_ceil
  refine ⟨fun k snap => k ≤ q ∧ ∃ s, InvT k snap s, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI
  · rw [hInitEq]
    exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
      rc_re.init R_re.init hCanI le_rfl (35 * R_re.init.cost + xI) T.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ hFitsI hQfI hDSGI
  · rw [hInitEq]
    exact stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
      clFn (fun _ _ => True) rc_re.init R_re.init hClampI le_rfl (35 * R_re.init.cost + xI)
      T.tInit htInitEq.symm.le (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ hFitsI hDSGI
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.init _) _ _ hWtP hWtG (xI / 1024)
      (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXI
        hQFlat.init (.cons x .nil)) (Nat.div_le_div_right hXI_le))
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ gq hq_in
    have hk : fuel < q := by omega
    have hDSS := hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in
    refine ⟨ramPhaseHaltsStepAt_mono_post
        (fun _ _ ⟨s', hp, hI'⟩ =>
          let ⟨h1, h2, h3⟩ := hp gq rfl hq_in; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
        (hHaltS hk hInvT ⟨gq, hq_in, rfl⟩), ?_, ?_⟩
    · rw [hStepEq]
      exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
        rc_re.step R_re.handle hCanS le_rfl (35 * R_re.handle.cost + xS) T.tStep
        snap (BitCodec.encode gq) (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil))
        (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
        (hFitsS fuel gq s hk hq_in hInvT.1.2) (hQfS fuel gq s hk hq_in hInvT.1.2) hDSS
    · rw [hStepEq]
      exact stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
        clFn (fun _ _ => True) rc_re.step R_re.handle hClampS le_rfl (35 * R_re.handle.cost + xS)
        T.tStep htStepEq.symm.le snap (BitCodec.encode gq)
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc gq) .nil))
        (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
        (hFitsS fuel gq s hk hq_in hInvT.1.2) hDSS
        (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
        (compQFit_true Ans R_re.handle _) _ _ hWtP hWtG (xS / 1024)
        (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXS
          hQFlat.handle _) (Nat.div_le_div_right (hXS_le fuel gq s hk hq_in hInvT.1.2)))
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ b
    have hDSF := hFinBundle fuel hfuel snap s hInvT.1.1 b
    refine ⟨hHaltF hfuel hInvT ⟨b, rfl⟩, ?_, ?_⟩
    · rw [hFinEq]
      exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
        rc_re.fin R_re.finish hCanF le_rfl (35 * R_re.finish.cost + xF) T.tFin
        snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) (hQfF fuel s b hfuel hInvT.1.2) hDSF
    · rw [hFinEq]
      exact stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
        clFn (fun _ _ => True) rc_re.fin R_re.finish hClampF le_rfl (35 * R_re.finish.cost + xF)
        T.tFin htFinEq.symm.le snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) hDSF
        (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
        (compQFit_true Ans R_re.finish _) _ _ hWtP hWtG (xF / 1024)
        (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq (by decide) hXQ1024 hXF
          hQFlat.finish _) (Nat.div_le_div_right (hXF_le fuel s b hfuel hInvT.1.2)))

theorem dynFig8_fs_phases_closed {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n g₀) :
    let dPrim : BitCodec (sessPrimSpec ℓ Pt).Domain := inferInstance
    let pPrim : BitCodec (Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') := inferInstance
    let dOut : BitCodec (FsG Pt ℓ).Domain := inferInstance
    let pOut : BitCodec (Σ q' : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range q') := inferInstance
    let pIn : BitCodec (Σ q' : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q') := inferInstance
    let dChal : BitCodec (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain := inferInstance
    let pChal : BitCodec (Σ q' : (sessPrimSpec ℓ Pt + FsG Pt ℓ).Domain,
      (sessPrimSpec ℓ Pt + FsG Pt ℓ).Range q') := inferInstance
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    letI := dPrim; letI := pPrim; letI := dOut; letI := pOut; letI := pIn
    letI := dChal; letI := pChal
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let Ans : AnsPred J_re :=
      fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q qc R₀ xS
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wFig8Game (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wFig8Game (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    RedLoopQueriesIn isNonChalTag R_re →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop)
      (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
        ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsG Pt ℓ) w T.initP T.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsG Pt ℓ) w qBufOK T.initP T.tInit
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (FsG Pt ℓ) w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsG Pt ℓ) w T.handleP T.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsG Pt ℓ) w qBufOK T.handleP T.tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (FsG Pt ℓ) w bPrim ansG_out T.handleP T.tStep
              Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsG Pt ℓ) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsG Pt ℓ) w qBufOK T.finishP T.tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (FsG Pt ℓ) w bPrim ansG_out T.finishP T.tFin
              Q_fin snap [b]) := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW
  have hcapNat := fits_fsCapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynFig8_clamped_phases_core fsG_sigma_split
    (fun gq => by rcases gq with (((((_ | _) | _) | _) | _) | _) <;>
      exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w hw0 n q) ⟨_, rfl⟩ (fsAnsCap ℓ q n) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (fsClampFn hw0 fsCapNat)
    (fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat)
    (fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n))
    (fsClampFn_eq_on_nonChal hw0)
    (fig8RedGenOK1_fs_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps)
    (fsSessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none)
    hqcCC.1 hqcCC.2
    (fun P_ht h1 h2 => fsSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt
      RAMMacros.none _ P_ht h1 h2)

theorem dynFig8_f8_phases_closed {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀) (hxS : xS ≤ dynFig8XS ℓ n q)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8G Pt ℓ).Domain → ℕ} {ansG_out : (Fig8G Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀) :
    let dPrim : BitCodec (sessPrimSpec ℓ Pt).Domain := inferInstance
    let pPrim : BitCodec (Σ q' : (sessPrimSpec ℓ Pt).Domain, (sessPrimSpec ℓ Pt).Range q') := inferInstance
    let dOut : BitCodec (Fig8G Pt ℓ).Domain := inferInstance
    let pOut : BitCodec (Σ q' : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q') := inferInstance
    let pIn : BitCodec (Σ q' : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range q') := inferInstance
    let dChal : BitCodec (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain := inferInstance
    let pChal : BitCodec (Σ q' : (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Domain,
      (sessPrimSpec ℓ Pt + Fig8G Pt ℓ).Range q') := inferInstance
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    letI := dPrim; letI := pPrim; letI := dOut; letI := pOut; letI := pIn
    letI := dChal; letI := pChal
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let Ans : AnsPred J_re :=
      fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qc R₀ xS
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := dynFig8XI ℓ q / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := xS / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wFig8Prim (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wFig8Game (Fig8G Pt ℓ) C K Dh encPt encT decT lam
          (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := dynFig8XF / 1024 }
    RedLoopQueriesIn isNonChalTag R_re →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
      (Q_in : (Fig8G Pt ℓ).Domain → Prop)
      (ansPredIn : (gq : (Fig8G Pt ℓ).Domain) → (Fig8G Pt ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t →
        natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.init) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.handle) →
      LayoutOK (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (compReq E EC_re R_re.finish) →
      R_re.init.cost ≤ fig8PhaseCostCap q →
      R_re.handle.cost ≤ fig8PhaseCostCap q →
      R_re.finish.cost ≤ fig8PhaseCostCap q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ dynFig8XI ℓ q)
        (XS : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ dynFig8XF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 ∧
        ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ ansG_in t ∧
        ansPredIn t ((fig8SmCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w T.initP T.tInit Q_init.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
          (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w qBufOK T.initP T.tInit
          (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ) w bPrim ansG_out T.initP T.tInit Q_init
          (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
          ∀ gq : (Fig8G Pt ℓ).Domain, Q_in gq →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w T.handleP T.tStep Q_step.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansG_in gq ∧
                BitCodec.encode (⟨gq, (gameOf (Fig8G Pt ℓ)).decR gq outBits⟩ :
                  Σ q', (Fig8G Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (Fig8G Pt ℓ)).decR gq outBits) ∧ Inv fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w qBufOK T.handleP T.tStep
              (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ) w bPrim ansG_out T.handleP T.tStep
              Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + Fig8G Pt ℓ) w qBufOK T.finishP T.tFin
              (ansBudgetSum bPrim ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (Fig8G Pt ℓ) w bPrim ansG_out T.finishP T.tFin
              Q_fin snap [b]) := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW
  have hcapNat := fits_fig8CapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  have hqcCC := f8SessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynFig8_clamped_phases_core fig8G_sigma_split
    (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;>
      exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fig8SmWireBij ℓ Pt)
    (fig8QC C K Dh encPt encT decT lam w hw0 n q) ⟨_, rfl⟩ (fig8AnsCap ℓ q n) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (fig8ClampFn hw0 fig8CapNat)
    (fig8AnsA₀_to_A_clamp hw0 hcapTag hcapNat)
    (fig8AnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n))
    (fig8ClampFn_eq_on_nonChal hw0)
    (fig8RedGenOK1_f8_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps)
    (f8SessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none)
    hqcCC.1 hqcCC.2
    (fun P_ht h1 h2 => f8SessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt
      RAMMacros.none _ P_ht h1 h2)

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core
