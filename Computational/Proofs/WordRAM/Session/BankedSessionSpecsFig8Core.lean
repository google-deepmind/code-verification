/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery -- proof-setup: allow-public-import WireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries -- proof-setup: allow-public-import QueryCodeCanonOn and WireQDom appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile -- proof-setup: allow-public-import CompXB, compLen, and compReq appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn -- proof-setup: allow-public-import QueryCodeOKOn appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileCodec -- proof-setup: allow-public-import CodecCode appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import DesSerOKG and RedGenOK1 appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC -- proof-setup: allow-public-import QueryCode appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Phase -- proof-setup: allow-public-import DesOK, InvN, and LayoutOK appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt -- proof-setup: allow-public-import ExtOKCHaltOn appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ -- proof-setup: allow-public-import stageQBufOK, sessChalQDom, and opCap canon/clamp predicates appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PhaseQSpec, QueryCodeClampOKOn, StagePhaseQBound, and sessAllPrimCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import compileDynFig8Red and mkDynFig8RedParams appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops -- proof-setup: allow-public-import RedLoopQueriesIn appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore -- proof-setup: allow-public-import Fig8SyntacticQueryPkg, wFig8Prim, and wFig8Game appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs -- proof-setup: allow-public-import fig8SmRTSer, fig8SmSer, and phaseDesCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap -- proof-setup: allow-public-import sessAllPrimCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 -- proof-setup: allow-public-import RAMPhaseRawHaltsAt and Fig8ROutBound appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode -- proof-setup: allow-public-import nativeRC appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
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
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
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
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared 3-Phase Closers for `#22` Session Slices `s3` & `s4` (`Session/BankedSessionSpecsFig8Core`)

**Not trusted.** Unified reduction-agnostic core bridges for all dynamic `Fig8G` (`s3`) and
`Fig8DFG` (`s4`) reductions, built over `AutoSessBankedCore` and `AutoSessBankedStage34`:

1. **`§1` Transducer `xS`-independence, `Fig8G` output round-trip, & budget/ceiling bounds**.
2. **`§2` Polymorphic `Fig8LikePhasesClosedProp`, `fig8Like_desSerOKG_3phases`, & `dynFig8Like_phases_core`**.
3. **`§3` Specialized `Fig8G` (`s3`) closers (`CkaG`, `PrngG`, `FsG`, `Fig8G`)**.

LEAVES: `#22` (`TCH-2` Session `s3` & `s4`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK)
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
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR
  atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8G_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true comp_queries_le_add
  desSerOKG_clamped_rawHalts_wireIso ecEq_canonOn_exprOn ecEq_clampOKOn_exprOn
  ecEq_wCost_of_compXB_div mkTransducer_progs_eq ramPhaseHaltsStepAt_mono_post
  shortAnsNonemptyAt_optRange shortAnsNonemptyAt_sum
  stagePhaseQBound_of_desSerOKG_clamped_wireIso stagePhaseQBound_of_phaseOKG_wireIso
  wCost_mono_rem)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (fig8AnsA₀_to_A_clamp
  fig8SmRTSer_bits_arm0_eq fsAnsA₀_to_A_clamp mul_1024_wtStageExtra_le_opCap_XQ
  noChalInLoops_of_loopQueriesIn sessOpOfBaseTag_ansB_le shortAnsAt_opCap_nonChal wtStage_toQ_le)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (ckaSessQueryCode_opCap_canonOn
  f8SessQueryCode_opCap_canonClamp fig8AnsA₀_eq_on_nonChal fig8ClampFn
  fig8ClampFn_eq_on_nonChal fsAnsA₀_eq_on_nonChal fsClampFn fsClampFn_eq_on_nonChal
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
  fig8SmRTSer fig8SmRTSer_bits_arm1 fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none fig8SmSer
  fig8SmSerLen nativeWire_decodeOut_eq phaseDesCode phaseDesLen)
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
open Computational.Proofs.WordRAM.Session.SessionTouchedClose
  (sessionRAMTimeMax_four_mul_lt_bankSize)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 (Fig8InitDesSpec RAMPhaseRawHaltsAt
  desSerOKG_nativeRC_finish_34 desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34
  dynFig8SmCodecCode_ccEq fig8InitDesSpec_dynInUnit fig8SmCodecCode_step_desOKT65
  fig8SmRSerCode_serNatOKPT_outBound fig8SmSer_bool_serNatOKPT fig8SmSer_unit_serNatOKPT
  inOK_of_len_le_34 phaseDesCode_bool_desOKT ramPhaseRawHaltsAt_of_phaseOKG_wireIso
  shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
  (fig8Slice_phases_haltStep_of_ext)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
  (ckaSessExtCodeC_extOKCHaltOn_closed f8SessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed prngSessExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser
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
    (xS₁ ≤ xS₂ → T₁.tInit ≤ T₂.tInit ∧ T₁.tStep ≤ T₂.tStep ∧ T₁.tFin ≤ T₂.tFin) :=
  ⟨⟨_, _, _, rfl, rfl⟩, fun hxS => ⟨le_rfl, by dsimp only [compileRedB, mkTransducer, nativeRC,
    Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN, phaseFuel]; omega, le_rfl⟩⟩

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
  have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hXI : dynFig8XI ℓ q / 1024 ≤ 1024000000 + 4194304 * (q + 2) := by
    dsimp only [dynFig8XI, fig8XI]; norm_num; omega
  have hXS : xS / 1024 ≤ n_red + 1024000000 + 4294967296 * (q + 2) := by
    dsimp only [dynFig8XS, fig8XS] at hxS; norm_num at hxS; omega
  have hXF : dynFig8XF / 1024 = 32768 := by decide
  have hqXS := Nat.mul_le_mul_left q hXS
  nlinarith

private theorem fig8BankCeiling_le_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hRatch : 102400000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hTimeGe : 65536 * (102400000 * (q + 3) ^ 2) + 1024 * (q + 3) * (n + 1) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have ⟨_, hw192⟩ := hWin
  have hCeil : Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q ≤
      4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, dynFig8HB, Fig8RedParamsInst.fig8HB, Fig8RedParamsInst.fig8FB, fig8Delta,
      Fig8RedParamsInst.fig8TD, fig8StepTD, fig8PhaseCostCap, fig8XS, fig8StepTS, sessQueryMaxF8]
    have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
    have hwQ := Nat.mul_le_mul_right (q + 2) hw192
    have hwℓ := Nat.mul_le_mul hw192 hℓ.le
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
  exact (congrArg (compileRedB 35 w E EC RL)
    (nativeRC_reSampR f E EC RL cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
      (dynFig8XI ℓ q) xS dynFig8XF).symm).trans
    (compileRedB_reSampR f 35 w E EC RL rc_re).symm

/-! ## §2. Unified Polymorphic `Fig8G` / `Fig8DFG` 3-Phase Engine -/

/-- Shared 3-phase `DesSerOKG` output bundle for any `Fig8G` (`s3`) or `Fig8DFG` (`s4`) reduction. -/
@[expose, reducible] def Fig8LikeDesSer3Prop {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιIn : Type} {G_in : OracleSpec ιIn} [BitCodec G_in.Domain]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (serBits : Cd_in.R.denote → List Bool)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G_in Cd_in (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF Δ : ℕ)
    (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
    (Q_in : G_in.Domain → Prop)
    (Reach : ℕ → (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))).σ.denote → Prop) : Prop :=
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
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.init
    (compilePhase w E EC_re rc_re.init R_re.init) (compLen E EC_re R_re.init)
    (35 * R_re.init.cost + xI) (RAMSnapshot.empty numRegs) (BitCodec.encode x)
    R_re.init (.cons x .nil) id
    (fun p z => (() = z.1) ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q p.2 z.2) ∧
  (∀ (k : ℕ) (_ : k < q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
    InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s → Reach (k + 1) s →
    ∀ (t : G_in.Domain), Q_in t →
      DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.step
        (compilePhase w E EC_re rc_re.step R_re.handle) (compLen E EC_re R_re.handle)
        (35 * R_re.handle.cost + xS) snap (BitCodec.encode t) R_re.handle
        (.cons s (.cons (Cd_in.qenc t) .nil)) id
        (fun p v => p.1 = serBits v.1 ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k p.2 v.2)) ∧
  (∀ (k : ℕ) (_ : k ≤ q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
    InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s → ∀ (b : Bool),
      DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.fin
        (compilePhase w E EC_re rc_re.fin R_re.finish) (compLen E EC_re R_re.finish)
        (35 * R_re.finish.cost + xF) snap (BitCodec.encode b) R_re.finish
        (.cons s (.cons b .nil)) id (fun p o => (nativeWire false).decodeOut p.1 = o))

/-- Shared 3-phase closure proposition for any dynamic `Fig8G` (`s3`) or `Fig8DFG` (`s4`)
reduction compiled to `(initP, handleP, finishP, tInit, tStep, tFin)` against challenger `W`. -/
@[expose, reducible] def Fig8LikePhasesClosedProp {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (serBits : Cd_in.R.denote → List Bool) (outBnd : Cd_in.R.denote → Prop)
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin))))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      G_in Cd_in (dynInTy .unit) .unit .bool .bool)
    {r : ℕ} (initP handleP finishP : RAMProgram r) (tInit tStep tFin : ℕ)
    (FB HB dst xI xS xF : ℕ) (CostI CostS CostF : Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (ansG_in : G_in.Domain → ℕ) (ansG_out : W.Domain → ℕ) : Prop :=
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
  let Q_init : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.init
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) R_re.init
      bPrimWords := 512, wPrimExtra := xI / 1024 }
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
      bPrimWords := 512, wPrimExtra := xF / 1024 }
  ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
    (Q_in : G_in.Domain → Prop)
    (ansPredIn : (gq : G_in.Domain) → G_in.Range gq → Prop)
    (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
    (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
    (∀ (g : J_re.Tag) x', Q_dom g x' →
      qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
        (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
    LayoutOK FB HB dst (compReq E EC_re R_re.init) →
    LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
    LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
    CostI → CostS → CostF →
    ∀ (Reach : ℕ → R_re.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
      (_ : XI (.cons x .nil) ≤ xI)
      (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
      (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        XS (.cons s (.cons (Cd_in.qenc t) .nil)) ≤ xS)
      (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
      (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
    (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
        RMatch t v.1 ∧ outBnd v.1 ∧ (serBits v.1).length ≤ ansG_in t ∧
        ansPredIn t (Cd_in.rdec t v.1) ∧ Reach k v.2) →
    compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))) →
    (∀ k s b, k ≤ q → Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
    WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
    (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      WireQDom J_re Ans Q_dom (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil)))) →
    (∀ k s b, k ≤ q → Reach k s →
      WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
    ∃ Inv : ℕ → RAMSnapshot r → Prop,
      (RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w initP tInit Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
        (RAMSnapshot.empty r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK initP tInit
        (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty r) (BitCodec.encode x) ∧
       StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out initP tInit Q_init
        (RAMSnapshot.empty r) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot r), Inv (fuel + 1) snap →
        ∀ gq : G_in.Domain, Q_in gq →
          RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w handleP tStep Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ :
                Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf G_in).decR gq outBits) ∧ Inv fuel snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK handleP tStep
            (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out handleP tStep
            Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot r), Inv fuel snap →
        ∀ b : Bool,
          RAMPhaseHaltsStepAt (r := r) (sessPrimSpec ℓ Pt + W) w finishP tFin Q_fin.qTotal
            (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (r := r) (sessPrimSpec ℓ Pt + W) w qBufOK finishP tFin
            (ansBudgetSum bPrim ansG_out) snap [b] ∧
          StagePhaseQBound (r₀ := r) (sessPrimSpec ℓ Pt) W w bPrim ansG_out finishP tFin
            Q_fin snap [b])

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmQDesCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRSerCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost
  sessPureExtCode

/-- Polymorphic 3-phase `DesSerOKG` bundle for any `Fig8G` or `Fig8DFG` reduction sharing
`phaseDesCode` init/finish codecs and `fig8SmSer` init/finish serializers. -/
theorem fig8Like_desSerOKG_3phases {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιIn : Type} {G_in : OracleSpec ιIn} [BitCodec G_in.Domain]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (serBits : Cd_in.R.denote → List Bool) (outBnd : Cd_in.R.denote → Prop)
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G_in Cd_in (dynInTy .unit) .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt)) (tD tS FB HB dst xI xS xF Δ : ℕ)
    (hcc : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool =
        phaseDesCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.desLen .bool =
        phaseDesLen (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧ cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (pos_of_ramWordWindow hWin) cc (dynInTy .unit))
    (hWH : Fits w (Hmax HB Δ q + tS))
    (htD_bool : w + 72 ≤ tD) (htS_min : 142 ≤ tS) (hHB512 : 513 ≤ HB)
    (hHBqMax : sessQueryMaxF8 ℓ n + 1 ≤ HB) :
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
    let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
    let AnsJ : AnsPred J_re := Ans
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : G_in.Domain → Prop),
      (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      DesOK (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle) 0
        (cc.desLen Cd_in.Q) HB cc.tD Cd_in.Q
        (fun bs v => ∃ t, Q_in t ∧ bs = BitCodec.encode t ∧ v = Cd_in.qenc t) →
      (∀ (k : ℕ) (_ : k < q) (t : G_in.Domain),
        SerNatOKP (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
          (compilePhase w E EC_re rc_re.step R_re.handle)
          (cc.desLen Cd_in.Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
          (cc.serLen Cd_in.R) HB (Hmax HB Δ q) cc.tS Cd_in.R
          (fun r => RMatch t r ∧ outBnd r)
          (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
            Cd_in.Q (Cd_in.qenc t) (c.data.mem (FB + 1)))
          (fun bs' r => bs' = serBits r)) →
      LayoutOK FB HB dst (compReq E EC_re R_re.init) →
      LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
      LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
      tD + (35 * R_re.init.cost + xI) ≤ Δ →
      tD + (35 * R_re.handle.cost + xS) ≤ Δ →
      tD + (35 * R_re.finish.cost + xF) ≤ Δ →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB AnsJ E EC_re R_re.init XI)
        (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB AnsJ E EC_re R_re.handle XS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB AnsJ E EC_re R_re.finish XF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re AnsJ (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
          RMatch t v.1 ∧ outBnd v.1) →
      Fig8LikeDesSer3Prop (q := q) Cd_in serBits hWin C K Dh encPt encT decT lam hBij qc AnsJ R₀
        cc FB HB dst xI xS xF Δ x Q_in Reach := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re rc_re AnsJ hGen x Q_in hQin hDesS hSerSFn hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI XS hXS XF hXF hOutM2
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hserEq, hserLenEq⟩ := hcc
  have hPt := (ptBitsOf_spec hPtF).2
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hFit512 : Fits w 512 :=
    lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  have hlI := (hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)
  have hDesI := (hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
    (compilePhase w E EC_re rc_re.init R_re.init) 1 HB
    (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
  have hSerI := hserLenEq ▸ (fig8SmSer_unit_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
    hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
    (P := fun _ => True) (Extra := fun _ => True) (htSEq ▸ le_trans (by decide : 20 ≤ 142) htS_min)
    (hserEq ▸ blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI)).toSerNatOKP
  refine ⟨desSerOKG_of_desSerOK (Ans := AnsJ) (cm := R_re.init)
    (desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI)
      (htDEq ▸ hDesI) hSerI (fun _ _ _ => rfl) (BitCodec.encode x) x
      (inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512 hHB512) rfl), ?_, ?_⟩
  · intro k hk snap s hinv hR t ht
    have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen Cd_in.Q + 5)
    exact desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS _ serBits id
      (fun r => RMatch t r ∧ outBnd r) (fun bs' r => bs' = serBits r) hWH' hLS (htDEq ▸ hΔS)
      hDesS k hk snap s hinv (BitCodec.encode t) (Cd_in.qenc t)
      (inOK_of_len_le_34 hw0 (hQin t ht).2 hQMaxFit hHBqMax) ⟨t, ht, rfl, rfl⟩
      (hOutM2 k t s hk ht hR) (hSerSFn k hk t) (fun _ _ _ hbs' => hbs')
  · intro k hk snap s hinv b
    have hlF := (hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)
    have hDesF := hdesLenB.symm ▸ (phaseDesCode_bool_desOKT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.fin R_re.finish) 0 HB cc.tD (htDEq ▸ htD_bool)
      (hdesB ▸ blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
    have hSerF := hserLenEq ▸ (fig8SmSer_bool_serNatOKPT (ℓ := ℓ) (Pt := Pt)
      (spec := wireSpec J_re) hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q)
      (tS := cc.tS) (P := fun _ => True) (Extra := fun _ => True) (htSEq ▸ htS_min)
      (hserEq ▸ blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF)).toSerNatOKP
    exact desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF k hk snap s hinv
      (BitCodec.encode b) b (inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length])
        (fits_one hw0) (by omega)) rfl (fun _ _ => trivial) hSerF
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)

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
      Fig8LikeDesSer3Prop (q := q) (fig8SmCodec ℓ Pt) (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        hWin C K Dh encPt encT decT lam hBij qc AnsJ R₀ cc
        (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
        (fig8Delta ℓ w n q) x Q_in Reach := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re cc AnsJ hGen x Q_in hQin hLI hLS hLF hcI hcS hcF
    Reach XI hXI XS hXS XF hXF hOutM2
  have hPt := (ptBitsOf_spec hPtF).2; have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  obtain ⟨hΔI, hΔS_max, hΔF⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hcI hcS hcF
  have hΔS : fig8StepTD ℓ w n + (35 * R_re.handle.cost + xS) ≤ fig8Delta ℓ w n q := by
    dsimp only [Fig8RedParamsInst.fig8TD, dynFig8XS] at hxS hΔS_max ⊢; omega
  let rc_re := nativeRC E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
    (dynFig8XI ℓ q) xS dynFig8XF
  obtain ⟨h1, h2, h3, h4, _, _, h7, h8⟩ :=
    dynFig8SmCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := fig8StepTD ℓ w n) (tS := fig8StepTS ℓ w n q) hw0
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := fig8StepTD ℓ w n)
    (tS := fig8StepTS ℓ w n q) hw0 hWin.1 hPt (by dsimp only [fig8StepTD, sessQueryMaxF8]; omega)
  exact fig8Like_desSerOKG_3phases (fig8SmCodec ℓ Pt) Fig8RMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
    hWin hPtF hℓ hW hBij qc AnsJ R₀ cc (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF (fig8Delta ℓ w n q)
    ⟨h1, h2, h3, h4, h7, h8⟩ hrIn (fig8_hWidth hWin hℓ hW)
    (by dsimp only [fig8StepTD]; omega) (fig8TS_ge_142 ℓ w n q)
    (by dsimp only [dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
    (by have := fig8_hLayHB ℓ n; dsimp only [dynFig8HB]; omega)
    hGen x Q_in hQin
    (fig8SmCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.step R_re.handle) 0 (dynFig8HB ℓ n) cc.tD cc.tS Q_in
      (fun t' ht' => let ⟨hnf', hl'⟩ := hQin t' ht'; ⟨hnf', fits_mono hl' hQMaxFit, by
        dsimp only [cc, dynFig8SmCodecCode, fig8StepTD]; have := Nat.mul_le_mul_left 67 hl'; omega⟩)
      (by dsimp only [cc, dynFig8SmCodecCode, fig8StepTD]; omega)
      (blockAt_stepN_des w E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
        (dynFig8XI ℓ q) xS dynFig8XF)).1
    (fun k hk t =>
      have hlS := (hGen.handle hXS).1 [0, 1] dynFig8Dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)
      (fig8SmRSerCode_serNatOKPT_outBound (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
        hw0 (M := RAMMacros.none) (HB := dynFig8HB ℓ n)
        (Hmax := Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q) (tS := cc.tS)
        (P := fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        (Extra := fun c => Repr w (aEnc ℓ Pt) (dynFig8HB ℓ n) (c.data.regs regHp) c.data.mem
          (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) (c.data.mem (dynFig8FB ℓ n + 1)))
        (fun _ h => h.2) le_rfl
        (blockAt_stepN_ser w E EC_re R_re cc (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst
          (dynFig8XI ℓ q) xS dynFig8XF hlS)).toSerNatOKP)
    hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2

private theorem fig8G_domain_encode_inj {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) {gq t : (Fig8G Pt ℓ).Domain}
    (heq : BitCodec.encode t = BitCodec.encode gq) : gq = t := by
  have h1 := lawful_fig8G_domain Pt ℓ hLaw gq []; have h2 := lawful_fig8G_domain Pt ℓ hLaw t []
  rw [List.append_nil] at h1 h2; rw [heq, h1] at h2; exact congrArg Prod.fst (Option.some.inj h2)

/-- Raw-to-banked-step halts lift assumption bundled for `dynFig8Like_phases_core`. -/
@[expose, reducible] def Fig8LikeHaltsLiftProp {ℓ w q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιIn : Type} {G_in : OracleSpec ιIn} [BitCodec G_in.Domain]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ)
    (HB Δ B_ceil : ℕ) (ansW : (sessPrimSpec ℓ Pt + W).Domain → ℕ)
    (σ : Ty (atomicSig ℓ Pt)) (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
    (Q_in : G_in.Domain → Prop) (Reach : ℕ → σ.denote → Prop) : Prop :=
  ∀ {qI qS qF : ℕ} {PostStep : List Bool → List Bool → σ.denote → σ.denote → Prop},
    RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
      initP tInit qI ansW
      (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
    (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          handleP tStep qS ansW
          (fun outBits snap' => ∃ s', PostStep bs outBits s s' ∧
            (InvN w (aEnc ℓ Pt) HB Δ q σ k snap' s' ∧ Reach k s')) snap bs) →
    (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          finishP tFin qF ansW (fun _ _ => True) snap bs) →
    let InvT := fun k snap s =>
      (InvN w (aEnc ℓ Pt) HB Δ q σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B_ceil
    RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w
      initP tInit qI (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
      (fun _ snap => ∃ s, True ∧ InvT q snap s)
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
    (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : σ.denote},
      InvT (k + 1) snap s →
      ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w
          handleP tStep qS (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' => ∃ s', PostStep bs outBits s s' ∧ InvT k snap' s') snap bs) ∧
    (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : σ.denote},
      InvT k snap s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseHaltsStepAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w
          finishP tFin qF (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap bs)

/-- Unified 3-phase closer over abstract source game `G_in` (`Fig8G` or `Fig8DFG`) and abstract
challenger `W`, covering both unclamped (`CkaG` / `PrngG`) and clamped (`FsG` / `Fig8G` / `Fig8DFG`)
modes via `hMode`. -/
theorem dynFig8Like_phases_core {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιIn : Type} {G_in : OracleSpec ιIn}
    [BitCodec G_in.Domain] [BitCodec (Σ q' : G_in.Domain, G_in.Range q')] [OracleRangeCodec G_in]
    (Cd_in : GameCodec (atomicSig ℓ Pt) G_in)
    (RMatch : G_in.Domain → Cd_in.R.denote → Prop)
    (serBits : Cd_in.R.denote → List Bool) (outBnd : Cd_in.R.denote → Prop)
    (hDomInj : ∀ {gq t : G_in.Domain}, BitCodec.encode t = BitCodec.encode gq → gq = t)
    (hPairEnc : ∀ (t : G_in.Domain) (r : Cd_in.R.denote) (outBits : List Bool),
      outBits = serBits r → RMatch t r → outBnd r →
      BitCodec.encode (⟨t, (gameOf G_in).decR t outBits⟩ : Σ q', G_in.Range q') =
        BitCodec.encode t ++ outBits ∧ (gameOf G_in).decR t outBits = Cd_in.rdec t r)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W]
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
        BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    (hDflt : ∀ gq : W.Domain, ∃ a : W.Range gq,
      ((OracleRangeCodec.codec (G := W) gq).encode a).length ≤ 1)
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (hqcXQ : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb w
      (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC)
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      G_in Cd_in (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (cc : CodecCode (atomicSig ℓ Pt)) (tD tS FB HB dst xI xS xF Δ : ℕ)
    (CostI CostS CostF : Prop)
    (initP handleP finishP : RAMProgram numRegs) (tInit tStep tFin : ℕ)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : G_in.Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
    let A₀ : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
    let e := WireIso.ofBij BR
    let ansW := ansBudgetSum bPrim ansG_out
    let B_ceil := Hmax HB Δ q + tS
    (initP = (compileRedB 35 w E EC_re R_re rc_re).initP ∧
      handleP = (compileRedB 35 w E EC_re R_re rc_re).handleP ∧
      finishP = (compileRedB 35 w E EC_re R_re rc_re).finishP) →
    tInit = rc_re.init.tPre + (35 * R_re.init.cost + xI) + rc_re.init.tSuf + 1 →
    tStep = rc_re.step.tPre + (35 * R_re.handle.cost + xS) + rc_re.step.tSuf + 1 →
    tFin = rc_re.fin.tPre + (35 * R_re.finish.cost + xF) + rc_re.fin.tSuf + 1 →
    (CostI → CostS → CostF →
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) →
    ∀ (Ans : AnsPred J_re),
      (∀ g₀ x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨.inr (.inr g₀), x'⟩ y' →
        capChal g₀ x' y') →
      (A₀ = Ans ⊕'
        (Σ' (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
          (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) ∧
          (∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) ∧
          (∀ g x' y', isNonChalTag g → clFn g x' y' = y') ∧
          QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            w RAMMacros.none (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            A₀ clFn w (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          RedLoopQueriesIn isNonChalTag R_re)) →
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
        (∀ g₀ x' y', P_ht ⟨.inr (.inr g₀), x'⟩ y' → capChal g₀ x' y') →
        ExtOKCHaltOn P_ht
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g = true)
          w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re) →
      (∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : G_in.Domain → Prop),
        (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
          (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
        LayoutOK FB HB dst (compReq E EC_re R_re.init) →
        LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
        LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
        tD + (35 * R_re.init.cost + xI) ≤ Δ →
        tD + (35 * R_re.handle.cost + xS) ≤ Δ →
        tD + (35 * R_re.finish.cost + xF) ≤ Δ →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF),
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
            RMatch t v.1 ∧ outBnd v.1) →
        Fig8LikeDesSer3Prop (q := q) Cd_in serBits hWin C K Dh encPt encT decT lam wb qc Ans R₀
          cc FB HB dst xI xS xF Δ x Q_in Reach) →
      (∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : G_in.Domain → Prop),
        (∀ t, Q_in t → natFieldsFit w Cd_in.Q Cd_in.qenc t ∧
          (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
        ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W) ansW →
        ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := I_chal) g = true)
          w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
        LayoutOK FB HB dst (compReq E EC_re R_re.init) →
        LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
        LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
        tD + (35 * R_re.init.cost + xI) ≤ Δ →
        tD + (35 * R_re.handle.cost + xS) ≤ Δ →
        tD + (35 * R_re.finish.cost + xF) ≤ Δ →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ xI)
          (XS : Env [R_re.σ, Cd_in.Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
            XS (.cons s (.cons (Cd_in.qenc t) .nil)) ≤ xS)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
            RMatch t v.1 ∧ outBnd v.1) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))) →
        (∀ k s b, k ≤ q → Reach k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
        Fig8LikeHaltsLiftProp (ℓ := ℓ) (w := w) (q := q) (G_in := G_in) (W := W)
          initP handleP finishP tInit tStep tFin HB Δ B_ceil ansW R_re.σ x Q_in Reach) →
      Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
        Cd_in RMatch serBits outBnd hWin C K Dh encPt encT decT lam wb qc Ans R₀
        initP handleP finishP tInit tStep tFin FB HB dst xI xS xF
        CostI CostS CostF bPrim ansG_in ansG_out := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re RL R_re rc_re A₀ e ansW B_ceil hProgs
    htInitEq htStepEq htFinEq hΔFn Ans hChalPA hMode hGen hqcCanFn hEC_htFn hDS3Fn hHaltsFn
  obtain ⟨hInitEq, hStepEq, hFinEq⟩ := hProgs
  intro x Q_in ansPredIn Q_dom qBufOK hQin hqBuf hLI hLS hLF hcI hcS hcF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hReachI hOutM hFitsI hFitsS hFitsF hQfI hQfS hQfF
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔFn hcI hcS hcF
  let mkQ : ∀ {Γ t}, Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re Γ t →
      ℕ → PhaseQSpec := fun cm xE =>
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) cm
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal)
        (fun _ => 0) cm
      bPrimWords := 512, wPrimExtra := xE / 1024 }
  have hNE := shortAnsNonemptyAt_sum hbPrim_ne (shortAnsNonemptyAt_optRange hSplit hDflt hansG_lo)
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb hbPrim_le ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hSplit wb hbPrim_le ansG_out
  have hPA₀ : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → A₀ g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact hChalPA g₀ x' y' hS
  have hROps := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega)
      RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hqcCan := hqcCanFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK hqBuf
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hCanI := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXI hROps.1
    hQFlat.init
  have hCanS := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXS hROps.2.1
    hQFlat.handle
  have hCanF := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXF hROps.2.2
    hQFlat.finish
  have hXQ1024 := let ⟨chalQC, hq⟩ := hqcXQ
    hq ▸ mul_1024_wtStageExtra_le_opCap_XQ hWin.1 hw0 wb chalQC hbPrim_le
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 wb
  have hOutM2 : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons (Cd_in.qenc t) .nil))),
        RMatch t v.1 ∧ outBnd v.1 := fun k t s hk ht hR v hv =>
    ⟨(hOutM k t s hk ht hR v hv).1, (hOutM k t s hk ht hR v hv).2.1⟩
  obtain ⟨hDSGI, hStepBundle, hFinBundle⟩ := hDS3Fn x Q_in hQin hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI XS hXS XF hXF hOutM2
  have mkBridge : ∀ {Γ t} (pc : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re Γ t) (X : Env Γ → ℕ)
      (hX : CompXB Ans E EC_re cm X)
      (hG : Computational.Proofs.WordRAM.Compile.CompCompile.GenOKC w RAMMacros.none (aEnc ℓ Pt)
        Ans 35 (Computational.Proofs.WordRAM.Compile.CompCompile.compileComp w E EC_re cm)
        (compLen E EC_re cm) (compReq E EC_re cm) X cm)
      (hOp : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps
        Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessPureOpB cm)
      (hFl : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn (I := J_re)
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I_chal) g = true) cm)
      (hNC : ∀ hL : RedLoopQueriesIn isNonChalTag R_re,
        Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops.LoopQueriesIn isNonChalTag cm)
      (tLim tPhase : ℕ) (hRoom : compReq E EC_re cm ≤ pc.room) (hxMax : tLim = pc.xMax)
      (htEq : tPhase = pc.tPre + (35 * cm.cost + tLim) + pc.tSuf + 1)
      (snap : RAMSnapshot numRegs) (inBits : List Bool) (ρ : Env Γ) (hXle : X ρ ≤ tLim)
      {α : Type} (fOut : t.denote → α) (Post : List Bool × RAMSnapshot numRegs → α → Prop)
      (hFits : compFitsW w (aEnc ℓ Pt) Ans cm ρ)
      (hDS : DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans pc (compilePhase w E EC_re pc cm)
        (compLen E EC_re cm) (35 * cm.cost + tLim) snap inBits cm ρ fOut Post),
      (∀ (P_ram : List Bool → RAMSnapshot numRegs → Prop),
        (∀ outBits snap' v, v ∈ gsupp J_re Ans (wireEval cm ρ) →
          Post (outBits, snap') (fOut v) → P_ram outBits snap') →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          (compilePhase w E EC_re pc cm) tPhase (mkQ cm tLim).qTotal ansW P_ram snap inBits) ∧
      StagePhaseQBound (r₀ := numRegs) (sessPrimSpec ℓ Pt) W w bPrim ansG_out
        (compilePhase w E EC_re pc cm) tPhase (mkQ cm tLim) snap inBits := by
    intro Γ t pc cm X hX hG hOp hFl hNC tLim tPhase hRoom hxMax htEq snap inBits ρ hXle
      α fOut Post hFits hDS
    subst hxMax
    have hWC := wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq
      (wt := fun p => BankedSessionPhaseQ.wtStageExtra w bPrim 512 (BR.toQ p.1 p.2))
      (show (0 : ℕ) < 1024 by decide) hXQ1024 hX hFl ρ) (Nat.div_le_div_right hXle)
    rcases hMode with hEq | ⟨clFn, hA_clamp, hEqAns, hIdNonChal, hqcOK, hqcClamp, hNoChal⟩
    · subst hEq
      have hPOK : PhaseOKG w RAMMacros.none (aEnc ℓ Pt) A₀ (compilePhase w E EC_re pc cm) tPhase
          snap inBits cm ρ fOut Post :=
        htEq ▸ phaseOKG_of_genOKC hG pc hRoom snap inBits ρ hXle fOut Post hDS hFits
      exact ⟨fun P_ram hPost => ramPhaseRawHaltsAt_of_phaseOKG_wireIso e w RAMMacros.none
          (aEnc ℓ Pt) A₀ _ tPhase (mkQ cm pc.xMax).qTotal ansW snap inBits cm ρ fOut Post P_ram
          hPOK hPA₀ (comp_queries_le_add hWtSum cm)
          (fun outBits snap' v _ hv hp => hPost outBits snap' v hv hp),
        stagePhaseQBound_of_phaseOKG_wireIso e bPrim ansG_out w (aEnc ℓ Pt) A₀ (fun _ _ => True)
          _ tPhase snap inBits cm ρ fOut Post hPOK (fun g x' y' _ hS => hPA₀ g x' y' hS)
          (compQFit_true A₀ cm ρ) _ _ hWtP hWtG (pc.xMax / 1024) hWC⟩
    · have hCl := ecEq_clampOKOn_exprOn hEqAns hIdNonChal E EC_re _ _ hEC_eq hExpr hSampOK
        hqcOK hqcClamp le_rfl hX hOp hFl (noChalInLoops_of_loopQueriesIn (hNC hNoChal))
      exact ⟨fun P_ram hPost => desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn
          (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase (mkQ cm pc.xMax).qTotal
          htEq.symm.le ansW snap inBits ρ (Nat.add_le_add_left hXle _) fOut Post P_ram hFits hDS
          (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
          (compQFit_true Ans cm ρ) (comp_queries_le_add hWtSum cm) hPost,
        stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀ clFn
          (fun _ _ => True) pc cm hCl hRoom (35 * cm.cost + pc.xMax) tPhase htEq.symm.le snap
          inBits ρ (Nat.add_le_add_left hXle _) fOut Post hFits hDS
          (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
          (compQFit_true Ans cm ρ) _ _ hWtP hWtG (pc.xMax / 1024) hWC⟩
  have hBrI := mkBridge rc_re.init R_re.init XI hXI (hGen.init hXI) hROps.1 hQFlat.init
    (fun h => h.1) xI tInit le_rfl rfl htInitEq
    (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil) hXI_le id _ hFitsI hDSGI
  have hBrS := fun {k : ℕ} (hk : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
      (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s) (hR : Reach (k + 1) s)
      (t : G_in.Domain) (ht : Q_in t) =>
    mkBridge rc_re.step R_re.handle XS hXS (hGen.handle hXS) hROps.2.1 hQFlat.handle
      (fun h => h.2.1) xS tStep le_rfl rfl htStepEq
      snap (BitCodec.encode t) (.cons s (.cons (Cd_in.qenc t) .nil)) (hXS_le _ t s hk ht hR) id _
      (hFitsS _ t s hk ht hR) (hStepBundle _ hk snap s hinv hR t ht)
  have hBrF := fun {k : ℕ} (hk : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
      (hinv : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s) (hR : Reach k s) (b : Bool) =>
    mkBridge rc_re.fin R_re.finish XF hXF (hGen.finish hXF) hROps.2.2 hQFlat.finish
      (fun h => h.2.2) xF tFin le_rfl rfl htFinEq
      snap (BitCodec.encode b) (.cons s (.cons b .nil)) (hXF_le _ s b hk hR) id _
      (hFitsF _ s b hk hR) (hFinBundle _ hk snap s hinv b)
  have hRawI : RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
      initP tInit (mkQ R_re.init xI).qTotal ansW
      (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) :=
    hInitEq ▸ hBrI.1 _ (fun _ _ v hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hReachI v hv⟩)
  have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : G_in.Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          handleP tStep (mkQ R_re.handle xS).qTotal ansW
          (fun outBits snap' => ∃ s',
            (∀ gq, bs = BitCodec.encode gq → Q_in gq →
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf G_in).decR gq outBits⟩ :
                Σ q', G_in.Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf G_in).decR gq outBits)) ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs := by
    rintro k hk snap s ⟨hinv, hR⟩ _ ⟨t, ht, rfl⟩; rw [hStepEq]
    refine (hBrS hk hinv hR t ht).1 _ fun outBits snap' v hv ⟨hout, hinv'⟩ => ?_
    obtain ⟨hm, hbnd, hbitsLe, hansP, hR'⟩ := hOutM k t s hk ht hR v hv
    refine ⟨v.2, fun gq hgq _ => ?_, hinv', hR'⟩
    have hqEq := hDomInj hgq; subst hqEq
    obtain ⟨hpair, hdec⟩ := hPairEnc gq v.1 outBits hout hm hbnd
    exact ⟨by dsimp only [id] at hout; rw [hout]; exact hbitsLe, hpair, hdec ▸ hansP⟩
  have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (r := numRegs) (sessPrimSpec ℓ Pt + W) w RAMMacros.none
          finishP tFin (mkQ R_re.finish xF).qTotal ansW (fun _ _ => True) snap bs := by
    rintro k hk snap s ⟨hinv, hR⟩ _ ⟨b, rfl⟩
    exact hFinEq ▸ (hBrF hk hinv hR b).1 _ (fun _ _ _ _ _ => trivial)
  have hEC_ht := hEC_htFn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
    (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb e ansW g (sessOpAnsCap ℓ o)
      (fun z => hCapOp_ans g z o ho) x' y' hS) hChalPA
  obtain ⟨hHaltI, hHaltS, hHaltF⟩ := hHaltsFn x Q_in hQin hNE hEC_ht hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF hRawI hRawS hRawF
  let InvT := fun k snap s =>
    (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B_ceil
  refine ⟨fun k snap => k ≤ q ∧ ∃ s, InvT k snap s, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI
  · exact hInitEq ▸ ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
      qBufOK rc_re.init R_re.init hCanI le_rfl (35 * R_re.init.cost + xI) tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ hFitsI hQfI hDSGI
  · exact hInitEq ▸ hBrI.2
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ gq hq_in
    have hk : fuel < q := by omega
    refine ⟨ramPhaseHaltsStepAt_mono_post
        (fun _ _ ⟨s', hp, hI'⟩ =>
          let ⟨h1, h2, h3⟩ := hp gq rfl hq_in; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
        (hHaltS hk hInvT ⟨gq, hq_in, rfl⟩),
      hStepEq ▸ ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
        qBufOK rc_re.step R_re.handle hCanS le_rfl (35 * R_re.handle.cost + xS) tStep snap
        (BitCodec.encode gq) (.cons s (.cons (Cd_in.qenc gq) .nil))
        (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
        (hFitsS fuel gq s hk hq_in hInvT.1.2) (hQfS fuel gq s hk hq_in hInvT.1.2)
        (hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in),
      hStepEq ▸ (hBrS hk hInvT.1.1 hInvT.1.2 gq hq_in).2⟩
  · rintro fuel snap ⟨hfuel, s, hInvT⟩ b
    exact ⟨hHaltF hfuel hInvT ⟨b, rfl⟩,
      hFinEq ▸ ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom
        qBufOK rc_re.fin R_re.finish hCanF le_rfl (35 * R_re.finish.cost + xF) tFin snap
        (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) (hQfF fuel s b hfuel hInvT.1.2)
        (hFinBundle fuel hfuel snap s hInvT.1.1 b),
      hFinEq ▸ (hBrF hfuel hInvT.1.1 hInvT.1.2 b).2⟩

/-! ## §3. Specialized `Fig8G` (`s3`) 3-Phase Closers (`CkaG`, `PrngG`, `FsG`, `Fig8G`) -/

private theorem dynFig8_phases_core {ℓ w n qep q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W]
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
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
      (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam I_chal w hw0 n q qc R₀ xS
    let A₀ : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ)
      (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) wb (capTag g₀) (.inr (.inr g₀)) x y)
    ∀ (Ans : AnsPred J_re),
      (A₀ = Ans ⊕'
        (Σ' (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
          (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) ∧
          (∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) ∧
          (∀ g x' y', isNonChalTag g → clFn g x' y' = y') ∧
          QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            w RAMMacros.none (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            A₀ clFn w (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          RedLoopQueriesIn isNonChalTag R_re)) →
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
            (decT := decT) (lam := lam) wb (capTag g₀) (.inr (.inr g₀)) x' y') →
        ExtOKCHaltOn P_ht
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g = true)
          w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re) →
      Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
        (fig8SmCodec ℓ Pt) Fig8RMatch
        (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
        hWin C K Dh encPt encT decT lam wb qc Ans R₀
        T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
        (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
        (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
        (R_re.finish.cost ≤ fig8PhaseCostCap q) bPrim ansG_in ansG_out := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re T A₀ Ans hMode hGen hqcCanFn hEC_htFn
  have hPt := (ptBitsOf_spec hPtF).2
  let tD := fig8StepTD ℓ w n; let tS := fig8StepTS ℓ w n q
  let FB := dynFig8FB ℓ n; let HB := dynFig8HB ℓ n; let dst := dynFig8Dst
  let xI := dynFig8XI ℓ q; let xF := dynFig8XF; let Δ := fig8Delta ℓ w n q
  let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  have hTeq : T = compileRedB 35 w E EC_re R_re rc_re :=
    compileDynFig8Red_eq_reSamp (W := W) hw0 C K Dh encPt encT decT lam I_chal qc R₀
  have hProgs : @Eq (RAMProgram numRegs) T.initP (compileRedB 35 w E EC_re R_re rc_re).initP ∧
      @Eq (RAMProgram numRegs) T.handleP (compileRedB 35 w E EC_re R_re rc_re).handleP ∧
      @Eq (RAMProgram numRegs) T.finishP (compileRedB 35 w E EC_re R_re rc_re).finishP :=
    mkTransducer_progs_eq hTeq
  have htInitEq : T.tInit = rc_re.init.tPre + (35 * R_re.init.cost + xI) + rc_re.init.tSuf + 1 := by
    rw [hTeq]; rfl
  have htStepEq : T.tStep = rc_re.step.tPre + (35 * R_re.handle.cost + xS) + rc_re.step.tSuf + 1 := by
    rw [hTeq]; rfl
  have htFinEq : T.tFin = rc_re.fin.tPre + (35 * R_re.finish.cost + xF) + rc_re.fin.tSuf + 1 := by
    rw [hTeq]; rfl
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have hrIn := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by dsimp only [tD, fig8StepTD, sessQueryMaxF8]; omega)
  obtain ⟨hcc1, hcc2, hcc3, hcc4, _, _, hcc7, hcc8⟩ :=
    dynFig8SmCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0
  refine dynFig8Like_phases_core (fig8SmCodec ℓ Pt) Fig8RMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
    (fig8G_domain_encode_inj hLaw)
    (fun t r outBits hout hm hbnd => (fig8RMatch_pair_encode_and_len hLaw t r outBits hout hm hbnd).2)
    hSplit hDflt hWin C K Dh encPt encT decT lam wb qc hqcXQ _ R₀ hOps cc tD tS FB HB dst
    xI xS xF Δ (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
    (R_re.finish.cost ≤ fig8PhaseCostCap q) T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
    hbPrim_ne hbPrim_le hansG_lo hProgs htInitEq htStepEq htFinEq
    (fun hcI hcS hcF => by
      obtain ⟨h1, h2, h3⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hcI hcS hcF
      exact ⟨h1, by dsimp only [tD, Δ, Fig8RedParamsInst.fig8TD, dynFig8XS, R_re, f] at hxS h2 ⊢; omega, h3⟩)
    Ans (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 hSplit wb (WireIso.ofBij BR)
      (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (capTag g₀) (hansG_hi g₀) x' y' hS)
    hMode hGen hqcCanFn hEC_htFn
    (fun x Q_in hQin hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2 =>
      fig8Like_desSerOKG_3phases (fig8SmCodec ℓ Pt) Fig8RMatch
        (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
        hWin hPtF hℓ hW wb qc Ans R₀ cc tD tS FB HB dst xI xS xF Δ
        ⟨hcc1, hcc2, hcc3, hcc4, hcc7, hcc8⟩ hrIn (fig8_hWidth hWin hℓ hW)
        (by dsimp only [tD, fig8StepTD]; omega) (fig8TS_ge_142 ℓ w n q)
        (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
        (by have := fig8_hLayHB ℓ n; dsimp only [HB, dynFig8HB]; omega)
        hGen x Q_in hQin
        (fig8SmCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none
          (compilePhase w E EC_re rc_re.step R_re.handle) 0 HB cc.tD cc.tS Q_in
          (fun t' ht' => let ⟨hnf', hl'⟩ := hQin t' ht'; ⟨hnf', fits_mono hl' hQMaxFit, by
            dsimp only [cc, dynFig8SmCodecCode, tD, fig8StepTD]
            have := Nat.mul_le_mul_left 67 hl'; omega⟩)
          (by dsimp only [cc, dynFig8SmCodecCode, tD, fig8StepTD]; omega)
          (blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
        (fun k hk t =>
          have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)
          (fig8SmRSerCode_serNatOKPT_outBound (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
            hw0 (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
            (P := fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
            (Extra := fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
              (fig8SmCodec ℓ Pt).Q ((fig8SmCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
            (fun _ h => h.2) le_rfl
            (blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS)).toSerNatOKP)
        hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2)
    (fun x Q_in hQin hNE hEC_ht hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le
        XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF {qI qS qF PostStep} hRawI hRawS hRawF =>
      fig8Slice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
        (tD := tD) (tS := tS) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
        (Δ := Δ) (B := Hmax HB Δ q + tS) (bankSize := bankSz w)
        (tInit := T.tInit) (tHandle := T.tStep) (tFinish := T.tFin)
        (qInit := qI) (qHandle := qS) (qFinish := qF)
        (PostInit := fun _ _ => True) (PostStep := PostStep) (PostFin := fun _ _ _ => True)
        hWin hLaw hPt wb cc (dynFig8SmCodecCode_ccEq hw0) hrIn qc R₀ hOps x Q_in
        hQin hQMaxFit le_rfl (fig8TS_ge_142 ℓ w n q) le_rfl
        (by dsimp only [HB, dynFig8HB, Fig8RedParamsInst.fig8HB]; omega)
        (fig8_hLayHB ℓ n) le_rfl (fig8BankCeiling_le_bankSz hWin hℓ hW)
        (fig8_hWidth hWin hℓ hW) Ans (WireIso.ofBij BR) (ansBudgetSum bPrim ansG_out) hNE hEC_ht
        hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2
        hFitsI hFitsS hFitsF hRawI hRawS hRawF)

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
    let hw0 := pos_of_ramWordWindow hWin
    let qc := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q qc R₀ xS
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodec ℓ Pt) Fig8RMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) qc
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
      (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
      (R_re.finish.cost ≤ fig8PhaseCostCap q) bPrim ansG_in ansG_out := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapChal := fits_ckaPrngAnsCap hWin.1; let hw0 := pos_of_ramWordWindow hWin
  exact dynFig8_phases_core ckaG_sigma_split
    (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaQC C K Dh encPt encT decT lam w hw0) ⟨_, rfl⟩ (fun _ => ckaPrngAnsCap) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo (fun _ _ => hansG_hi _)
    (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap) (PSum.inl rfl)
    (fig8RedGenOK1_cka_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq =>
      ckaSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 =>
      ckaSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2)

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
    let hw0 := pos_of_ramWordWindow hWin
    let qc := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q qc R₀ xS
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodec ℓ Pt) Fig8RMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) qc
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
      (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
      (R_re.finish.cost ≤ fig8PhaseCostCap q) bPrim ansG_in ansG_out := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapChal := fits_ckaPrngAnsCap hWin.1; let hw0 := pos_of_ramWordWindow hWin
  exact dynFig8_phases_core prngG_sigma_split
    (fun gq => by rcases gq with ((_ | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngQC C K Dh encPt encT decT lam w hw0) ⟨_, rfl⟩ (fun _ => ckaPrngAnsCap) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo (fun _ _ => hansG_hi _)
    (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap) (PSum.inl rfl)
    (fig8RedGenOK1_prng_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq =>
      prngSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 =>
      prngSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2)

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
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q qc R₀ xS
    RedLoopQueriesIn isNonChalTag R_re →
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodec ℓ Pt) Fig8RMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) qc
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
      (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
      (R_re.finish.cost ≤ fig8PhaseCostCap q) bPrim ansG_in ansG_out := by
  dsimp only; intro hNoChal
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fsCapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynFig8_phases_core fsG_sigma_split
    (fun gq => by rcases gq with (((((_ | _) | _) | _) | _) | _) <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt)
    (fsQC C K Dh encPt encT decT lam w hw0 n q) ⟨_, rfl⟩ (fsAnsCap ℓ q n) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (PSum.inr ⟨fsClampFn hw0 fsCapNat, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n), fsClampFn_eq_on_nonChal hw0,
      fsSessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩)
    (fig8RedGenOK1_fs_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps) hqcCC.2
    (fun P_ht h1 h2 =>
      fsSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2)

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
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fig8QC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynFig8Red C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q qc R₀ xS
    RedLoopQueriesIn isNonChalTag R_re →
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodec ℓ Pt) Fig8RMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (fig8SmWireBij ℓ Pt) qc
      (fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) xS dynFig8XF
      (R_re.init.cost ≤ fig8PhaseCostCap q) (R_re.handle.cost ≤ fig8PhaseCostCap q)
      (R_re.finish.cost ≤ fig8PhaseCostCap q) bPrim ansG_in ansG_out := by
  dsimp only; intro hNoChal
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW; have hcapNat := fits_fig8CapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  have hqcCC := f8SessQueryCode_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynFig8_phases_core fig8G_sigma_split
    (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fig8SmWireBij ℓ Pt)
    (fig8QC C K Dh encPt encT decT lam w hw0 n q) ⟨_, rfl⟩ (fig8AnsCap ℓ q n) R₀ hOps hxS
    hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo hansG_hi
    (fig8ChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat)
    (PSum.inr ⟨fig8ClampFn hw0 fig8CapNat, fig8AnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      fig8AnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n), fig8ClampFn_eq_on_nonChal hw0,
      f8SessQueryCode_opCap_okOn (B := 35) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩)
    (fig8RedGenOK1_f8_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps) hqcCC.2
    (fun P_ht h1 h2 =>
      f8SessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2)

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core
