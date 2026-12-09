/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, GenClampOKC appear in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base -- proof-setup: allow-public-import fsPadSmallTag appears in public signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon -- proof-setup: allow-public-import stageQBufOKWhereLocal appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers -- proof-setup: allow-public-import dynFsCompiledReds, dynFsCompileCodeInst, dynFsPubCC, dynFsSlotCC appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs -- proof-setup: allow-public-import DesOKT, SerNatOKPT, GenOKCHT appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices -- proof-setup: allow-public-import ShortAnsNonemptyAt, RAMPhaseRawHaltsAt appear in public signatures
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful

/-!
# Tight-Fuel Codecs, `1536`-Divisor `CompXBSum → WCost`, & 3-Phase Closers for Slice `s2` 1-Stage Adapters (`BankedSessionSpecsS2Adv1PhaseCore`)

**Not trusted; `0` `BankedSessionSpecs` imports.** Provides tight-fuel codecs, `1536`-divisor
`wtStageExtra ≤ qc.XQ` bounds, and unified 3-phase closers (`dynFsPubRed_phases_closed`,
`dynFsSlot1_phases_closed`) across all 5 dynamic 1-stage `Fs` transducers.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SlotG WireG fsQ sessionRAMTimeMax)
open SessionPrim (SessOp curveOpList grpOpList sessPrimSpec spqrOpList symOpList)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum natToBits ramRunPhase)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig SigCodec Ty atomicFsOps atomicSig derivedMsgKeysT fsaeadPubCodec saltPrfTargetIface slotOtccaCodec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl symIn)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (blockAt_app)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB compileRedB_tFin compileRedB_tInit compileRedB_tStep compQFit desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (navCode navSteps)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK regC regSt regT regX)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT SerNatOKPT.toSerNatOKP)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCHT GenOKCHT.toGenOKC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fsG_domain lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SerI (nserBase nserBool nserNat nserOpt nserPrefixed nserProd nserSum nserUnit)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPtDesCode_length sLayPtDesLen sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatSer flatSer_time_le flatTimeConst prefixedFlatSer ptEncDomSer_bits regQ_ge13 sEnc_eq_aEnc sessDomSer sessDomTy sessDom_tyFlat sessOpFlat sessOpTagBits sessOpTagBits_eq symOpDomSer_bits tyFlat valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (GenClampOKC GenClampOKC.mono_X NoChalInLoops QueryCodeClampOKOn compClampOKG_of_compOKG_noChal desSerOKG_clamped_wCost_ramRunPhase_q genClamp_bind genClamp_caseOpt genClamp_caseSum genClamp_ite genClamp_queryAt primCallWords_le_div sessAllPrimCap splitQWithin_restrictAnsAt_iff_wCost3 wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (wCost_mono_rem comp_queries_le_add desSerOKG_clamped_rawHalts_wireIso)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (wCost_wireEval_le_comp_queries_on wCost_zero_of_queriesIn genClampOKC_of_genOKC_id wCost_of_compXBSum_div compXBSum_of_compXB supportWhere_ramRunPhase_subset_of_canonQueriesWhere ramPhaseCanonQueriesWhere_mono_qBuf)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2TwoStage (fsFB_add_dst_lt)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (fsPadSmallTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on fsPubPadClamp fsPubPadClamp_mem_fsPubPadA fsPubPadRawA fsaeadPubQC_clamp_and_canonOn sessAllPrimCap_le_fsPrimAnsCap shortAnsAt_fsPad_prim shortAnsAt_to_fsPubPadRawA stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFsPubRed)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFsPubCC dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (sessSmallOp)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsPadIface fsPadSurj)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsPubAnsCap fsPubTD fsPubTS fsPubXMax fsSlotCC fsaeadPubQC saltPrfQC slotOtccaQC wireOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_ok35 fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsPubQLOfQ assocSumCode_length assocSumVal flatNSer fsPubQL fsPubQLOfQ fsPubQL_adm fsPubQL_layEnc fsPubRTSer ofNSerI oneStageGameCodecCode phaseDesAssoc6Code phaseDesAssoc6Len phaseDesCode phaseDesLen slotQ_adm slotQ_layEnc slotRTSer sumL6 sumR6)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (flatDesConst fsPubPadA fsSaltPadA padDomCodec padPairCodec)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)
open Computational.Proofs.WordRAM.Session.PrependConstIds (encode_idKeyPair_length encode_pair_length)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt ramPhaseHaltsStepAt_mono_post_sess)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (dynFsSlotCC_desOKT_rIn flatNSer_nserIT fsPubRTSer_t fsSlotCC_desOKT_bool fsSlotCC_serNatOKPT_R fsSlotCC_serNatOKPT_bool fsSlotCC_serNatOKPT_unit keep_fp_st_ok ofNSerI_t phaseDesCode_desOKT sLayPt_desFOKNT_flat serNatOKPT_of_nwTSerCode)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt desFOKT_assocSum desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT nativeRC_phases_haltStep_of_raw_halts)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP blockAt_finN_des blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser desSerOKG_finishN desSerOKG_handleN desSerOK_initN finishPCN handlePCN initPCN nativeRC sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore

/-! ## §1. Tight `CodecCode` / `(xI, xS, xF)`, Program Equality (`rfl`), & `< bankSz w` Headroom -/

@[expose] def fsPubTightTD (ℓ n : ℕ) : ℕ := 140 * n + 2 ^ 16 * ℓ + 2 ^ 32
@[expose] def fsPubTightTS (ℓ n q : ℕ) : ℕ := 200 * n + 2 ^ 18 * ℓ + 2 ^ 35 * (fsQ q + 1)
@[expose] def fsPubActualXI : ℕ := 2 ^ 20
@[expose] def fsPubActualXS (ℓ n q : ℕ) : ℕ := fsPubXMax ℓ n q
@[expose] def fsPubActualXF : ℕ := 2 ^ 20
@[expose] def fsPubTightDelta (ℓ n q C_max : ℕ) : ℕ := fsPubTightTD ℓ n + (35 * C_max + fsPubActualXS ℓ n q)
@[expose] def CodecCode.withTimes {S : Sig} (c : CodecCode S) (tD' tS' : ℕ) : CodecCode S :=
  CodecCode.mk c.des c.ser c.desLen c.serLen tD' tS' c.des_length c.ser_length

theorem CodecCode.withTimes_eqs {S : Sig} (c : CodecCode S) (tD' tS' : ℕ) :
    (CodecCode.withTimes c tD' tS').des = c.des ∧ (CodecCode.withTimes c tD' tS').desLen = c.desLen ∧
    (CodecCode.withTimes c tD' tS').ser = c.ser ∧ (CodecCode.withTimes c tD' tS').serLen = c.serLen :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] def dynFsPubCCTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (w : ℕ) (hw : 0 < w) (n q : ℕ) :
    CodecCode (atomicSig ℓ Pt) :=
  CodecCode.withTimes (dynFsPubCC ℓ Pt w hw n q) (fsPubTightTD ℓ n) (fsPubTightTS ℓ n q)

@[expose] def fsSlotActualXI (q : ℕ) : ℕ := 2 ^ 20 + fsQ q * 2 ^ 16
@[expose] def fsSlotActualXS (ℓ n q : ℕ) : ℕ := 720 * n + 1400000 * ℓ + 2 ^ 17 * fsQ q + 2 ^ 34
@[expose] def fsSlotActualXF : ℕ := 2 ^ 20
@[expose] def fsSlotTightDelta (ℓ n q C_max : ℕ) : ℕ := fsOtherTD ℓ n + (35 * C_max + fsSlotActualXS ℓ n q) + 2

theorem fsPubTight_le (ℓ n q : ℕ) :
    fsPubTightTD ℓ n ≤ fsPubTD ℓ n ∧ fsPubTightTS ℓ n q ≤ fsPubTS ℓ n q ∧
    fsPubActualXI ≤ fsPubXMax ℓ n q ∧ fsPubActualXS ℓ n q ≤ fsPubXMax ℓ n q ∧ fsPubActualXF ≤ fsPubXMax ℓ n q := by
  dsimp only [fsPubTightTD, fsPubTD, fsPubTightTS, fsPubTS, fsPubActualXI, fsPubActualXS, fsPubActualXF, fsPubXMax]
  exact ⟨by omega, by omega, by omega, le_rfl, by omega⟩

theorem fsSlotActual_le (ℓ n q : ℕ) :
    fsSlotActualXI q ≤ fsOtherXMax ℓ n q ∧ fsSlotActualXS ℓ n q ≤ fsOtherXMax ℓ n q ∧ fsSlotActualXF ≤ fsOtherXMax ℓ n q := by
  dsimp only [fsSlotActualXI, fsSlotActualXS, fsSlotActualXF, fsOtherXMax]; exact ⟨by omega, by omega, by omega⟩

theorem compileRedB_nativeRC_tight {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc₁ cc₀ : CodecCode S) (FB HB dst xI₁ xS₁ xF₁ xI₀ xS₀ xF₀ : ℕ)
    (hdes : cc₁.des = cc₀.des) (hdesL : cc₁.desLen = cc₀.desLen) (hser : cc₁.ser = cc₀.ser) (_hserL : cc₁.serLen = cc₀.serLen)
    (htD : cc₁.tD ≤ cc₀.tD) (htS : cc₁.tS ≤ cc₀.tS) (hxI : xI₁ ≤ xI₀) (hxS : xS₁ ≤ xS₀) (hxF : xF₁ ≤ xF₀) :
    let rc₁ := nativeRC E EC R cc₁ FB HB dst xI₁ xS₁ xF₁
    let T₀ := compileRedB B w E EC R (nativeRC E EC R cc₀ FB HB dst xI₀ xS₀ xF₀)
    T₀.r = numRegs ∧ compilePhase w E EC rc₁.init R.init = T₀.initP ∧
    compilePhase w E EC rc₁.step R.handle = T₀.handleP ∧ compilePhase w E EC rc₁.fin R.finish = T₀.finishP ∧
    T₀.tStepK = [] ∧
    rc₁.init.tPre + (B * R.init.cost + rc₁.init.xMax) + rc₁.init.tSuf + 1 ≤ T₀.tInit ∧
    rc₁.step.tPre + (B * R.handle.cost + rc₁.step.xMax) + rc₁.step.tSuf + 1 ≤ T₀.tStep ∧
    rc₁.fin.tPre + (B * R.finish.cost + rc₁.fin.xMax) + rc₁.fin.tSuf + 1 ≤ T₀.tFin := by
  intro rc₁ T₀
  refine ⟨rfl,
    by dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer, compilePhase, phaseProg, nativeRC, initPCN]; rw [hdes, hdesL, hser],
    by dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer, compilePhase, phaseProg, nativeRC, handlePCN]; rw [hdes, hdesL, hser],
    by dsimp only [rc₁, T₀, compileRedB, Computational.Proofs.WordRAM.Compile.Transducer.mkTransducer, compilePhase, phaseProg, nativeRC, finishPCN]; rw [hdes, hdesL, hser],
    rfl,
    by simp only [T₀, compileRedB_tInit, rc₁, nativeRC, initPCN]; omega,
    by simp only [T₀, compileRedB_tStep, rc₁, nativeRC, handlePCN]; omega,
    by simp only [T₀, compileRedB_tFin, rc₁, nativeRC, finishPCN]; omega⟩

theorem dynFsPubCCTight_desOKT_rIn {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote → Prop)
    (hIn : ∀ bs v, In bs v → bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) v ∧
      ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) v ∧ 4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) w bs.length ≤ fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des (dynInTy .unit) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).desLen (dynInTy .unit)) hb (dynFsPubCCTight ℓ Pt w hw n q).tD (dynInTy .unit) In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, dynInTy, show 3 + (fsPubTightTD ℓ n - 3) = fsPubTightTD ℓ n by omega] using
    phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt (dynInTy .unit) rfl M p o hb (fsPubTightTD ℓ n - 3) In
      (fun bs v hv => ⟨(hIn bs v hv).1, (hIn bs v hv).2.1, by have := (hIn bs v hv).2.2; omega⟩) hc

theorem dynFsPubCCTight_desOKT_Q {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → (fsaeadPubCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ t : (FsG Pt ℓ).Domain, vR = (fsaeadPubCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧
      ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) ∧ 66 * bs.length + w + 4220 ≤ fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des (fsaeadPubCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).desLen (fsaeadPubCodec ℓ Pt).Q) hb (dynFsPubCCTight ℓ Pt w hw n q).tD (fsaeadPubCodec ℓ Pt).Q In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  have hfc : flatDesConst (fsPubQL ℓ Pt) ≤ 4096 := by simp [flatDesConst]
  let tL := fsPubQL ℓ Pt; let hnt := adm_noTbl tL fsPubQL_adm; let lD := sLayPtDesLen w hw tL hnt
  obtain ⟨hpro, hrest1⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hrest2⟩ := blockAt_app hrest1 (rfl : ([RAMInstr.const regQ 0]).length = 1)
  change BlockAt p (o + 3) _ at h0; change BlockAt p (o + 4) _ at hrest2
  obtain ⟨hdes, haAll⟩ := blockAt_app hrest2 (sLayPtDesCode_length w hw tL hnt (o + 4))
  obtain ⟨ha1, ha234⟩ := blockAt_app haAll (assocSumCode_length _)
  obtain ⟨ha2, ha34⟩ := blockAt_app ha234 (assocSumCode_length _)
  obtain ⟨ha3, ha4⟩ := blockAt_app ha34 (assocSumCode_length _)
  let In0 : List Bool → tL.denote → Prop := fun bs vL => bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt tL hnt) vL ∧ ValFitsW w (aEnc ℓ Pt) tL vL
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) lD hb regC regQ regT regX (· = regSt) tL (fun m => 66 * m + flatDesConst tL + w + 16) In0 :=
    sLayPt_desFOKNT_flat hw hPt tL fsPubQL_adm rfl M p (o + 4) hb (· = regSt) (fun i hi => keep_fp_st_ok i (Or.inr hi)) _ In0 (fun _ _ ⟨hbs, hvf⟩ => ⟨hbs, hvf, le_rfl⟩) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  let In1 : List Bool → _ → Prop := fun bs v1 => ∃ v0, In0 bs v0 ∧ assocSumVal v0 = v1
  let In2 : List Bool → _ → Prop := fun bs v2 => ∃ v1, In1 bs v1 ∧ assocSumVal v1 = v2
  let In3 : List Bool → _ → Prop := fun bs v3 => ∃ v2, In2 bs v2 ∧ assocSumVal v2 = v3
  have hF1 := desFOKT_assocSum (spec := spec) hw (In' := In1) (by omega) rfl hF0 ha1 (fun _ _ h => h)
  have hF2 := desFOKT_assocSum (spec := spec) hw (In' := In2) (by omega) rfl hF1 ha2 (fun _ _ h => h)
  have hF3 := desFOKT_assocSum (spec := spec) hw (In' := In3) (by omega) rfl hF2 ha3 (fun _ _ h => h)
  have hF4 := desFOKT_assocSum (spec := spec) hw (len' := 1 + lD + 104) (In' := In) (by omega) (by omega) hF3 ha4 (fun bs vR hvR => by
    obtain ⟨t, rfl, hbs, hvf, -⟩ := hIn bs vR hvR
    exact ⟨_, ⟨_, ⟨_, ⟨fsPubQLOfQ t, ⟨hbs.trans (fsPubQL_layEnc t).symm, hvf⟩, rfl⟩, rfl⟩, rfl⟩, by rcases t with (((((_ | _) | _) | _) | _) | _) <;> rfl⟩)
  have hOut := desOKT_of_desFOKT (spec := spec) (T := fsPubTightTD ℓ n) hpro hF4 rfl (by omega) (fun bs vR hvR => by
    obtain ⟨_, _, _, _, hT⟩ := hIn bs vR hvR; dsimp only [tL] at hfc ⊢; omega)
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, phaseDesAssoc6Len, lD, tL, show 3 + (1 + lD + 104) = 4 + lD + 104 by omega] using hOut

theorem fsSlotCC_desOKT_Q_flat {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → (slotOtccaCodec ℓ Pt).Q.denote → Prop)
    (hIn : ∀ bs vR, In bs vR → ∃ t : (SlotG Pt ℓ).Domain, vR = (slotOtccaCodec ℓ Pt).qenc t ∧ bs = BitCodec.encode t ∧
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q vR ∧ 66 * bs.length + w + 4120 ≤ fsOtherTD ℓ n)
    (hc : BlockAt p o ((fsSlotCC ℓ Pt w hw n q).des (slotOtccaCodec ℓ Pt).Q o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((fsSlotCC ℓ Pt w hw n q).desLen (slotOtccaCodec ℓ Pt).Q) hb (fsSlotCC ℓ Pt w hw n q).tD (slotOtccaCodec ℓ Pt).Q In := by
  have hfc : flatDesConst (slotOtccaCodec ℓ Pt).Q ≤ 4096 := by simp [flatDesConst]
  obtain ⟨hpro, hrest⟩ := blockAt_app hc (rfl : desPrologue.length = 3)
  obtain ⟨h0, hdes⟩ := blockAt_app hrest (rfl : ([RAMInstr.const regQ 0]).length = 1)
  rw [show o + 3 + 1 = o + 4 by omega] at hdes
  have hN : DesFOKNT (spec := spec) w M (aEnc ℓ Pt) p (o + 4) (sLayPtDesLen w hw (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm)) hb regC regQ regT regX (· = regSt) (slotOtccaCodec ℓ Pt).Q (fun m => 66 * m + flatDesConst (slotOtccaCodec ℓ Pt).Q + w + 16) In :=
    sLayPt_desFOKNT_flat hw hPt (slotOtccaCodec ℓ Pt).Q slotQ_adm (by simp only [tyFlat, Bool.and_self]) M p (o + 4) hb (· = regSt)
      (fun i hi => keep_fp_st_ok i (Or.inr hi)) _ In (fun bs vR hvR => by obtain ⟨t, rfl, hbs, hvf, _⟩ := hIn bs vR hvR; exact ⟨hbs.trans (slotQ_layEnc t).symm, hvf, le_rfl⟩) hdes
  have hF0 := desFOKT_of_constZero_desFOKNT (spec := spec) hw h0 hN (by decide)
  simpa [fsSlotCC, oneStageGameCodecCode, phaseDesLen, show 3 + (1 + sLayPtDesLen w hw (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm)) = 4 + sLayPtDesLen w hw (slotOtccaCodec ℓ Pt).Q (adm_noTbl _ slotQ_adm) by omega] using
    desOKT_of_desFOKT (spec := spec) (T := fsOtherTD ℓ n) hpro hF0 rfl (by unfold fsOtherTD; omega)
      (fun bs vR hvR => by obtain ⟨_, _, _, _, hT⟩ := hIn bs vR hvR; omega)

theorem dynFsPubCCTight_desOKT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : ℕ) (In : List Bool → Bool → Prop)
    (hIn : ∀ bs b, In bs b → bs = BitCodec.encode b ∧ 4 + ndesTD (sLayPt ℓ Pt .bool trivial) w bs.length ≤ fsPubTightTD ℓ n)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).des .bool o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).desLen .bool) hb (dynFsPubCCTight ℓ Pt w hw n q).tD .bool In := by
  have hT3 : 3 ≤ fsPubTightTD ℓ n := by unfold fsPubTightTD; omega
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, show 3 + (fsPubTightTD ℓ n - 3) = fsPubTightTD ℓ n by omega] using
    phaseDesCode_desOKT (ℓ := ℓ) (Pt := Pt) (spec := spec) hw hPt .bool rfl M p o hb (fsPubTightTD ℓ n - 3) In
      (fun bs b hb' => ⟨(hIn bs b hb').1.trans (by rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]), trivial, by have := (hIn bs b hb').2; omega⟩) hc

theorem dynFsPubCCTight_serNatOKPT_unit {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser .unit o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).serLen .unit) HB Hmax (dynFsPubCCTight ℓ Pt w hw n q).tS .unit (fun _ => True) Extra (fun bs _ => bs = []) := by
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sUnit (ofNSerI_t (flatNSer_nserIT w .unit rfl [])) (HB := HB) (Hmax := Hmax) (tS := fsPubTightTS ℓ n q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl [] v; dsimp only [flatTimeConst] at ht; change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).time v + 5) ≤ fsPubTightTS ℓ n q; rw [show (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits v = [] from rfl] at ht; simp only [List.length_nil] at ht; unfold fsPubTightTS; omega) hc
  have hbits : ∀ u : Unit, (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .unit rfl []).bits u = [] := fun _ => rfl
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, sUnit, ofNSerI, flatNSer, hbits] using h

theorem dynFsPubCCTight_serNatOKPT_bool {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {Extra : RAMCfg numRegs → Prop}
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser .bool o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).serLen .bool) HB Hmax (dynFsPubCCTight ℓ Pt w hw n q).tS .bool (fun _ => True) Extra (fun bs b => bs = BitCodec.encode b) := by
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  have h := serNatOKPT_of_nwTSerCode (spec := spec) hw (M := M) sBool (ofNSerI_t (flatNSer_nserIT w .bool rfl [])) (HB := HB) (Hmax := Hmax) (tS := fsPubTightTS ℓ n q) (P := fun _ => True) (Extra := Extra)
    (fun v _ => by have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl [] v; dsimp only [flatTimeConst] at ht; change 2 * (5 + (flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).time v + 5) ≤ fsPubTightTS ℓ n q; rw [show ((flatSer (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool rfl []).bits v).length = 1 by cases v <;> rfl] at ht; simp only [navCode, navSteps, List.flatMap_nil, List.length_cons, List.length_nil] at ht; unfold fsPubTightTS; omega) hc
  have hbits : ∀ b : Bool, (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool rfl []).bits b = BitCodec.encode b := fun b => by cases b <;> rfl
  simpa [dynFsPubCCTight, CodecCode.withTimes, dynFsPubCC, dynOneStageGameCodecCode, sBool, ofNSerI, hbits] using h

theorem dynFsPubCCTight_serNatOKPT_R {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (M : RAMMacros) (p : RAMProgram numRegs) (o HB Hmax : ℕ) {P : (fsaeadPubCodec ℓ Pt).R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    (htS : ∀ v, P v → 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsPubTightTS ℓ n q)
    (hc : BlockAt p o ((dynFsPubCCTight ℓ Pt w hw n q).ser (fsaeadPubCodec ℓ Pt).R o)) :
    SerNatOKPT (spec := spec) w M (aEnc ℓ Pt) p o ((dynFsPubCCTight ℓ Pt w hw n q).serLen (fsaeadPubCodec ℓ Pt).R) HB Hmax (dynFsPubCCTight ℓ Pt w hw n q).tS (fsaeadPubCodec ℓ Pt).R P Extra (fun bs v => bs = (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v) :=
  serNatOKPT_of_nwTSerCode (spec := spec) hw (fsPubRTSer w []) (fsPubRTSer_t w []) htS hc

private theorem fsTight_bank_and_fits_of_le {ℓ w n qep q B : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hHm : B ≤ (4 * n + 268435456) + (q + 4) * (1000 * n + 137506062336 * (q + 3) + 2199023255552) + (200 * n + 549755813888 * (q + 3))) :
    Fits w B ∧ B ≤ bankSz w := by
  have hw64 := hWin.1
  have h1 : 2 ^ 58 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h2 := sessionRAMTimeMax_fits_headroom hW
  have hw_mul : 131072 * (q + 3) * (n + 1) ≤ 2048 * (w + 1) * (q + 3) * (n + 1) := by have := Nat.mul_le_mul_right ((q + 3) * (n + 1)) (by omega : 131072 ≤ 2048 * (w + 1)); linarith
  have hHead : 2 ^ 57 + 2 ^ 42 * (q + 3) ^ 2 + 65536 * ((q + 3) * (n + 1)) < 2 ^ w := by
    rw [show (2 : ℕ) ^ 58 = 2 * 2 ^ 57 by norm_num] at h1; rw [show (2 : ℕ) ^ 43 = 2 * 2 ^ 42 by norm_num] at h2
    have hAssoc : 65536 * (q + 3) * (n + 1) = 65536 * ((q + 3) * (n + 1)) := Nat.mul_assoc _ _ _; set P := 2 ^ w; clear_value P; linarith
  have h_qn1 : n ≤ (q + 3) * (n + 1) := by nlinarith
  have h_qn2 : (q + 4) * n ≤ 2 * ((q + 3) * (n + 1)) := by nlinarith
  have h_qq : (q + 4) * (q + 3) = (q + 3) ^ 2 + (q + 3) := by ring
  have h_qlin : 128 * (q + 3) ≤ (q + 3) ^ 2 + 4096 := by by_cases hq : q + 3 ≤ 64 <;> nlinarith
  have hDist : (q + 4) * (1000 * n + 137506062336 * (q + 3) + 2199023255552) = 1000 * ((q + 4) * n) + 137506062336 * ((q + 4) * (q + 3)) + 2199023255552 * (q + 3) + 2199023255552 := by ring
  rw [hDist, h_qq] at hHm
  have h16 : 16 * B < 2 ^ w := by norm_num at hHead ⊢; set P := 2 ^ w; set Q := (q + 3) ^ 2; set A := (q + 3) * (n + 1); clear_value P Q A; linarith
  have hpow : 2 ^ w = 16 * bankSz w := (congrArg (2 ^ ·) (by omega : w = 4 + (w - 4))).trans (Nat.pow_add 2 4 (w - 4))
  exact ⟨by dsimp only [Fits]; omega, by rw [hpow] at h16; omega⟩

theorem fsPubTight_bank_and_fits {ℓ w n qep q C_max : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let B := Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q; Fits w B ∧ B ≤ bankSz w := by
  intro B; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  exact fsTight_bank_and_fits_of_le hWin hW (Nat.add_le_add (Nat.add_le_add (by dsimp only [fsHB, fsFB, sessQueryMaxSlot]; omega)
    (Nat.mul_le_mul (by omega) (by dsimp only [fsPubTightDelta, fsPubTightTD, fsPubActualXS, fsPubXMax]; omega))) (by dsimp only [fsPubTightTS]; omega))

theorem fsSlotTight_bank_and_fits {ℓ w n qep q C_max : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hC : C_max ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let B := Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q; Fits w B ∧ B ≤ bankSz w := by
  intro B; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  exact fsTight_bank_and_fits_of_le hWin hW (Nat.add_le_add (Nat.add_le_add (by dsimp only [fsHB, fsFB, sessQueryMaxSlot]; omega)
    (Nat.mul_le_mul (by omega) (by dsimp only [fsSlotTightDelta, fsOtherTD, fsSlotActualXS]; omega))) (by dsimp only [fsOtherTS]; omega))

/-! ## §2. `1536`-Divisor `wtStageExtra ≤ qc.XQ`, `StagePhaseQBound`, & `GenClampOKC` -/

private def boolLeafSlack48 {S : Sig} : Ty S → ℕ
  | .unit | .nat | .base _ | .list _ | .tbl _ => 0
  | .bool => 24
  | .opt t => 16 + boolLeafSlack48 t
  | .prod t u => boolLeafSlack48 t + boolLeafSlack48 u
  | .sum t u => 16 + max (boolLeafSlack48 t) (boolLeafSlack48 u)

private theorem flatSer_bits_48_le {S : Sig} [SigCodec S] {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      48 * ((flatSer (w := w) h13 t h π).bits v).length ≤ 2 * (flatSer (w := w) h13 t h π).time v + ((flatSer (w := w) h13 t h π).bits v).length + boolLeafSlack48 t
  | .unit, _, _, _ => by simp [flatSer, nserUnit, boolLeafSlack48]
  | .bool, _, _, _ => by simp [flatSer, nserBool, boolLeafSlack48]; omega
  | .nat, _, _, _ => by simp [flatSer, nserNat, boolLeafSlack48]; omega
  | .base _, _, _, _ => by simp [flatSer, nserBase, boolLeafSlack48]; omega
  | .opt _, _, _, none => by simp [flatSer, nserOpt, boolLeafSlack48]; omega
  | .opt t, h, π, some a => by have := flatSer_bits_48_le (w := w) h13 t h (π ++ [false]) a; simp only [flatSer, nserOpt, boolLeafSlack48, List.length_cons]; omega
  | .prod t u, h, π, v => by have := flatSer_bits_48_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1; have := flatSer_bits_48_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2; simp only [flatSer, nserProd, boolLeafSlack48, List.length_append]; omega
  | .sum t u, h, π, .inl a => by have := flatSer_bits_48_le (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a; have := Nat.le_max_left (boolLeafSlack48 t) (boolLeafSlack48 u); simp only [flatSer, nserSum, boolLeafSlack48, List.length_cons]; omega
  | .sum t u, h, π, .inr b => by have := flatSer_bits_48_le (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b; have := Nat.le_max_right (boolLeafSlack48 t) (boolLeafSlack48 u); simp only [flatSer, nserSum, boolLeafSlack48, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

private theorem wtStageExtra_1536_le_fsCov_XQ_aux {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hw64 : 64 ≤ w) (o : SessOp) (ho : sessOpFlat o = true) (hf : fsCov o = true) (hs : sessSmallOp o = true)
    (x : (sessDomTy ℓ Pt o).denote) (pq : (sessPrimSpec ℓ Pt).Domain) (hbPrim : bPrim pq ≤ sessAllPrimCap ℓ o)
    (hbits : (sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho).bits x = BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)) :
    let S0 := sessDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho; let cap := fsPrimAnsCap ℓ n o
    1536 * wtStageExtra (G := W) w bPrim 512 (.inl pq) ≤ 2 * (5 + S0.time x + 5) + ((S0.bits x).length + cap) + 4 + (66 * cap + 2 ^ 16) + 12 := by
  intro S0 cap; dsimp only [wtStageExtra]
  by_cases hle : primCallWords w bPrim pq ≤ 512
  · rw [show primCallWords w bPrim pq - 512 = 0 by omega]; omega
  · have hEnc : ∀ {m k : ℕ}, m < 2 ^ k → (BitCodec.encode m).length ≤ 2 * k + 2 := fun {m k} hm => by
      have hfm : ∀ bs : List Bool, (bs.flatMap fun b => [true, b]).length = 2 * bs.length := fun bs => by
        induction bs with | nil => rfl | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons, ih]; omega
      have hnb : ∀ k' m' : ℕ, m' < 2 ^ k' → (natToBits m').length ≤ k' := by
        intro k'; induction k' with
        | zero => intro m' hm'; cases m' with | zero => simp [natToBits] | succ _ => omega
        | succ k' ih => intro m' hm'; cases m' with
          | zero => simp [natToBits]
          | succ m' => rw [natToBits, List.length_cons]; exact Nat.succ_le_succ (ih _ (by rw [Nat.pow_succ] at hm'; omega))
      change (((natToBits m).flatMap fun b => [true, b]) ++ [false, false]).length ≤ 2 * k + 2
      rw [List.length_append, hfm]; have := hnb k m hm; simp only [List.length_cons, List.length_nil]; omega
    have hIdx : ∀ {α : Type} [BEq α] (a : α) (l : List α), l.idxOf a ≤ l.length := fun {α} _ a l => by
      have hgo : ∀ (p : α → Bool) (l : List α) (acc : ℕ), List.findIdx.go p l acc ≤ acc + l.length := fun p l => by
        induction l with | nil => intro _; simp [List.findIdx.go] | cons _ _ ih => intro acc; simp only [List.findIdx.go, List.length_cons]; split; omega; have := ih (acc + 1); omega
      simpa [List.idxOf, List.findIdx] using hgo (· == a) l 0
    have hTag : (sessOpTagBits o).length ≤ 76 := by
      have hPair : ∀ {a b : ℕ}, a < 2 ^ 3 → b < 2 ^ 4 → (BitCodec.encode a ++ BitCodec.encode b).length ≤ 76 := fun ha hb => by
        rw [List.length_append]; have := hEnc ha; have := hEnc hb; omega
      rw [sessOpTagBits_eq]; rcases o with o | o | o | _ | _ | o | _
      · have hidx : symOpList.idxOf o + 1 < 2 ^ 4 := by have := hIdx o symOpList; have : symOpList.length = 10 := rfl; omega
        cases o with
        | hmacSha256Op w_tag =>
            have h0 := hEnc (m := 0) (k := 0) (by decide); have hw := hEnc (m := w_tag) (k := 32) (of_decide_eq_true hs)
            change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (w_tag : Nat))).length ≤ 76
            rw [List.length_append, List.length_append]; omega
        | _ => exact hPair (by decide) hidx
      · exact hPair (by decide) (by have := hIdx o grpOpList; have : grpOpList.length = 8 := rfl; omega)
      · exact hPair (by decide) (by have := hIdx o spqrOpList; have : spqrOpList.length = 12 := rfl; omega)
      · exact (hEnc (m := 3) (k := 3) (by decide)).trans (by omega)
      · exact (hEnc (m := 4) (k := 3) (by decide)).trans (by omega)
      · exact hPair (by decide) (by have := hIdx o curveOpList; have : curveOpList.length = 2 := rfl; omega)
      · exact (hEnc (m := 6) (k := 3) (by decide)).trans (by omega)
    have hSl : boolLeafSlack48 (sessDomTy ℓ Pt o) ≤ 256 := by
      rcases o with o | o | o | _ | _ | o | _
      · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSymOp.dom, boolLeafSlack48] <;> omega
      · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicGroupOp.dom, boolLeafSlack48] <;> omega
      · cases o <;> dsimp [sessDomTy, ReductionDsl.AtomicSpqrKemOp.dom, boolLeafSlack48] <;> omega
      · dsimp [sessDomTy, boolLeafSlack48]; omega
      · dsimp [sessDomTy, boolLeafSlack48]; omega
      · cases o <;> dsimp [sessDomTy, boolLeafSlack48] <;> omega
      · dsimp [sessDomTy, boolLeafSlack48]; omega
    have hdiv := primCallWords_le_div hw64 bPrim pq
    have hser : 48 * (S0.bits x).length ≤ 2 * S0.time x + (S0.bits x).length + 2048 := by
      have := flatSer_bits_48_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 (sessDomTy ℓ Pt o) (sessDom_tyFlat o ho) [] x
      dsimp only [S0, sessDomSer, prefixedFlatSer, nserPrefixed]; rw [List.length_append]; simp only [List.length_append, List.length_singleton]; omega
    have hcap := hbPrim.trans (sessAllPrimCap_le_fsPrimAnsCap (n := n) hf)
    have hbits_len : (S0.bits x).length = (BitCodec.encode pq).length + 1 := by dsimp only [S0]; rw [hbits]; rfl
    have hq32 := Nat.mul_div_le (BitCodec.encode pq).length 32; have hb64 := Nat.mul_div_le (bPrim pq) 64
    dsimp only [S0, cap] at hser hcap hbits_len ⊢; omega

theorem mul_1536_wtStageExtra_le_fsCovPrimCode {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hw0 : 0 < w) {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let B := fsPadSurj ℓ Pt C encT W I hI
    ∀ (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) W) C encT o).isSome = true }),
      fsPadSmallTag (I := I) (.inl (.inl o)) = true → ∀ (x : ((atomicFsOps ℓ Pt C encT).dom o.1).denote),
        1536 * wtStageExtra (G := W) w bPrim 512 (B.toQ (.inl (.inl o)) x) ≤ (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x := by
  intro B o hs x; rcases o with ⟨_ | (⟨⟩ | symOp), ho⟩
  · exact nomatch ho
  · exact wtStageExtra_1536_le_fsCov_XQ_aux (W := W) hw64 .ptEnc rfl rfl rfl x ⟨.ptEnc, x⟩ (hbPrim _) (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x)
  · have hsm : sessSmallOp (.sym symOp) = true := by cases symOp <;> simp [sessSmallOp, fsPadSmallTag] at hs ⊢; exact hs
    exact wtStageExtra_1536_le_fsCov_XQ_aux (W := W) hw64 (.sym symOp) rfl rfl hsm x ⟨.sym symOp, symIn ℓ Pt symOp x⟩ (hbPrim _) (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] symOp x)

private theorem mul_1536_wtStageExtra_le_fsPad_QC {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] [OracleRangeCodec W]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (qc : QueryCode (fsPadIface ℓ Pt C encT W I))
    (hPrim : ∀ o x, qc.XQ (.inl (.inl o)) x = (fsCovPrimCode ℓ Pt w hw0 n [false] o).2.2.2 x)
    (g : (fsPadIface ℓ Pt C encT W I).Tag) (hs : fsPadSmallTag g = true) (x : ((fsPadIface ℓ Pt C encT W I).dom g).denote) :
    1536 * wtStageExtra (G := W) w bPrim 512 ((fsPadSurj ℓ Pt C encT W I hI).toQ g x) ≤ qc.XQ g x := by
  rcases g with ((o | ⟨_, hs0⟩ | _) | _)
  · rw [hPrim]; exact mul_1536_wtStageExtra_le_fsCovPrimCode hw64 hw0 W hI hbPrim o hs x
  · exact nomatch hs0
  · change 1536 * 0 ≤ _; exact Nat.zero_le _
  · exact Bool.noConfusion hs

theorem mul_1536_wtStageExtra_le_fsaeadPubQC_XQ {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) (fsaeadPubWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote), 1536 * wtStageExtra (G := FsPubG Pt ℓ) w bPrim 512 (B.toQ g x) ≤ (fsaeadPubQC ℓ Pt C encT w hw0 n q).XQ g x :=
  mul_1536_wtStageExtra_le_fsPad_QC hw64 hw0 (FsPubG Pt ℓ) (fsaeadPubWireSurjR ℓ Pt w hw0) hbPrim _ (fun _ _ => rfl)

theorem mul_1536_wtStageExtra_le_slotOtccaQC_XQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0) (slotOtccaWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote), 1536 * wtStageExtra (G := SlotG Pt ℓ) w bPrim 512 (B.toQ g x) ≤ (slotOtccaQC ℓ Pt C encT w hw0 n).XQ g x :=
  mul_1536_wtStageExtra_le_fsPad_QC hw64 hw0 (SlotG Pt ℓ) (slotOtccaWireSurjR ℓ Pt w hw0) hbPrim _ (fun _ _ => rfl)

theorem mul_1536_wtStageExtra_le_saltPrfQC_XQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) (saltPrfWireSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote), 1536 * wtStageExtra (G := SaltPrfG) w bPrim 512 (B.toQ g x) ≤ (saltPrfQC ℓ Pt C encT w hw0 n).XQ g x :=
  mul_1536_wtStageExtra_le_fsPad_QC hw64 hw0 SaltPrfG (saltPrfWireSurjR ℓ Pt w hw0) hbPrim _ (fun _ _ => rfl)

theorem mul_1536_wtStageExtra_le_wireOtccaQC_XQ {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw64 : 64 ≤ w) (hw0 : 0 < w) {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let I_pad := fsPadIface ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0)
    let B := fsPadSurj ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw0) (wireOtccaSurjR ℓ Pt w hw0)
    ∀ (g : I_pad.Tag), fsPadSmallTag g = true → ∀ (x : (I_pad.dom g).denote), 1536 * wtStageExtra (G := WireG ℓ) w bPrim 512 (B.toQ g x) ≤ (wireOtccaQC ℓ Pt C encT w hw0 n).XQ g x :=
  mul_1536_wtStageExtra_le_fsPad_QC hw64 hw0 (WireG ℓ) (wireOtccaSurjR ℓ Pt w hw0) hbPrim _ (fun _ _ => rfl)

theorem fsSlot_wPrimExtra_sum_le {ℓ n_red qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    fsSlotActualXI q / 1536 + fsQ q * (fsSlotActualXS ℓ n_red q / 1536) + fsSlotActualXF / 1536 ≤
      64 * ratchetFsAdapterBudgetN (fsQ q) (qep + 1) + 4 * (fsQ q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hXI : fsSlotActualXI q / 1536 ≤ 683 + 43 * fsQ q := Nat.div_le_of_le_mul (by dsimp only [fsSlotActualXI]; norm_num; linarith)
  have hXS : fsSlotActualXS ℓ n_red q / 1536 ≤ n_red + 86 * fsQ q + 922643145 := Nat.div_le_of_le_mul (by dsimp only [fsSlotActualXS]; norm_num; linarith)
  have hXF : fsSlotActualXF / 1536 = 682 := by decide
  have hqXS := Nat.mul_le_mul_left (fsQ q) hXS; unfold ratchetFsAdapterBudgetN; norm_num at hqXS ⊢; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

/-! ## §3. Generic 3-Phase Closers (`dynFsPubRed` & Unified `dynFsSlot1`) -/

theorem stagePhaseQBound_of_desSerOKG_clamped {S : Sig} {O : Ops S} {ι ιP ιG : Type}
    {T : OracleSpec ι} {I : Iface S T} {Prim : OracleSpec ιP} {G_out : OracleSpec ιG}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    [BitCodec Prim.Domain] [BitCodec (Σ q : Prim.Domain, Prim.Range q)] [BitCodec G_out.Domain] [BitCodec (Σ q : G_out.Domain, G_out.Range q)]
    (e : WireIso (wireSpec I) (Prim + G_out)) (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A A₀ : AnsPred I)
    (clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) {g : Gen} {lB req B : ℕ} {X : Env Γ → ℕ}
    (hClampGen : GenClampOKC A₀ clampTag w enc A B g lB req X cm) (hroom : req ≤ pc.room) (tB fuel : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    (bPrim : Prim.Domain → ℕ) (ansG_out : G_out.Domain → ℕ) (qs : PhaseQSpec) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρ : Env Γ) (hFB : B * cm.cost + X ρ ≤ tB) {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hfits : compFitsW w enc A cm ρ) (hDS : DesSerOKG I w RAMMacros.none enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x → ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g', x⟩ a → A₀ g' x a)
    (hA_clamp : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (clampTag g' x a)) (hQfit : compQFit A Q_dom cm ρ)
    (hWPrim : WCost (fun q y => A q.1 q.2 y) (fun q => wtStagePrim (G := G_out) (e.toQ q)) (wireEval cm ρ) qs.qPrim)
    (hWExtra : WCost (fun q y => A q.1 q.2 y) (fun q => wtStageExtra (G := G_out) w bPrim qs.bPrimWords (e.toQ q)) (wireEval cm ρ) qs.wPrimExtra)
    (hWGame : WCost (fun q y => A q.1 q.2 y) (fun q => wtStageGame (Prim := Prim) (e.toQ q)) (wireEval cm ρ) qs.qGame) :
    StagePhaseQBound Prim G_out w bPrim ansG_out (phaseProg pc (g pc.offs pc.dst pc.pre.length)) fuel qs snap bs := by
  unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
  have mk := fun (wt : (Prim + G_out).Domain → ℕ) (lim : ℕ) (hW : WCost (fun q y => A q.1 q.2 y) (fun q => wt (e.toQ q)) (wireEval cm ρ) lim) =>
    wCost_evalRAMPhase_wireIso e (ansBudgetSum bPrim ansG_out) wt w _ fuel snap bs (fun q => wt (e.toQ q)) (fun _ _ => le_rfl) lim
      (desSerOKG_clamped_wCost_ramRunPhase_q w enc A A₀ clampTag Q_dom pc cm hClampGen hroom tB fuel hFuel snap bs ρ hFB m Rel hfits hDS
        (ShortAnsAt (wireSpec I) (ansBudgetSum bPrim ansG_out ∘ e.toQ)) hPA₀ hA_clamp hQfit _ lim hW)
  exact ⟨mk _ qs.qPrim hWPrim, mk _ qs.wPrimExtra hWExtra, mk _ qs.qGame hWGame⟩

theorem phaseProg_compilePhase_init_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀} (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀) (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).init
    compilePhase w E EC pc R.init = phaseProg pc (compileComp w E EC R.init pc.offs pc.dst pc.pre.length) := rfl

theorem phaseProg_compilePhase_step_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀} (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀) (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).step
    compilePhase w E EC pc R.handle = phaseProg pc (compileComp w E EC R.handle pc.offs pc.dst pc.pre.length) := rfl

theorem phaseProg_compilePhase_fin_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀} (w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀) (FB HB dst xI xS xF : ℕ) :
    let pc := (nativeRC E EC R cc FB HB dst xI xS xF).fin
    compilePhase w E EC pc R.finish = phaseProg pc (compileComp w E EC R.finish pc.offs pc.dst pc.pre.length) := rfl

theorem compileComp_clampOKOn_of_expr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)] [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {Uo : O.Op → Prop} {Uq U_eq : I.Tag → Prop} {A A₀ : AnsPred I}
    {clampTag : (g : I.Tag) → (I.dom g).denote → (I.cod g).denote → (I.cod g).denote}
    (hEqAns : ∀ g x y, U_eq g → (A₀ g x y ↔ A g x y)) (hId : ∀ g x a, U_eq g → clampTag g x a = a)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) {w B : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), ExprOps Uo e → GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hBase : ∀ {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ},
      CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm' X' → CompOps Uo cm' → QueriesIn Uq cm' →
      GenOKC w RAMMacros.none enc A B (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') X' cm')
    (hqcClamp : QueryCodeClampOKOn (O := O) A₀ clampTag w enc A B Uq qc) (hB : 35 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) (hL : NoChalInLoops U_eq cm) :
    GenClampOKC A₀ clampTag w enc A B (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm := by
  have ofBase : ∀ {Γ' t'} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}, CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm' X' →
      CompOps Uo cm' → QueriesIn Uq cm' → QueriesIn U_eq cm' →
      GenClampOKC A₀ clampTag w enc A B (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm') X' cm' :=
    fun hX' hO' hU' hQ' => let hGen := hBase hX' hO' hU'; ⟨hGen.1, let ⟨tm, htm, hok⟩ := hGen.2; ⟨tm, htm, fun p offs dst room o hr hblk => compClampOKG_of_compOKG_noChal hEqAns hId (hok p offs dst room o hr hblk) hQ'⟩⟩
  revert hO hU hL; induction hX with
  | ret e X hXe => intro hO hU _; exact ofBase (.ret e X hXe) hO hU trivial
  | sample s e X hXs => intro hO hU _; exact ofBase (.sample s e X hXs) hO hU trivial
  | query g e X hXq => intro hO hU _; exact (genClamp_queryAt g e (hqcClamp g hU) (hExpr e hO)).mono_X hXq
  | bind c k Xc Xk X _ _ hXY ihc ihk => intro hO hU hL; exact (genClamp_bind c k (fun ρ => X ρ - Xc ρ) (ihc hO.1 hU.1 hL.1) (ihk hO.2 hU.2 hL.2) (fun ρ x hx => by have := (hXY ρ).2 x hx; omega) (by omega)).mono_X (fun ρ => by have := (hXY ρ).1; omega)
  | ite b c d _ _ _ _ _ hXite ihc ihd => intro hO hU hL; exact (genClamp_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1 hL.1) (ihd hO.2.2 hU.2 hL.2) (by omega)).mono_X hXite
  | caseOpt e n s _ _ _ _ _ hXopt ihn ihs => intro hO hU hL; exact (genClamp_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1 hL.1) (ihs hO.2.2 hU.2 hL.2) (by omega)).mono_X hXopt
  | caseSum e l r _ _ _ _ _ hXsum ihl ihr => intro hO hU hL; exact (genClamp_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1 hL.1) (ihr hO.2.2 hU.2 hL.2) (by omega)).mono_X hXsum
  | iter n e body Xb Y X hb hY hXit _ => intro hO hU hL; exact ofBase (.iter n e body Xb Y X hb hY hXit) hO hU hL
  | findM K l pred Xp X hp hXfm _ => intro hO hU hL; exact ofBase (.findM K l pred Xp X hp hXfm) hO hU hL
  | anyM K l pred Xp X hp hXam _ => intro hO hU hL; exact ofBase (.anyM K l pred Xp X hp hXam) hO hU hL
  | mapM K l fn Xf X hf hXmm _ => intro hO hU hL; exact ofBase (.mapM K l fn Xf X hf hXmm) hO hU hL
  | consumeFirstM K l pred mk Xp X hp hXcf _ => intro hO hU hL; exact ofBase (.consumeFirstM K l pred mk Xp X hp hXcf) hO hU hL
  | foldM K l z fn Xf Y X hf hY hXfd _ => intro hO hU hL; exact ofBase (.foldM K l z fn Xf Y X hf hY hXfd) hO hU hL

theorem dynInUnit_in_ok {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (xIn : (IdentityKey × IdentityKey) × Unit) :
    let hnt : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).NoTbl := ⟨⟨trivial, trivial⟩, trivial⟩
    BitCodec.encode xIn = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) hnt) xIn ∧ ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn ∧
    InOK w (fsHB ℓ n) (BitCodec.encode xIn) ∧
    4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) hnt) w (BitCodec.encode xIn).length ≤ fsPubTightTD ℓ n ∧
    4 + ndesTD (sLayPt ℓ Pt (dynInTy .unit) hnt) w (BitCodec.encode xIn).length ≤ fsOtherTD ℓ n := by
  intro hnt; have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1; have hw192 := hWin.2
  have hlen : (BitCodec.encode xIn).length = 512 := by rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
  have hlay : BitCodec.encode xIn = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (dynInTy .unit) hnt) xIn := by rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]
  have hfit512 : Fits w 512 := lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)
  refine ⟨hlay, valFitsW_of_layNoNatTag (sLayPt ℓ Pt (dynInTy .unit) hnt) rfl xIn (by rwa [← hlay, hlen]),
    inOK_of_len_le (n := 512) hw0 (le_of_eq hlen) hfit512 (by unfold fsHB fsFB; omega), ?_, ?_⟩ <;>
    (rw [hlen]; dsimp only [fsPubTightTD, fsOtherTD, dynInTy, Computational.Proofs.WordRAM.Session.DynIdBase.IdsT, ReductionDsl.IdKey, sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt, Option.getD, Computational.Proofs.WordRAM.Native.LeafSpec.Frame.size, ndesTD, layK]; omega)

theorem fsSaltPadA_game_uncond {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    (g₀ : (saltPrfTargetIface ℓ Pt).Tag) (x : ((saltPrfTargetIface ℓ Pt).dom g₀).denote) (y : ((saltPrfTargetIface ℓ Pt).cod g₀).denote) :
    fsSaltPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x y := by
  cases g₀; rcases y with ⟨⟨ck, iv⟩, macKey⟩
  change (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt derivedMsgKeysT _) ((ck, iv), macKey)).length ≤ 2048
  rw [sLayPt_layEnc_eq_sLay, sLay_layEnc]; change (BitCodec.encode ((ck, iv), macKey)).length ≤ 2048
  rw [encode_pair_length, encode_pair_length, encode_bitVec_length, encode_bitVec_length, encode_bitVec_length]; decide

theorem shortAnsAt_to_fsSaltPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (hw0 : 0 < w)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : SaltPrfG.Domain → ℕ} (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0) hI)
    ∀ (g : I_pad.Tag) (x : (I_pad.dom g).denote) (y : (I_pad.cod g).denote),
      g.isLeft = true → ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y → fsSaltPadA ℓ Pt C encT w hw0 n g x y := by
  intro hI _ _ I_pad e g x y hL hSA; rcases g with ((o | ⟨_, hs⟩ | g₀) | _)
  · exact shortAnsAt_fsPad_prim Computational.Proofs.WordRAM.Session.FsSimBase.saltPrfG_sigma_split hI hbPrim o x y hSA
  · exact nomatch hs
  · exact fsSaltPadA_game_uncond C encT hw0 g₀ x y
  · exact Bool.noConfusion hL

private theorem fsPad_q1_le_prim_add_game {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I_R) Γ t) (qp qg : ℕ) {wP wG : (fsPadIface ℓ Pt C encT W I_R).Tag → ℕ}
    (hQL : QueriesIn (fun g : (fsPadIface ℓ Pt C encT W I_R).Tag => g.isLeft = true) cm)
    (hqp : cm.queries wP (fun _ => 0) ≤ qp) (hqg : cm.queries wG (fun _ => 0) ≤ qg)
    (hwP : ∀ o, 1 ≤ wP (.inl (.inl o)) := by intro _; exact le_rfl) (hwG : ∀ g₀, 1 ≤ wG (.inl (.inr (.inr g₀))) := by intro _; exact le_rfl) :
    cm.queries (fun _ => 1) (fun _ => 0) ≤ qp + qg := by
  have hsub : ∀ {Γ' t'} (c0 : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I_R) Γ' t'),
      QueriesIn (fun g : (fsPadIface ℓ Pt C encT W I_R).Tag => g.isLeft = true) c0 →
      c0.queries (fun _ => 1) (fun _ => 0) ≤ c0.queries (fun g : (fsPadIface ℓ Pt C encT W I_R).Tag => if g.isLeft then 1 else 0) (fun _ => 0) := by
    intro _ _ c0 hq0; induction c0 with
    | ret _ | sample _ _ => simp [Comp.queries]
    | query g _ => change 1 ≤ (if g.isLeft then 1 else 0) + 0; rw [show g.isLeft = true from hq0]; decide
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => have := ih1 hq0.1; have := ih2 hq0.2; dsimp only [Comp.queries]; omega
    | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih => dsimp only [Comp.queries]; exact Nat.mul_le_mul_left K (ih hq0)
  have hsplit := comp_queries_le_add (I := fsPadIface ℓ Pt C encT W I_R) (w₀ := fun g => if g.isLeft then 1 else 0) (w₁ := wP) (w₂ := wG)
    (by rintro ((o | ⟨_, hs⟩ | g₀) | _); have := hwP o; change 1 ≤ _ + _; omega; exact nomatch hs; have := hwG g₀; change 1 ≤ _ + _; omega; exact Nat.zero_le _) cm
  have := hsub cm hQL; omega

private theorem fsPad_stagePhaseQBound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')] [OracleRangeCodec W]
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I_R) (A A₀ : AnsPred (fsPadIface ℓ Pt C encT W I_R))
    (cl : (g : (fsPadIface ℓ Pt C encT W I_R).Tag) → ((fsPadIface ℓ Pt C encT W I_R).dom g).denote → ((fsPadIface ℓ Pt C encT W I_R).cod g).denote → ((fsPadIface ℓ Pt C encT W I_R).cod g).denote)
    (Q_dom : ∀ g : (fsPadIface ℓ Pt C encT W I_R).Tag, ((fsPadIface ℓ Pt C encT W I_R).dom g).denote → Prop)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (sc : SampCode (fsPadIface ℓ Pt C encT W I_R)) (qc : QueryCode (fsPadIface ℓ Pt C encT W I_R))
    (pc : PhaseCode) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (cm : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I_R) Γ t)
    {X : Env Γ → ℕ} {xCap : ℕ} (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : W.Domain → ℕ) (Q : PhaseQSpec)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ) {β : Type} (m : t.denote → β) {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {PnoP : (fsPadIface ℓ Pt C encT W I_R).Tag → Prop} {wP wG : (fsPadIface ℓ Pt C encT W I_R).Tag → ℕ}
    (hXSum : CompXBSum A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X) (hX_le : X ρ ≤ xCap)
    (hClamp : let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) X cm)
    (hroom : compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm ≤ pc.room) (tB fuel : ℕ) (hFuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel) (hFB : 35 * cm.cost + xCap ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) A cm ρ)
    (hDS : let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
      DesSerOKG (fsPadIface ℓ Pt C encT W I_R) w RAMMacros.none (aEnc ℓ Pt) A pc (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) pc cm) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) cm) tB snap bs cm ρ m Rel)
    (hPA₀ : ∀ g' x a, Q_dom g' x → let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
      ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W I_R)) (ansBudgetSum bPrim ansG_out ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W I_R hI)).toQ) ⟨g', x⟩ a → A₀ g' x a)
    (hAcl : ∀ g' x a, Q_dom g' x → A₀ g' x a → A g' x (cl g' x a)) (hQfit : compQFit A Q_dom cm ρ)
    (hXQ1536 : ∀ g : (fsPadIface ℓ Pt C encT W I_R).Tag, fsPadSmallTag g = true → ∀ x, 1536 * wtStageExtra (G := W) w bPrim 512 ((fsPadSurj ℓ Pt C encT W I_R hI).toQ g x) ≤ qc.XQ g x)
    (hQSmall : QueriesIn (fun g => fsPadSmallTag g = true) cm) (hQLeft : QueriesIn (fun g : (fsPadIface ℓ Pt C encT W I_R).Tag => g.isLeft = true) cm)
    (hQ : Q.bPrimWords = 512 ∧ (xCap / 1536 ≤ Q.wPrimExtra ∨ QueriesIn PnoP cm) ∧ cm.queries wP (fun _ => 0) ≤ Q.qPrim ∧ cm.queries wG (fun _ => 0) ≤ Q.qGame)
    (hPnoP : ∀ o, ¬ PnoP (.inl (.inl o)) := by intro _ h; exact h) (hwP : ∀ o, 1 ≤ wP (.inl (.inl o)) := by intro _; exact le_rfl) (hwG : ∀ g₀, 1 ≤ wG (.inl (.inr (.inr g₀))) := by intro _; exact le_rfl) :
    StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) pc cm) fuel Q snap bs := by
  let _ := padDomCodec ℓ Pt C encT W I_R hI; let _ := padPairCodec ℓ Pt C encT W I_R hI
  let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W I_R hI)
  have qConj : ∀ {U₁ U₂ : (fsPadIface ℓ Pt C encT W I_R).Tag → Prop} {Γ' t'} (c0 : Comp (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W I_R) Γ' t'),
      QueriesIn U₁ c0 → QueriesIn U₂ c0 → QueriesIn (fun g => U₁ g ∧ U₂ g) c0 := by
    intro U₁ U₂ _ _ c0 h1 h2; induction c0 with
    | ret _ | sample _ _ => trivial | query _ _ => exact ⟨h1, h2⟩
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h1 h2
  refine stagePhaseQBound_of_desSerOKG_clamped e w (aEnc ℓ Pt) A A₀ cl Q_dom pc cm hClamp hroom tB fuel hFuel bPrim ansG_out Q snap bs ρ ((Nat.add_le_add_left hX_le _).trans hFB) m Rel hfits hDS hPA₀ hAcl hQfit ?_ ?_ ?_
  · refine wCost_mono_rem (wCost_wireEval_le_comp_queries_on A (fun g x hL => ?_) cm hQLeft ρ) hQ.2.2.1
    rcases g with ((o | ⟨_, hs⟩ | _) | _); exact hwP o; exact nomatch hs; exact Nat.zero_le _; exact Bool.noConfusion hL
  · rw [hQ.1]; rcases hQ.2.1 with hdiv | hnoP
    · exact wCost_mono_rem (wCost_of_compXBSum_div (by decide : 0 < 1536) hXQ1536 hXSum hQSmall ρ) ((Nat.div_le_div_right hX_le).trans hdiv)
    · refine wCost_mono_rem (wCost_zero_of_queriesIn A (fun g x ⟨hL, hg⟩ => ?_) cm (qConj cm hQLeft hnoP) ρ) (Nat.zero_le _)
      rcases g with ((o | ⟨_, hs⟩ | _) | _); exact False.elim (hPnoP o hg); exact nomatch hs; rfl; exact Bool.noConfusion hL
  · refine wCost_mono_rem (wCost_wireEval_le_comp_queries_on A (fun g x hL => ?_) cm hQLeft ρ) hQ.2.2.2
    rcases g with ((_ | ⟨_, hs⟩ | g₀) | _); exact Nat.zero_le _; exact nomatch hs; exact hwG g₀; exact Bool.noConfusion hL

theorem dynFsPubRed_clamp_and_canon {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey) (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp)) (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let hw0 := pos_of_ramWordWindow hWin; let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI)
    let A := fsPubPadA ℓ Pt C encT w hw0 n q; let A₀ := fsPubPadRawA ℓ Pt C encT w hw0 n q; let cl := fsPubPadClamp ℓ Pt C encT w hw0
    let sc := fsAdvSampCode ℓ Pt C encT (FsPubG Pt ℓ) w hw0; let qc := fsaeadPubQC ℓ Pt C encT w hw0 n q; let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    ∀ (E : ExtCode (atomicFsOps ℓ Pt C encT))
      (_hExprPub : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)} (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB ex →
        GenOK w RAMMacros.none (aEnc ℓ Pt) 35 (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (FsPubG Pt ℓ).Domain → ℕ) (n_out : ℕ) (qPredOut : (FsPubG Pt ℓ).Domain → Prop)
      {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {cm : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ t} {X : Env Γ → ℕ}
      (_hX : CompXB A E EC cm X) (_hOps : CompOps fsOpB cm) (_hQLeft : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) cm)
      (_hNoChalL : NoChalInLoops (fun g : I_pub.Tag => match g with | .inl (.inl _) => True | _ => False) cm),
      let P := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim ansG_out ∘ e.toQ)
      let Q_dom : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
        g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredOut (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True
      let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm ∧
      GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  intro hw0 hI _ _ I_pub e A A₀ cl sc qc EC E hExprPub bPrim ansG_out n_out qPredOut Γ t cm X hX hOps hQLeft hNoChalL P Q_dom qBuf
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (FsPubG Pt ℓ) hWin.1 _ rfl
  obtain ⟨hqcClamp, hqcCanonFn⟩ := fsaeadPubQC_clamp_and_canonOn (n := n) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP hcapPub
  have hqcCanon := hqcCanonFn P Q_dom qBuf (fun g x hL hQ =>
    stageQBufOKWhere_of_fsPad (C := C) (encT := encT) (n_out := n_out) (FsPubG Pt ℓ) hI qPredOut g x hL
      (by rcases g with ((_ | ⟨_, hs⟩ | _) | _); exact trivial; exact nomatch hs; exact hQ.2; exact trivial))
  have hBaseComp := fun {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)} {cm' : Comp (atomicFsOps ℓ Pt C encT) I_pub Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E EC cm' X') (ho : CompOps fsOpB cm') (hu : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) cm') =>
    (asmCompileComp_canonSum_on (P := P) (Q := Q_dom) (qBufOK := qBuf) E sc qc hExprPub hscOK hqcCanon le_rfl (compXBSum_of_compXB hx) ho hu).toGenOKCF
  exact ⟨compileComp_clampOKOn_of_expr (U_eq := fun g : I_pub.Tag => match g with | .inl (.inl _) => True | _ => False)
      (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ _ h; exact Iff.rfl; exact nomatch hs; exact False.elim h; exact False.elim h)
      (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ _ h; rfl; exact nomatch hs; exact False.elim h; exact False.elim h)
      E sc qc hExprPub hBaseComp hqcClamp le_rfl hX hOps hQLeft hNoChalL,
    asmCompileComp_canonSum_on (P := P) (Q := Q_dom) (qBufOK := qBuf) E sc qc hExprPub hscOK hqcCanon le_rfl (compXBSum_of_compXB hX) hOps hQLeft⟩

/-- Unified 3-phase (`init`, `handle`, `finish`) closer backing both `dynFsPubRed_phases_closed` and `dynFsSlot1_phases_closed`. -/
private theorem dynFs1Stage_phases_closed_core {ℓ w n q B : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ιW κG : Type} (W_out : OracleSpec ιW) [BitCodec W_out.Domain] [BitCodec (Σ q' : W_out.Domain, W_out.Range q')] [OracleRangeCodec W_out]
    {G : OracleSpec κG} [BitCodec G.Domain] (Cd : GameCodec (atomicSig ℓ Pt) G) (hLawG : LawfulBitCodec G.Domain)
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey)
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W_out)} (hI : WireSurj W_out I_R)
    (cc cc₀ : CodecCode (atomicSig ℓ Pt)) (Δ xI xS xF x₀ : ℕ)
    (hcc : cc.des = cc₀.des ∧ cc.desLen = cc₀.desLen ∧ cc.ser = cc₀.ser ∧ cc.serLen = cc₀.serLen ∧ cc.tD ≤ cc₀.tD ∧ cc.tS ≤ cc₀.tS)
    (hxLe : xI ≤ x₀ ∧ xS ≤ x₀ ∧ xF ≤ x₀)
    (hB : Hmax (fsHB ℓ n) Δ (fsQ q) + cc.tS ≤ B) (hWH : Fits w (Hmax (fsHB ℓ n) Δ (fsQ q) + cc.tS)) (hBank : B ≤ bankSz w)
    (A A₀ : AnsPred (fsPadIface ℓ Pt C encT W_out I_R))
    (cl : (g : (fsPadIface ℓ Pt C encT W_out I_R).Tag) → ((fsPadIface ℓ Pt C encT W_out I_R).dom g).denote → ((fsPadIface ℓ Pt C encT W_out I_R).cod g).denote → ((fsPadIface ℓ Pt C encT W_out I_R).cod g).denote)
    (E : ExtCode (atomicFsOps ℓ Pt C encT)) (sc : SampCode (fsPadIface ℓ Pt C encT W_out I_R)) (qc : QueryCode (fsPadIface ℓ Pt C encT W_out I_R))
    (R : CostedReduction (atomicFsOps ℓ Pt C encT) (fsPadIface ℓ Pt C encT W_out I_R) G Cd (dynInTy .unit) .unit .bool .bool)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out ansG_cap : W_out.Domain → ℕ)
    (Q_dom : ∀ g : (fsPadIface ℓ Pt C encT W_out I_R).Tag, ((fsPadIface ℓ Pt C encT W_out I_R).dom g).denote → Prop)
    (qBufStrong qBufOut : ℕ → List Bool → Prop) (PostStep : G.Domain → List Bool → Prop)
    (RSerBits : Cd.R.denote → List Bool) (P_out : Cd.R.denote → Prop)
    (hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W_out) (ansBudgetSum bPrim ansG_out))
    (hqBufImp : ∀ r bs, qBufStrong r bs → qBufOut r bs)
    (hAnsLe : ∀ r qbs (qw : (sessPrimSpec ℓ Pt + W_out).Domain) rest, qBufStrong r qbs → BitCodec.decode qbs = some (qw, rest) → ansBudgetSum bPrim ansG_out qw ≤ ansBudgetSum bPrim ansG_cap qw)
    (hPA₀ : ∀ g x a, Q_dom g x → let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_out ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ) ⟨g, x⟩ a → A₀ g x a)
    (hAcl : ∀ g x a, Q_dom g x → A₀ g x a → A g x (cl g x a))
    (hXQ1536 : ∀ g : (fsPadIface ℓ Pt C encT W_out I_R).Tag, fsPadSmallTag g = true → ∀ x, 1536 * wtStageExtra (G := W_out) w bPrim 512 ((fsPadSurj ℓ Pt C encT W_out I_R hI).toQ g x) ≤ qc.XQ g x)
    (hQSmall : QueriesIn (fun g => fsPadSmallTag g = true) R.init ∧ QueriesIn (fun g => fsPadSmallTag g = true) R.handle ∧ QueriesIn (fun g => fsPadSmallTag g = true) R.finish)
    (hQLeft : QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => g.isLeft = true) R.init ∧ QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => g.isLeft = true) R.handle ∧ QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => g.isLeft = true) R.finish)
    (hΔI : cc.tD + (35 * R.init.cost + xI) ≤ Δ) (hΔS : cc.tD + (35 * R.handle.cost + xS) ≤ Δ) (hΔF : cc.tD + (35 * R.finish.cost + xF) ≤ Δ)
    (hLI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init))
    (hLS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle))
    (hLF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish))
    {Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop} {Q_ok : G.Domain → Prop}
    (hQInOK : ∀ t, Q_ok t → InOK w (fsHB ℓ n) (BitCodec.encode t))
    (XI : Env [dynInTy .unit] → ℕ) (hXISum : CompXBSum A E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init XI) (hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ xI)
    (XS : Env [R.σ, Cd.Q] → ℕ) (hXSSum : CompXBSum A E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle XS)
    (hXS_le : ∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ xS)
    (XF : Env [R.σ, .bool] → ℕ) (hXFSum : CompXBSum A E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish XF)
    (hXF_le : ∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hGenHT_I : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenOKCHT (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_cap ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) XI R.init)
    (hGenHT_S : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenOKCHT (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_cap ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) XS R.handle)
    (hGenHT_F : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenOKCHT (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_cap ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) XF R.finish)
    (hClampI : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) XI R.init)
    (hClampS : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) XS R.handle)
    (hClampF : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) XF R.finish)
    (hCanI : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenCanonC (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_out ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) Q_dom qBufStrong w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init) XI R.init)
    (hCanS : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenCanonC (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_out ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) Q_dom qBufStrong w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle) XS R.handle)
    (hCanF : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      GenCanonC (ShortAnsAt (wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) (ansBudgetSum bPrim ansG_out ∘ (Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)).toQ)) Q_dom qBufStrong w (aEnc ℓ Pt) A 35 (compileComp w E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) (compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish) XF R.finish)
    (hDesI : ∀ xIn, let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      DesOKT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).init R.init) 1 (cc.desLen (dynInTy .unit)) (fsHB ℓ n) cc.tD (dynInTy .unit) (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn))
    (hDesS : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      DesOKT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).step R.handle) 0 (cc.desLen Cd.Q) (fsHB ℓ n) cc.tD Cd.Q (fun bs' vR => ∃ t', Q_ok t' ∧ bs' = BitCodec.encode t' ∧ vR = Cd.qenc t'))
    (hDesF : let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      DesOKT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).fin R.finish) 0 (cc.desLen .bool) (fsHB ℓ n) cc.tD .bool (fun bs' b' => bs' = BitCodec.encode b'))
    (hSerI : ∀ HB, let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      SerNatOKPT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).init R.init) (1 + cc.desLen (dynInTy .unit) + 5 + compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.init + 7 + 2) (cc.serLen .unit) HB (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS .unit (fun _ => True) (fun _ => True) (fun bs _ => bs = []))
    (hSerS : ∀ HB (Extra : RAMCfg numRegs → Prop), let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      SerNatOKPT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).step R.handle) (cc.desLen Cd.Q + 5 + compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.handle + 7 + 2) (cc.serLen Cd.R) HB (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS Cd.R P_out Extra (fun bs v => bs = RSerBits v))
    (hSerF : ∀ HB, let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
      SerNatOKPT (spec := wireSpec (fsPadIface ℓ Pt C encT W_out I_R)) w RAMMacros.none (aEnc ℓ Pt) (compilePhase w E (asmExtCodeC sc qc concreteCompMapCfmCode) (nativeRC E (asmExtCodeC sc qc concreteCompMapCfmCode) R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF).fin R.finish) (cc.desLen .bool + 5 + compLen E (asmExtCodeC sc qc concreteCompMapCfmCode) R.finish + 3 + 2) (cc.serLen .bool) HB (Hmax (fsHB ℓ n) Δ (fsQ q)) cc.tS .bool (fun _ => True) (fun _ => True) (fun bs b => bs = BitCodec.encode b))
    (hRtime : ∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → ∀ v ∈ gsupp (fsPadIface ℓ Pt C encT W_out I_R) A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), P_out v.1 ∧ PostStep t (RSerBits v.1) ∧ Reach xIn k v.2)
    (hInitReach : ∀ xIn v, v ∈ gsupp (fsPadIface ℓ Pt C encT W_out I_R) A (wireEval R.init (.cons xIn .nil)) → Reach xIn (fsQ q) v.2)
    (hFitsI : ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil))
    (hFitsS : ∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hFitsF : ∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil)))
    (hQOutI : ∀ xIn, compQFit A Q_dom R.init (.cons xIn .nil))
    (hQOutS : ∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s → compQFit A Q_dom R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQOutF : ∀ xIn k s b, k ≤ fsQ q → Reach xIn k s → compQFit A Q_dom R.finish (.cons s (.cons b .nil)))
    (Q_init Q_step Q_fin : PhaseQSpec)
    (hQI : Q_init.bPrimWords = 512 ∧ (xI / 1536 ≤ Q_init.wPrimExtra ∨ QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => False | _ => True) R.init) ∧
      R.init.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qPrim ∧ R.init.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qGame)
    (hQS : Q_step.bPrimWords = 512 ∧ (xS / 1536 ≤ Q_step.wPrimExtra ∨ QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => False | _ => True) R.handle) ∧
      R.handle.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qPrim ∧ R.handle.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qGame)
    (hQF : Q_fin.bPrimWords = 512 ∧ (xF / 1536 ≤ Q_fin.wPrimExtra ∨ QueriesIn (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => False | _ => True) R.finish) ∧
      R.finish.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qPrim ∧ R.finish.queries (fun g : (fsPadIface ℓ Pt C encT W_out I_R).Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qGame) :
    let EC := asmExtCodeC sc qc concreteCompMapCfmCode
    let rcTight := nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF
    let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
    let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
    let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
    let T_orig := compileRedB 35 w E EC R (nativeRC E EC R cc₀ (fsFB ℓ n) (fsHB ℓ n) fsDst x₀ x₀ x₀)
    (T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧ tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
    ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop,
      ∀ xIn : (IdentityKey × IdentityKey) × Unit,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.initP tInitTight Q_init.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv xIn (fsQ q) snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufOut T_orig.initP tInitTight (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.initP tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)) ∧
        (∀ k snap, Inv xIn (k + 1) snap → ∀ t : G.Domain, Q_ok t →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.handleP tStepTight Q_step.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap') snap (BitCodec.encode t) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufOut T_orig.handleP tStepTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode t) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
        (∀ k snap, Inv xIn k snap → ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.finishP tFinTight Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap (BitCodec.encode b) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufOut T_orig.finishP tFinTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode b) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b)) := by
  intro EC rcTight tInitTight tStepTight tFinTight T_orig
  have hw0 := pos_of_ramWordWindow hWin; have hw64 := hWin.1
  let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
  let I_pad := fsPadIface ℓ Pt C encT W_out I_R; let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT W_out I_R hI)
  let qFuel := fsQ q; let ansW_out := ansBudgetSum bPrim ansG_out; let ansW_cap := ansBudgetSum bPrim ansG_cap
  let pInit := compilePhase w E EC rcTight.init R.init; let pStep := compilePhase w E EC rcTight.step R.handle; let pFin := compilePhase w E EC rcTight.fin R.finish
  have hEqProg := compileRedB_nativeRC_tight 35 w E EC R cc cc₀ (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF x₀ x₀ x₀ hcc.1 hcc.2.1 hcc.2.2.1 hcc.2.2.2.1 hcc.2.2.2.2.1 hcc.2.2.2.2.2 hxLe.1 hxLe.2.1 hxLe.2.2
  refine ⟨⟨rfl, hEqProg.2.2.2.2.1, hEqProg.2.2.2.2.2.1, hEqProg.2.2.2.2.2.2.1, hEqProg.2.2.2.2.2.2.2⟩,
    fun xIn k snap => k ≤ qFuel ∧ ∃ s, (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s) ∧ ∀ a ∈ snap.touched, a < B, fun xIn => ?_⟩
  have hdstB : fsFB ℓ n + fsDst < B := fsFB_add_dst_lt ((Nat.le_add_right _ _).trans hB)
  have hBoolIn : ∀ b : Bool, InOK w (fsHB ℓ n) (BitCodec.encode b) := fun b =>
    inOK_of_len_le (n := 1) hw0 (by rw [encode_bool_length]) (lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by omega) hw64)) (by unfold fsHB fsFB; omega)
  have hPinit : pInit = phaseProg (initPCN cc (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.init) xI (compLen E EC R.init) (dynInTy .unit) .unit) (compileComp w E EC R.init [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5)) := by
    dsimp only [pInit, compilePhase, rcTight, nativeRC, initPCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] fsDst) (by simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]; omega))
  have hPstep : pStep = phaseProg (handlePCN cc (fsFB ℓ n) fsDst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R) (compileComp w E EC R.handle [0, 1] fsDst (cc.desLen Cd.Q + 5)) := by
    dsimp only [pStep, compilePhase, rcTight, nativeRC, handlePCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] fsDst) (by simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]))
  have hPfin : pFin = phaseProg (finishPCN cc (fsFB ℓ n) fsDst (compReq E EC R.finish) xF (compLen E EC R.finish) .bool .bool) (compileComp w E EC R.finish [0, 1] fsDst (cc.desLen .bool + 5)) := by
    dsimp only [pFin, compilePhase, rcTight, nativeRC, finishPCN]; exact congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] fsDst) (by simp [cc.des_length, Computational.Proofs.WordRAM.Compile.Phase.stStoreCode]))
  obtain ⟨_, hvfIn, hInI, _, _⟩ := dynInUnit_in_ok (ℓ := ℓ) (Pt := Pt) (n := n) hWin xIn
  have hDSI : DesSerOK I_pad w RAMMacros.none (aEnc ℓ Pt) rcTight.init pInit (compLen E EC R.init) (35 * R.init.cost + xI) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.prod .unit R.σ) (.cons (t := dynInTy .unit) xIn .nil) id (fun p z => () = z.1 ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ qFuel p.2 z.2) := by
    have hD := (hDesI xIn).1; have hS := (hSerI (fsHB ℓ n)).toSerNatOKP
    dsimp only [pInit, EC, rcTight] at hPinit ⊢; rw [hPinit] at hD hS ⊢; dsimp only [nativeRC]
    exact desSerOK_initN w hw0 RAMMacros.none (aEnc ℓ Pt) cc (fsFB ℓ n) (fsHB ℓ n) fsDst _ Δ qFuel xI _ (35 * R.init.cost + xI) (σ := R.σ) _ (hGenHT_I.1 [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5)) (fun bs v => bs = BitCodec.encode xIn ∧ v = xIn) (fun _ => ()) (fun bs _ => bs = []) hWH hLI hΔI hD hS (fun _ _ _ => rfl) (BitCodec.encode xIn) xIn hInI ⟨rfl, rfl⟩
  have hCanStrongI := ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong rcTight.init R.init hCanI le_rfl (35 * R.init.cost + xI) tInitTight (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil) (Nat.add_le_add_left (hXI_le xIn) _) id _ (hFitsI xIn hvfIn) (wireQDom_of_compQFit I_pad R.init _ (hQOutI xIn)) hDSI
  have hRawI : RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W_out) w RAMMacros.none pInit tInitTight Q_init.qTotal ansW_out (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ qFuel snap s ∧ Reach xIn qFuel s)) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) :=
    desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.init R.init hClampI le_rfl (35 * R.init.cost + xI) tInitTight Q_init.qTotal le_rfl ansW_out (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil) (Nat.add_le_add_left (hXI_le xIn) _) id _ _ (hFitsI xIn hvfIn) (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA₀ hAcl (hQOutI xIn) (fsPad_q1_le_prim_add_game R.init Q_init.qPrim Q_init.qGame hQLeft.1 hQI.2.2.1 hQI.2.2.2) (fun _ _ v hv hrel => ⟨v.2, trivial, hrel.2, hInitReach xIn v hv⟩)
  have mkHandleDS : ∀ {k : ℕ} (_hk : k < qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ (k + 1) snap s) (_hR : Reach xIn (k + 1) s) {t : G.Domain} (_ht : Q_ok t),
      DesSerOKG I_pad w RAMMacros.none (aEnc ℓ Pt) A rcTight.step pStep (compLen E EC R.handle) (35 * R.handle.cost + xS) snap (BitCodec.encode t) R.handle (.cons s (.cons (Cd.qenc t) .nil)) id (fun p v => p.1 = RSerBits v.1 ∧ InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k p.2 v.2) := by
    intro k hk snap s hinv hR t ht
    have hD := hDesS.1; have hS := (hSerS (fsHB ℓ n) (fun c => Repr w (aEnc ℓ Pt) (fsHB ℓ n) (c.data.regs regHp) c.data.mem Cd.Q (Cd.qenc t) (c.data.mem (fsFB ℓ n + 1)))).toSerNatOKP
    dsimp only [pStep, EC, rcTight] at hPstep ⊢; rw [hPstep] at hD hS ⊢; dsimp only [nativeRC]
    exact desSerOKG_handleN w RAMMacros.none (aEnc ℓ Pt) A cc (fsFB ℓ n) (fsHB ℓ n) fsDst _ Δ qFuel xS _ (35 * R.handle.cost + xS) R.handle _ (hGenHT_S.1 [0, 1] fsDst (cc.desLen Cd.Q + 5)) (fun bs' vR => ∃ t', Q_ok t' ∧ bs' = BitCodec.encode t' ∧ vR = Cd.qenc t') RSerBits id P_out (fun bs' v => bs' = RSerBits v) hWH hLS hΔS hD k hk snap s hinv (BitCodec.encode t) (Cd.qenc t) (hQInOK t ht) ⟨t, ht, rfl, rfl⟩ (fun v hv => (hRtime xIn k t s hk ht hR v hv).1) hS (fun _ _ _ hbs' => hbs')
  have mkFinDS : ∀ {k : ℕ} (_hk : k ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} (_hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s) (b : Bool),
      DesSerOKG I_pad w RAMMacros.none (aEnc ℓ Pt) A rcTight.fin pFin (compLen E EC R.finish) (35 * R.finish.cost + xF) snap (BitCodec.encode b) R.finish (.cons s (.cons b .nil)) id (fun p o => (nativeWire false).decodeOut p.1 = o) := by
    intro k hk snap s hinv b
    have hD := hDesF.1; have hS := (hSerF (fsHB ℓ n)).toSerNatOKP
    dsimp only [pFin, EC, rcTight] at hPfin ⊢; rw [hPfin] at hD hS ⊢; dsimp only [nativeRC]
    exact desSerOKG_finishN w RAMMacros.none (aEnc ℓ Pt) A cc (fsFB ℓ n) (fsHB ℓ n) fsDst _ Δ qFuel xF _ (35 * R.finish.cost + xF) R.finish _ (hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5)) (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) hWH hLF hΔF hD k hk snap s hinv (BitCodec.encode b) b (hBoolIn b) rfl (fun _ _ => trivial) hS (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
  have mkCanStrongS := fun {k : ℕ} (hk : k < qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ (k + 1) snap s) (hR : Reach xIn (k + 1) s) {t : G.Domain} (ht : Q_ok t) =>
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong rcTight.step R.handle hCanS le_rfl (35 * R.handle.cost + xS) tStepTight snap (BitCodec.encode t) (.cons s (.cons (Cd.qenc t) .nil)) (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ (hFitsS xIn k t s hk ht hR) (wireQDom_of_compQFit I_pad R.handle _ (hQOutS xIn k t s hk ht hR)) (mkHandleDS hk hinv hR ht)
  have mkCanStrongF := fun {k : ℕ} (hk : k ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} (hinv : InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s) (hR : Reach xIn k s) (b : Bool) =>
    ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW_out w (aEnc ℓ Pt) A Q_dom qBufStrong rcTight.fin R.finish hCanF le_rfl (35 * R.finish.cost + xF) tFinTight snap (BitCodec.encode b) (.cons s (.cons b .nil)) (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ (hFitsF xIn k s b hk hR) (wireQDom_of_compQFit I_pad R.finish _ (hQOutF xIn k s b hk hR)) (mkFinDS hk hinv b)
  have hHaltsAll := nativeRC_phases_haltStep_of_raw_halts (sessPrimSpec ℓ Pt + W_out) (qFuel := qFuel) hw0 hNE hBank (pInit := pInit) (pHandle := pStep) (pFinish := pFin) (tInit := tInitTight) (tHandle := tStepTight) (tFinish := tFinTight)
    (Inv := fun k snap s => InvN w (aEnc ℓ Pt) (fsHB ℓ n) Δ qFuel R.σ k snap s ∧ Reach xIn k s) (PostInit := fun _ _ => True)
    (Q_in := fun bs => ∃ t : G.Domain, Q_ok t ∧ bs = BitCodec.encode t) (PostStep := fun bs out _ _ => ∃ t, Q_ok t ∧ bs = BitCodec.encode t ∧ PostStep t out)
    (InFin := fun bs => ∃ b : Bool, bs = BitCodec.encode b) (PostFin := fun _ _ _ => True) hRawI
    (fun ho => nativeRC_init_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF Δ qFuel hB hWH hLI hΔI hDSI hInI ⟨rfl, rfl⟩ (hDesI xIn) (fun _ _ => trivial) (hSerI 0) (hXI_le xIn) hGenHT_I (hFitsI xIn hvfIn) tInitTight hdstB (supportWhere_ramRunPhase_subset_of_canonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong pInit tInitTight ansW_out ansW_cap hAnsLe hCanStrongI _ ho))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨t, ht, hbs⟩ => by
      subst hbs; exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.step R.handle hClampS le_rfl (35 * R.handle.cost + xS) tStepTight Q_step.qTotal le_rfl ansW_out snap (BitCodec.encode t) (.cons s (.cons (Cd.qenc t) .nil)) (Nat.add_le_add_left (hXS_le xIn k t s hk ht hR) _) id _ _ (hFitsS xIn k t s hk ht hR) (mkHandleDS hk hinv hR ht) hPA₀ hAcl (hQOutS xIn k t s hk ht hR) (fsPad_q1_le_prim_add_game R.handle Q_step.qPrim Q_step.qGame hQLeft.2.1 hQS.2.2.1 hQS.2.2.2) (fun out _ v hv ⟨(hout : out = _), hinv'⟩ => ⟨v.2, ⟨t, ht, rfl, by rw [hout]; exact (hRtime xIn k t s hk ht hR v hv).2.1⟩, hinv', (hRtime xIn k t s hk ht hR v hv).2.2⟩))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨t, ht, hbs⟩ _ _ ho => by
      subst hbs; exact nativeRC_handle_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF Δ qFuel hB hWH hLS hΔS hk ⟨hinv, htch⟩ (mkHandleDS hk hinv hR ht) (hQInOK t ht) ⟨t, ht, rfl, rfl⟩ hDesS (fun _ _ => trivial) (fun _ _ _ => trivial) (fun v hv => (hRtime xIn k t s hk ht hR v hv).1) (hSerS 0 (fun _ => True)) (hXS_le xIn k t s hk ht hR) hGenHT_S (hFitsS xIn k t s hk ht hR) tStepTight hdstB (supportWhere_ramRunPhase_subset_of_canonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong pStep tStepTight ansW_out ansW_cap hAnsLe (mkCanStrongS hk hinv hR ht) _ ho))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ {bs} ⟨b, hbs⟩ => by
      subst hbs; exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) A A₀ cl Q_dom rcTight.fin R.finish hClampF le_rfl (35 * R.finish.cost + xF) tFinTight Q_fin.qTotal le_rfl ansW_out snap (BitCodec.encode b) (.cons s (.cons b .nil)) (Nat.add_le_add_left (hXF_le xIn k s b hk hR) _) id _ _ (hFitsF xIn k s b hk hR) (mkFinDS hk hinv b) hPA₀ hAcl (hQOutF xIn k s b hk hR) (fsPad_q1_le_prim_add_game R.finish Q_fin.qPrim Q_fin.qGame hQLeft.2.2 hQF.2.2.1 hQF.2.2.2) (fun _ _ _ _ _ => trivial))
    (fun {k} hk {snap} {s} ⟨hinv, hR⟩ htch {bs} ⟨b, hbs⟩ _ _ ho => by
      subst hbs; exact nativeRC_finish_touched_lt e ansW_cap E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst xI xS xF Δ qFuel hB hWH hLF hΔF hk ⟨hinv, htch⟩ (mkFinDS hk hinv b) (hBoolIn b) rfl hDesF (fun _ _ => trivial) (hSerF 0) (hXF_le xIn k s b hk hR) hGenHT_F (hFitsF xIn k s b hk hR) tFinTight hdstB (supportWhere_ramRunPhase_subset_of_canonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w qBufStrong pFin tFinTight ansW_out ansW_cap hAnsLe (mkCanStrongF hk hinv hR b) _ ho))
  have hEncInj : ∀ {t₁ t₂ : G.Domain}, BitCodec.encode t₁ = BitCodec.encode t₂ → t₁ = t₂ := fun {t₁ t₂} heq => by
    have h1 := hLawG t₁ []; have h2 := hLawG t₂ []; simp only [List.append_nil] at h1 h2; rw [heq, h2] at h1; exact (Prod.mk.inj (Option.some.inj h1)).1.symm
  refine ⟨?_, fun k snap ⟨hk1, s, ⟨hinv, hR⟩, htch⟩ t ht => ?_, fun k snap ⟨hk, s, ⟨hinv, hR⟩, htch⟩ b => ?_⟩
  · rw [← hEqProg.2.1]
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + W_out) (fun _ _ h => by rcases h with ⟨s, _, hi⟩; exact ⟨le_rfl, s, hi⟩) hHaltsAll.1,
      ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp pInit tInitTight ansW_out hCanStrongI,
      fsPad_stagePhaseQBound hI A A₀ cl Q_dom E sc qc rcTight.init R.init bPrim ansG_out Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) (.cons xIn .nil) id hXISum (hXI_le xIn) hClampI le_rfl (35 * R.init.cost + xI) tInitTight le_rfl le_rfl (hFitsI xIn hvfIn) (desSerOKG_of_desSerOK (Ans := A) hDSI) hPA₀ hAcl (hQOutI xIn) hXQ1536 hQSmall.1 hQLeft.1 hQI⟩
  · have hk : k < qFuel := Nat.lt_of_succ_le hk1; rw [← hEqProg.2.2.1]
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess (sessPrimSpec ℓ Pt + W_out) (fun _ _ h => by rcases h with ⟨s', ⟨t', _, henc, hp⟩, hi⟩; have := hEncInj henc.symm; subst this; exact ⟨hp, Nat.le_of_lt hk, s', hi⟩) (hHaltsAll.2.1 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨t, ht, rfl⟩),
      ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp pStep tStepTight ansW_out (mkCanStrongS hk hinv hR ht),
      fsPad_stagePhaseQBound hI A A₀ cl Q_dom E sc qc rcTight.step R.handle bPrim ansG_out Q_step snap (BitCodec.encode t) (.cons s (.cons (Cd.qenc t) .nil)) id hXSSum (hXS_le xIn k t s hk ht hR) hClampS le_rfl (35 * R.handle.cost + xS) tStepTight le_rfl le_rfl (hFitsS xIn k t s hk ht hR) (mkHandleDS hk hinv hR ht) hPA₀ hAcl (hQOutS xIn k t s hk ht hR) hXQ1536 hQSmall.2.1 hQLeft.2.1 hQS⟩
  · rw [← hEqProg.2.2.2.1]
    exact ⟨hHaltsAll.2.2 hk ⟨⟨hinv, hR⟩, htch⟩ ⟨b, rfl⟩,
      ramPhaseCanonQueriesWhere_mono_qBuf (sessPrimSpec ℓ Pt + W_out) w hqBufImp pFin tFinTight ansW_out (mkCanStrongF hk hinv hR b),
      fsPad_stagePhaseQBound hI A A₀ cl Q_dom E sc qc rcTight.fin R.finish bPrim ansG_out Q_fin snap (BitCodec.encode b) (.cons s (.cons b .nil)) id hXFSum (hXF_le xIn k s b hk hR) hClampF le_rfl (35 * R.finish.cost + xF) tFinTight le_rfl le_rfl (hFitsF xIn k s b hk hR) (mkFinDS hk hinv b) hPA₀ hAcl (hQOutF xIn k s b hk hR) hXQ1536 hQSmall.2.2 hQLeft.2.2 hQF⟩

private theorem hQSpec_cast {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} {Q : PhaseQSpec} {x : ℕ} {p₁ p₂ : I.Tag → Prop} {w₁ w₂ v₁ v₂ : I.Tag → ℕ}
    (hp : p₁ = p₂) (hw : w₁ = w₂) (hv : v₁ = v₂)
    (h : Q.bPrimWords = 512 ∧ (x / 1536 ≤ Q.wPrimExtra ∨ QueriesIn p₁ c) ∧ c.queries w₁ (fun _ => 0) ≤ Q.qPrim ∧ c.queries v₁ (fun _ => 0) ≤ Q.qGame) :
    Q.bPrimWords = 512 ∧ (x / 1536 ≤ Q.wPrimExtra ∨ QueriesIn p₂ c) ∧ c.queries w₂ (fun _ => 0) ≤ Q.qPrim ∧ c.queries v₂ (fun _ => 0) ≤ Q.qGame := by
  subst hp hw hv; exact h

theorem dynFsPubRed_phases_closed {ℓ w n q C_max B : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (encT : Pt → PublicKey)
    (hB : Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q ≤ B)
    (hWH : Fits w (Hmax (fsHB ℓ n) (fsPubTightDelta ℓ n q C_max) (fsQ q) + fsPubTightTS ℓ n q))
    (hBank : B ≤ bankSz w) (hcapPub : ∀ g₀, Fits w (fsPubAnsCap ℓ q g₀)) :
    let hw0 := pos_of_ramWordWindow hWin; let hI := fsaeadPubWireSurjR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let _ := padPairCodec ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let I_pub := fsPadIface ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0)
    let B_surj := fsPadSurj ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw0) hI
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj B_surj
    let A := fsPubPadA ℓ Pt C encT w hw0 n q; let A₀ := fsPubPadRawA ℓ Pt C encT w hw0 n q; let cl := fsPubPadClamp ℓ Pt C encT w hw0
    let cc := dynFsPubCCTight ℓ Pt w hw0 n q; let _Δ := fsPubTightDelta ℓ n q C_max; let qFuel := fsQ q
    ∀ (E : ExtCode (atomicFsOps ℓ Pt C encT)) (sc : SampCode I_pub) (qc : QueryCode I_pub)
      (R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pub (FsG Pt ℓ) (fsaeadPubCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out : (FsPubG Pt ℓ).Domain → ℕ) (n_out : ℕ) (qPredOut : (FsPubG Pt ℓ).Domain → Prop) (PostStep : (FsG Pt ℓ).Domain → List Bool → Prop),
      let EC := asmExtCodeC sc qc concreteCompMapCfmCode; let P := ShortAnsAt (wireSpec I_pub) (ansBudgetSum bPrim ansG_out ∘ e.toQ)
      let Q_dom : ∀ g : I_pub.Tag, (I_pub.dom g).denote → Prop := fun g x =>
        g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredOut (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True
      let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut
      ∀ (_hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) (ansBudgetSum bPrim ansG_out))
      (_hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) (_hansOut : ∀ g₀ x₀, ansG_out (hI.toQ g₀ x₀) ≤ fsPubAnsCap ℓ q g₀)
      (_hXQ1536 : ∀ g : I_pub.Tag, fsPadSmallTag g = true → ∀ x, 1536 * wtStageExtra (G := FsPubG Pt ℓ) w bPrim 512 (B_surj.toQ g x) ≤ qc.XQ g x)
      (_hQSmall : QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.init ∧ QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.handle ∧ QueriesIn (fun g : I_pub.Tag => fsPadSmallTag g = true) R.finish)
      (_hQLeft : QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.init ∧ QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.handle ∧ QueriesIn (fun g : I_pub.Tag => g.isLeft = true) R.finish)
      (_hcI : R.init.cost ≤ C_max) (_hcS : R.handle.cost ≤ C_max) (_hcF : R.finish.cost ≤ C_max)
      (_hLI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.init)) (_hLS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.handle)) (_hLF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.finish))
      {Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop} {Q_ok : (FsG Pt ℓ).Domain → Prop}
      (_hQok : ∀ t, Q_ok t → InOK w (fsHB ℓ n) (BitCodec.encode t) ∧ ValFitsW w (aEnc ℓ Pt) (fsPubQL ℓ Pt) (fsPubQLOfQ t) ∧ 66 * (BitCodec.encode t).length + w + 4220 ≤ fsPubTightTD ℓ n)
      (XI : Env [dynInTy .unit] → ℕ) (_hXI : CompXB A E EC R.init XI) (_hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsPubActualXI)
      (XS : Env [R.σ, (fsaeadPubCodec ℓ Pt).Q] → ℕ) (_hXS : CompXB A E EC R.handle XS) (_hXS_le : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → XS (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)) ≤ fsPubActualXS ℓ n q)
      (XF : Env [R.σ, .bool] → ℕ) (_hXF : CompXB A E EC R.finish XF) (_hXF_le : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsPubActualXF)
      (_hGenHT_I : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hGenHT_S : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hGenHT_F : GenOKCHT P w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hClampI : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hClampS : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hClampF : GenClampOKC A₀ cl w (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hCanI : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hCanS : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hCanF : GenCanonC P Q_dom qBuf w (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hRtime : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → ∀ v ∈ gsupp I_pub A (wireEval R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v.1 + 5) ≤ fsPubTightTS ℓ n q ∧ PostStep t ((fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits v.1) ∧ Reach xIn k v.2)
      (_hInitReach : ∀ xIn v, v ∈ gsupp I_pub A (wireEval R.init (.cons xIn .nil)) → Reach xIn qFuel v.2)
      (_hFitsI : ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil))
      (_hFitsS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)))
      (_hFitsF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil)))
      (_hQOutI : ∀ xIn, compQFit A Q_dom R.init (.cons xIn .nil))
      (_hQOutS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → compQFit A Q_dom R.handle (.cons s (.cons ((fsaeadPubCodec ℓ Pt).qenc t) .nil)))
      (_hQOutF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → compQFit A Q_dom R.finish (.cons s (.cons b .nil)))
      (Q_init Q_step Q_fin : PhaseQSpec)
      (_hQI : Q_init.bPrimWords = 512 ∧ (fsPubActualXI / 1536 ≤ Q_init.wPrimExtra ∨ QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.init) ∧
        R.init.queries (fun g : I_pub.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qPrim ∧ R.init.queries (fun g : I_pub.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qGame)
      (_hQS : Q_step.bPrimWords = 512 ∧ (fsPubActualXS ℓ n q / 1536 ≤ Q_step.wPrimExtra ∨ QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.handle) ∧
        R.handle.queries (fun g : I_pub.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qPrim ∧ R.handle.queries (fun g : I_pub.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qGame)
      (_hQF : Q_fin.bPrimWords = 512 ∧ (fsPubActualXF / 1536 ≤ Q_fin.wPrimExtra ∨ QueriesIn (fun g : I_pub.Tag => match g with | .inl (.inl _) => False | _ => True) R.finish) ∧
        R.finish.queries (fun g : I_pub.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qPrim ∧ R.finish.queries (fun g : I_pub.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qGame),
      let rcTight := nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF
      let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
      let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
      let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
      let T_orig := compileRedB 35 w E EC R (nativeRC E EC R (dynFsPubCC ℓ Pt w hw0 n q) (fsFB ℓ n) (fsHB ℓ n) fsDst (fsPubXMax ℓ n q) (fsPubXMax ℓ n q) (fsPubXMax ℓ n q))
      (T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧ tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
      ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop,
        ∀ xIn : (IdentityKey × IdentityKey) × Unit,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w T_orig.initP tInitTight Q_init.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv xIn qFuel snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut) T_orig.initP tInitTight (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out T_orig.initP tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)) ∧
          (∀ k snap, Inv xIn (k + 1) snap → ∀ t : (FsG Pt ℓ).Domain, Q_ok t →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w T_orig.handleP tStepTight Q_step.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap') snap (BitCodec.encode t) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut) T_orig.handleP tStepTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode t) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
          (∀ k snap, Inv xIn k snap → ∀ b : Bool,
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w T_orig.finishP tFinTight Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap (BitCodec.encode b) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + FsPubG Pt ℓ) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) n_out qPredOut) T_orig.finishP tFinTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode b) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (FsPubG Pt ℓ) w bPrim ansG_out T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b)) := by
  intro hw0 hI _ _ I_pub B_surj e A A₀ cl cc Δ qFuel E sc qc R bPrim ansG_out n_out qPredOut PostStep EC P Q_dom qBuf
    hNE hbPrim hansOut hXQ1536 hQSmall hQLeft hcI hcS hcF hLI hLS hLF Reach Q_ok hQok XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hGenHT_I hGenHT_S hGenHT_F hClampI hClampS hClampF hCanI hCanS hCanF hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF Q_init Q_step Q_fin hQI hQS hQF
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed; have hTight := fsPubTight_le ℓ n q
  have hcc := CodecCode.withTimes_eqs (dynFsPubCC ℓ Pt w hw0 n q) (fsPubTightTD ℓ n) (fsPubTightTS ℓ n q)
  have hAct : fsPubActualXI ≤ fsPubActualXS ℓ n q ∧ fsPubActualXF ≤ fsPubActualXS ℓ n q := by dsimp only [fsPubActualXI, fsPubActualXF, fsPubActualXS, fsPubXMax]; exact ⟨by omega, by omega⟩
  exact dynFs1Stage_phases_closed_core (FsPubG Pt ℓ) (fsaeadPubCodec ℓ Pt) (lawful_fsG_domain Pt ℓ hLaw) hWin C encT hI cc (dynFsPubCC ℓ Pt w hw0 n q) Δ fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF (fsPubXMax ℓ n q)
    ⟨hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2, hTight.1, hTight.2.1⟩ ⟨hTight.2.2.1, hTight.2.2.2.1, hTight.2.2.2.2⟩ hB hWH hBank A A₀ cl E sc qc R bPrim ansG_out ansG_out Q_dom qBuf qBuf PostStep
    (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).bits (fun v => 2 * (5 + (fsPubRTSer (ℓ := ℓ) (Pt := Pt) w []).time v + 5) ≤ fsPubTightTS ℓ n q)
    hNE (fun _ _ h => h) (fun _ _ _ _ _ _ => le_rfl) (fun g x y hQ hP => shortAnsAt_to_fsPubPadRawA C encT hw0 hbPrim hansOut g x y hQ.1 hP) (fun g x y hQ hy => fsPubPadClamp_mem_fsPubPadA C encT hw0 hWin.1 hcapPub g x y hQ.1 hy)
    hXQ1536 hQSmall hQLeft (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcI) hAct.1)) (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcS) le_rfl)) (Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcF) hAct.2))
    hLI hLS hLF (fun t ht => (hQok t ht).1) XI (compXBSum_of_compXB hXI) hXI_le XS (compXBSum_of_compXB hXS) hXS_le XF (compXBSum_of_compXB hXF) hXF_le
    hGenHT_I hGenHT_S hGenHT_F hClampI hClampS hClampF hCanI hCanS hCanF
    (fun xIn => let ⟨hlay, hvf, _, htD, _⟩ := dynInUnit_in_ok (ℓ := ℓ) (Pt := Pt) (n := n) hWin xIn
      dynFsPubCCTight_desOKT_rIn (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 1 (fsHB ℓ n) _ (fun _ _ ⟨hbs, hv⟩ => by subst hbs hv; exact ⟨hlay, hvf, htD⟩) (blockAt_initN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF))
    (dynFsPubCCTight_desOKT_Q (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n) _ (fun _ _ ⟨t', ht', hbs', hvR⟩ => ⟨t', hvR, hbs', (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩) (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF))
    (dynFsPubCCTight_desOKT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n) _ (fun bs' b' hb' => ⟨hb', by rw [show bs'.length = 1 by rw [hb', encode_bool_length]]; have := hWin.2; dsimp only [fsPubTightTD, sLayPt, ndesTD, layK]; omega⟩) (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF))
    (fun HB => dynFsPubCCTight_serNatOKPT_unit (spec := wireSpec I_pub) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) (blockAt_initN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF (hGenHT_I.1 [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5))))
    (fun HB Extra => dynFsPubCCTight_serNatOKPT_R (spec := wireSpec I_pub) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := Extra) (fun _ hv => hv) (blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF (hGenHT_S.1 [0, 1] fsDst (cc.desLen (fsaeadPubCodec ℓ Pt).Q + 5))))
    (fun HB => dynFsPubCCTight_serNatOKPT_bool (spec := wireSpec I_pub) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) (blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst fsPubActualXI (fsPubActualXS ℓ n q) fsPubActualXF (hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5))))
    hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF Q_init Q_step Q_fin
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQI)
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQS)
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQF)

theorem dynFsSlot1_phases_closed {ℓ w n q C_max B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W_out : OracleSpec ιW) [BitCodec W_out.Domain] [BitCodec (Σ q' : W_out.Domain, W_out.Range q')] [OracleRangeCodec W_out]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt) (hDomOutL : LawfulBitCodec W_out.Domain)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (C : Crypto) (encT : Pt → PublicKey)
    {I_R : Iface (atomicSig ℓ Pt) (unifSpec + W_out)} (hI : WireSurj W_out I_R)
    (hB : Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q ≤ B)
    (hWH : Fits w (Hmax (fsHB ℓ n) (fsSlotTightDelta ℓ n q C_max) (fsQ q) + fsOtherTS ℓ q)) (hBank : B ≤ bankSz w) :
    let hw0 := pos_of_ramWordWindow hWin
    let _ := padDomCodec ℓ Pt C encT W_out I_R hI; let _ := padPairCodec ℓ Pt C encT W_out I_R hI
    let I_pad := fsPadIface ℓ Pt C encT W_out I_R; let B_surj := fsPadSurj ℓ Pt C encT W_out I_R hI
    let e := Computational.Proofs.WordRAM.Session.WireSurjIso.WireIso.ofSurj B_surj
    let cc := dynFsSlotCC ℓ Pt w hw0 n q; let _Δ := fsSlotTightDelta ℓ n q C_max; let qFuel := fsQ q
    ∀ (A : AnsPred I_pad) (E : ExtCode (atomicFsOps ℓ Pt C encT)) (qc : QueryCode I_pad)
      (R : CostedReduction (atomicFsOps ℓ Pt C encT) I_pad (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
      (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (ansG_out ansG_cap : W_out.Domain → ℕ)
      (n_out : ℕ) (qPredStrong qPredOut : W_out.Domain → Prop) (PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop)
      (_hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W_out) (ansBudgetSum bPrim ansG_out))
      (_hqPredImp : ∀ gq, qPredStrong gq → qPredOut gq) (_hansCap : ∀ gq, qPredStrong gq → ansG_out gq ≤ ansG_cap gq)
      (_hXQ1536 : ∀ g : I_pad.Tag, fsPadSmallTag g = true → ∀ x, 1536 * wtStageExtra (G := W_out) w bPrim 512 (B_surj.toQ g x) ≤ qc.XQ g x)
      (_hQSmall : QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.init ∧ QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.handle ∧ QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) R.finish)
      (_hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.init ∧ QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.handle ∧ QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R.finish)
      (_hcI : R.init.cost ≤ C_max) (_hcS : R.handle.cost ≤ C_max) (_hcF : R.finish.cost ≤ C_max) (sc : SampCode I_pad),
      let EC := asmExtCodeC sc qc concreteCompMapCfmCode
      ∀ (_hLI : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.init)) (_hLS : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.handle)) (_hLF : LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst (compReq E EC R.finish))
      {Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R.σ.denote → Prop} {Q_ok : (SlotG Pt ℓ).Domain → Prop}
      (_hQok : ∀ t, Q_ok t → InOK w (fsHB ℓ n) (BitCodec.encode t) ∧ ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧ 66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n)
      (XI : Env [dynInTy .unit] → ℕ) (_hXISum : CompXBSum A E EC R.init XI) (_hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q)
      (XS : Env [R.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ) (_hXSSum : CompXBSum A E EC R.handle XS) (_hXS_le : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n q)
      (XF : Env [R.σ, .bool] → ℕ) (_hXFSum : CompXBSum A E EC R.finish XF) (_hXF_le : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF)
      (_hGenHT_I : GenOKCHT (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hGenHT_S : GenOKCHT (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hGenHT_F : GenOKCHT (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_cap ∘ e.toQ)) w RAMMacros.none (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hCan_I : GenCanonC (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong) w (aEnc ℓ Pt) A 35 (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
      (_hCan_S : GenCanonC (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong) w (aEnc ℓ Pt) A 35 (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
      (_hCan_F : GenCanonC (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ))
        (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True)
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong) w (aEnc ℓ Pt) A 35 (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
      (_hPA_out : ∀ g x y, (g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True) → ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim ansG_out ∘ e.toQ) ⟨g, x⟩ y → A g x y)
      (_hRtime : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → ∀ v ∈ gsupp I_pad A (wireEval R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
        2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧ PostStep t ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1) ∧ Reach xIn k v.2)
      (_hInitReach : ∀ xIn v, v ∈ gsupp I_pad A (wireEval R.init (.cons xIn .nil)) → Reach xIn qFuel v.2)
      (_hFitsI : ∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn → compFitsW w (aEnc ℓ Pt) A R.init (.cons xIn .nil))
      (_hFitsS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → compFitsW w (aEnc ℓ Pt) A R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hFitsF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b .nil)))
      (_hQOutI : ∀ xIn, compQFit A (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True) R.init (.cons xIn .nil))
      (_hQOutS : ∀ xIn k t s, k < qFuel → Q_ok t → Reach xIn (k + 1) s → compQFit A (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True) R.handle (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hQOutF : ∀ xIn k s b, k ≤ qFuel → Reach xIn k s → compQFit A (fun g x => g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True) R.finish (.cons s (.cons b .nil)))
      (Q_init Q_step Q_fin : PhaseQSpec)
      (_hQI : Q_init.bPrimWords = 512 ∧ (fsSlotActualXI q / 1536 ≤ Q_init.wPrimExtra ∨ QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.init) ∧
        R.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qPrim ∧ R.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_init.qGame)
      (_hQS : Q_step.bPrimWords = 512 ∧ (fsSlotActualXS ℓ n q / 1536 ≤ Q_step.wPrimExtra ∨ QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.handle) ∧
        R.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qPrim ∧ R.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_step.qGame)
      (_hQF : Q_fin.bPrimWords = 512 ∧ (fsSlotActualXF / 1536 ≤ Q_fin.wPrimExtra ∨ QueriesIn (fun g : I_pad.Tag => match g with | .inl (.inl _) => False | _ => True) R.finish) ∧
        R.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qPrim ∧ R.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ Q_fin.qGame),
      let rcTight := nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF
      let tInitTight := rcTight.init.tPre + (35 * R.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
      let tStepTight := rcTight.step.tPre + (35 * R.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
      let tFinTight := rcTight.fin.tPre + (35 * R.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
      let T_orig := compileRedB 35 w E EC R (nativeRC E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q) (fsOtherXMax ℓ n q))
      (T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧ tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
      ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot numRegs → Prop,
        ∀ xIn : (IdentityKey × IdentityKey) × Unit,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.initP tInitTight Q_init.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ snap₀ => Inv xIn qFuel snap₀) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut) T_orig.initP tInitTight (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty numRegs) (BitCodec.encode xIn) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.initP tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode xIn)) ∧
          (∀ k snap, Inv xIn (k + 1) snap → ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.handleP tStepTight Q_step.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap') snap (BitCodec.encode t) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut) T_orig.handleP tStepTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode t) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
          (∀ k snap, Inv xIn k snap → ∀ b : Bool,
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W_out) w T_orig.finishP tFinTight Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap (BitCodec.encode b) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W_out) w (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut) T_orig.finishP tFinTight (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode b) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W_out w bPrim ansG_out T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b)) := by
  intro hw0 _ _ I_pad B_surj e cc Δ qFuel A E qc R bPrim ansG_out ansG_cap n_out qPredStrong qPredOut PostStep
    hNE hqPredImp hansCap hXQ1536 hQSmall hQLeft hcI hcS hcF sc EC hLI hLS hLF Reach Q_ok hQok XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
    hGenHT_I hGenHT_S hGenHT_F hCan_I hCan_S hCan_F hPA_out hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF Q_init Q_step Q_fin hQI hQS hQF
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed; have hAct := fsSlotActual_le ℓ n q
  have hActXS : fsSlotActualXI q ≤ fsSlotActualXS ℓ n q ∧ fsSlotActualXF ≤ fsSlotActualXS ℓ n q := by dsimp only [fsSlotActualXI, fsSlotActualXF, fsSlotActualXS]; exact ⟨by omega, by omega⟩
  let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := fun g x =>
    g.isLeft = true ∧ match g, x with | .inl (.inr (.inr g₀)), x₀ => qPredStrong (hI.toQ g₀ x₀) ∧ (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ n_out | _, _ => True
  exact dynFs1Stage_phases_closed_core W_out (slotOtccaCodec ℓ Pt) (lawful_slotG_domain Pt ℓ hLaw) hWin C encT hI cc cc Δ (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF (fsOtherXMax ℓ n q)
    ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl⟩ hAct hB hWH hBank A A (fun _ _ a => a) E sc qc R bPrim ansG_out ansG_cap Q_dom
    (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredStrong) (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) W_out n_out qPredOut) PostStep
    (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (fun v => 2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q) hNE
    (fun _ qbs hq => by rcases qbs with _ | ⟨hd, tl⟩; exact ⟨hq.1, let ⟨gq, hp, he⟩ := hq.2; ⟨gq, hqPredImp gq hp, he⟩⟩; cases hd; exact hq; exact ⟨hq.1, let ⟨gq, hp, he⟩ := hq.2; ⟨gq, hqPredImp gq hp, he⟩⟩)
    (fun _ qbs qw rest hqb hdec => by
      rcases qbs with _ | ⟨hd, tl⟩; obtain ⟨_, _, _, he⟩ := hqb; cases he
      cases hd
      · change (BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl).map (fun p => (Sum.inl p.1, p.2)) = some (qw, rest) at hdec
        rcases hdtl : BitCodec.decode (α := (sessPrimSpec ℓ Pt).Domain) tl with _ | ⟨pq, r'⟩
        · simp [hdtl] at hdec
        · simp only [hdtl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec; rcases hdec with ⟨rfl, rfl⟩; exact le_rfl
      · obtain ⟨_, gq', hgp, he⟩ := hqb; injection he with _ htl; subst htl
        change (BitCodec.decode (α := W_out.Domain) (BitCodec.encode gq')).map (fun p => (Sum.inr p.1, p.2)) = some (qw, rest) at hdec
        have hdW := hDomOutL gq' []; simp only [List.append_nil] at hdW; rw [hdW] at hdec
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec; rw [← hdec.1]; exact hansCap gq' hgp)
    (fun g' x a hQ hsa => hPA_out g' x a ⟨hQ.1, by rcases g' with ((_ | ⟨_, hs⟩ | _) | _); exact trivial; exact nomatch hs; exact hQ.2; exact trivial⟩ hsa)
    (fun _ _ _ _ ha => ha) hXQ1536 hQSmall hQLeft
    ((Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcI) hActXS.1)).trans (Nat.le_add_right _ 2))
    ((Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcS) le_rfl)).trans (Nat.le_add_right _ 2))
    ((Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_left 35 hcF) hActXS.2)).trans (Nat.le_add_right _ 2))
    hLI hLS hLF (fun t ht => (hQok t ht).1) XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le hGenHT_I hGenHT_S hGenHT_F
    (genClampOKC_of_genOKC_id hGenHT_I.toGenOKC) (genClampOKC_of_genOKC_id hGenHT_S.toGenOKC) (genClampOKC_of_genOKC_id hGenHT_F.toGenOKC) hCan_I hCan_S hCan_F
    (fun xIn => let ⟨hlay, hvf, _, _, htD⟩ := dynInUnit_in_ok (ℓ := ℓ) (Pt := Pt) (n := n) hWin xIn
      dynFsSlotCC_desOKT_rIn (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 1 (fsHB ℓ n) _ (fun _ _ ⟨hbs, hv⟩ => by subst hbs hv; exact ⟨hlay, hvf, htD⟩) (blockAt_initN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF))
    (fsSlotCC_desOKT_Q_flat (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n) _ (fun _ _ ⟨t', ht', hbs', hvR⟩ => ⟨t', hvR, hbs', hvR ▸ (hQok t' ht').2.1, hbs' ▸ (hQok t' ht').2.2⟩) (blockAt_stepN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF))
    (fsSlotCC_desOKT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0 hPtEq RAMMacros.none _ 0 (fsHB ℓ n) _ (fun bs' b' hb' => ⟨hb', by rw [show bs'.length = 1 by rw [hb', encode_bool_length]]; have := hWin.2; dsimp only [fsOtherTD, sLayPt, ndesTD, layK]; omega⟩) (blockAt_finN_des w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF))
    (fun HB => fsSlotCC_serNatOKPT_unit (spec := wireSpec I_pad) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) (blockAt_initN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF (hGenHT_I.1 [1] fsDst (1 + cc.desLen (dynInTy .unit) + 5))))
    (fun HB Extra => fsSlotCC_serNatOKPT_R (spec := wireSpec I_pad) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := Extra) (fun _ hv => hv) (blockAt_stepN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF (hGenHT_S.1 [0, 1] fsDst (cc.desLen (slotOtccaCodec ℓ Pt).Q + 5))))
    (fun HB => fsSlotCC_serNatOKPT_bool (spec := wireSpec I_pad) (n := n) (q := q) hw0 RAMMacros.none _ _ HB (Hmax (fsHB ℓ n) Δ qFuel) (Extra := fun _ => True) (blockAt_finN_ser w E EC R cc (fsFB ℓ n) (fsHB ℓ n) fsDst (fsSlotActualXI q) (fsSlotActualXS ℓ n q) fsSlotActualXF (hGenHT_F.1 [0, 1] fsDst (cc.desLen .bool + 5))))
    hRtime hInitReach hFitsI hFitsS hFitsF hQOutI hQOutS hQOutF Q_init Q_step Q_fin
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQI)
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQS)
    (hQSpec_cast (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) (funext fun g => by rcases g with ((_ | _ | _) | _) <;> rfl) hQF)

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
