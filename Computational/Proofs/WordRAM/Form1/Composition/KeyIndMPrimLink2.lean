/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink2

/-!
# Two-Stage `KemShCr` `MPrim` Transducer Linker & `KeyIndMPrimTransducerLinksSlack` (`KeyIndMPrimLink2`, SC5)

Constructs concrete 2-stage linked native word-RAM programs `(mprimShcrProg1, mprimShcrProg2)`
over `mprimRegs R.r r_B` for `KeyIndMPrimTransducerLinksSlack.shcr_link`, proves unconditional
`GQBlock` query caps (`mkMPrimShcrNat_bounded`, `cAdvK` caps), `ramProgramBits ≤ pqxdhDescH`,
and assembles `KeyIndMPrimTransducerLinksSlack` from 1-stage `(sig_link, gdh_link)` + `ShcrMPrimExecSound`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink2

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMCfg RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  RAMTransducerMid RAMWidthOK RAMWordWindow ShortAnsAt TargetRAMWithin2 TwoStageRAMTransducer
  ansBudgetSum decodeOrDefault eqOnAnsAt evalOracleRAM evalRAMPhase natFieldBits packBits
  ramCanonQueriesWhere ramComposeD ramInstrBits ramInstrPreCost ramLinkFactor ramLoad
  ramProgramBits ramRunHaltsAt ramStep ramStepWithin ramWireMax restrictAnsAt specAnsAt
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapDhWithSign GapDhWithSignAdv
  GapSigEufCma GapSigEufCmaAdv KemShCr KemShCrAdv KeyIndAdversary KeyIndQuery KeyIndResponse
  PrimBaseSpec PrimQuery QueryBudget Setup gdhPrimQueryBudget gdhQueryBudget isPrimQuery₀
  keyIndSpec primBaseImpl primQueryBudget primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (gdhAdvOf gdhWire keyIndGame shcrAdvOf shcrWire sigAdvOf
  sigWire)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAdviceBudget
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimImpl sessPrimSpec)
open CryptoVerification.E2E.Abstract (GapDhMPrimRAMWithin GapSigMPrimRAMWithin KemShCrMPrimRAMWithin
  MPrimGA ModelPrimBundle SessPrimBundle mprimAnsBudget routeMPrimToPrimBase simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest KeyIndAdvOK
  RAMRed2ForAbstract RAMRedForAbstract ShcrIn₁Honest ShcrIn₂Honest SigDdhAnsHonest SigInHonest
  gdhChalPreds isQueryBoundP_mono_pred keyIndNIO pqChalAnsBudget restrictHonest sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (KeyIndMPrimRAMWithinWords
  KeyIndMPrimTransducerLinksSlack RAMPhaseMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink (AdvMPrimMode GQBlock GQBootOK
  GQBudget GQCapInv GQDisjRange GQInertInstr GQValidTarget InstrSys198 RWireMode WellFormedGQProg
  advMPrimDispBasePC advMPrimGQBlocks advMPrimGQBlocksAux_pairwise advMPrimGQBlocksAux_progAt
  advMPrimGQBlocksAux_range cfgQueryBudget_of_guardedBlocks compileAdvMPrim
  compileAdvMPrim_inert_outside compileAdvMPrim_instrBits_le compileAdvMPrim_length_le
  compileRPhase compileRPhase_instrBits_le compileRPhase_length_le compileRPhase_progAllowed
  contigByteTree contigByteTree_length_le contigByteTree_progAllowed contigByteTree_sum_le
  dropBit1Code dropBit1Code_length dropBit1Code_progAllowed exec_mprimConstBootCode
  gqInertInstr_of_instrAllowed gqRegOK gqRegOK_mEmbB gqRegOK_mEmbR gqRegOK_mSys
  gqValidTarget_of_disjRange guardedQueryCode guardedQueryCode_length isGQProtectedReg mCapReg
  mEmbB mEmbR mRegALen mRegAOut mRegAPtr mRegARet mRegAVal mRegAbortPtr mRegBank mRegBankSz
  mRegCarry mRegConst mRegDst mRegEnd mRegHiBit mRegMask mRegOne mRegPaused mRegQSaveL mRegRLen
  mRegROutR mRegRPtr mRegRem0 mRegRem1 mRegSrc mRegStageBI mRegStageBO mRegStageRI mRegStageRO
  mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp mRegW mRegWSub1 mRegWidth mRegZero
  mSys mSys_ne mprimConstBootCode mprimConstBootCode_length mprimRegs natFieldBits_mEmbR_le
  natFieldBits_mprimRegs_le prependBit1Code prependBit1Code_length prependBit1Code_progAllowed
  progSys198_sum_le rPhaseDispLeaves rPhaseDispLeaves_valid rPrimCoreCode rPrimCoreCode_inert_outside
  rPrimCoreCode_length rPrimCoreGQBlock rQuerySubroutineCode sumSelectedCaps)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  kemShCr_adv_le_of_mprimStage12 mprimStage1 mprimStage2)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (natFieldBits_pos_two
  ramInstrBits_ge_six streamAppendCode streamAppendCode_length unpackWords_getElem
  unpackWords_length wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt binTreeAux
  isQueryBoundP_evalRAMPhase_of_cfgBudget isQueryBoundP_mono_nat liftPred natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advDispLeaves advHaltSitesAux advQuerySitesAux clampCapCode clampCapCode_exec
  clampCapCode_length compileHaltStubs copyWordsCode copyWordsCode_length copyWordsLoop
  progAllowed_append progAllowed_cons progAllowed_nil streamAppendCode_progAllowed)

/-! ## §1. Concrete 2-Stage Linked Programs (`mprimShcrProg1`, `mprimShcrProg2`, `mkMPrimShcrNat`) -/

abbrev mRegQF          {r_R r_B : ℕ} : Fin (mprimRegs r_R r_B) := mSys 44
abbrev mRegSaveQBase   {r_R r_B : ℕ} : Fin (mprimRegs r_R r_B) := mSys 45
abbrev mRegSaveIn2Base {r_R r_B : ℕ} : Fin (mprimRegs r_R r_B) := mSys 46
abbrev mRegIn2Len      {r_R r_B : ℕ} : Fin (mprimRegs r_R r_B) := mSys 47

/-- Compile-time parameters for `(mprimShcrProg1, mprimShcrProg2)`. -/
structure MPrimShcrParams where
  w      : ℕ
  n      : ℕ
  qFuel  : ℕ
  cnt0   : ℕ
  cnt1   : ℕ
  q_prim : ℕ
  cAdvK  : ℕ

namespace MPrimShcrParams

@[expose] def bankSz (P : MPrimShcrParams) : ℕ := 2 ^ (P.w - 4)
@[expose] def bankBase (P : MPrimShcrParams) : ℕ := 4 * P.bankSz
@[expose] def stageRIn (P : MPrimShcrParams) : ℕ := 5 * P.bankSz
@[expose] def stageROut (P : MPrimShcrParams) : ℕ := 6 * P.bankSz
@[expose] def saveLowBase (P : MPrimShcrParams) : ℕ := 7 * P.bankSz
@[expose] def saveQBase (P : MPrimShcrParams) : ℕ := 7 * P.bankSz + 2 ^ 12
@[expose] def saveIn2Base (P : MPrimShcrParams) : ℕ := 7 * P.bankSz + 2 ^ 20
@[expose] def abortSlot (P : MPrimShcrParams) : ℕ := 7 * P.bankSz + 2 ^ 21
@[expose] def stageBIn (P : MPrimShcrParams) : ℕ := 7 * P.bankSz + 2 ^ 22
@[expose] def stageBOut (P : MPrimShcrParams) : ℕ := 11 * P.bankSz + 2 ^ 23
@[expose] def saveLowWords (P : MPrimShcrParams) : ℕ := wordsFor P.w ramWireMin + 2
@[expose] def cap0 (P : MPrimShcrParams) : ℕ := min P.q_prim (2 ^ P.w - 1)
@[expose] def cap1 (P : MPrimShcrParams) : ℕ := min P.cAdvK (2 ^ P.w - 1)
@[expose] def qf   (P : MPrimShcrParams) : ℕ := min P.qFuel (2 ^ P.w - 1)
@[expose] def c0   (P : MPrimShcrParams) : ℕ := min P.cnt0 (2 ^ P.w - 1)
@[expose] def c1   (P : MPrimShcrParams) : ℕ := min P.cnt1 (2 ^ P.w - 1)
@[expose] def nCap (P : MPrimShcrParams) : ℕ := min P.n (2 ^ P.w - 1)

end MPrimShcrParams

/-- `6`-instruction fixed-range zeroing gadget (`mem[dstBase .. dstBase + nWords) := 0`). -/
@[expose] def zeroFixedWordsCode {r_R r_B : ℕ} (dstBase nWords basePC : ℕ) :
    RAMProgram (mprimRegs r_R r_B) :=
  [ .const mRegDst dstBase, .const mRegEnd (dstBase + nWords),
    .branch (.eq mRegDst mRegEnd) (basePC + 6), .store mRegDst mRegZero,
    .bin .add mRegDst mRegDst mRegOne, .jump (basePC + 2) ]

@[simp] theorem zeroFixedWordsCode_length {r_R r_B : ℕ} (dstBase nWords basePC : ℕ) :
    (zeroFixedWordsCode (r_R := r_R) (r_B := r_B) dstBase nWords basePC).length = 6 := rfl

/-- `11`-instruction dynamic word copy (`wordsFor w rLen` words from `rSrc` to `rDst`). -/
@[expose] def copyDynWordsCode {r_R r_B : ℕ}
    (rSrc rLen rDst : Fin (mprimRegs r_R r_B)) (basePC : ℕ) :
    RAMProgram (mprimRegs r_R r_B) :=
  [ .copy mRegSrc rSrc, .copy mRegDst rDst, .bin .add mRegEnd rLen mRegWSub1,
    .bin .div mRegEnd mRegEnd mRegWidth, .bin .add mRegEnd mRegSrc mRegEnd,
    .branch (.eq mRegSrc mRegEnd) (basePC + 11), .load mRegW mRegSrc,
    .store mRegDst mRegW, .bin .add mRegSrc mRegSrc mRegOne,
    .bin .add mRegDst mRegDst mRegOne, .jump (basePC + 5) ]

@[simp] theorem copyDynWordsCode_length {r_R r_B : ℕ}
    (rSrc rLen rDst : Fin (mprimRegs r_R r_B)) (basePC : ℕ) :
    (copyDynWordsCode rSrc rLen rDst basePC).length = 11 := rfl

/-- `45`-instruction bit-exact response packer writing `packBits w ((true :: encode kq) ++ respBits)`. -/
@[expose] def concatRespToACode {r_R r_B : ℕ}
    (rRespPtr : Fin (mprimRegs r_R r_B)) (basePC : ℕ) :
    RAMProgram (mprimRegs r_R r_B) :=
  [ .const mRegAVal 0 ] ++
  streamAppendCode mRegSaveQBase mRegQSaveL mRegAOut mRegAVal mRegZero mRegOne mRegWidth
    mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1) ++
  streamAppendCode rRespPtr mRegRLen mRegAOut mRegAVal mRegZero mRegOne mRegWidth
    mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 23)

@[simp] theorem concatRespToACode_length {r_R r_B : ℕ}
    (rRespPtr : Fin (mprimRegs r_R r_B)) (basePC : ℕ) :
    (concatRespToACode rRespPtr basePC).length = 45 := by
  simp [concatRespToACode, streamAppendCode_length]

/-- `184`-instruction canonical `KeyIndQuery` save + 1-bit tag strip + per-kind budget check. -/
@[expose] def prepKeyIndForRCode {r_R r_B : ℕ}
    (abortPC nextPhasePC basePC : ℕ) : RAMProgram (mprimRegs r_R r_B) :=
  [ .const mRegQSaveL 0 ] ++
  streamAppendCode mRegAPtr mRegALen mRegSaveQBase mRegQSaveL mRegZero mRegOne mRegWidth
    mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp (basePC + 1) ++
  [ .bin .add mRegRPtr mRegBank mRegOne ] ++
  dropBit1Code mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24) ++
  [ .bin .sub mRegTmp mRegQSaveL mRegOne, .store mRegBank mRegTmp, .load mRegW mRegRPtr,
    .bin .and mRegTmp mRegW (mRegConst 63), .branch (.eq mRegTmp (mRegConst 23)) (basePC + 181),
    .branch (.eq mRegRem0 mRegZero) abortPC, .bin .sub mRegRem0 mRegRem0 mRegOne, .jump nextPhasePC,
    .branch (.eq mRegRem1 mRegZero) abortPC, .bin .sub mRegRem1 mRegRem1 mRegOne, .jump nextPhasePC ]

@[simp] theorem prepKeyIndForRCode_length {r_R r_B : ℕ} (abortPC nextPhasePC basePC : ℕ) :
    (prepKeyIndForRCode (r_R := r_R) (r_B := r_B) abortPC nextPhasePC basePC).length = 184 := by
  simp [prepKeyIndForRCode, streamAppendCode_length, dropBit1Code_length]

/-- `53`-instruction Stage-2 `resumeP` / `handlePostP` response clamp + pack + return jump. -/
@[expose] def deliverResp2Code {r_R r_B : ℕ} (nCap dispPC basePC : ℕ) :
    RAMProgram (mprimRegs r_R r_B) :=
  [ .copy mRegRPtr mRegROutR, .const mRegTmp nCap, .branch (.lt mRegTmp mRegRLen) (basePC + 4),
    .jump (basePC + 7), .copy mRegRPtr mRegStageRO, .store mRegStageRO mRegZero,
    .const mRegRLen 2 ] ++
  concatRespToACode mRegRPtr (basePC + 7) ++
  [ .jump dispPC ]

@[simp] theorem deliverResp2Code_length {r_R r_B : ℕ} (nCap dispPC basePC : ℕ) :
    (deliverResp2Code (r_R := r_R) (r_B := r_B) nCap dispPC basePC).length = 53 := by
  simp [deliverResp2Code, concatRespToACode_length]

/-- `6`-instruction self-contained abort block. -/
@[expose] def shcrAbortCode {r_R r_B : ℕ} (abortSlot : ℕ) :
    RAMProgram (mprimRegs r_R r_B) :=
  [ .const mRegPaused 3, .const mRegAbortPtr abortSlot, .const mRegTmp 0,
    .store mRegAbortPtr mRegTmp, .const mRegTmp 1, .halt mRegAbortPtr mRegTmp ]

@[simp] theorem shcrAbortCode_length {r_R r_B : ℕ} (abortSlot : ℕ) :
    (shcrAbortCode (r_R := r_R) (r_B := r_B) abortSlot).length = 6 := rfl

/-! ### Stage-1 & Stage-2 Program Layouts (`mprimShcrProg1`, `mprimShcrProg2`) -/

/-- Pure length of `compileRPhase` depending only on `p_R`. -/
@[expose] def rPhaseCompiledLen {r_R r_B : ℕ} (p_R : RAMProgram r_R) : ℕ :=
  (compileRPhase (r_B := r_B) 0 0 0 0 0 p_R).length

theorem compileRPhase_length_indep {r_R r_B : ℕ}
    (phaseBasePC exitPC rQuerySubPC abortPC qIdxBase : ℕ) (p_R : RAMProgram r_R) :
    (compileRPhase (r_B := r_B) phaseBasePC exitPC rQuerySubPC abortPC qIdxBase p_R).length =
      rPhaseCompiledLen (r_B := r_B) p_R := by
  dsimp only [rPhaseCompiledLen, compileRPhase]
  simp only [List.length_append, KeyIndMPrimLink.compileRBodyAux_length,
    KeyIndMPrimLink.compileRLSStubsAux_length, KeyIndMPrimLink.compileRHaltStubsAux_length,
    KeyIndMPrimLink.compileRQueryStubsAux_length]

theorem contigByteTree_length_indep {r_R r_B : ℕ} :
    ∀ (d fuel byteOff ab₁ bp₁ ab₂ bp₂ : ℕ)
      (l₁ l₂ : List (Fin (mprimRegs r_R r_B) × ℕ)),
      l₁.length = l₂.length →
      (contigByteTree ab₁ d fuel byteOff bp₁ l₁).length =
        (contigByteTree ab₂ d fuel byteOff bp₂ l₂).length
  | 0, _, _, _, _, _, _, [], [] => fun _ => by simp [contigByteTree]
  | 0, _, _, _, _, _, _, (_, _) :: _, (_, _) :: _ => fun _ => by simp [contigByteTree]
  | 0, _, _, _, _, _, _, [], _ :: _ => fun h => by simp at h
  | 0, _, _, _, _, _, _, _ :: _, [] => fun h => by simp at h
  | d + 1, 0, _, ab₁, bp₁, ab₂, bp₂, l₁, l₂ => fun h => by
      simp only [contigByteTree]; exact contigByteTree_length_indep d 8 0 ab₁ bp₁ ab₂ bp₂ l₁ l₂ h
  | d + 1, fuel + 1, byteOff, ab₁, bp₁, ab₂, bp₂, l₁, l₂ => fun h => by
      rw [contigByteTree, contigByteTree]; dsimp only; rw [h]
      split_ifs with hcnt hMid hD4
      · exact contigByteTree_length_indep d 8 0 ab₁ bp₁ ab₂ bp₂ l₁ l₂ h
      · let mid := (((l₂.length + 256 ^ d - 1) / 256 ^ d) / 2) * 256 ^ d
        have hR := contigByteTree_length_indep (d + 1) fuel
          (byteOff + ((l₂.length + 256 ^ d - 1) / 256 ^ d) / 2) ab₁ (bp₁ + 1) ab₂ (bp₂ + 1)
          (l₁.drop mid) (l₂.drop mid) (by simp [h])
        have hL := contigByteTree_length_indep (d + 1) fuel byteOff
          ab₁ (bp₁ + 1 + (contigByteTree ab₁ (d + 1) fuel (byteOff + ((l₂.length + 256 ^ d - 1) / 256 ^ d) / 2) (bp₁ + 1) (l₁.drop mid)).length)
          ab₂ (bp₂ + 1 + (contigByteTree ab₂ (d + 1) fuel (byteOff + ((l₂.length + 256 ^ d - 1) / 256 ^ d) / 2) (bp₂ + 1) (l₂.drop mid)).length)
          (l₁.take mid) (l₂.take mid) (by simp [h])
        simp only [List.length_append, List.length_singleton]; rw [hL, hR]
      · rfl
      · rfl

@[expose] def boot1DonePC : ℕ := 274
@[expose] def initPhase1PC : ℕ := 293
@[expose] def postInit1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  initPhase1PC + rPhaseCompiledLen (r_B := r_B) R.initP
@[expose] def qHandler1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postInit1PC (r_B := r_B) R + 1
@[expose] def prePhase1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  qHandler1PC (r_B := r_B) R + 192
@[expose] def postPre1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  prePhase1PC (r_B := r_B) R + rPhaseCompiledLen (r_B := r_B) R.handlePreP
@[expose] def hHandler1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postPre1PC (r_B := r_B) R + 366
@[expose] def cdPhase1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  hHandler1PC (r_B := r_B) R + 5
@[expose] def postCD1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  cdPhase1PC (r_B := r_B) R + rPhaseCompiledLen (r_B := r_B) R.chDoneP
@[expose] def rQuerySub1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postCD1PC (r_B := r_B) R + 1

@[expose] def rLeaves1 (R : TwoStageRAMTransducer) {r_B : ℕ} :
    List (Fin (mprimRegs R.r r_B) × ℕ) :=
  rPhaseDispLeaves initPhase1PC R.initP ++
  rPhaseDispLeaves (prePhase1PC (r_B := r_B) R) R.handlePreP ++
  rPhaseDispLeaves (cdPhase1PC (r_B := r_B) R) R.chDoneP

@[expose] def rSub1TreeLen (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  (contigByteTree 0 4 7 0 0 (rLeaves1 (r_B := r_B) R)).length

@[expose] def abort1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  rQuerySub1PC (r_B := r_B) R + 305 + rSub1TreeLen (r_B := r_B) R

@[expose] def advBase1PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  abort1PC (r_B := r_B) R + 6

/-- Stage-1 boot prefix (`274` instructions). -/
@[expose] def segBoot1 {r_R r_B : ℕ} (P : MPrimShcrParams) : RAMProgram (mprimRegs r_R r_B) :=
  [ .const (mCapReg 0) P.cap0, .const (mCapReg 1) P.cap1, .const (mCapReg 2) 0,
    .const (mCapReg 3) 0, .const mRegRem0 P.c0, .const mRegRem1 P.c1 ] ++
  mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut

@[simp] theorem segBoot1_length {r_R r_B : ℕ} (P : MPrimShcrParams) :
    (segBoot1 (r_R := r_R) (r_B := r_B) P).length = boot1DonePC := by
  simp [segBoot1, boot1DonePC, mprimConstBootCode_length]

/-- Stage-1 pre-`initP` setup (`19` instructions at `274..293`). -/
@[expose] def segPreInit1 {r_R r_B : ℕ} (P : MPrimShcrParams) : RAMProgram (mprimRegs r_R r_B) :=
  [ .const mRegQF P.qf, .const mRegSaveQBase P.saveQBase,
    .const mRegSaveIn2Base P.saveIn2Base, .const mRegPaused 0 ] ++
  copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.bankBase P.saveLowWords 278 ++
  zeroFixedWordsCode 0 P.saveLowWords 287

@[simp] theorem segPreInit1_length {r_R r_B : ℕ} (P : MPrimShcrParams) :
    (segPreInit1 (r_R := r_R) (r_B := r_B) P).length = 19 := by
  simp [segPreInit1, copyWordsCode_length, zeroFixedWordsCode_length]

/-- Stage-1 `KeyIndQuery` handler (`192` instructions at `qHandler1PC`). -/
@[expose] def segQHandler1 (R : TwoStageRAMTransducer) {r_B : ℕ} :
    RAMProgram (mprimRegs R.r r_B) :=
  let base := qHandler1PC (r_B := r_B) R
  [ .branch (.eq mRegQF mRegZero) (base + 3), .bin .sub mRegQF mRegQF mRegOne,
    .jump (base + 8), .const mRegPaused 0, .store mRegBank mRegOne,
    .bin .add mRegTmp mRegBank mRegOne, .store mRegTmp mRegZero,
    .jump (cdPhase1PC (r_B := r_B) R) ] ++
  prepKeyIndForRCode (abort1PC (r_B := r_B) R) (prePhase1PC (r_B := r_B) R) (base + 8)

@[simp] theorem segQHandler1_length (R : TwoStageRAMTransducer) {r_B : ℕ} :
    (segQHandler1 (r_B := r_B) R).length = 192 := by
  simp [segQHandler1, prepKeyIndForRCode_length]

/-- Stage-1 post-`handlePreP` pause/continue handler (`366` instructions at `postPre1PC`). -/
@[expose] def segPostPre1 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) : RAMProgram (mprimRegs R.r r_B) :=
  let base := postPre1PC (r_B := r_B) R
  let ab := abort1PC (r_B := r_B) R
  let disp := advMPrimDispBasePC .shifted (advBase1PC (r_B := r_B) R) p_B
  [ .branch (.eq mRegRLen mRegZero) ab, .load mRegW mRegROutR,
    .bin .and mRegTmp mRegW mRegOne, .branch (.eq mRegTmp mRegZero) (base + 165),
    .const mRegPaused 2 ] ++
  copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.saveLowBase P.saveLowWords (base + 5) ++
  dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 14) ++
  [ .bin .sub mRegRLen mRegRLen mRegOne, .halt mRegStageRO mRegRLen ] ++
  dropBit1Code mRegROutR mRegRLen mRegStageRO (base + 165) ++
  [ .bin .sub mRegRLen mRegRLen mRegOne, .const mRegTmp P.nCap,
    .branch (.lt mRegTmp mRegRLen) (base + 318), .jump (base + 320),
    .store mRegStageRO mRegZero, .const mRegRLen 2 ] ++
  concatRespToACode mRegStageRO (base + 320) ++
  [ .jump disp ]

@[simp] theorem segPostPre1_length (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) :
    (segPostPre1 P R p_B).length = 366 := by
  simp [segPostPre1, copyWordsCode_length, dropBit1Code_length, concatRespToACode_length]

/-- Stage-1 `p_B` halt handler (`5` instructions at `hHandler1PC`). -/
@[expose] def segHHandler1 {r_R r_B : ℕ} : RAMProgram (mprimRegs r_R r_B) :=
  [ .load mRegW mRegAPtr, .bin .and mRegPaused mRegW mRegOne,
    .store mRegBank mRegOne, .bin .add mRegTmp mRegBank mRegOne, .store mRegTmp mRegPaused ]

@[simp] theorem segHHandler1_length {r_R r_B : ℕ} :
    (segHHandler1 (r_R := r_R) (r_B := r_B)).length = 5 := rfl

/-- Complete Stage-1 linked native word-RAM program over `MPrimGA ℓ Pt`. -/
@[expose] def mprimShcrProg1 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) : RAMProgram (mprimRegs R.r r_B) :=
  let ab := abort1PC (r_B := r_B) R
  let sub := rQuerySub1PC (r_B := r_B) R
  let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length
  let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePreP).length
  segBoot1 P ++ segPreInit1 P ++
  compileRPhase initPhase1PC (postInit1PC (r_B := r_B) R) sub ab 0 R.initP ++
  [ .jump (advBase1PC (r_B := r_B) R) ] ++ segQHandler1 R ++
  compileRPhase (prePhase1PC (r_B := r_B) R) (postPre1PC (r_B := r_B) R) sub ab qi1 R.handlePreP ++
  segPostPre1 P R p_B ++ segHHandler1 ++
  compileRPhase (cdPhase1PC (r_B := r_B) R) (postCD1PC (r_B := r_B) R) sub ab qi2 R.chDoneP ++
  [ .halt mRegROutR mRegRLen ] ++
  rQuerySubroutineCode .primOnly ab sub (rLeaves1 (r_B := r_B) R) ++
  shcrAbortCode P.abortSlot ++
  compileAdvMPrim .shifted (advBase1PC (r_B := r_B) R) (qHandler1PC (r_B := r_B) R)
    (hHandler1PC (r_B := r_B) R) ab p_B

@[expose] def boot2DonePC : ℕ := 276
@[expose] def resPhase2PC : ℕ := 315
@[expose] def postRes2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  resPhase2PC + rPhaseCompiledLen (r_B := r_B) R.resumeP
@[expose] def qHandler2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postRes2PC (r_B := r_B) R + 53
@[expose] def postPhase2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  qHandler2PC (r_B := r_B) R + 189
@[expose] def postPost2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postPhase2PC (r_B := r_B) R + rPhaseCompiledLen (r_B := r_B) R.handlePostP
@[expose] def hHandler2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postPost2PC (r_B := r_B) R + 53
@[expose] def finPrep2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  hHandler2PC (r_B := r_B) R + 2
@[expose] def finPhase2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  finPrep2PC (r_B := r_B) R + 300
@[expose] def postFin2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  finPhase2PC (r_B := r_B) R + rPhaseCompiledLen (r_B := r_B) R.finishP
@[expose] def rQuerySub2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  postFin2PC (r_B := r_B) R + 1

@[expose] def rLeaves2 (R : TwoStageRAMTransducer) {r_B : ℕ} :
    List (Fin (mprimRegs R.r r_B) × ℕ) :=
  rPhaseDispLeaves resPhase2PC R.resumeP ++
  rPhaseDispLeaves (postPhase2PC (r_B := r_B) R) R.handlePostP ++
  rPhaseDispLeaves (finPhase2PC (r_B := r_B) R) R.finishP

@[expose] def rSub2TreeLen (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  (contigByteTree 0 4 7 0 0 (rLeaves2 (r_B := r_B) R)).length

@[expose] def abort2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  rQuerySub2PC (r_B := r_B) R + 305 + rSub2TreeLen (r_B := r_B) R

@[expose] def advBase2PC (R : TwoStageRAMTransducer) {r_B : ℕ} : ℕ :=
  abort2PC (r_B := r_B) R + 6

/-- Stage-2 clamping boot prefix (`276` instructions). -/
@[expose] def segBoot2 {r_R r_B : ℕ} (P : MPrimShcrParams) : RAMProgram (mprimRegs r_R r_B) :=
  clampCapCode (mCapReg 0) mRegTmp P.cap0 0 ++
  clampCapCode (mCapReg 1) mRegTmp P.cap1 3 ++
  [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ] ++
  mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut

@[simp] theorem segBoot2_length {r_R r_B : ℕ} (P : MPrimShcrParams) :
    (segBoot2 (r_R := r_R) (r_B := r_B) P).length = boot2DonePC := by
  simp [segBoot2, boot2DonePC, clampCapCode_length, mprimConstBootCode_length]

/-- Stage-2 entry & input-window restoration (`39` instructions at `276..315`). -/
@[expose] def segEntry2 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ} :
    RAMProgram (mprimRegs R.r r_B) :=
  [ .branch (.eq mRegPaused (mRegConst 3)) (abort2PC (r_B := r_B) R),
    .load mRegIn2Len mRegZero, .const mRegSaveIn2Base P.saveIn2Base,
    .const mRegSaveQBase P.saveQBase, .const mRegQF P.qf ] ++
  copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 1 P.saveIn2Base P.saveLowWords 281 ++
  [ .branch (.eq mRegPaused (mRegConst 2)) 292, .jump (finPrep2PC (r_B := r_B) R),
    .store mRegBank mRegIn2Len, .bin .add mRegRPtr mRegBank mRegOne ] ++
  copyDynWordsCode mRegOne mRegIn2Len mRegRPtr 294 ++
  copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW P.saveLowBase 0 P.saveLowWords 305 ++
  [ .jump resPhase2PC ]

@[simp] theorem segEntry2_length (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ} :
    (segEntry2 (r_B := r_B) P R).length = 39 := by
  simp [segEntry2, copyWordsCode_length, copyDynWordsCode_length]

/-- Stage-2 `KeyIndQuery` handler (`189` instructions at `qHandler2PC`). -/
@[expose] def segQHandler2 (R : TwoStageRAMTransducer) {r_B : ℕ} :
    RAMProgram (mprimRegs R.r r_B) :=
  let base := qHandler2PC (r_B := r_B) R
  [ .branch (.eq mRegQF mRegZero) (base + 3), .bin .sub mRegQF mRegQF mRegOne,
    .jump (base + 5), .const mRegPaused 0, .jump (finPrep2PC (r_B := r_B) R) ] ++
  prepKeyIndForRCode (abort2PC (r_B := r_B) R) (postPhase2PC (r_B := r_B) R) (base + 5)

@[simp] theorem segQHandler2_length (R : TwoStageRAMTransducer) {r_B : ℕ} :
    (segQHandler2 (r_B := r_B) R).length = 189 := by
  simp [segQHandler2, prepKeyIndForRCode_length]

/-- Stage-2 `finishP` input builder (`300` instructions at `finPrep2PC`). -/
@[expose] def segFinPrep2 (R : TwoStageRAMTransducer) {r_B : ℕ} :
    RAMProgram (mprimRegs R.r r_B) :=
  let base := finPrep2PC (r_B := r_B) R
  [ .bin .add mRegTmp mRegIn2Len mRegOne, .store mRegBank mRegTmp,
    .bin .add mRegRPtr mRegBank mRegOne, .branch (.eq mRegPaused mRegZero) (base + 153),
    .jump (base + 5) ] ++
  prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr true (base + 5) ++
  [ .jump (base + 300) ] ++
  prependBit1Code mRegSaveIn2Base mRegIn2Len mRegRPtr false (base + 153)

@[simp] theorem segFinPrep2_length (R : TwoStageRAMTransducer) {r_B : ℕ} :
    (segFinPrep2 (r_B := r_B) R).length = 300 := by
  simp [segFinPrep2, prependBit1Code_length]

/-- Complete Stage-2 linked native word-RAM program over `MPrimGA ℓ Pt`. -/
@[expose] def mprimShcrProg2 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) : RAMProgram (mprimRegs R.r r_B) :=
  let ab := abort2PC (r_B := r_B) R
  let sub := rQuerySub2PC (r_B := r_B) R
  let disp := advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B
  let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length
  let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePostP).length
  segBoot2 P ++ segEntry2 P R ++
  compileRPhase resPhase2PC (postRes2PC (r_B := r_B) R) sub ab 0 R.resumeP ++
  deliverResp2Code P.nCap disp (postRes2PC (r_B := r_B) R) ++ segQHandler2 R ++
  compileRPhase (postPhase2PC (r_B := r_B) R) (postPost2PC (r_B := r_B) R) sub ab qi1 R.handlePostP ++
  deliverResp2Code P.nCap disp (postPost2PC (r_B := r_B) R) ++
  [ .load mRegW mRegAPtr, .bin .and mRegPaused mRegW mRegOne ] ++ segFinPrep2 R ++
  compileRPhase (finPhase2PC (r_B := r_B) R) (postFin2PC (r_B := r_B) R) sub ab qi2 R.finishP ++
  [ .halt mRegROutR mRegRLen ] ++
  rQuerySubroutineCode .primOnly ab sub (rLeaves2 (r_B := r_B) R) ++
  shcrAbortCode P.abortSlot ++
  compileAdvMPrim .shifted (advBase2PC (r_B := r_B) R) (qHandler2PC (r_B := r_B) R)
    (hHandler2PC (r_B := r_B) R) ab p_B

/-- Stage-1 `MPrimGA ℓ Pt` computation (`State := RAMSnapshot (mprimRegs R.r r_B)`). -/
@[expose] def mprimShcrChooseW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_H : ℕ) (ps : Bytes × Bytes) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) (Bytes × RAMSnapshot (mprimRegs R.r r_B)) :=
  (fun o => (decodeOrDefault ([] : Bytes) o.1, o.2)) <$>
    evalRAMPhase (spec := MPrimGA ℓ Pt) P.w RAMMacros.none (mprimShcrProg1 P R p_B) T_H
      (RAMSnapshot.empty (mprimRegs R.r r_B)) (BitCodec.encode ps)

/-- Stage-2 `MPrimGA ℓ Pt` computation resuming from `st : RAMSnapshot (mprimRegs R.r r_B)`. -/
@[expose] def mprimShcrFindW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_H : ℕ) (st : RAMSnapshot (mprimRegs R.r r_B)) (sc : Bytes × Bytes) :
    OracleComp (unifSpec + MPrimGA ℓ Pt) Bytes :=
  (fun o => decodeOrDefault ([] : Bytes) o.1) <$>
    evalRAMPhase (spec := MPrimGA ℓ Pt) P.w RAMMacros.none (mprimShcrProg2 P R p_B) T_H st
      (BitCodec.encode sc)

/-- Concrete native 2-stage `KemShCrAdv` built from `(mprimShcrProg1, mprimShcrProg2)`. -/
@[expose] def mkMPrimShcrNat (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (sP : SessPrimBundle ℓ Pt) (P : MPrimShcrParams)
    (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B) (T_H : ℕ) : KemShCrAdv where
  State := RAMSnapshot (mprimRegs R.r r_B)
  choosePk pk sk :=
    simulateQ (routeMPrimToPrimBase ℓ Pt sP) (mprimShcrChooseW ℓ Pt P R p_B T_H (pk, sk))
  findCollision st ss ct :=
    simulateQ (routeMPrimToPrimBase ℓ Pt sP) (mprimShcrFindW ℓ Pt P R p_B T_H st (ss, ct))
  q_prim := P.q_prim + P.cAdvK

/-! ## §2. Unconditional `GQBootOK`, `WellFormedGQProg`, & `CfgQueryBudget` Proofs -/

@[expose] def S_cls_sess : Fin 4 → Bool := ![false, true, false, false]
@[expose] def S_cls_all  : Fin 4 → Bool := ![true, true, false, false]

@[expose] def shcrBlocks1 (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B) :
    List (GQBlock R.r r_B) :=
  rPrimCoreGQBlock R.r r_B .primOnly (rQuerySub1PC (r_B := r_B) R) ::
    advMPrimGQBlocks (r_R := R.r) .shifted (advBase1PC (r_B := r_B) R) p_B

@[expose] def shcrBlocks2 (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B) :
    List (GQBlock R.r r_B) :=
  rPrimCoreGQBlock R.r r_B .primOnly (rQuerySub2PC (r_B := r_B) R) ::
    advMPrimGQBlocks (r_R := R.r) .shifted (advBase2PC (r_B := r_B) R) p_B

local macro "pc1_omega" : tactic => `(tactic| (
  dsimp only [advBase1PC, abort1PC, rQuerySub1PC, postCD1PC, cdPhase1PC, hHandler1PC,
    postPre1PC, prePhase1PC, qHandler1PC, postInit1PC, initPhase1PC, boot1DonePC] at *
  omega))

local macro "pc2_omega" : tactic => `(tactic| (
  dsimp only [advBase2PC, abort2PC, rQuerySub2PC, postFin2PC, finPhase2PC, finPrep2PC,
    hHandler2PC, postPost2PC, postPhase2PC, qHandler2PC, postRes2PC, resPhase2PC, boot2DonePC] at *
  omega))

private theorem rSub_length_eq {r_R r_B : ℕ} (ab sub : ℕ)
    (leaves : List (Fin (mprimRegs r_R r_B) × ℕ)) :
    (rQuerySubroutineCode .primOnly ab sub leaves).length =
      305 + (contigByteTree 0 4 7 0 0 leaves).length := by
  dsimp only [rQuerySubroutineCode]
  rw [List.length_append, rPrimCoreCode_length, contigByteTree_length_indep 4 7 0 _ _ 0 0 _ _ rfl]

private theorem progAt_of_eq {r : ℕ} {p q : RAMProgram r} (h : p = q) : ProgAt p 0 q :=
  fun i hi => by rw [Nat.zero_add, h]; exact List.getElem?_eq_getElem hi

private theorem progAt_split_at {r : ℕ} {p a b : RAMProgram r} {off mid : ℕ}
    (h : ProgAt p off (a ++ b)) (hmid : off + a.length = mid) :
    ProgAt p off a ∧ ProgAt p mid b := by
  obtain ⟨h1, h2⟩ := ProgAt.split_append h; rw [hmid] at h2; exact ⟨h1, h2⟩

/-- Segment-splitting helper extracting `ProgAt` for every segment of `mprimShcrProg1`. -/
theorem mprimShcrProg1_segments (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) :
    let p := mprimShcrProg1 P R p_B
    let ab := abort1PC (r_B := r_B) R
    let sub := rQuerySub1PC (r_B := r_B) R
    let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length
    let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePreP).length
    ProgAt p 0 (segBoot1 P) ∧
    ProgAt p boot1DonePC (segPreInit1 P) ∧
    ProgAt p initPhase1PC (compileRPhase initPhase1PC (postInit1PC (r_B := r_B) R) sub ab 0 R.initP) ∧
    ProgAt p (postInit1PC (r_B := r_B) R) [ .jump (advBase1PC (r_B := r_B) R) ] ∧
    ProgAt p (qHandler1PC (r_B := r_B) R) (segQHandler1 R) ∧
    ProgAt p (prePhase1PC (r_B := r_B) R)
      (compileRPhase (prePhase1PC (r_B := r_B) R) (postPre1PC (r_B := r_B) R) sub ab qi1 R.handlePreP) ∧
    ProgAt p (postPre1PC (r_B := r_B) R) (segPostPre1 P R p_B) ∧
    ProgAt p (hHandler1PC (r_B := r_B) R) segHHandler1 ∧
    ProgAt p (cdPhase1PC (r_B := r_B) R)
      (compileRPhase (cdPhase1PC (r_B := r_B) R) (postCD1PC (r_B := r_B) R) sub ab qi2 R.chDoneP) ∧
    ProgAt p (postCD1PC (r_B := r_B) R) [ .halt mRegROutR mRegRLen ] ∧
    ProgAt p sub (rQuerySubroutineCode .primOnly ab sub (rLeaves1 (r_B := r_B) R)) ∧
    ProgAt p ab (shcrAbortCode P.abortSlot) ∧
    ProgAt p (advBase1PC (r_B := r_B) R)
      (compileAdvMPrim .shifted (advBase1PC (r_B := r_B) R) (qHandler1PC (r_B := r_B) R)
        (hHandler1PC (r_B := r_B) R) ab p_B) ∧
    p.length = advBase1PC (r_B := r_B) R +
      (compileAdvMPrim (r_R := R.r) .shifted (advBase1PC (r_B := r_B) R)
        (qHandler1PC (r_B := r_B) R) (hHandler1PC (r_B := r_B) R) ab p_B).length := by
  let p := mprimShcrProg1 P R p_B
  let ab := abort1PC (r_B := r_B) R; let sub := rQuerySub1PC (r_B := r_B) R
  let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length
  let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePreP).length
  have hLI := compileRPhase_length_indep (r_B := r_B) initPhase1PC (postInit1PC (r_B := r_B) R) sub ab 0 R.initP
  have hLP := compileRPhase_length_indep (r_B := r_B) (prePhase1PC (r_B := r_B) R) (postPre1PC (r_B := r_B) R) sub ab qi1 R.handlePreP
  have hLC := compileRPhase_length_indep (r_B := r_B) (cdPhase1PC (r_B := r_B) R) (postCD1PC (r_B := r_B) R) sub ab qi2 R.chDoneP
  have hLSub : (rQuerySubroutineCode .primOnly ab sub (rLeaves1 (r_B := r_B) R)).length =
      305 + rSub1TreeLen (r_B := r_B) R := rSub_length_eq ab sub _
  have h0 : ProgAt p 0 (mprimShcrProg1 P R p_B) := progAt_of_eq rfl
  dsimp only [mprimShcrProg1] at h0; simp only [List.append_assoc] at h0
  obtain ⟨hBoot, r1⟩ := progAt_split_at (mid := boot1DonePC) h0 (by rw [segBoot1_length, Nat.zero_add])
  obtain ⟨hPreI, r2⟩ := progAt_split_at (mid := initPhase1PC) r1 (by rw [segPreInit1_length]; rfl)
  obtain ⟨hInit, r3⟩ := progAt_split_at (mid := postInit1PC (r_B := r_B) R) r2 (by rw [hLI]; rfl)
  obtain ⟨hPI,   r4⟩ := progAt_split_at (mid := qHandler1PC (r_B := r_B) R) r3 (by rw [List.length_singleton]; rfl)
  obtain ⟨hQH,   r5⟩ := progAt_split_at (mid := prePhase1PC (r_B := r_B) R) r4 (by rw [segQHandler1_length]; rfl)
  obtain ⟨hPre,  r6⟩ := progAt_split_at (mid := postPre1PC (r_B := r_B) R) r5 (by rw [hLP]; rfl)
  obtain ⟨hPP,   r7⟩ := progAt_split_at (mid := hHandler1PC (r_B := r_B) R) r6 (by rw [segPostPre1_length]; rfl)
  obtain ⟨hHH,   r8⟩ := progAt_split_at (mid := cdPhase1PC (r_B := r_B) R) r7 (by rw [segHHandler1_length]; rfl)
  obtain ⟨hCD,   r9⟩ := progAt_split_at (mid := postCD1PC (r_B := r_B) R) r8 (by rw [hLC]; rfl)
  obtain ⟨hPCD, r10⟩ := progAt_split_at (mid := rQuerySub1PC (r_B := r_B) R) r9 (by rw [List.length_singleton]; rfl)
  obtain ⟨hSub, r11⟩ := progAt_split_at (mid := abort1PC (r_B := r_B) R) r10 (by rw [hLSub]; pc1_omega)
  obtain ⟨hAb, hAdv⟩ := progAt_split_at (mid := advBase1PC (r_B := r_B) R) r11 (by rw [shcrAbortCode_length]; rfl)
  refine ⟨hBoot, hPreI, hInit, hPI, hQH, hPre, hPP, hHH, hCD, hPCD, hSub, hAb, hAdv, ?_⟩
  dsimp only [p, mprimShcrProg1, ab, sub, qi1, qi2] at hLI hLP hLC hLSub ⊢
  simp only [List.length_append, segBoot1_length, segPreInit1_length, hLI, List.length_singleton,
    segQHandler1_length, hLP, segPostPre1_length, segHHandler1_length, hLC, hLSub, shcrAbortCode_length]
  pc1_omega

/-- Segment-splitting helper extracting `ProgAt` for every segment of `mprimShcrProg2`. -/
theorem mprimShcrProg2_segments (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) :
    let p := mprimShcrProg2 P R p_B
    let ab := abort2PC (r_B := r_B) R
    let sub := rQuerySub2PC (r_B := r_B) R
    let disp := advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B
    let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length
    let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePostP).length
    ProgAt p 0 (segBoot2 P) ∧
    ProgAt p boot2DonePC (segEntry2 P R) ∧
    ProgAt p resPhase2PC (compileRPhase resPhase2PC (postRes2PC (r_B := r_B) R) sub ab 0 R.resumeP) ∧
    ProgAt p (postRes2PC (r_B := r_B) R) (deliverResp2Code P.nCap disp (postRes2PC (r_B := r_B) R)) ∧
    ProgAt p (qHandler2PC (r_B := r_B) R) (segQHandler2 R) ∧
    ProgAt p (postPhase2PC (r_B := r_B) R)
      (compileRPhase (postPhase2PC (r_B := r_B) R) (postPost2PC (r_B := r_B) R) sub ab qi1 R.handlePostP) ∧
    ProgAt p (postPost2PC (r_B := r_B) R) (deliverResp2Code P.nCap disp (postPost2PC (r_B := r_B) R)) ∧
    ProgAt p (hHandler2PC (r_B := r_B) R) [ .load mRegW mRegAPtr, .bin .and mRegPaused mRegW mRegOne ] ∧
    ProgAt p (finPrep2PC (r_B := r_B) R) (segFinPrep2 R) ∧
    ProgAt p (finPhase2PC (r_B := r_B) R)
      (compileRPhase (finPhase2PC (r_B := r_B) R) (postFin2PC (r_B := r_B) R) sub ab qi2 R.finishP) ∧
    ProgAt p (postFin2PC (r_B := r_B) R) [ .halt mRegROutR mRegRLen ] ∧
    ProgAt p sub (rQuerySubroutineCode .primOnly ab sub (rLeaves2 (r_B := r_B) R)) ∧
    ProgAt p ab (shcrAbortCode P.abortSlot) ∧
    ProgAt p (advBase2PC (r_B := r_B) R)
      (compileAdvMPrim .shifted (advBase2PC (r_B := r_B) R) (qHandler2PC (r_B := r_B) R)
        (hHandler2PC (r_B := r_B) R) ab p_B) ∧
    p.length = advBase2PC (r_B := r_B) R +
      (compileAdvMPrim (r_R := R.r) .shifted (advBase2PC (r_B := r_B) R)
        (qHandler2PC (r_B := r_B) R) (hHandler2PC (r_B := r_B) R) ab p_B).length := by
  let p := mprimShcrProg2 P R p_B
  let ab := abort2PC (r_B := r_B) R; let sub := rQuerySub2PC (r_B := r_B) R
  let disp := advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B
  let qi1 := (KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length
  let qi2 := qi1 + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePostP).length
  have hLR := compileRPhase_length_indep (r_B := r_B) resPhase2PC (postRes2PC (r_B := r_B) R) sub ab 0 R.resumeP
  have hLP := compileRPhase_length_indep (r_B := r_B) (postPhase2PC (r_B := r_B) R) (postPost2PC (r_B := r_B) R) sub ab qi1 R.handlePostP
  have hLF := compileRPhase_length_indep (r_B := r_B) (finPhase2PC (r_B := r_B) R) (postFin2PC (r_B := r_B) R) sub ab qi2 R.finishP
  have hLSub : (rQuerySubroutineCode .primOnly ab sub (rLeaves2 (r_B := r_B) R)).length =
      305 + rSub2TreeLen (r_B := r_B) R := rSub_length_eq ab sub _
  have h0 : ProgAt p 0 (mprimShcrProg2 P R p_B) := progAt_of_eq rfl
  dsimp only [mprimShcrProg2] at h0; simp only [List.append_assoc] at h0
  obtain ⟨hBoot, r1⟩ := progAt_split_at (mid := boot2DonePC) h0 (by rw [segBoot2_length, Nat.zero_add])
  obtain ⟨hEnt,  r2⟩ := progAt_split_at (mid := resPhase2PC) r1 (by rw [segEntry2_length]; rfl)
  obtain ⟨hRes,  r3⟩ := progAt_split_at (mid := postRes2PC (r_B := r_B) R) r2 (by rw [hLR]; rfl)
  obtain ⟨hPR,   r4⟩ := progAt_split_at (mid := qHandler2PC (r_B := r_B) R) r3 (by rw [deliverResp2Code_length]; rfl)
  obtain ⟨hQH,   r5⟩ := progAt_split_at (mid := postPhase2PC (r_B := r_B) R) r4 (by rw [segQHandler2_length]; rfl)
  obtain ⟨hPost, r6⟩ := progAt_split_at (mid := postPost2PC (r_B := r_B) R) r5 (by rw [hLP]; rfl)
  obtain ⟨hPP,   r7⟩ := progAt_split_at (mid := hHandler2PC (r_B := r_B) R) r6 (by rw [deliverResp2Code_length]; rfl)
  obtain ⟨hHH,   r8⟩ := progAt_split_at (mid := finPrep2PC (r_B := r_B) R) r7 (by simp only [List.length_cons, List.length_nil]; rfl)
  obtain ⟨hFP,   r9⟩ := progAt_split_at (mid := finPhase2PC (r_B := r_B) R) r8 (by rw [segFinPrep2_length]; rfl)
  obtain ⟨hFin, r10⟩ := progAt_split_at (mid := postFin2PC (r_B := r_B) R) r9 (by rw [hLF]; rfl)
  obtain ⟨hPF,  r11⟩ := progAt_split_at (mid := rQuerySub2PC (r_B := r_B) R) r10 (by rw [List.length_singleton]; rfl)
  obtain ⟨hSub, r12⟩ := progAt_split_at (mid := abort2PC (r_B := r_B) R) r11 (by rw [hLSub]; pc2_omega)
  obtain ⟨hAb, hAdv⟩ := progAt_split_at (mid := advBase2PC (r_B := r_B) R) r12 (by rw [shcrAbortCode_length]; rfl)
  refine ⟨hBoot, hEnt, hRes, hPR, hQH, hPost, hPP, hHH, hFP, hFin, hPF, hSub, hAb, hAdv, ?_⟩
  dsimp only [p, mprimShcrProg2, ab, sub, disp, qi1, qi2] at hLR hLP hLF hLSub ⊢
  simp only [List.length_append, segBoot2_length, segEntry2_length, hLR, deliverResp2Code_length,
    segQHandler2_length, hLP, List.length_cons, List.length_nil, segFinPrep2_length, hLF, hLSub,
    shcrAbortCode_length]
  pc2_omega

/-! ### `GQBootOK` for `segBoot1` and `segBoot2` -/

private theorem next_of_step {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w maxTime : ℕ} {p : RAMProgram r} {c c' : RAMCfg r} {instr : RAMInstr r}
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c))
    (hp : p[c.pc]? = some instr) :
    RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) ∧
      p[c.pc]? = some instr := by
  refine ⟨?_, hp⟩
  unfold ramStepWithin at hst; rw [hp] at hst; dsimp only at hst
  split_ifs at hst with hpre
  · rw [mem_support_bind_iff] at hst; obtain ⟨st, h1, h2⟩ := hst
    cases st with
    | fault => simp at h2
    | halt _ _ => dsimp only at h2; split_ifs at h2 <;> simp at h2
    | next c1 =>
        dsimp only at h2; split_ifs at h2 with ht
        · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at h2; subst h2; exact h1
        · simp at h2
  · simp at hst

private theorem const_next_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {d : Fin r} {v : ℕ} {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) ∧
      p[c.pc]? = some (.const d v)) :
    c'.pc = c.pc + 1 ∧ c'.data.regs = Function.update c.data.regs d v := by
  obtain ⟨hs, hp⟩ := h; unfold ramStep at hs; rw [hp] at hs; dsimp only at hs
  split_ifs at hs
  · simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs; subst hs; exact ⟨rfl, rfl⟩
  · simp at hs

private theorem copy_next_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {p : RAMProgram r} {d s : Fin r} {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) ∧
      p[c.pc]? = some (.copy d s)) :
    c'.pc = c.pc + 1 ∧ c'.data.regs = Function.update c.data.regs d (c.data.regs s) := by
  obtain ⟨hs, hp⟩ := h; unfold ramStep at hs; rw [hp] at hs
  simp only [support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs; subst hs; exact ⟨rfl, rfl⟩

private theorem branch_lt_next_eq {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w t : ℕ} {p : RAMProgram r} {i j : Fin r} {c c' : RAMCfg r}
    (h : RAMStep.next c' ∈ support (ramStep (spec := spec) w RAMMacros.none p c) ∧
      p[c.pc]? = some (.branch (.lt i j) t)) :
    c'.data.regs = c.data.regs ∧
    ((c.data.regs i < c.data.regs j ∧ c'.pc = t) ∨
     (¬ (c.data.regs i < c.data.regs j) ∧ c'.pc = c.pc + 1)) := by
  obtain ⟨hs, hp⟩ := h; unfold ramStep at hs; rw [hp] at hs; dsimp only at hs
  by_cases hlt : c.data.regs i < c.data.regs j
  · simp only [decide_eq_true hlt, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
    subst hs; exact ⟨rfl, Or.inl ⟨hlt, rfl⟩⟩
  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff, RAMStep.next.injEq] at hs
    subst hs; exact ⟨rfl, Or.inr ⟨hlt, rfl⟩⟩

private theorem initByteConstsAux_length_local {r_R r_B : ℕ} : ∀ (n : ℕ), n ≤ 256 →
    (KeyIndMPrimLink.initByteConstsAux (r_R := r_R) (r_B := r_B) n).length = n
  | 0, _ => rfl
  | n + 1, hn => by
      have hk : 256 - (n + 1) < 256 := by omega
      rw [KeyIndMPrimLink.initByteConstsAux]
      simp only [hk, ↓reduceDIte, List.length_cons, initByteConstsAux_length_local n (by omega)]

private theorem initByteConstsAux_getElem {r_R r_B : ℕ} :
    ∀ (n i : ℕ) (hn : n ≤ 256) (hi : i < n),
      (KeyIndMPrimLink.initByteConstsAux (r_R := r_R) (r_B := r_B) n)[i]? =
        some (.const (mRegConst (256 - n + i) (by omega)) (256 - n + i))
  | 0, _, _, hi => by omega
  | n + 1, 0, hn, _ => by
      have hk : 256 - (n + 1) < 256 := by omega
      rw [KeyIndMPrimLink.initByteConstsAux]; simp only [hk, ↓reduceDIte, List.getElem?_cons_zero, Nat.add_zero]
  | n + 1, i + 1, hn, hi => by
      have hk : 256 - (n + 1) < 256 := by omega
      rw [KeyIndMPrimLink.initByteConstsAux]; simp only [hk, ↓reduceDIte, List.getElem?_cons_succ]
      rw [initByteConstsAux_getElem (r_R := r_R) (r_B := r_B) n i (by omega) (by omega)]
      simp only [show 256 - n + i = 256 - (n + 1) + (i + 1) by omega]

private theorem sumSelectedCaps_update_noncap {r_R r_B : ℕ} (S_cls : Fin 4 → Bool)
    (regs : Fin (mprimRegs r_R r_B) → ℕ) {k : ℕ} (hk : k < 304) (v : ℕ)
    (hOut : k < 16 ∨ 20 ≤ k) :
    sumSelectedCaps S_cls (Function.update regs (mSys k hk) v) = sumSelectedCaps S_cls regs := by
  have hNe : ∀ j : Fin 4, mCapReg (r_R := r_R) (r_B := r_B) j ≠ mSys k hk :=
    fun j => mSys_ne (by have := j.isLt; omega)
  simp [sumSelectedCaps, Function.update_of_ne (hNe 0), Function.update_of_ne (hNe 1),
    Function.update_of_ne (hNe 2), Function.update_of_ne (hNe 3)]

/-- Stepwise invariant on `mprimConstBootCode` starting at `off` (`off + 268 = donePC`). -/
@[expose] def ConstBootTailInv {r_R r_B : ℕ} (off : ℕ) (S_cls : Fin 4 → Bool) (capTotal : ℕ)
    (c : RAMCfg (mprimRegs r_R r_B)) : Prop :=
  off ≤ c.pc ∧ c.pc < off + 268 ∧
  sumSelectedCaps S_cls c.data.regs ≤ capTotal ∧
  (off + 1 ≤ c.pc → c.data.regs mRegZero = 0) ∧
  (off + 2 ≤ c.pc → c.data.regs mRegOne = 1) ∧
  (∀ m : Fin 256, off + 12 + m.val < c.pc → c.data.regs (mRegConst m.val m.isLt) = m.val)

private theorem step_mprimConstBootCode {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B w maxTime off : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    {bBase bSz sRI sRO sBI sBO : ℕ} {S_cls : Fin 4 → Bool} {capTotal : ℕ}
    (hProg : ProgAt p off (mprimConstBootCode w bBase bSz sRI sRO sBI sBO))
    {c c' : RAMCfg (mprimRegs r_R r_B)}
    (hInv : ConstBootTailInv off S_cls capTotal c)
    (hst : RAMStep.next c' ∈ support (ramStepWithin (spec := spec) w RAMMacros.none maxTime p c)) :
    (c'.pc < off + 268 ∧ ConstBootTailInv off S_cls capTotal c') ∨
    (c'.pc = off + 268 ∧ c'.data.regs mRegZero = 0 ∧ c'.data.regs mRegOne = 1 ∧
      (∀ m : Fin 256, c'.data.regs (mRegConst m.val m.isLt) = m.val) ∧
      sumSelectedCaps S_cls c'.data.regs ≤ capTotal) := by
  obtain ⟨hLo, hHi, hCap, hZ, hO, hC⟩ := hInv
  obtain ⟨h12, h256⟩ := ProgAt.split_append hProg
  by_cases h12Lt : c.pc < off + 12
  · let idx := c.pc - off
    have hIdx : idx < 12 := by omega
    have hp_eq : off + idx = c.pc := by omega
    rcases hidx : idx with _ | _ | idx'
    · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by rw [← hp_eq, hidx]; exact h12 0 (by simp)))
      exact Or.inl ⟨by omega, by omega, by omega,
        by rw [hrg', sumSelectedCaps_update_noncap S_cls c.data.regs (by decide) 0 (Or.inl (by decide))]; exact hCap,
        fun _ => by rw [hrg']; simp, fun _ => by omega, fun _ _ => by omega⟩
    · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by rw [← hp_eq, hidx]; exact h12 1 (by simp)))
      exact Or.inl ⟨by omega, by omega, by omega,
        by rw [hrg', sumSelectedCaps_update_noncap S_cls c.data.regs (by decide) 1 (Or.inl (by decide))]; exact hCap,
        fun _ => by rw [hrg', Function.update_of_ne (mSys_ne (by decide))]; exact hZ (by omega),
        fun _ => by rw [hrg']; simp, fun _ _ => by omega⟩
    · have h12k : ∀ j, 2 ≤ j → j < 12 → ∃ (k : ℕ) (hk : k < 304) (v : ℕ), (k < 16 ∨ 20 ≤ k) ∧ k ≠ 9 ∧ k ≠ 4 ∧
          p[off + j]? = some (.const (mSys k hk) v) := by
        intro j hj1 hj2; have hp := h12 j hj2
        interval_cases j <;> (refine ⟨_, _, _, ?_, ?_, ?_, hp⟩ <;> decide)
      obtain ⟨k, hk, v, hOut, hk9, hk4, hp⟩ := h12k idx (by omega) hIdx
      obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by rwa [hp_eq] at hp))
      exact Or.inl ⟨by omega, by omega, by omega,
        by rw [hrg', sumSelectedCaps_update_noncap S_cls c.data.regs hk v hOut]; exact hCap,
        fun _ => by rw [hrg', Function.update_of_ne (mSys_ne (Ne.symm hk9))]; exact hZ (by omega),
        fun _ => by rw [hrg', Function.update_of_ne (mSys_ne (Ne.symm hk4))]; exact hO (by omega),
        fun _ _ => by omega⟩
  · let i := c.pc - (off + 12)
    have hi : i < 256 := by omega
    have hp_i0 := (show ProgAt p (off + 12) (KeyIndMPrimLink.initByteConstsAux 256) by simpa using h256)
      i (by rw [initByteConstsAux_length_local 256 le_rfl]; exact hi)
    have hElem := initByteConstsAux_getElem (r_R := r_R) (r_B := r_B) 256 i le_rfl hi
    rw [List.getElem?_eq_getElem (by rw [initByteConstsAux_length_local 256 le_rfl]; exact hi)] at hElem
    injection hElem with hEqInstr
    have hp_c : p[c.pc]? = some (.const (mRegConst i hi) i) := by
      rw [← show off + 12 + i = c.pc by omega, hp_i0, hEqInstr]; simp [mRegConst, mSys]
    obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst hp_c)
    have hCap' : sumSelectedCaps S_cls c'.data.regs ≤ capTotal := by
      rw [hrg']; dsimp only [mRegConst]
      rw [sumSelectedCaps_update_noncap S_cls c.data.regs (by omega) i (Or.inr (by omega))]; exact hCap
    have hZ' : c'.data.regs mRegZero = 0 := by
      rw [hrg']; dsimp only [mRegConst]; rw [Function.update_of_ne (mSys_ne (by omega))]; exact hZ (by omega)
    have hO' : c'.data.regs mRegOne = 1 := by
      rw [hrg']; dsimp only [mRegConst]; rw [Function.update_of_ne (mSys_ne (by omega))]; exact hO (by omega)
    have hC' : ∀ m : Fin 256, m.val ≤ i → c'.data.regs (mRegConst m.val m.isLt) = m.val := by
      intro m hm; rw [hrg']
      by_cases hmi : m.val = i
      · rw [show mRegConst (r_R := r_R) (r_B := r_B) m.val m.isLt = mRegConst i hi by simp [mRegConst, mSys, hmi],
          Function.update_self, hmi]
      · dsimp only [mRegConst]; rw [Function.update_of_ne (mSys_ne (by omega))]; exact hC m (by omega)
    by_cases hDone : c.pc + 1 < off + 268
    · exact Or.inl ⟨by omega, by omega, by omega, hCap', fun _ => hZ', fun _ => hO', fun m hm => hC' m (by omega)⟩
    · exact Or.inr ⟨by omega, hZ', hO', fun m => hC' m (by omega), hCap'⟩

private theorem no_query_mprimConstBootCode {r_R r_B off pc : ℕ}
    {p : RAMProgram (mprimRegs r_R r_B)} {w bBase bSz sRI sRO sBI sBO : ℕ}
    (h268 : ProgAt p off (mprimConstBootCode w bBase bSz sRI sRO sBI sBO))
    (hLo : off ≤ pc) (hHi : pc < off + 268)
    {ptr len o ol : Fin (mprimRegs r_R r_B)} :
    p[pc]? ≠ some (.query ptr len o ol) := by
  dsimp only [mprimConstBootCode] at h268
  obtain ⟨h12, h256⟩ := progAt_split_at (mid := off + 12) h268 (by simp)
  by_cases h12Lt : pc < off + 12
  · let j := pc - off; have hj : j < 12 := by omega
    have hp := h12 j hj; rw [show off + j = pc by omega] at hp
    interval_cases j <;> (dsimp at hp; intro h; rw [hp] at h; cases h)
  · let j := pc - (off + 12); have hj : j < 256 := by omega
    have hp_j := h256 j (by rw [initByteConstsAux_length_local 256 le_rfl]; exact hj)
    have hEl := initByteConstsAux_getElem (r_R := r_R) (r_B := r_B) 256 j le_rfl hj
    rw [List.getElem?_eq_getElem (by rw [initByteConstsAux_length_local 256 le_rfl]; exact hj)] at hEl
    injection hEl with hEq; rw [show off + 12 + j = pc by omega] at hp_j
    intro h; rw [hp_j, hEq] at h; cases h

private theorem sumSelectedCaps_le_of_caps {r_R r_B : ℕ} {S_cls : Fin 4 → Bool}
    {regs : Fin (mprimRegs r_R r_B) → ℕ} {q_prim cAdvK capTotal : ℕ}
    (hCapBound : (if S_cls 0 then q_prim else 0) + (if S_cls 1 then cAdvK else 0) ≤ capTotal)
    (hc0 : regs (mCapReg 0) ≤ q_prim) (hc1 : regs (mCapReg 1) ≤ cAdvK)
    (hc2 : regs (mCapReg 2) = 0) (hc3 : regs (mCapReg 3) = 0) :
    sumSelectedCaps S_cls regs ≤ capTotal := by
  unfold sumSelectedCaps
  change (if S_cls 0 then regs (mCapReg 0) else 0) + (if S_cls 1 then regs (mCapReg 1) else 0) +
    (if S_cls 2 then regs (mCapReg 2) else 0) + (if S_cls 3 then regs (mCapReg 3) else 0) ≤ capTotal
  rw [hc2, hc3]
  rcases h0 : S_cls 0 with _ | _ <;> rcases h1 : S_cls 1 with _ | _ <;> simp [h0, h1] at hCapBound ⊢ <;> omega

/-- Stage-1 boot invariant on `[0, 274)`. -/
@[expose] def BootInv1 {r_R r_B : ℕ} (P : MPrimShcrParams) (S_cls : Fin 4 → Bool) (capTotal : ℕ)
    (c : RAMCfg (mprimRegs r_R r_B)) : Prop :=
  if c.pc < 6 then
    (1 ≤ c.pc → c.data.regs (mCapReg 0) ≤ P.q_prim) ∧
    (2 ≤ c.pc → c.data.regs (mCapReg 1) ≤ P.cAdvK) ∧
    (3 ≤ c.pc → c.data.regs (mCapReg 2) = 0) ∧
    (4 ≤ c.pc → c.data.regs (mCapReg 3) = 0)
  else
    ConstBootTailInv 6 S_cls capTotal c

theorem gqBootOK_segBoot1 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B maxTime : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (P : MPrimShcrParams) (S_cls : Fin 4 → Bool) (capTotal : ℕ)
    (hProg : ProgAt p 0 (segBoot1 P))
    (hCapBound : (if S_cls 0 then P.q_prim else 0) + (if S_cls 1 then P.cAdvK else 0) ≤ capTotal) :
    GQBootOK spec P.w maxTime p S_cls capTotal boot1DonePC (BootInv1 P S_cls capTotal) where
  bootDone_pos := by decide
  no_query pc hpc ptr len o ol := by
    dsimp only [segBoot1] at hProg
    obtain ⟨h6, h268⟩ := progAt_split_at (mid := 6) hProg (by simp)
    by_cases h6Lt : pc < 6
    · have hp := h6 pc h6Lt; rw [Nat.zero_add] at hp
      interval_cases pc <;> (dsimp at hp; intro h; rw [hp] at h; cases h)
    · exact no_query_mprimConstBootCode h268 (by omega) (by dsimp [boot1DonePC] at hpc; omega)
  step_boot {c c'} hpc hInv hst := by
    dsimp only [segBoot1] at hProg
    obtain ⟨h6, h268⟩ := progAt_split_at (mid := 6) hProg (by simp)
    by_cases h6Lt : c.pc < 6
    · unfold BootInv1 at hInv; simp only [h6Lt, ↓reduceIte] at hInv
      obtain ⟨h0, h1, h2, h3⟩ := hInv
      have hc0 : P.cap0 ≤ P.q_prim := Nat.min_le_left _ _
      have hc1 : P.cap1 ≤ P.cAdvK := Nat.min_le_left _ _
      have hp := h6 c.pc h6Lt; rw [Nat.zero_add] at hp
      interval_cases hpc_v : c.pc
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by simp [BootInv1, hpc', hpc_v, hrg', hc0]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by
          have := h0 (by omega); simp [mCapReg, mSys] at this
          simp [BootInv1, hpc', hpc_v, hrg', mCapReg, mSys, Fin.ext_iff, hc1, this]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by
          have := h0 (by omega); have := h1 (by omega); simp [mCapReg, mSys] at *
          simp [BootInv1, mCapReg, mSys, Fin.ext_iff, *]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by
          have := h0 (by omega); have := h1 (by omega); have := h2 (by omega); simp [mCapReg, mSys] at *
          simp [BootInv1, mCapReg, mSys, Fin.ext_iff, *]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by
          have := h0 (by omega); have := h1 (by omega); have := h2 (by omega); have := h3 (by omega)
          simp [mCapReg, mSys] at *
          simp [BootInv1, mCapReg, mSys, Fin.ext_iff, *]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v] using hp))
        refine Or.inl ⟨by dsimp [boot1DonePC]; omega, ?_⟩
        unfold BootInv1; rw [hpc', hpc_v]; simp only [show ¬ (5 + 1 < 6) by decide, ↓reduceIte]
        exact ⟨by omega, by omega, sumSelectedCaps_le_of_caps hCapBound
          (by simpa [hrg', mCapReg, mRegRem1, mSys, Fin.ext_iff] using h0 (by omega))
          (by simpa [hrg', mCapReg, mRegRem1, mSys, Fin.ext_iff] using h1 (by omega))
          (by simpa [hrg', mCapReg, mRegRem1, mSys, Fin.ext_iff] using h2 (by omega))
          (by simpa [hrg', mCapReg, mRegRem1, mSys, Fin.ext_iff] using h3 (by omega)),
          fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
    · unfold BootInv1 at hInv; simp only [h6Lt, ↓reduceIte] at hInv
      rcases step_mprimConstBootCode h268 hInv hst with ⟨_, hInv'⟩ | ⟨_, hZ, hO, hC, hCap⟩
      · exact Or.inl ⟨by dsimp [boot1DonePC]; omega, by
          unfold BootInv1; simp [show ¬ c'.pc < 6 by have := hInv'.1; omega, hInv']⟩
      · exact Or.inr ⟨by dsimp [boot1DonePC]; omega, hZ, hO, hC, hCap⟩

/-- Stage-2 clamping boot invariant on `[0, 276)`. -/
@[expose] def BootInv2 {r_R r_B : ℕ} (P : MPrimShcrParams) (S_cls : Fin 4 → Bool) (capTotal : ℕ)
    (c : RAMCfg (mprimRegs r_R r_B)) : Prop :=
  if c.pc < 8 then
    ((c.pc = 1 ∨ c.pc = 2) → c.data.regs mRegTmp = P.cap0) ∧
    (3 ≤ c.pc → c.data.regs (mCapReg 0) ≤ P.q_prim) ∧
    ((c.pc = 4 ∨ c.pc = 5) → c.data.regs mRegTmp = P.cap1) ∧
    (6 ≤ c.pc → c.data.regs (mCapReg 1) ≤ P.cAdvK) ∧
    (7 ≤ c.pc → c.data.regs (mCapReg 2) = 0)
  else
    ConstBootTailInv 8 S_cls capTotal c

theorem gqBootOK_segBoot2 {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r_R r_B maxTime : ℕ} {p : RAMProgram (mprimRegs r_R r_B)}
    (P : MPrimShcrParams) (S_cls : Fin 4 → Bool) (capTotal : ℕ)
    (hProg : ProgAt p 0 (segBoot2 P))
    (hCapBound : (if S_cls 0 then P.q_prim else 0) + (if S_cls 1 then P.cAdvK else 0) ≤ capTotal) :
    GQBootOK spec P.w maxTime p S_cls capTotal boot2DonePC (BootInv2 P S_cls capTotal) where
  bootDone_pos := by decide
  no_query pc hpc ptr len o ol := by
    have hSplit : ProgAt p 0 ((clampCapCode (mCapReg 0) mRegTmp P.cap0 0 ++
        clampCapCode (mCapReg 1) mRegTmp P.cap1 3 ++ [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ]) ++
        mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut) := by
      simpa [segBoot2, List.append_assoc] using hProg
    obtain ⟨h8, h268⟩ := progAt_split_at (mid := 8) hSplit (by simp [clampCapCode])
    by_cases h8Lt : pc < 8
    · have hp := h8 pc (by simp only [List.length_append, clampCapCode_length, List.length_cons, List.length_nil]; exact h8Lt)
      rw [Nat.zero_add] at hp
      interval_cases pc <;> (dsimp [clampCapCode] at hp; intro h; rw [hp] at h; cases h)
    · exact no_query_mprimConstBootCode h268 (by omega) (by dsimp [boot2DonePC] at hpc; omega)
  step_boot {c c'} hpc hInv hst := by
    have hSplit : ProgAt p 0 ((clampCapCode (mCapReg 0) mRegTmp P.cap0 0 ++
        clampCapCode (mCapReg 1) mRegTmp P.cap1 3 ++ [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ]) ++
        mprimConstBootCode P.w P.bankBase P.bankSz P.stageRIn P.stageROut P.stageBIn P.stageBOut) := by
      simpa [segBoot2, List.append_assoc] using hProg
    obtain ⟨h8, h268⟩ := progAt_split_at (mid := 8) hSplit (by simp [clampCapCode])
    by_cases h8Lt : c.pc < 8
    · unfold BootInv2 at hInv; simp only [h8Lt, ↓reduceIte] at hInv
      obtain ⟨hT0, hC0, hT1, hC1, hC2⟩ := hInv
      have hc0 : P.cap0 ≤ P.q_prim := Nat.min_le_left _ _
      have hc1 : P.cap1 ≤ P.cAdvK := Nat.min_le_left _ _
      have hp := h8 c.pc (by simp only [List.length_append, clampCapCode_length, List.length_cons, List.length_nil]; exact h8Lt)
      rw [Nat.zero_add] at hp
      interval_cases hpc_v : c.pc
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by simp [BootInv2, hpc', hpc_v, hrg']⟩
      · obtain ⟨hrg', hBr⟩ := branch_lt_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        have hTmp := hT0 (Or.inl rfl)
        rcases hBr with ⟨hlt, hpc'⟩ | ⟨_, hpc'⟩
        · exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by simp [BootInv2, hpc', hrg']; omega⟩
        · exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by simp [BootInv2, hpc', hpc_v, hrg', hTmp]⟩
      · obtain ⟨hpc', hrg'⟩ := copy_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by
          simp [BootInv2, hpc', hpc_v, hrg', hT0 (Or.inr rfl), hc0]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by
          have := hC0 (by omega); simp [mCapReg, mSys] at this
          simp [BootInv2, hpc', hpc_v, hrg', mCapReg, mRegTmp, mSys, Fin.ext_iff, this]⟩
      · obtain ⟨hrg', hBr⟩ := branch_lt_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        have hTmp := hT1 (Or.inl rfl); have h0' := hC0 (by omega)
        rcases hBr with ⟨hlt, hpc'⟩ | ⟨_, hpc'⟩
        · exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by simp [BootInv2, hpc', hrg', h0']; omega⟩
        · exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by simp [BootInv2, hpc', hpc_v, hrg', hTmp, h0']⟩
      · obtain ⟨hpc', hrg'⟩ := copy_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by
          have := hC0 (by omega); have hTmp := hT1 (Or.inr rfl); simp [mCapReg, mSys] at this hTmp
          simp [BootInv2, hpc', hpc_v, hrg', mCapReg, mSys, Fin.ext_iff, hTmp, hc1, this]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by
          have := hC0 (by omega); have := hC1 (by omega); simp [mCapReg, mSys] at *
          simp [BootInv2, mCapReg, mSys, Fin.ext_iff, *]⟩
      · obtain ⟨hpc', hrg'⟩ := const_next_eq (next_of_step hst (by simpa [hpc_v, clampCapCode] using hp))
        refine Or.inl ⟨by dsimp [boot2DonePC]; omega, ?_⟩
        unfold BootInv2; rw [hpc', hpc_v]; simp only [show ¬ (7 + 1 < 8) by decide, ↓reduceIte]
        exact ⟨by omega, by omega, sumSelectedCaps_le_of_caps hCapBound
          (by simpa [hrg', mCapReg, mSys, Fin.ext_iff] using hC0 (by omega))
          (by simpa [hrg', mCapReg, mSys, Fin.ext_iff] using hC1 (by omega))
          (by simpa [hrg', mCapReg, mSys, Fin.ext_iff] using hC2 (by omega))
          (by rw [hrg', Function.update_self]),
          fun _ => by omega, fun _ => by omega, fun _ _ => by omega⟩
    · unfold BootInv2 at hInv; simp only [h8Lt, ↓reduceIte] at hInv
      rcases step_mprimConstBootCode h268 hInv hst with ⟨_, hInv'⟩ | ⟨_, hZ, hO, hC, hCap⟩
      · exact Or.inl ⟨by dsimp [boot2DonePC]; omega, by
          unfold BootInv2; simp [show ¬ c'.pc < 8 by have := hInv'.1; omega, hInv']⟩
      · exact Or.inr ⟨by dsimp [boot2DonePC]; omega, hZ, hO, hC, hCap⟩

/-! ### `WellFormedGQProg` for `mprimShcrProg1` and `mprimShcrProg2` -/

private theorem gqOK {r_R r_B : ℕ} (k : ℕ) (hk : k < 304 := by decide)
    (h : k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 9 ∧ k ≠ 11 ∧ ¬ (16 ≤ k ∧ k < 20) ∧ k < 48 := by decide) :
    gqRegOK (r_R := r_R) (r_B := r_B) (mSys k hk) = true :=
  gqRegOK_mSys (k := k) hk (by omega)

private theorem gqInert_of_progAllowed {r_R r_B bootDonePC base : ℕ}
    {blocks : List (GQBlock r_R r_B)} {p seg : RAMProgram (mprimRegs r_R r_B)}
    (hAllow : ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks) seg)
    (hProg : ProgAt p base seg)
    {pc : ℕ} (hpc : pc < p.length) (hLo : base ≤ pc) (hHi : pc < base + seg.length) :
    GQInertInstr bootDonePC blocks p[pc] := by
  have hi : pc - base < seg.length := by omega
  have hp_eq := hProg (pc - base) hi
  rw [show base + (pc - base) = pc by omega, List.getElem?_eq_getElem hpc] at hp_eq
  injection hp_eq with hInstr; rw [hInstr]
  exact gqInertInstr_of_instrAllowed (hAllow seg[pc - base] (List.getElem_mem hi))

private theorem gqDisj_sub {r_R r_B bootDone base len base' len' : ℕ}
    {blocks : List (GQBlock r_R r_B)}
    (hD : GQDisjRange bootDone blocks base len) (h1 : base ≤ base') (h2 : base' + len' ≤ base + len) :
    GQDisjRange bootDone blocks base' len' :=
  ⟨by have := hD.1; omega, fun b hb => by rcases hD.2 b hb with h | h <;> omega⟩

private theorem zeroFixedWordsCode_progAllowed {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)} (dstBase nWords basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 6) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (zeroFixedWordsCode dstBase nWords basePC) := by
  simp [zeroFixedWordsCode, ProgAllowed, InstrAllowed, mRegDst, mRegEnd, gqOK 3, gqOK 10,
    gqValidTarget_of_disjRange hD (u := 6) (by decide),
    gqValidTarget_of_disjRange hD (u := 2) (by decide)]

private theorem copyWordsCode_progAllowed_mprim {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)} (srcBase dstBase nWords basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 9) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW srcBase dstBase nWords basePC) := by
  have hV9 : GQValidTarget bootDonePC blocks (basePC + 3 + 6) := by
    simpa [Nat.add_assoc] using gqValidTarget_of_disjRange hD (u := 9) (by decide)
  simp [copyWordsCode, copyWordsLoop, ProgAllowed, InstrAllowed, mRegW, mRegSrc, mRegDst, mRegEnd,
    gqOK 0, gqOK 2, gqOK 3, gqOK 10, hV9, gqValidTarget_of_disjRange hD (u := 3) (by decide)]

private theorem copyDynWordsCode_progAllowed {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)}
    (rSrc rLen rDst : Fin (mprimRegs r_R r_B)) (basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 11) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (copyDynWordsCode rSrc rLen rDst basePC) := by
  simp [copyDynWordsCode, ProgAllowed, InstrAllowed, mRegW, mRegSrc, mRegDst, mRegEnd,
    gqOK 0, gqOK 2, gqOK 3, gqOK 10,
    gqValidTarget_of_disjRange hD (u := 11) (by decide),
    gqValidTarget_of_disjRange hD (u := 5) (by decide)]

private theorem concatRespToACode_progAllowed {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)} (rRespPtr : Fin (mprimRegs r_R r_B)) (basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 45) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (concatRespToACode rRespPtr basePC) := by
  have hV := fun u (hu : u ≤ 45) => gqValidTarget_of_disjRange hD hu
  dsimp only [concatRespToACode]
  refine progAllowed_append (progAllowed_append (by simp [ProgAllowed, InstrAllowed, mRegAVal, gqOK 24]) ?_) ?_
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 1)
      (gqOK 24) (gqOK 39) (gqOK 40) (gqOK 41) (gqOK 1)
      (by simpa [Nat.add_assoc] using hV 2 (by decide)) (by simpa [Nat.add_assoc] using hV 16 (by decide))
      (by simpa [Nat.add_assoc] using hV 17 (by decide)) (by simpa [Nat.add_assoc] using hV 23 (by decide))
  · exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 23)
      (gqOK 24) (gqOK 39) (gqOK 40) (gqOK 41) (gqOK 1)
      (by simpa [Nat.add_assoc] using hV 24 (by decide)) (by simpa [Nat.add_assoc] using hV 38 (by decide))
      (by simpa [Nat.add_assoc] using hV 39 (by decide)) (by simpa [Nat.add_assoc] using hV 45 (by decide))

private theorem prepKeyIndForRCode_progAllowed {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)} (abortPC nextPhasePC basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 184)
    (hAb : GQValidTarget bootDonePC blocks abortPC)
    (hNext : GQValidTarget bootDonePC blocks nextPhasePC) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (prepKeyIndForRCode abortPC nextPhasePC basePC) := by
  have hV := fun u (hu : u ≤ 184) => gqValidTarget_of_disjRange hD hu
  dsimp only [prepKeyIndForRCode]
  refine progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
    (by simp [ProgAllowed, InstrAllowed, mRegQSaveL, gqOK 38]) ?_)
    (by simp [ProgAllowed, InstrAllowed, mRegRPtr, gqOK 25]))
    (dropBit1Code_progAllowed mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24)
      (gqDisj_sub hD (by omega) (by omega))))
    (by simp [ProgAllowed, InstrAllowed, mRegW, mRegTmp, mRegRem0, mRegRem1,
      gqOK 0, gqOK 1, gqOK 36, gqOK 37, hV 181 (by decide), hAb, hNext])
  exact streamAppendCode_progAllowed _ _ _ _ _ _ _ _ _ _ _ (basePC + 1)
    (gqOK 38) (gqOK 39) (gqOK 40) (gqOK 41) (gqOK 1)
    (by simpa [Nat.add_assoc] using hV 2 (by decide)) (by simpa [Nat.add_assoc] using hV 16 (by decide))
    (by simpa [Nat.add_assoc] using hV 17 (by decide)) (by simpa [Nat.add_assoc] using hV 23 (by decide))

private theorem deliverResp2Code_progAllowed {r_R r_B bootDonePC : ℕ}
    {blocks : List (GQBlock r_R r_B)} (nCap dispPC basePC : ℕ)
    (hD : GQDisjRange bootDonePC blocks basePC 53)
    (hDisp : GQValidTarget bootDonePC blocks dispPC) :
    ProgAllowed (gqRegOK (r_R := r_R) (r_B := r_B)) (GQValidTarget bootDonePC blocks)
      (deliverResp2Code nCap dispPC basePC) := by
  dsimp only [deliverResp2Code]
  exact progAllowed_append (progAllowed_append
    (by simp [ProgAllowed, InstrAllowed, mRegTmp, mRegRPtr, mRegRLen, gqOK 1, gqOK 25, gqOK 26,
      gqValidTarget_of_disjRange hD (u := 4) (by decide),
      gqValidTarget_of_disjRange hD (u := 7) (by decide)])
    (concatRespToACode_progAllowed mRegRPtr (basePC + 7) (gqDisj_sub hD (by omega) (by omega))))
    (by simp [ProgAllowed, InstrAllowed, hDisp])

private theorem shcrBlocks_bounds_gen {r_R r_B : ℕ} (sub adv : ℕ) (p_B : RAMProgram r_B) :
    ∀ b ∈ rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks (r_R := r_R) .shifted adv p_B,
      b.gqPC = sub + 147 ∨
      (adv + p_B.length + 5 ≤ b.gqPC ∧ b.gqPC + 8 ≤ advMPrimDispBasePC .shifted adv p_B) := by
  intro b hb
  rcases List.mem_cons.1 hb with rfl | hbAdv
  · exact Or.inl rfl
  · obtain ⟨h1, h2, _⟩ := advMPrimGQBlocksAux_range .shifted (adv + p_B.length + 1) (advQuerySitesAux 0 p_B) b hbAdv
    exact Or.inr ⟨by omega, by dsimp [advMPrimDispBasePC, AdvMPrimMode.siteLen] at h2 ⊢; omega⟩

private theorem disjRange_before_sub_gen {r_R r_B : ℕ} {bootDone sub adv : ℕ} (p_B : RAMProgram r_B)
    (hSubAdv : sub + 147 ≤ adv) (base len : ℕ) (h1 : bootDone ≤ base) (h2 : base + len ≤ sub + 147) :
    GQDisjRange bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B)
      base len :=
  ⟨h1, fun b hb => Or.inl (by rcases shcrBlocks_bounds_gen sub adv p_B b hb with hEq | ⟨hAdv, _⟩ <;> omega)⟩

private theorem validTarget_before_sub_gen {r_R r_B : ℕ} {bootDone sub adv : ℕ} (p_B : RAMProgram r_B)
    (hSubAdv : sub + 147 ≤ adv) (t : ℕ) (h1 : bootDone ≤ t) (h2 : t ≤ sub + 147) :
    GQValidTarget bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) t := by
  simpa using gqValidTarget_of_disjRange (disjRange_before_sub_gen p_B hSubAdv t 0 h1 (by omega)) (u := 0) le_rfl

private theorem shcrBlocks_valid_targets {r_R r_B : ℕ} {bootDone sub ab adv : ℕ} (p_B : RAMProgram r_B)
    (hSub : bootDone ≤ sub) (hAb : sub + 305 ≤ ab) (hAdv : ab + 6 = adv) :
    let blocks := rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks (r_R := r_R) .shifted adv p_B
    GQValidTarget bootDone blocks ab ∧ GQValidTarget bootDone blocks adv ∧
    GQValidTarget bootDone blocks (advMPrimDispBasePC .shifted adv p_B) := by
  have hBnd := shcrBlocks_bounds_gen (r_R := r_R) sub adv p_B
  refine ⟨⟨by omega, fun b hb _ => by rcases hBnd b hb with h | ⟨_, _⟩ <;> omega⟩,
    ⟨by omega, fun b hb _ => by rcases hBnd b hb with h | ⟨_, _⟩ <;> omega⟩,
    ⟨by dsimp [advMPrimDispBasePC]; omega, fun b hb _ => by
      rcases hBnd b hb with h | ⟨_, _⟩ <;> (dsimp [advMPrimDispBasePC] at *; omega)⟩⟩

private theorem rPhase_inert_before_sub {r_R r_B bootDone sub ab : ℕ}
    {blocks : List (GQBlock r_R r_B)} {prog : RAMProgram (mprimRegs r_R r_B)}
    {base exitPC qi pc : ℕ} {p_R : RAMProgram r_R}
    (hD : GQDisjRange bootDone blocks base (rPhaseCompiledLen (r_B := r_B) p_R))
    (hExit : GQValidTarget bootDone blocks exitPC)
    (hSub : GQValidTarget bootDone blocks sub) (hAb : GQValidTarget bootDone blocks ab)
    (hP : ProgAt prog base (compileRPhase base exitPC sub ab qi p_R))
    (hpc : pc < prog.length) (hLo : base ≤ pc) (hHi : pc < base + rPhaseCompiledLen (r_B := r_B) p_R) :
    GQInertInstr bootDone blocks prog[pc] := by
  have hL := compileRPhase_length_indep (r_B := r_B) base exitPC sub ab qi p_R
  exact gqInert_of_progAllowed
    (compileRPhase_progAllowed base exitPC sub ab qi p_R (by rwa [hL]) hExit hSub hAb)
    hP hpc hLo (by rwa [hL])

private theorem rLeaves3_valid {r_R r_B bootDone : ℕ} {blocks : List (GQBlock r_R r_B)}
    {b1 b2 b3 : ℕ} {p1 p2 p3 : RAMProgram r_R}
    (h1 : GQDisjRange bootDone blocks b1 (rPhaseCompiledLen (r_B := r_B) p1))
    (h2 : GQDisjRange bootDone blocks b2 (rPhaseCompiledLen (r_B := r_B) p2))
    (h3 : GQDisjRange bootDone blocks b3 (rPhaseCompiledLen (r_B := r_B) p3)) :
    ∀ p ∈ rPhaseDispLeaves (r_B := r_B) b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3,
      gqRegOK p.1 = true ∧ GQValidTarget bootDone blocks p.2 := by
  intro p hp
  have hL : ∀ b (p_R : RAMProgram r_R),
      GQDisjRange bootDone blocks b (rPhaseCompiledLen (r_B := r_B) p_R) →
      p ∈ rPhaseDispLeaves (r_B := r_B) b p_R → gqRegOK p.1 = true ∧ GQValidTarget bootDone blocks p.2 :=
    fun b p_R hD hp' =>
      rPhaseDispLeaves_valid p_R (by rwa [compileRPhase_length_indep (r_B := r_B) b 0 0 0 0 p_R]) p hp'
  rcases List.mem_append.1 hp with hp12 | hp3
  · rcases List.mem_append.1 hp12 with hp1 | hp2
    · exact hL _ _ h1 hp1
    · exact hL _ _ h2 hp2
  · exact hL _ _ h3 hp3

private theorem shcr_wellFormedGQProg_gen (P : MPrimShcrParams) {r_R r_B : ℕ}
    (p_B : RAMProgram r_B) {prog : RAMProgram (mprimRegs r_R r_B)}
    (bootDone sub ab adv qh hh : ℕ) (leaves : List (Fin (mprimRegs r_R r_B) × ℕ))
    (hSubGe : bootDone ≤ sub)
    (hAbEq : ab = sub + 305 + (contigByteTree 0 4 7 0 0 leaves).length)
    (hAdvEq : adv = ab + 6)
    (hP_sub : ProgAt prog sub (rQuerySubroutineCode .primOnly ab sub leaves))
    (hP_ab : ProgAt prog ab (shcrAbortCode P.abortSlot))
    (hP_adv : ProgAt prog adv (compileAdvMPrim .shifted adv qh hh ab p_B))
    (hP_len : prog.length = adv + (compileAdvMPrim (r_R := r_R) .shifted adv qh hh ab p_B).length)
    (hQhVal : GQValidTarget bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) qh)
    (hHhVal : GQValidTarget bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) hh)
    (hLeavesVal : ∀ p ∈ leaves,
      gqRegOK p.1 = true ∧
      GQValidTarget bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) p.2)
    (hInertLt : ∀ pc (hpc : pc < prog.length), bootDone ≤ pc → pc < sub →
      GQInertInstr bootDone (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) (prog[pc]'hpc)) :
    WellFormedGQProg bootDone ab
      (rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks .shifted adv p_B) prog := by
  let blocks := rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks (r_R := r_R) .shifted adv p_B
  let disp := advMPrimDispBasePC .shifted adv p_B
  have hBnd := shcrBlocks_bounds_gen (r_R := r_R) sub adv p_B
  have hAbVal : GQValidTarget bootDone blocks ab := (shcrBlocks_valid_targets p_B hSubGe (by omega) hAdvEq.symm).1
  obtain ⟨hP_core, hP_tree0⟩ := ProgAt.split_append hP_sub
  have hP_tree : ProgAt prog (sub + 305) (contigByteTree ab 4 7 0 (sub + 305) leaves) := by
    simpa [rPrimCoreCode_length] using hP_tree0
  refine ⟨hAbVal, fun b hb => by rcases hBnd b hb with h | ⟨_, _⟩ <;> omega, ?_, ?_, fun pc hpc hBootGe hOutGQ => ?_⟩
  · simp only [List.map_cons, List.pairwise_cons]
    refine ⟨fun d hd => ?_, advMPrimGQBlocksAux_pairwise .shifted _ _⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hd
    obtain ⟨h1, _⟩ := advMPrimGQBlocksAux_range .shifted _ _ b hb
    dsimp only [rPrimCoreGQBlock] at h1 ⊢; left; omega
  · intro b hb; rcases List.mem_cons.1 hb with rfl | hbAdv
    · have hS0 : ProgAt prog sub
          (((KeyIndMPrimLink.prependBitFromSrcCode mRegRLen mRegStageRI false sub ++
             [ .bin .add mRegRLen mRegRLen mRegOne ]) ++
            guardedQueryCode ab (rPrimCoreGQBlock r_R r_B .primOnly sub)) ++
           ([ .branch (.eq mRegRLen mRegZero) ab ] ++
            dropBit1Code mRegStageRO mRegRLen mRegROutR (sub + 155) ++
            [ .bin .sub mRegRLen mRegRLen mRegOne ])) := by
        simpa [rPrimCoreCode, List.append_assoc] using hP_core
      obtain ⟨⟨_, hGQ0⟩, _⟩ := (ProgAt.split_append hS0).imp ProgAt.split_append id
      refine ⟨by simpa [KeyIndMPrimLink.prependBitFromSrcCode_length, rPrimCoreGQBlock] using hGQ0,
        by simp [rPrimCoreGQBlock, mRegStageRI, mSys, Fin.ext_iff],
        by simp [rPrimCoreGQBlock, mRegTmp, mSys, Fin.ext_iff],
        by have := gqOK (r_R := r_R) (r_B := r_B) 14; unfold gqRegOK at this; simpa [rPrimCoreGQBlock] using this,
        by have := gqOK (r_R := r_R) (r_B := r_B) 26; unfold gqRegOK at this; simpa [rPrimCoreGQBlock] using this⟩
    · have hSAdv : ProgAt prog adv
          ((KeyIndMPrimLink.compileAdvMPrimBodyAux 52 adv (adv + p_B.length + 1)
              (adv + p_B.length + 1 + 52 * (advQuerySitesAux 0 p_B).length) ab p_B.length 0 0 p_B ++
            KeyIndMPrimLink.compileAdvMPrimStubsAux .shifted adv qh ab
              p_B.length (adv + p_B.length + 1) 0 (advQuerySitesAux 0 p_B)) ++
           (compileHaltStubs (mEmbB (r_R := r_R)) mRegAPtr mRegALen hh (advHaltSitesAux 0 p_B) ++
            binTreeAux mRegARet mRegTmp mRegAVal (advDispFuel (advQuerySitesAux 0 p_B).length) 0 disp
              (advDispLeaves (mEmbB (r_R := r_R)) adv (advQuerySitesAux 0 p_B)))) := by
        simpa [compileAdvMPrim, disp, advMPrimDispBasePC, List.append_assoc] using hP_adv
      obtain ⟨⟨_, hQS0⟩, _⟩ := (ProgAt.split_append hSAdv).imp ProgAt.split_append id
      have hQS : ProgAt prog (adv + p_B.length + 1)
          (KeyIndMPrimLink.compileAdvMPrimStubsAux .shifted adv qh ab
            p_B.length (adv + p_B.length + 1) 0 (advQuerySitesAux 0 p_B)) := by
        simpa [KeyIndMPrimLink.compileAdvMPrimBodyAux_length, ← Nat.add_assoc] using hQS0
      have hRng := advMPrimGQBlocksAux_range .shifted (adv + p_B.length + 1) (advQuerySitesAux 0 p_B) b hbAdv
      exact ⟨advMPrimGQBlocksAux_progAt .shifted adv qh ab p_B.length (adv + p_B.length + 1) 0
        (advQuerySitesAux 0 p_B) hQS b hbAdv,
        hRng.2.2.2.2.1, hRng.2.2.2.2.2.1, hRng.2.2.2.2.2.2.1, hRng.2.2.2.2.2.2.2⟩
  · by_cases hLtSub : pc < sub
    · exact hInertLt pc hpc hBootGe hLtSub
    · by_cases hLtTree : pc < sub + 305
      · exact rPrimCoreCode_inert_outside .primOnly ab sub hP_core hSubGe hAbVal
          (fun b hb => by rcases hBnd b hb with h | ⟨_, _⟩ <;> (left; omega))
          (fun b hb => by rcases hBnd b hb with h | ⟨_, _⟩; { right; omega }; { left; omega })
          hpc (Nat.le_of_not_lt hLtSub) hLtTree (hOutGQ _ (List.mem_cons_self ..))
      · by_cases hLtAb : pc < ab
        · have hTLen := contigByteTree_length_indep (r_R := r_R) (r_B := r_B) 4 7 0 ab (sub + 305) 0 0 leaves leaves rfl
          exact gqInert_of_progAllowed
            (contigByteTree_progAllowed ab hAbVal 4 7 0 (sub + 305) leaves hLeavesVal
              ⟨by omega, fun b hb => by rw [hTLen]; rcases hBnd b hb with h | ⟨_, _⟩; { right; omega }; { left; omega }⟩)
            hP_tree hpc (by omega) (by rw [hTLen]; omega)
        · by_cases hLtAdv : pc < adv
          · exact gqInert_of_progAllowed
              (by simp [shcrAbortCode, ProgAllowed, InstrAllowed, mRegTmp, mRegPaused, mRegAbortPtr,
                    gqOK 1, gqOK 31, gqOK 42])
              hP_ab hpc (by omega) (by rw [shcrAbortCode_length]; omega)
          · exact compileAdvMPrim_inert_outside .shifted adv qh hh ab p_B hP_adv (by omega)
              hQhVal hHhVal hAbVal (fun _ hb => List.mem_cons_of_mem _ hb)
              (fun b hb hNot => (List.mem_cons.1 hb).elim
                (fun h => Or.inr (by subst h; dsimp only [rPrimCoreGQBlock]; omega))
                (fun h => False.elim (hNot h)))
              hpc (by omega) (by rw [← hP_len]; exact hpc) hOutGQ

theorem wellFormedGQProg_prog1 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) :
    WellFormedGQProg boot1DonePC (abort1PC (r_B := r_B) R) (shcrBlocks1 R p_B)
      (mprimShcrProg1 P R p_B) := by
  obtain ⟨_, hP_preI, hP_init, hP_pi, hP_qh, hP_pre, hP_pp, hP_hh, hP_cd, hP_pcd,
    hP_sub, hP_ab, hP_adv, hP_len⟩ := mprimShcrProg1_segments P R p_B
  generalize mprimShcrProg1 P R p_B = prog at *
  have hSA : rQuerySub1PC (r_B := r_B) R + 147 ≤ advBase1PC (r_B := r_B) R := by pc1_omega
  have hD : ∀ base len, boot1DonePC ≤ base → base + len ≤ rQuerySub1PC (r_B := r_B) R →
      GQDisjRange boot1DonePC (shcrBlocks1 R p_B) base len := fun b l h1 h2 =>
    disjRange_before_sub_gen p_B hSA b l h1 (by omega)
  have hV : ∀ t, boot1DonePC ≤ t → t ≤ rQuerySub1PC (r_B := r_B) R →
      GQValidTarget boot1DonePC (shcrBlocks1 R p_B) t := fun t h1 h2 =>
    validTarget_before_sub_gen p_B hSA t h1 (by omega)
  have hSubGe : boot1DonePC ≤ rQuerySub1PC (r_B := r_B) R := by pc1_omega
  obtain ⟨hAbVal, hAdvVal, hDispVal⟩ :
      GQValidTarget boot1DonePC (shcrBlocks1 R p_B) (abort1PC (r_B := r_B) R) ∧
      GQValidTarget boot1DonePC (shcrBlocks1 R p_B) (advBase1PC (r_B := r_B) R) ∧
      GQValidTarget boot1DonePC (shcrBlocks1 R p_B) (advMPrimDispBasePC .shifted (advBase1PC (r_B := r_B) R) p_B) :=
    shcrBlocks_valid_targets (r_R := R.r) (ab := abort1PC (r_B := r_B) R) p_B hSubGe (by pc1_omega) rfl
  have hD_init := hD initPhase1PC (rPhaseCompiledLen (r_B := r_B) R.initP) (by pc1_omega) (by pc1_omega)
  have hD_pre := hD (prePhase1PC (r_B := r_B) R) (rPhaseCompiledLen (r_B := r_B) R.handlePreP) (by pc1_omega) (by pc1_omega)
  have hD_cd := hD (cdPhase1PC (r_B := r_B) R) (rPhaseCompiledLen (r_B := r_B) R.chDoneP) (by pc1_omega) (by pc1_omega)
  have hSubV := hV _ hSubGe le_rfl
  refine shcr_wellFormedGQProg_gen P p_B boot1DonePC (rQuerySub1PC (r_B := r_B) R) (abort1PC (r_B := r_B) R)
    (advBase1PC (r_B := r_B) R) (qHandler1PC (r_B := r_B) R) (hHandler1PC (r_B := r_B) R)
    (rLeaves1 (r_B := r_B) R) hSubGe rfl rfl hP_sub hP_ab hP_adv hP_len
    (hV _ (by pc1_omega) (by pc1_omega)) (hV _ (by pc1_omega) (by pc1_omega))
    (rLeaves3_valid hD_init hD_pre hD_cd) fun pc hpc hBootGe hLtSub => ?_
  change GQInertInstr boot1DonePC (shcrBlocks1 R p_B) _
  by_cases hLtInit : pc < initPhase1PC
  · have hD_pi := hD boot1DonePC 19 le_rfl (by pc1_omega)
    refine gqInert_of_progAllowed ?_ hP_preI hpc hBootGe (by rw [segPreInit1_length]; pc1_omega)
    dsimp only [segPreInit1]
    exact progAllowed_append (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, mRegPaused, mRegQF, mRegSaveQBase, mRegSaveIn2Base,
        gqOK 31, gqOK 44, gqOK 45, gqOK 46])
      (copyWordsCode_progAllowed_mprim 0 P.bankBase P.saveLowWords 278 (gqDisj_sub hD_pi (by decide) (by decide))))
      (zeroFixedWordsCode_progAllowed 0 P.saveLowWords 287 (gqDisj_sub hD_pi (by decide) (by decide)))
  · by_cases hLtPI : pc < postInit1PC (r_B := r_B) R
    · exact rPhase_inert_before_sub hD_init (hV _ (by pc1_omega) (by pc1_omega)) hSubV hAbVal
        hP_init hpc (by omega) (by dsimp [postInit1PC] at hLtPI; exact hLtPI)
    · by_cases hLtQH : pc < qHandler1PC (r_B := r_B) R
      · exact gqInert_of_progAllowed (by simp [ProgAllowed, InstrAllowed, hAdvVal])
          hP_pi hpc (by omega) (by rw [List.length_singleton]; dsimp [qHandler1PC] at hLtQH; omega)
      · by_cases hLtPre : pc < prePhase1PC (r_B := r_B) R
        · have hD_qh := hD (qHandler1PC (r_B := r_B) R) 192 (by pc1_omega) (by pc1_omega)
          refine gqInert_of_progAllowed ?_ hP_qh hpc (by omega) (by rw [segQHandler1_length]; dsimp [prePhase1PC] at hLtPre; omega)
          dsimp only [segQHandler1]
          exact progAllowed_append
            (by simp [ProgAllowed, InstrAllowed, mRegTmp, mRegPaused, mRegQF, gqOK 1, gqOK 31, gqOK 44,
              gqValidTarget_of_disjRange hD_qh (u := 3) (by decide),
              gqValidTarget_of_disjRange hD_qh (u := 8) (by decide),
              hV (cdPhase1PC (r_B := r_B) R) (by pc1_omega) (by pc1_omega)])
            (prepKeyIndForRCode_progAllowed _ _ _ (gqDisj_sub hD_qh (by omega) (by omega)) hAbVal
              (hV (prePhase1PC (r_B := r_B) R) (by pc1_omega) (by pc1_omega)))
        · by_cases hLtPP : pc < postPre1PC (r_B := r_B) R
          · exact rPhase_inert_before_sub hD_pre (hV _ (by pc1_omega) (by pc1_omega)) hSubV hAbVal
              hP_pre hpc (by omega) (by dsimp [postPre1PC] at hLtPP; exact hLtPP)
          · by_cases hLtHH : pc < hHandler1PC (r_B := r_B) R
            · have hD_pp := hD (postPre1PC (r_B := r_B) R) 366 (by pc1_omega) (by pc1_omega)
              refine gqInert_of_progAllowed ?_ hP_pp hpc (by omega) (by rw [segPostPre1_length]; dsimp [hHandler1PC] at hLtHH; omega)
              dsimp only [segPostPre1]
              exact progAllowed_append (progAllowed_append (progAllowed_append
                (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
                  (by simp [ProgAllowed, InstrAllowed, mRegW, mRegTmp, mRegPaused, gqOK 0, gqOK 1, gqOK 31,
                    hAbVal, gqValidTarget_of_disjRange hD_pp (u := 165) (by decide)])
                  (copyWordsCode_progAllowed_mprim 0 P.saveLowBase P.saveLowWords _ (gqDisj_sub hD_pp (by omega) (by omega))))
                  (dropBit1Code_progAllowed mRegROutR mRegRLen mRegStageRO _ (gqDisj_sub hD_pp (by omega) (by omega))))
                  (by simp [ProgAllowed, InstrAllowed, mRegRLen, gqOK 26]))
                  (dropBit1Code_progAllowed mRegROutR mRegRLen mRegStageRO _ (gqDisj_sub hD_pp (by omega) (by omega))))
                  (by simp [ProgAllowed, InstrAllowed, mRegTmp, mRegRLen, gqOK 1, gqOK 26,
                    gqValidTarget_of_disjRange hD_pp (u := 318) (by decide),
                    gqValidTarget_of_disjRange hD_pp (u := 320) (by decide)]))
                  (concatRespToACode_progAllowed mRegStageRO _ (gqDisj_sub hD_pp (by omega) (by omega))))
                  (by simp [ProgAllowed, InstrAllowed, hDispVal])
            · by_cases hLtCD : pc < cdPhase1PC (r_B := r_B) R
              · exact gqInert_of_progAllowed
                  (by simp [segHHandler1, ProgAllowed, InstrAllowed, mRegW, mRegTmp, mRegPaused,
                    gqOK 0, gqOK 1, gqOK 31])
                  hP_hh hpc (by omega) (by rw [segHHandler1_length]; dsimp [cdPhase1PC] at hLtCD; omega)
              · by_cases hLtPCD : pc < postCD1PC (r_B := r_B) R
                · exact rPhase_inert_before_sub hD_cd (hV _ (by pc1_omega) (by pc1_omega)) hSubV hAbVal
                    hP_cd hpc (by omega) (by dsimp [postCD1PC] at hLtPCD; exact hLtPCD)
                · exact gqInert_of_progAllowed (by simp [ProgAllowed, InstrAllowed])
                    hP_pcd hpc (by omega) (by rw [List.length_singleton]; dsimp [rQuerySub1PC] at hLtSub; omega)

theorem wellFormedGQProg_prog2 (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) :
    WellFormedGQProg boot2DonePC (abort2PC (r_B := r_B) R) (shcrBlocks2 R p_B)
      (mprimShcrProg2 P R p_B) := by
  obtain ⟨_, hP_ent, hP_res, hP_pr, hP_qh, hP_post, hP_pp, hP_hh, hP_fp, hP_fin, hP_pf,
    hP_sub, hP_ab, hP_adv, hP_len⟩ := mprimShcrProg2_segments P R p_B
  generalize mprimShcrProg2 P R p_B = prog at *
  have hSA : rQuerySub2PC (r_B := r_B) R + 147 ≤ advBase2PC (r_B := r_B) R := by pc2_omega
  have hD : ∀ base len, boot2DonePC ≤ base → base + len ≤ rQuerySub2PC (r_B := r_B) R →
      GQDisjRange boot2DonePC (shcrBlocks2 R p_B) base len := fun b l h1 h2 =>
    disjRange_before_sub_gen p_B hSA b l h1 (by omega)
  have hV : ∀ t, boot2DonePC ≤ t → t ≤ rQuerySub2PC (r_B := r_B) R →
      GQValidTarget boot2DonePC (shcrBlocks2 R p_B) t := fun t h1 h2 =>
    validTarget_before_sub_gen p_B hSA t h1 (by omega)
  have hSubGe : boot2DonePC ≤ rQuerySub2PC (r_B := r_B) R := by pc2_omega
  obtain ⟨hAbVal, _, hDispVal⟩ :
      GQValidTarget boot2DonePC (shcrBlocks2 R p_B) (abort2PC (r_B := r_B) R) ∧
      GQValidTarget boot2DonePC (shcrBlocks2 R p_B) (advBase2PC (r_B := r_B) R) ∧
      GQValidTarget boot2DonePC (shcrBlocks2 R p_B) (advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B) :=
    shcrBlocks_valid_targets (r_R := R.r) (ab := abort2PC (r_B := r_B) R) p_B hSubGe (by pc2_omega) rfl
  have hD_res := hD resPhase2PC (rPhaseCompiledLen (r_B := r_B) R.resumeP) (by pc2_omega) (by pc2_omega)
  have hD_post := hD (postPhase2PC (r_B := r_B) R) (rPhaseCompiledLen (r_B := r_B) R.handlePostP) (by pc2_omega) (by pc2_omega)
  have hD_fin := hD (finPhase2PC (r_B := r_B) R) (rPhaseCompiledLen (r_B := r_B) R.finishP) (by pc2_omega) (by pc2_omega)
  have hSubV := hV _ hSubGe le_rfl
  have hFPV := hV (finPrep2PC (r_B := r_B) R) (by pc2_omega) (by pc2_omega)
  refine shcr_wellFormedGQProg_gen P p_B boot2DonePC (rQuerySub2PC (r_B := r_B) R) (abort2PC (r_B := r_B) R)
    (advBase2PC (r_B := r_B) R) (qHandler2PC (r_B := r_B) R) (hHandler2PC (r_B := r_B) R)
    (rLeaves2 (r_B := r_B) R) hSubGe rfl rfl hP_sub hP_ab hP_adv hP_len
    (hV _ (by pc2_omega) (by pc2_omega)) (hV _ (by pc2_omega) (by pc2_omega))
    (rLeaves3_valid hD_res hD_post hD_fin) fun pc hpc hBootGe hLtSub => ?_
  change GQInertInstr boot2DonePC (shcrBlocks2 R p_B) _
  by_cases hLtRes : pc < resPhase2PC
  · have hD_ent := hD 276 39 (by decide) (by pc2_omega)
    refine gqInert_of_progAllowed ?_ hP_ent hpc hBootGe (by rw [segEntry2_length]; pc2_omega)
    dsimp only [segEntry2]
    exact progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append (progAllowed_append
      (by simp [ProgAllowed, InstrAllowed, mRegQF, mRegSaveQBase, mRegSaveIn2Base, mRegIn2Len, hAbVal,
        gqOK 44, gqOK 45, gqOK 46, gqOK 47])
      (copyWordsCode_progAllowed_mprim 1 P.saveIn2Base P.saveLowWords 281 (gqDisj_sub hD_ent (by decide) (by decide))))
      (by simp [ProgAllowed, InstrAllowed, mRegRPtr, gqOK 25, hFPV,
        show GQValidTarget boot2DonePC (shcrBlocks2 R p_B) 292 from gqValidTarget_of_disjRange hD_ent (u := 16) (by decide)]))
      (copyDynWordsCode_progAllowed mRegOne mRegIn2Len mRegRPtr 294 (gqDisj_sub hD_ent (by decide) (by decide))))
      (copyWordsCode_progAllowed_mprim P.saveLowBase 0 P.saveLowWords 305 (gqDisj_sub hD_ent (by decide) (by decide))))
      (by simp [ProgAllowed, InstrAllowed,
        show GQValidTarget boot2DonePC (shcrBlocks2 R p_B) resPhase2PC from gqValidTarget_of_disjRange hD_ent (u := 39) (by decide)])
  · by_cases hLtPR : pc < postRes2PC (r_B := r_B) R
    · exact rPhase_inert_before_sub hD_res (hV _ (by pc2_omega) (by pc2_omega)) hSubV hAbVal
        hP_res hpc (by omega) (by dsimp [postRes2PC] at hLtPR; exact hLtPR)
    · by_cases hLtQH : pc < qHandler2PC (r_B := r_B) R
      · exact gqInert_of_progAllowed
          (deliverResp2Code_progAllowed P.nCap _ _ (hD _ 53 (by pc2_omega) (by pc2_omega)) hDispVal)
          hP_pr hpc (by omega) (by rw [deliverResp2Code_length]; dsimp [qHandler2PC] at hLtQH; omega)
      · by_cases hLtPost : pc < postPhase2PC (r_B := r_B) R
        · have hD_qh := hD (qHandler2PC (r_B := r_B) R) 189 (by pc2_omega) (by pc2_omega)
          refine gqInert_of_progAllowed ?_ hP_qh hpc (by omega) (by rw [segQHandler2_length]; dsimp [postPhase2PC] at hLtPost; omega)
          dsimp only [segQHandler2]
          exact progAllowed_append
            (by simp [ProgAllowed, InstrAllowed, mRegPaused, mRegQF, gqOK 31, gqOK 44,
              gqValidTarget_of_disjRange hD_qh (u := 3) (by decide),
              gqValidTarget_of_disjRange hD_qh (u := 5) (by decide), hFPV])
            (prepKeyIndForRCode_progAllowed _ _ _ (gqDisj_sub hD_qh (by omega) (by omega)) hAbVal
              (hV _ (by pc2_omega) (by pc2_omega)))
        · by_cases hLtPP : pc < postPost2PC (r_B := r_B) R
          · exact rPhase_inert_before_sub hD_post (hV _ (by pc2_omega) (by pc2_omega)) hSubV hAbVal
              hP_post hpc (by omega) (by dsimp [postPost2PC] at hLtPP; exact hLtPP)
          · by_cases hLtHH : pc < hHandler2PC (r_B := r_B) R
            · exact gqInert_of_progAllowed
                (deliverResp2Code_progAllowed P.nCap _ _ (hD _ 53 (by pc2_omega) (by pc2_omega)) hDispVal)
                hP_pp hpc (by omega) (by rw [deliverResp2Code_length]; dsimp [hHandler2PC] at hLtHH; omega)
            · by_cases hLtFP : pc < finPrep2PC (r_B := r_B) R
              · exact gqInert_of_progAllowed (by simp [ProgAllowed, InstrAllowed, mRegW, mRegPaused, gqOK 0, gqOK 31])
                  hP_hh hpc (by omega) (by simp only [List.length_cons, List.length_nil]; dsimp [finPrep2PC] at hLtFP; omega)
              · by_cases hLtFin : pc < finPhase2PC (r_B := r_B) R
                · have hD_fp := hD (finPrep2PC (r_B := r_B) R) 300 (by pc2_omega) (by pc2_omega)
                  refine gqInert_of_progAllowed ?_ hP_fp hpc (by omega) (by rw [segFinPrep2_length]; dsimp [finPhase2PC] at hLtFin; omega)
                  dsimp only [segFinPrep2]
                  exact progAllowed_append (progAllowed_append (progAllowed_append
                    (by simp [ProgAllowed, InstrAllowed, mRegTmp, mRegRPtr, gqOK 1, gqOK 25,
                      gqValidTarget_of_disjRange hD_fp (u := 153) (by decide),
                      gqValidTarget_of_disjRange hD_fp (u := 5) (by decide)])
                    (prependBit1Code_progAllowed mRegSaveIn2Base mRegIn2Len mRegRPtr true _ (gqDisj_sub hD_fp (by omega) (by omega))))
                    (by simp [ProgAllowed, InstrAllowed, gqValidTarget_of_disjRange hD_fp (u := 300) (by decide)]))
                    (prependBit1Code_progAllowed mRegSaveIn2Base mRegIn2Len mRegRPtr false _ (gqDisj_sub hD_fp (by omega) (by omega)))
                · by_cases hLtPF : pc < postFin2PC (r_B := r_B) R
                  · exact rPhase_inert_before_sub hD_fin (hV _ (by pc2_omega) (by pc2_omega)) hSubV hAbVal
                      hP_fin hpc (by omega) (by dsimp [postFin2PC] at hLtPF; exact hLtPF)
                  · exact gqInert_of_progAllowed (by simp [ProgAllowed, InstrAllowed])
                      hP_pf hpc (by omega) (by rw [List.length_singleton]; dsimp [rQuerySub2PC] at hLtSub; omega)

/-! ### `IsQueryBoundP` & `KemShCrAdv.Bounded` Corollaries -/

private theorem mprimSessSound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {r_R r_B w : ℕ} (hw : 1 ≤ w) (subPC : ℕ)
    (blocks : List (GQBlock r_R r_B))
    (hMem : ∀ b ∈ blocks, b = rPrimCoreGQBlock r_R r_B .primOnly subPC ∨ b.cls = 1) :
    ∀ b ∈ blocks, S_cls_sess b.cls = false →
      ∀ (mem : ℕ → ℕ) (addr len : ℕ) (q : (MPrimGA ℓ Pt).Domain) (rem : List Bool),
        mem addr &&& b.mask.val = b.tag.val →
        BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (unpackWords w mem addr len) = some (q, rem) →
        decide (q matches .inr _) = true → False := by
  intro b hb hCls mem addr len q rem hMask hDec hP
  rcases hMem b hb with rfl | hCls1
  · dsimp only [rPrimCoreGQBlock] at hMask
    cases len with
    | zero =>
        rw [List.eq_nil_of_length_eq_zero (unpackWords_length (by omega) mem addr 0)] at hDec
        cases hDec
    | succ len' =>
        have hBit0 : (unpackWords w mem addr (len' + 1))[0]'(by rw [unpackWords_length (by omega)]; omega) = false := by
          rw [unpackWords_getElem (by omega) mem addr (len' + 1) 0 (by omega)]
          simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod]
          rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, hMask]; rfl
        rcases hU : unpackWords w mem addr (len' + 1) with _ | ⟨hd, tl⟩
        · have := congrArg List.length hU; rw [unpackWords_length (by omega), List.length_nil] at this; omega
        · have hhd : hd = false := by simpa [hU] using hBit0
          subst hhd; rw [hU] at hDec
          change (BitCodec.decode (α := PrimQuery) tl).map (fun (a, tail) => ((Sum.inl a : (MPrimGA ℓ Pt).Domain), tail)) = some (q, rem) at hDec
          rcases hd' : BitCodec.decode (α := PrimQuery) tl with _ | ⟨pq, rem'⟩
          · simp [hd'] at hDec
          · simp only [hd', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hDec
            obtain ⟨rfl, _⟩ := hDec; simp at hP
  · rw [hCls1] at hCls; simp [S_cls_sess] at hCls

private theorem mprimAllSound {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {r_R r_B w : ℕ} (subPC : ℕ) (blocks : List (GQBlock r_R r_B))
    (hMem : ∀ b ∈ blocks, b = rPrimCoreGQBlock r_R r_B .primOnly subPC ∨ b.cls = 1) :
    ∀ b ∈ blocks, S_cls_all b.cls = false →
      ∀ (mem : ℕ → ℕ) (addr len : ℕ) (q : (MPrimGA ℓ Pt).Domain) (rem : List Bool),
        mem addr &&& b.mask.val = b.tag.val →
        BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (unpackWords w mem addr len) = some (q, rem) →
        (fun _ : (MPrimGA ℓ Pt).Domain => true) q = true → False := by
  intro b hb hCls; rcases hMem b hb with rfl | hCls1
  · simp [rPrimCoreGQBlock, S_cls_all] at hCls
  · rw [hCls1] at hCls; simp [S_cls_all] at hCls

private theorem shcrBlocks_cls_gen {r_R r_B : ℕ} (sub adv : ℕ) (p_B : RAMProgram r_B) :
    ∀ b ∈ rPrimCoreGQBlock r_R r_B .primOnly sub :: advMPrimGQBlocks (r_R := r_R) .shifted adv p_B,
      b = rPrimCoreGQBlock r_R r_B .primOnly sub ∨ b.cls = 1 := fun b hb =>
  (List.mem_cons.1 hb).elim Or.inl (fun hbAdv => Or.inr (advMPrimGQBlocksAux_range .shifted _ _ b hbAdv).2.2.1)

private theorem ramLoad_pc_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c₀ : RAMCfg r}
    (h : ramLoad w snap bs = some c₀) : c₀.pc = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; injection h with hEq; rw [← hEq]

private theorem isQueryBoundP_mprimShcr_gen (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {r_R r_B w T_H bootDone ab capTotal : ℕ}
    {S_cls : Fin 4 → Bool} {pred : (MPrimGA ℓ Pt).Domain → Bool}
    {blocks : List (GQBlock r_R r_B)} {prog : RAMProgram (mprimRegs r_R r_B)}
    {BootInv : RAMCfg (mprimRegs r_R r_B) → Prop}
    (hBoot : GQBootOK (MPrimGA ℓ Pt) w T_H prog S_cls capTotal bootDone BootInv)
    (hWF : WellFormedGQProg bootDone ab blocks prog)
    (hSound : ∀ b ∈ blocks, S_cls b.cls = false →
      ∀ (mem : ℕ → ℕ) (addr len : ℕ) (q : (MPrimGA ℓ Pt).Domain) (rem : List Bool),
        mem addr &&& b.mask.val = b.tag.val →
        BitCodec.decode (α := (MPrimGA ℓ Pt).Domain) (unpackWords w mem addr len) = some (q, rem) →
        pred q = true → False)
    (hInit : ∀ c : RAMCfg (mprimRegs r_R r_B), c.pc = 0 → BootInv c)
    (st : RAMSnapshot (mprimRegs r_R r_B)) (bs : List Bool) :
    IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none prog T_H st bs)
      (fun q => liftPred pred q = true) capTotal :=
  isQueryBoundP_evalRAMPhase_of_cfgBudget
    (cfgQueryBudget_of_guardedBlocks (MPrimGA ℓ Pt) S_cls pred hBoot hWF hSound)
    fun c hc => by
      have hpc := ramLoad_pc_zero hc; have hpos := hBoot.bootDone_pos
      exact ⟨by unfold GQCapInv; simp [hpc, hpos, hInit c hpc], by unfold GQBudget; simp [hpc, hpos]⟩

theorem isQueryBoundP_mprimShcrChooseW_sess (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (P : MPrimShcrParams) (hw : 1 ≤ P.w)
    (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B) (T_H : ℕ)
    (ps : Bytes × Bytes) :
    IsQueryBoundP (mprimShcrChooseW ℓ Pt P R p_B T_H ps)
      (fun q => q matches .inr (.inr _)) P.cAdvK := by
  dsimp only [mprimShcrChooseW]; rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp [liftPred] at hq ⊢)
    (isQueryBoundP_mprimShcr_gen ℓ Pt
      (gqBootOK_segBoot1 (maxTime := T_H) P S_cls_sess P.cAdvK (mprimShcrProg1_segments P R p_B).1 (by simp [S_cls_sess]))
      (wellFormedGQProg_prog1 P R p_B)
      (mprimSessSound hw (rQuerySub1PC R) (shcrBlocks1 R p_B) (shcrBlocks_cls_gen _ _ p_B))
      (fun c hpc => by simp [BootInv1, hpc]) _ _)

theorem isQueryBoundP_mprimShcrFindW_sess (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (P : MPrimShcrParams) (hw : 1 ≤ P.w)
    (R : TwoStageRAMTransducer) {r_B : ℕ} (p_B : RAMProgram r_B) (T_H : ℕ)
    (st : RAMSnapshot (mprimRegs R.r r_B)) (sc : Bytes × Bytes) :
    IsQueryBoundP (mprimShcrFindW ℓ Pt P R p_B T_H st sc)
      (fun q => q matches .inr (.inr _)) P.cAdvK := by
  dsimp only [mprimShcrFindW]; rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp [liftPred] at hq ⊢)
    (isQueryBoundP_mprimShcr_gen ℓ Pt
      (gqBootOK_segBoot2 (maxTime := T_H) P S_cls_sess P.cAdvK (mprimShcrProg2_segments P R p_B).1 (by simp [S_cls_sess]))
      (wellFormedGQProg_prog2 P R p_B)
      (mprimSessSound hw (rQuerySub2PC R) (shcrBlocks2 R p_B) (shcrBlocks_cls_gen _ _ p_B))
      (fun c hpc => by simp [BootInv2, hpc]) _ _)

private theorem isQueryBoundP_liftCoins_prim_cont {α β : Type} (M : ProbComp α)
    (K : α → OracleComp PrimBaseSpec β) {Q : ℕ}
    (hK : ∀ a, IsQueryBoundP (K a) (fun q => isPrimQuery₀ q = true) Q) :
    IsQueryBoundP
      (simulateQ (fun u => (query (spec := PrimBaseSpec) (.inl u) :
          OracleComp PrimBaseSpec (unifSpec u))) M >>= K)
      (fun q => isPrimQuery₀ q = true) Q := by
  induction M using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, pure_bind]; exact hK a
  | query_bind u mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query, bind_assoc]
      change IsQueryBoundP (liftM (PrimBaseSpec.query (.inl u)) >>= _) _ Q
      rw [isQueryBoundP_query_bind_iff]
      simp only [show isPrimQuery₀ (.inl u) = false from rfl, Bool.false_eq_true, not_false_eq_true,
        true_or, ↓reduceIte, true_and]; exact ih

private theorem isQueryBoundP_routeMPrimToPrimBase_prim (ℓ : ℕ) (Pt : Type)
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (sP : SessPrimBundle ℓ Pt) {α : Type} (X : OracleComp (unifSpec + MPrimGA ℓ Pt) α) :
    ∀ {Q : ℕ},
      IsQueryBoundP X (fun q => liftPred (fun _ : (MPrimGA ℓ Pt).Domain => true) q = true) Q →
      IsQueryBoundP (simulateQ (routeMPrimToPrimBase ℓ Pt sP) X)
        (fun q => isPrimQuery₀ q = true) Q := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro Q _; simp
  | query_bind t mx ih =>
      intro Q hQ; rw [isQueryBoundP_query_bind_iff] at hQ; rw [simulateQ_bind, simulateQ_spec_query]
      rcases t with u | (pq | spq)
      · dsimp only [routeMPrimToPrimBase]
        change IsQueryBoundP (liftM (PrimBaseSpec.query (.inl u)) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]
        simp only [show isPrimQuery₀ (.inl u) = false from rfl, Bool.false_eq_true, not_false_eq_true,
          true_or, ↓reduceIte, true_and]
        exact fun v => ih v (by simpa only [show liftPred (fun _ => true) (.inl u) = false from rfl, Bool.false_eq_true, ↓reduceIte] using hQ.2 v)
      · dsimp only [routeMPrimToPrimBase]
        have hPos : 0 < Q := hQ.1.elim (fun h => False.elim (h rfl)) id
        change IsQueryBoundP (liftM (PrimBaseSpec.query (.inr pq)) >>= _) _ Q
        rw [isQueryBoundP_query_bind_iff]
        simp only [show isPrimQuery₀ (.inr pq) = true from rfl, ↓reduceIte]
        exact ⟨Or.inr hPos, fun a => ih a (by simpa only [show liftPred (fun _ => true) (Sum.inr (Sum.inl pq)) = true from rfl, ↓reduceIte] using hQ.2 a)⟩
      · dsimp only [routeMPrimToPrimBase]
        exact isQueryBoundP_liftCoins_prim_cont _ _ fun a =>
          isQueryBoundP_mono_nat (ih a (by simpa only [show liftPred (fun _ => true) (Sum.inr (Sum.inr spq)) = true from rfl, ↓reduceIte] using hQ.2 a)) (Nat.sub_le Q 1)

/-- **`mkMPrimShcrNat` is unconditionally `Bounded`** (including on arbitrary unreachable `st`). -/
theorem mkMPrimShcrNat_bounded (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (sP : SessPrimBundle ℓ Pt)
    (P : MPrimShcrParams) (R : TwoStageRAMTransducer) {r_B : ℕ}
    (p_B : RAMProgram r_B) (T_H : ℕ) :
    (mkMPrimShcrNat ℓ Pt sP P R p_B T_H).Bounded :=
  ⟨fun pk sk => isQueryBoundP_routeMPrimToPrimBase_prim ℓ Pt sP _ (by
      dsimp only [mkMPrimShcrNat, mprimShcrChooseW]; rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_mprimShcr_gen ℓ Pt
        (gqBootOK_segBoot1 (maxTime := T_H) P S_cls_all (P.q_prim + P.cAdvK)
          (mprimShcrProg1_segments P R p_B).1 (by simp [S_cls_all]))
        (wellFormedGQProg_prog1 P R p_B)
        (mprimAllSound (rQuerySub1PC R) (shcrBlocks1 R p_B) (shcrBlocks_cls_gen _ _ p_B))
        (fun c hpc => by simp [BootInv1, hpc]) _ _),
   fun st ss ct => isQueryBoundP_routeMPrimToPrimBase_prim ℓ Pt sP _ (by
      dsimp only [mkMPrimShcrNat, mprimShcrFindW]; rw [isQueryBoundP_map_iff]
      exact isQueryBoundP_mprimShcr_gen ℓ Pt
        (gqBootOK_segBoot2 (maxTime := T_H) P S_cls_all (P.q_prim + P.cAdvK)
          (mprimShcrProg2_segments P R p_B).1 (by simp [S_cls_all]))
        (wellFormedGQProg_prog2 P R p_B)
        (mprimAllSound (rQuerySub2PC R) (shcrBlocks2 R p_B) (shcrBlocks_cls_gen _ _ p_B))
        (fun c hpc => by simp [BootInv2, hpc]) _ _)⟩

/-! ## §3. Unconditional `r_B`-Unbounded `ramProgramBits` Bound (`mprimShcrProg12_ramProgramBits_le`) -/

/-- Tighter instruction-bit predicate (`≤ 140` bits/instr) for glue segments. -/
@[expose] def InstrSys40 {r_R r_B : ℕ} : RAMInstr (mprimRegs r_R r_B) → Prop
  | .const d v => d.val < 512 ∧ v < 2 ^ 40
  | .copy d s => d.val < 512 ∧ s.val < 512
  | .load d s => d.val < 512 ∧ s.val < 512
  | .store d s => d.val < 512 ∧ s.val < 512
  | .rand d s => d.val < 512 ∧ s.val < 512
  | .halt d s => d.val < 512 ∧ s.val < 512
  | .bin _ d i j => d.val < 512 ∧ i.val < 512 ∧ j.val < 512
  | .jump t => t < 2 ^ 40
  | .branch (.eq i j) t => i.val < 512 ∧ j.val < 512 ∧ t < 2 ^ 40
  | .branch (.lt i j) t => i.val < 512 ∧ j.val < 512 ∧ t < 2 ^ 40
  | .query p l o n => p.val < 512 ∧ l.val < 512 ∧ o.val < 512 ∧ n.val < 512
  | .macro _ _ _ _ _ => False

private theorem instrSys198_branch_eq {r_R r_B : ℕ} {i j : Fin (mprimRegs r_R r_B)} {t : ℕ} :
    InstrSys198 (.branch (.eq i j) t) ↔ i.val < 512 ∧ j.val < 512 ∧ t < 2 ^ 198 := Iff.rfl
private theorem instrSys198_branch_lt {r_R r_B : ℕ} {i j : Fin (mprimRegs r_R r_B)} {t : ℕ} :
    InstrSys198 (.branch (.lt i j) t) ↔ i.val < 512 ∧ j.val < 512 ∧ t < 2 ^ 198 := Iff.rfl

private theorem all_append {α : Type} {P : α → Prop} {xs ys : List α} :
    (∀ x ∈ xs ++ ys, P x) ↔ (∀ x ∈ xs, P x) ∧ (∀ x ∈ ys, P x) :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun x hx => h x (List.mem_append_right _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_append.1 hx).elim (h1 x) (h2 x)⟩

private theorem all_cons {α : Type} {P : α → Prop} {a : α} {xs : List α} :
    (∀ x ∈ a :: xs, P x) ↔ P a ∧ ∀ x ∈ xs, P x :=
  ⟨fun h => ⟨h a (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩,
   fun ⟨h1, h2⟩ x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ h1) (h2 x)⟩

private theorem all_nil {α : Type} {P : α → Prop} : (∀ x ∈ ([] : List α), P x) ↔ True :=
  ⟨fun _ => trivial, fun _ _ hx => by cases hx⟩

local syntax "split_and" : tactic
local macro_rules
  | `(tactic| split_and) => `(tactic| first | exact True.intro | (apply And.intro <;> split_and) | skip)

local macro "split_sys" : tactic => `(tactic| (
  repeat (first | rw [all_append] | rw [all_cons] | rw [all_nil] | rw [instrSys198_branch_eq] | rw [instrSys198_branch_lt])
  dsimp only [InstrSys40, InstrSys198, mCapReg, mRegW, mRegTmp, mRegSrc, mRegDst, mRegOne,
    mRegEnd, mRegZero, mRegMask, mRegWSub1, mRegHiBit, mRegWidth, mRegBank, mRegBankSz,
    mRegStageRI, mRegStageRO, mRegStageBI, mRegStageBO, mRegCarry, mRegAVal, mRegAPtr,
    mRegALen, mRegAOut, mRegRPtr, mRegRLen, mRegROutR, mRegPaused,
    mRegRem0, mRegRem1, mRegQSaveL, mRegStreamIdx, mRegStreamT1, mRegStreamT2,
    mRegAbortPtr, mRegQF, mRegSaveQBase, mRegSaveIn2Base, mRegIn2Len,
    mRegConst, mSys]
  split_and
))

private theorem ramInstrBits_le_140_of_sys40 {r_R r_B : ℕ} {instr : RAMInstr (mprimRegs r_R r_B)}
    (h : InstrSys40 instr) : ramInstrBits instr ≤ 140 := by
  have hR : ∀ {x : ℕ}, x < 512 → natFieldBits x ≤ 20 := fun hx => natFieldBits_le_of_lt_pow (k := 9) hx
  have hT : ∀ {x : ℕ}, x < 2 ^ 40 → natFieldBits x ≤ 82 := fun hx => natFieldBits_le_of_lt_pow (k := 40) hx
  cases instr with
  | const d v => have := hR h.1; have := hT h.2; simp [ramInstrBits]; omega
  | copy d s | load d s | store d s | rand d s | halt d s => have := hR h.1; have := hR h.2; simp [ramInstrBits]; omega
  | bin _ d i j => have := hR h.1; have := hR h.2.1; have := hR h.2.2; simp [ramInstrBits]; omega
  | jump t => have := hT h; simp [ramInstrBits]; omega
  | branch cnd t =>
      cases cnd with
      | eq i j | lt i j => have := hR h.1; have := hR h.2.1; have := hT h.2.2; simp [ramInstrBits]; omega
  | query p l o n => have := hR h.1; have := hR h.2.1; have := hR h.2.2.1; have := hR h.2.2.2; simp [ramInstrBits]; omega
  | «macro» _ _ _ _ _ => exact False.elim h

private theorem progSys40_sum_le {r_R r_B : ℕ} {seg : RAMProgram (mprimRegs r_R r_B)}
    (h : ∀ instr ∈ seg, InstrSys40 instr) :
    (seg.map ramInstrBits).sum ≤ 140 * seg.length := by
  induction seg with
  | nil => simp
  | cons hd tl ih =>
      have := ramInstrBits_le_140_of_sys40 (h hd (List.mem_cons_self ..))
      have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem initByteConstsAux_sys40 {r_R r_B : ℕ} :
    ∀ n ≤ 256, ∀ instr ∈ KeyIndMPrimLink.initByteConstsAux (r_R := r_R) (r_B := r_B) n, InstrSys40 instr
  | 0, _, _, hm => by simp [KeyIndMPrimLink.initByteConstsAux] at hm
  | n + 1, hn, instr, hm => by
      have hk : 256 - (n + 1) < 256 := by omega
      rw [KeyIndMPrimLink.initByteConstsAux] at hm
      simp only [hk, ↓reduceDIte, List.mem_cons] at hm
      rcases hm with rfl | hrest
      · exact ⟨by simp [mRegConst, mSys]; omega, by omega⟩
      · exact initByteConstsAux_sys40 n (by omega) instr hrest

private theorem fixedBinDispatch_length_local {r_R r_B : ℕ} (regKey : Fin (mprimRegs r_R r_B)) :
    ∀ (d lo basePC : ℕ) (ts : List ℕ) (dflt : ℕ), lo + 2 ^ d ≤ 256 →
      (KeyIndMPrimLink.fixedBinDispatch (r_R := r_R) (r_B := r_B) regKey d lo basePC ts dflt).length = 2 ^ (d + 1) - 1
  | 0, _, _, _, _, _ => rfl
  | d + 1, lo, basePC, ts, dflt, hbound => by
      have : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hmid : lo + 2 ^ d < 256 := by omega
      simp only [KeyIndMPrimLink.fixedBinDispatch, hmid, ↓reduceDIte, List.length_append, List.length_singleton]
      rw [fixedBinDispatch_length_local regKey d (lo + 2 ^ d) _ _ _ (by omega),
          fixedBinDispatch_length_local regKey d lo _ _ _ (by omega)]
      have : 1 ≤ 2 ^ (d + 1) := Nat.pow_pos (by decide)
      have : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega

private theorem rQuerySitesAux_pc_lt_local {r_R : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_R)) (s : ℕ × Fin r_R × Fin r_R × Fin r_R × Fin r_R),
      s ∈ KeyIndMPrimLink.rQuerySitesAux pc xs → s.1 < pc + xs.length
  | _, [], _, hs => by simp [KeyIndMPrimLink.rQuerySitesAux] at hs
  | pc, instr :: rest, s, hs => by
      cases instr with
      | query _ _ _ _ =>
          simp only [KeyIndMPrimLink.rQuerySitesAux, List.mem_cons] at hs
          rcases hs with rfl | hs
          · simp
          · have := rQuerySitesAux_pc_lt_local (pc + 1) rest s hs; simp; omega
      | _ =>
          simp only [KeyIndMPrimLink.rQuerySitesAux] at hs
          have := rQuerySitesAux_pc_lt_local (pc + 1) rest s hs; simp; omega

private theorem fixedBinDispatch_sys40 {r_R r_B : ℕ} (regKey : Fin (mprimRegs r_R r_B))
    (hKey : regKey.val < 512) :
    ∀ (d lo basePC : ℕ) (ts : List ℕ) (dflt : ℕ),
      lo + 2 ^ d ≤ 256 → basePC + (2 ^ (d + 1) - 1) < 2 ^ 40 →
      (∀ t ∈ ts, t < 2 ^ 40) → dflt < 2 ^ 40 →
      ∀ instr ∈ KeyIndMPrimLink.fixedBinDispatch regKey d lo basePC ts dflt, InstrSys40 instr
  | 0, _, _, ts, dflt, _, _, hTs, hDflt, instr, hm => by
      rcases ts with _ | ⟨t, tl⟩ <;>
        (simp only [KeyIndMPrimLink.fixedBinDispatch, List.mem_singleton] at hm; subst hm)
      · exact hDflt
      · exact hTs t (List.mem_cons_self ..)
  | d + 1, lo, basePC, ts, dflt, hLo, hEnd, hTs, hDflt, instr, hm => by
      have : 1 ≤ 2 ^ d := Nat.pow_pos (by decide)
      have hpow1 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have : 1 ≤ 2 ^ (d + 1) := Nat.pow_pos (by decide)
      have hmid : lo + 2 ^ d < 256 := by omega
      simp only [KeyIndMPrimLink.fixedBinDispatch, hmid, ↓reduceDIte] at hm
      have hRLen := fixedBinDispatch_length_local (r_R := r_R) (r_B := r_B) regKey d
        (lo + 2 ^ d) (basePC + 1) (ts.drop (2 ^ d)) dflt (by omega)
      rcases List.mem_append.1 hm with hm12 | hmL
      · rcases List.mem_append.1 hm12 with hm0 | hmR
        · simp only [List.mem_singleton] at hm0; subst hm0
          exact ⟨hKey, by simp [mRegConst, mSys]; omega, by omega⟩
        · exact fixedBinDispatch_sys40 regKey hKey d (lo + 2 ^ d) (basePC + 1) (ts.drop (2 ^ d)) dflt
            (by omega) (by omega) (fun t ht => hTs t (List.mem_of_mem_drop ht)) hDflt instr hmR
      · exact fixedBinDispatch_sys40 regKey hKey d lo _ (ts.take (2 ^ d)) dflt
          (by omega) (by omega) (fun t ht => hTs t (List.mem_of_mem_take ht)) hDflt instr hmL

private theorem shiftLRepeat_sys40 {r_R r_B : ℕ} :
    ∀ n : ℕ, ∀ instr ∈ KeyIndMPrimLink.shiftLRepeat (r_R := r_R) (r_B := r_B) n, InstrSys40 instr
  | 0 => by dsimp only [KeyIndMPrimLink.shiftLRepeat]; split_sys
  | n + 1 => all_append.2 ⟨by dsimp only [KeyIndMPrimLink.shiftL1Step]; split_sys <;> omega,
      shiftLRepeat_sys40 n⟩

private theorem shiftRRepeat_sys40 {r_R r_B : ℕ} :
    ∀ n : ℕ, ∀ instr ∈ KeyIndMPrimLink.shiftRRepeat (r_R := r_R) (r_B := r_B) n, InstrSys40 instr
  | 0 => by dsimp only [KeyIndMPrimLink.shiftRRepeat]; split_sys
  | n + 1 => all_append.2 ⟨by dsimp only [KeyIndMPrimLink.shiftR1Step]; split_sys <;> omega,
      shiftRRepeat_sys40 n⟩

private theorem prependBitFromSrcCode_sys40 {r_R r_B : ℕ}
    (rLen rDst : Fin (mprimRegs r_R r_B)) (b₀ : Bool) (basePC : ℕ)
    (hL : rLen.val < 512) (hD : rDst.val < 512) (hEnd : basePC + 146 < 2 ^ 40) :
    ∀ instr ∈ KeyIndMPrimLink.prependBitFromSrcCode rLen rDst b₀ basePC, InstrSys40 instr := by
  have h1 : ∀ instr ∈ KeyIndMPrimLink.shiftL1Step (r_R := r_R) (r_B := r_B), InstrSys40 instr :=
    (all_append.1 (shiftLRepeat_sys40 1)).1
  have h8 : ∀ instr ∈ KeyIndMPrimLink.shiftL8Block (r_R := r_R) (r_B := r_B), InstrSys40 instr := by
    dsimp only [KeyIndMPrimLink.shiftL8Block]; repeat rw [all_append]
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩
  dsimp only [KeyIndMPrimLink.prependBitFromSrcCode, KeyIndMPrimLink.prependBitLoopCode]
  refine all_append.2 ⟨by split_sys <;> (first | omega | (cases b₀ <;> simp)),
    all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2
      ⟨by split_sys <;> omega, h8⟩, by split_sys <;> omega⟩,
      fixedBinDispatch_sys40 mRegEnd (by simp [mRegEnd, mSys]) 3 0 ((basePC + 6) + 67)
        (List.ofFn fun (r : Fin 8) => ((basePC + 6) + 82) + 8 * (7 - r.val))
        ((basePC + 6) + 138) (by decide) (by omega)
        (fun t ht => by rw [List.mem_ofFn] at ht; obtain ⟨r, rfl⟩ := ht; omega) (by omega)⟩,
      shiftLRepeat_sys40 7⟩, by split_sys <;> omega⟩⟩

private theorem prependBit1Code_sys40 {r_R r_B : ℕ}
    (rSrc rLen rDst : Fin (mprimRegs r_R r_B)) (b₀ : Bool) (basePC : ℕ)
    (hS : rSrc.val < 512) (hL : rLen.val < 512) (hD : rDst.val < 512) (hEnd : basePC + 147 < 2 ^ 40) :
    ∀ instr ∈ prependBit1Code rSrc rLen rDst b₀ basePC, InstrSys40 instr :=
  all_cons.2 ⟨⟨by simp [mRegSrc, mSys], hS⟩, prependBitFromSrcCode_sys40 rLen rDst b₀ (basePC + 1) hL hD (by omega)⟩

private theorem dropBit1Code_sys40 {r_R r_B : ℕ}
    (rSrc rLen rDst : Fin (mprimRegs r_R r_B)) (basePC : ℕ)
    (hS : rSrc.val < 512) (hL : rLen.val < 512) (hD : rDst.val < 512) (hEnd : basePC + 149 < 2 ^ 40) :
    ∀ instr ∈ dropBit1Code rSrc rLen rDst basePC, InstrSys40 instr := by
  have h1 : ∀ instr ∈ KeyIndMPrimLink.shiftR1Step (r_R := r_R) (r_B := r_B), InstrSys40 instr :=
    (all_append.1 (shiftRRepeat_sys40 1)).1
  have h8 : ∀ instr ∈ KeyIndMPrimLink.shiftR8Block (r_R := r_R) (r_B := r_B), InstrSys40 instr := by
    dsimp only [KeyIndMPrimLink.shiftR8Block]; repeat rw [all_append]
    exact ⟨⟨⟨⟨⟨⟨⟨h1, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩, h1⟩
  dsimp only [dropBit1Code, KeyIndMPrimLink.dropBitLoopCode]
  refine all_append.2 ⟨by split_sys <;> omega,
    all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2
      ⟨by split_sys <;> omega, h8⟩, by split_sys <;> omega⟩,
      fixedBinDispatch_sys40 mRegEnd (by simp [mRegEnd, mSys]) 3 0 ((basePC + 8) + 67)
        (List.ofFn fun (r : Fin 8) => ((basePC + 8) + 82) + 8 * (7 - r.val))
        ((basePC + 8) + 138) (by decide) (by omega)
        (fun t ht => by rw [List.mem_ofFn] at ht; obtain ⟨r, rfl⟩ := ht; omega) (by omega)⟩,
      shiftRRepeat_sys40 7⟩, by split_sys <;> omega⟩⟩

private theorem streamAppendCode_sys40 {r_R r_B : ℕ}
    (rSB rSL rDB rDL : Fin (mprimRegs r_R r_B)) (bp : ℕ)
    (h1 : rSB.val < 512) (h2 : rSL.val < 512) (h3 : rDB.val < 512) (h4 : rDL.val < 512)
    (hB : bp + 22 < 2 ^ 40) :
    ∀ x ∈ streamAppendCode rSB rSL rDB rDL mRegZero mRegOne mRegWidth
      mRegStreamIdx mRegStreamT1 mRegStreamT2 mRegTmp bp, InstrSys40 x := by
  dsimp only [streamAppendCode]; split_sys <;> omega

private theorem rPrimCoreCode_sys40 {r_R r_B : ℕ} (abortPC corePC : ℕ)
    (hAb : abortPC < 2 ^ 40) (hEnd : corePC + 305 < 2 ^ 40) :
    ∀ instr ∈ rPrimCoreCode (r_R := r_R) (r_B := r_B) .primOnly abortPC corePC, InstrSys40 instr := by
  dsimp only [rPrimCoreCode, guardedQueryCode, rPrimCoreGQBlock]
  refine all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2
    ⟨prependBitFromSrcCode_sys40 mRegRLen mRegStageRI false corePC
      (by simp [mRegRLen, mSys]) (by simp [mRegStageRI, mSys]) (by omega),
     by split_sys <;> omega⟩, by split_sys <;> omega⟩, by split_sys <;> omega⟩,
    dropBit1Code_sys40 mRegStageRO mRegRLen mRegROutR (corePC + 155)
      (by simp [mRegStageRO, mSys]) (by simp [mRegRLen, mSys]) (by simp [mRegROutR, mSys]) (by omega)⟩,
    by split_sys <;> omega⟩

private theorem concatRespToACode_sys40 {r_R r_B : ℕ}
    (rRespPtr : Fin (mprimRegs r_R r_B)) (basePC : ℕ)
    (hRP : rRespPtr.val < 512) (hEnd : basePC + 45 < 2 ^ 40) :
    ∀ instr ∈ concatRespToACode rRespPtr basePC, InstrSys40 instr := by
  dsimp only [concatRespToACode]
  exact all_append.2 ⟨all_append.2 ⟨by split_sys <;> omega,
    streamAppendCode_sys40 _ _ _ _ (basePC + 1) (by simp [mRegSaveQBase, mSys]) (by simp [mRegQSaveL, mSys])
      (by simp [mRegAOut, mSys]) (by simp [mRegAVal, mSys]) (by omega)⟩,
    streamAppendCode_sys40 _ _ _ _ (basePC + 23) hRP (by simp [mRegRLen, mSys])
      (by simp [mRegAOut, mSys]) (by simp [mRegAVal, mSys]) (by omega)⟩

private theorem prepKeyIndForRCode_sys40 {r_R r_B : ℕ}
    (abortPC nextPhasePC basePC : ℕ)
    (hAb : abortPC < 2 ^ 40) (hNext : nextPhasePC < 2 ^ 40) (hEnd : basePC + 184 < 2 ^ 40) :
    ∀ instr ∈ prepKeyIndForRCode (r_R := r_R) (r_B := r_B) abortPC nextPhasePC basePC, InstrSys40 instr := by
  dsimp only [prepKeyIndForRCode]
  exact all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨all_append.2
    ⟨by split_sys <;> omega,
     streamAppendCode_sys40 _ _ _ _ (basePC + 1) (by simp [mRegAPtr, mSys]) (by simp [mRegALen, mSys])
      (by simp [mRegSaveQBase, mSys]) (by simp [mRegQSaveL, mSys]) (by omega)⟩,
    by split_sys <;> omega⟩,
    dropBit1Code_sys40 mRegSaveQBase mRegQSaveL mRegRPtr (basePC + 24)
      (by simp [mRegSaveQBase, mSys]) (by simp [mRegQSaveL, mSys]) (by simp [mRegRPtr, mSys]) (by omega)⟩,
    by split_sys <;> omega⟩

theorem prog_length_le_bits {r : ℕ} (xs : RAMProgram r) :
    xs.length ≤ (xs.map ramInstrBits).sum := by
  induction xs with
  | nil => simp
  | cons hd tl ih => have := ramInstrBits_ge_six hd; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem rQuerySitesAux_length_le {r_R : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_R)), (KeyIndMPrimLink.rQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [KeyIndMPrimLink.rQuerySitesAux]
  | pc, hd :: tl => by have := rQuerySitesAux_length_le (pc + 1) tl; cases hd <;> simp [KeyIndMPrimLink.rQuerySitesAux] <;> omega

theorem advQuerySitesAux_length_le {r_B : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_B)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advQuerySitesAux]
  | pc, hd :: tl => by have := advQuerySitesAux_length_le (pc + 1) tl; cases hd <;> simp [advQuerySitesAux] <;> omega

private theorem advHaltSitesAux_length_le {r_B : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r_B)), (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => by simp [advHaltSitesAux]
  | pc, hd :: tl => by have := advHaltSitesAux_length_le (pc + 1) tl; cases hd <;> simp [advHaltSitesAux] <;> omega

private theorem mprimShcrParams_bounds (P : MPrimShcrParams) (hw : RAMWordWindow P.w) :
    P.cap0 < 2 ^ 196 ∧ P.cap1 < 2 ^ 196 ∧ P.qf < 2 ^ 196 ∧ P.c0 < 2 ^ 196 ∧
    P.c1 < 2 ^ 196 ∧ P.nCap < 2 ^ 196 ∧ P.bankBase < 2 ^ 196 ∧ P.bankSz < 2 ^ 196 ∧
    P.stageRIn < 2 ^ 196 ∧ P.stageROut < 2 ^ 196 ∧ P.stageBIn < 2 ^ 196 ∧
    P.stageBOut < 2 ^ 196 ∧ P.saveLowBase < 2 ^ 196 ∧ P.saveQBase < 2 ^ 196 ∧
    P.saveIn2Base < 2 ^ 196 ∧ P.abortSlot < 2 ^ 196 ∧ P.saveLowWords < 2 ^ 40 := by
  obtain ⟨hw64, hw192⟩ := hw
  have hPowW : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hPowWPos : 1 ≤ 2 ^ P.w := Nat.pow_pos (by decide)
  have hBankSzLe : P.bankSz ≤ 2 ^ 188 := Nat.pow_le_pow_right (by decide) (by omega)
  have hSLW : P.saveLowWords ≤ ramWireMin + 2 := by
    dsimp [MPrimShcrParams.saveLowWords]; have := wordsFor_le_self P.w ramWireMin; omega
  have hMin : ∀ a, min a (2 ^ P.w - 1) < 2 ^ 196 := fun a => by have := Nat.min_le_right a (2 ^ P.w - 1); omega
  dsimp only [MPrimShcrParams.cap0, MPrimShcrParams.cap1, MPrimShcrParams.qf, MPrimShcrParams.c0,
    MPrimShcrParams.c1, MPrimShcrParams.nCap, MPrimShcrParams.bankBase, MPrimShcrParams.stageRIn,
    MPrimShcrParams.stageROut, MPrimShcrParams.stageBIn, MPrimShcrParams.stageBOut,
    MPrimShcrParams.saveLowBase, MPrimShcrParams.saveQBase, MPrimShcrParams.saveIn2Base,
    MPrimShcrParams.abortSlot]
  exact ⟨hMin _, hMin _, hMin _, hMin _, hMin _, hMin _,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by unfold ramWireMin at hSLW; omega⟩

private theorem shcr_common_tail_bits_le (P : MPrimShcrParams) {r_R r_B : ℕ}
    (p_B : RAMProgram r_B) (hw : RAMWordWindow P.w) (hRr : r_R ≤ 256)
    (b1 e1 q1 b2 e2 q2 b3 e3 q3 sub ab adv qh hh : ℕ) (p1 p2 p3 : RAMProgram r_R)
    (h1 : b1 + rPhaseCompiledLen (r_B := r_B) p1 ≤ 2 ^ 40 ∧ e1 < 2 ^ 40 ∧ b1 + p1.length + 1 < 2 ^ 40)
    (h2 : b2 + rPhaseCompiledLen (r_B := r_B) p2 ≤ 2 ^ 40 ∧ e2 < 2 ^ 40 ∧ b2 + p2.length + 1 < 2 ^ 40)
    (h3 : b3 + rPhaseCompiledLen (r_B := r_B) p3 ≤ 2 ^ 40 ∧ e3 < 2 ^ 40 ∧ b3 + p3.length + 1 < 2 ^ 40)
    (hSub : sub < 2 ^ 40) (hAb : ab < 2 ^ 40)
    (hAbEq : ab = sub + 305 + (contigByteTree (r_R := r_R) (r_B := r_B) 0 4 7 0 0
      (rPhaseDispLeaves b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3)).length)
    (hQh : qh < 2 ^ 40) (hHh : hh < 2 ^ 198)
    (hEnd : adv + (compileAdvMPrim (r_R := r_R) .shifted adv qh hh ab p_B).length ≤ 2 ^ 198) :
    let leaves := rPhaseDispLeaves (r_B := r_B) b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3
    ((compileRPhase (r_B := r_B) b1 e1 sub ab q1 p1).map ramInstrBits).sum +
    ((compileRPhase (r_B := r_B) b2 e2 sub ab q2 p2).map ramInstrBits).sum +
    ((compileRPhase (r_B := r_B) b3 e3 sub ab q3 p3).map ramInstrBits).sum +
    ((rQuerySubroutineCode .primOnly ab sub leaves).map ramInstrBits).sum +
    ((shcrAbortCode (r_R := r_R) (r_B := r_B) P.abortSlot).map ramInstrBits).sum +
    ((compileAdvMPrim (r_R := r_R) .shifted adv qh hh ab p_B).map ramInstrBits).sum +
    (([RAMInstr.halt (r := mprimRegs r_R r_B) mRegROutR mRegRLen]).map ramInstrBits).sum +
    ((mprimConstBootCode (r_R := r_R) (r_B := r_B) P.w P.bankBase P.bankSz P.stageRIn P.stageROut
        P.stageBIn P.stageBOut).map ramInstrBits).sum ≤
      512 * (p_B.map ramInstrBits).sum +
      135 * ((p1.map ramInstrBits).sum + (p2.map ramInstrBits).sum + (p3.map ramInstrBits).sum) +
      87300 := by
  intro leaves
  have hw192 := hw.2
  obtain ⟨_, _, _, _, _, _, hp_bb, hp_bs, hp_ri, hp_ro, hp_bi, hp_bo, _, _, _, hp_abs, _⟩ :=
    mprimShcrParams_bounds P hw
  have hB1 := compileRPhase_instrBits_le (r_B := r_B) hRr b1 e1 sub ab q1 p1 (by rw [compileRPhase_length_indep]; exact h1.1) h1.2.1 hSub hAb
  have hB2 := compileRPhase_instrBits_le (r_B := r_B) hRr b2 e2 sub ab q2 p2 (by rw [compileRPhase_length_indep]; exact h2.1) h2.2.1 hSub hAb
  have hB3 := compileRPhase_instrBits_le (r_B := r_B) hRr b3 e3 sub ab q3 p3 (by rw [compileRPhase_length_indep]; exact h3.1) h3.2.1 hSub hAb
  have hL40 : ∀ p ∈ leaves, p.1.val < 1024 ∧ p.2 < 2 ^ 40 := by
    intro p hp
    have hOne : ∀ pb (p_R : RAMProgram r_R), pb + p_R.length + 1 < 2 ^ 40 →
        p ∈ rPhaseDispLeaves (r_B := r_B) pb p_R → p.1.val < 1024 ∧ p.2 < 2 ^ 40 := by
      intro pb p_R hpb hpR; simp only [rPhaseDispLeaves, List.mem_map] at hpR
      obtain ⟨⟨pc, _, _, _, outLen⟩, hm, rfl⟩ := hpR
      have := rQuerySitesAux_pc_lt_local 0 p_R _ hm; exact ⟨by dsimp [mEmbR]; omega, by omega⟩
    rcases List.mem_append.1 hp with hp12 | hp3
    · exact (List.mem_append.1 hp12).elim (hOne b1 p1 h1.2.2) (hOne b2 p2 h2.2.2)
    · exact hOne b3 p3 h3.2.2 hp3
  have hTree := contigByteTree_sum_le ab (sub + 305) leaves hAb
    (by rw [contigByteTree_length_indep 4 7 0 ab (sub + 305) 0 0 leaves leaves rfl]; dsimp only [leaves]; omega) hL40
  have hAdv := compileAdvMPrim_instrBits_le (r_B := r_B) hRr .shifted adv qh hh ab p_B hEnd hQh hHh hAb
  have hCore : ((rPrimCoreCode (r_R := r_R) (r_B := r_B) .primOnly ab sub).map ramInstrBits).sum ≤ 140 * 305 := by
    simpa [rPrimCoreCode_length] using progSys40_sum_le (rPrimCoreCode_sys40 ab sub hAb (by omega))
  have hAbC : ((shcrAbortCode (r_R := r_R) (r_B := r_B) P.abortSlot).map ramInstrBits).sum ≤ 450 * 6 :=
    progSys198_sum_le (by dsimp only [shcrAbortCode]; split_sys <;> omega)
  have hHalt : (([RAMInstr.halt (r := mprimRegs r_R r_B) mRegROutR mRegRLen]).map ramInstrBits).sum ≤ 140 :=
    progSys40_sum_le (by split_sys <;> omega)
  have hBoot : ((mprimConstBootCode (r_R := r_R) (r_B := r_B) P.w P.bankBase P.bankSz P.stageRIn P.stageROut
      P.stageBIn P.stageBOut).map ramInstrBits).sum ≤ 450 * 12 + 140 * 256 := by
    have hHalf : 2 ^ (P.w - 1) < 2 ^ 198 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : P.w - 1 ≤ 192)) (by decide)
    have h12 : (([ .const mRegZero 0, .const mRegOne 1, .const mRegMask (2 ^ (P.w - 1) - 1),
        .const mRegWSub1 (P.w - 1), .const mRegHiBit (2 ^ (P.w - 1)), .const mRegWidth P.w,
        .const mRegBank P.bankBase, .const mRegBankSz P.bankSz, .const mRegStageRI P.stageRIn,
        .const mRegStageRO P.stageROut, .const mRegStageBI P.stageBIn,
        .const mRegStageBO P.stageBOut ] : RAMProgram (mprimRegs r_R r_B)).map ramInstrBits).sum ≤ 450 * 12 :=
      progSys198_sum_le (by split_sys <;> omega)
    have h256 : ((KeyIndMPrimLink.initByteConstsAux (r_R := r_R) (r_B := r_B) 256).map ramInstrBits).sum ≤ 140 * 256 := by
      simpa [initByteConstsAux_length_local 256 le_rfl] using progSys40_sum_le (initByteConstsAux_sys40 (r_R := r_R) (r_B := r_B) 256 le_rfl)
    dsimp only [mprimConstBootCode]; simp only [List.map_append, List.sum_append]; omega
  have hLSplit : leaves.length = (rPhaseDispLeaves (r_B := r_B) b1 p1).length +
      (rPhaseDispLeaves (r_B := r_B) b2 p2).length + (rPhaseDispLeaves (r_B := r_B) b3 p3).length := by
    simp only [leaves, List.length_append]
  unfold rQuerySubroutineCode; simp only [List.map_append, List.sum_append]; rw [hLSplit] at hTree; omega

private theorem mprimShcrProg1_bits_sum_le (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (p_B : RAMProgram r_B) (hw : RAMWordWindow P.w) (hRr : R.r ≤ 256)
    (hLI_p : R.initP.length ≤ 2 ^ 30) (hLPre_p : R.handlePreP.length ≤ 2 ^ 30)
    (hLCD_p : R.chDoneP.length ≤ 2 ^ 30) (hAdv1Lt36 : advBase1PC (r_B := r_B) R < 2 ^ 36)
    (hEnd1_198 : advBase1PC (r_B := r_B) R +
      (compileAdvMPrim (r_R := R.r) .shifted (advBase1PC (r_B := r_B) R)
        (qHandler1PC (r_B := r_B) R) (hHandler1PC (r_B := r_B) R) (abort1PC (r_B := r_B) R) p_B).length ≤ 2 ^ 198)
    (hDisp1_198 : advMPrimDispBasePC .shifted (advBase1PC (r_B := r_B) R) p_B < 2 ^ 198) :
    ((mprimShcrProg1 P R p_B).map ramInstrBits).sum ≤
      512 * (p_B.map ramInstrBits).sum +
      135 * ((R.initP.map ramInstrBits).sum + (R.handlePreP.map ramInstrBits).sum +
        (R.chDoneP.map ramInstrBits).sum) + 200000 := by
  obtain ⟨hp_c0, hp_c1, hp_qf, hp_k0, hp_k1, hp_nc, hp_bb, _, _, _, _, _, hp_slb, hp_sqb, hp_si2, _, hp_slw⟩ :=
    mprimShcrParams_bounds P hw
  have hCommon := shcr_common_tail_bits_le P p_B hw hRr
    initPhase1PC (postInit1PC (r_B := r_B) R) 0
    (prePhase1PC (r_B := r_B) R) (postPre1PC (r_B := r_B) R) (KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length
    (cdPhase1PC (r_B := r_B) R) (postCD1PC (r_B := r_B) R)
    ((KeyIndMPrimLink.rQuerySitesAux 0 R.initP).length + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePreP).length)
    (rQuerySub1PC (r_B := r_B) R) (abort1PC (r_B := r_B) R) (advBase1PC (r_B := r_B) R)
    (qHandler1PC (r_B := r_B) R) (hHandler1PC (r_B := r_B) R) R.initP R.handlePreP R.chDoneP
    ⟨by pc1_omega, by pc1_omega, by pc1_omega⟩ ⟨by pc1_omega, by pc1_omega, by pc1_omega⟩
    ⟨by pc1_omega, by pc1_omega, by pc1_omega⟩ (by pc1_omega) (by pc1_omega) rfl
    (by pc1_omega) (by pc1_omega) hEnd1_198
  have hBootH : (([ .const (mCapReg 0) P.cap0, .const (mCapReg 1) P.cap1, .const (mCapReg 2) 0,
      .const (mCapReg 3) 0, .const mRegRem0 P.c0, .const mRegRem1 P.c1 ] :
      RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 450 * 6 :=
    progSys198_sum_le (by split_sys <;> omega)
  have hPreInit1 : ((segPreInit1 (r_R := R.r) (r_B := r_B) P).map ramInstrBits).sum ≤ 450 * 19 :=
    progSys198_sum_le (by dsimp only [segPreInit1, copyWordsCode, copyWordsLoop, zeroFixedWordsCode]; split_sys <;> omega)
  have hQH1 : ((segQHandler1 (r_B := r_B) R).map ramInstrBits).sum ≤ 140 * 192 :=
    progSys40_sum_le (all_append.2 ⟨by
      dsimp only [advBase1PC, abort1PC, rQuerySub1PC, postCD1PC, cdPhase1PC, hHandler1PC, postPre1PC,
        prePhase1PC, qHandler1PC] at hAdv1Lt36 ⊢; split_sys <;> omega,
      prepKeyIndForRCode_sys40 _ _ _ (by pc1_omega) (by pc1_omega) (by pc1_omega)⟩)
  have hPP1 : ((segPostPre1 P R p_B).map ramInstrBits).sum ≤ 450 * 23 + 140 * 343 := by
    have hD1 := progSys40_sum_le (dropBit1Code_sys40 (r_R := R.r) (r_B := r_B) mRegROutR mRegRLen mRegStageRO
      (postPre1PC (r_B := r_B) R + 14) (by simp [mRegROutR, mSys]) (by simp [mRegRLen, mSys]) (by simp [mRegStageRO, mSys]) (by pc1_omega))
    have hD2 := progSys40_sum_le (dropBit1Code_sys40 (r_R := R.r) (r_B := r_B) mRegROutR mRegRLen mRegStageRO
      (postPre1PC (r_B := r_B) R + 165) (by simp [mRegROutR, mSys]) (by simp [mRegRLen, mSys]) (by simp [mRegStageRO, mSys]) (by pc1_omega))
    have hCR := progSys40_sum_le (concatRespToACode_sys40 (r_R := R.r) (r_B := r_B) mRegStageRO
      (postPre1PC (r_B := r_B) R + 320) (by simp [mRegStageRO, mSys]) (by pc1_omega))
    have hRest : (([ .branch (.eq mRegRLen mRegZero) (abort1PC (r_B := r_B) R), .load mRegW mRegROutR,
        .bin .and mRegTmp mRegW mRegOne, .branch (.eq mRegTmp mRegZero) (postPre1PC (r_B := r_B) R + 165),
        .const mRegPaused 2 ] ++
        copyWordsCode mRegOne mRegSrc mRegDst mRegEnd mRegW 0 P.saveLowBase P.saveLowWords (postPre1PC (r_B := r_B) R + 5) ++
        [ .bin .sub mRegRLen mRegRLen mRegOne, .halt mRegStageRO mRegRLen,
          .bin .sub mRegRLen mRegRLen mRegOne, .const mRegTmp P.nCap,
          .branch (.lt mRegTmp mRegRLen) (postPre1PC (r_B := r_B) R + 318), .jump (postPre1PC (r_B := r_B) R + 320),
          .store mRegStageRO mRegZero, .const mRegRLen 2,
          .jump (advMPrimDispBasePC .shifted (advBase1PC (r_B := r_B) R) p_B) ] :
        RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 450 * 23 :=
      progSys198_sum_le (by
        dsimp only [copyWordsCode, copyWordsLoop]
        split_sys <;> first | exact hDisp1_198 | pc1_omega)
    dsimp only [segPostPre1]; simp only [dropBit1Code_length, concatRespToACode_length] at hD1 hD2 hCR
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hRest ⊢; omega
  have hHH1 : ((segHHandler1 (r_R := R.r) (r_B := r_B)).map ramInstrBits).sum ≤ 140 * 5 :=
    progSys40_sum_le (by dsimp only [segHHandler1]; split_sys <;> omega)
  have hPI1 : (([ RAMInstr.jump (advBase1PC (r_B := r_B) R) ] : RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 140 :=
    progSys40_sum_le (by split_sys; omega)
  dsimp only [mprimShcrProg1, segBoot1]; simp only [List.map_append, List.sum_append]
  change _ ≤ _ at hCommon; dsimp only [rLeaves1] at *; omega

private theorem mprimShcrProg2_bits_sum_le (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (p_B : RAMProgram r_B) (hw : RAMWordWindow P.w) (hRr : R.r ≤ 256)
    (hLRes_p : R.resumeP.length ≤ 2 ^ 30) (hLPost_p : R.handlePostP.length ≤ 2 ^ 30)
    (hLFin_p : R.finishP.length ≤ 2 ^ 30) (hAdv2Lt36 : advBase2PC (r_B := r_B) R < 2 ^ 36)
    (hEnd2_198 : advBase2PC (r_B := r_B) R +
      (compileAdvMPrim (r_R := R.r) .shifted (advBase2PC (r_B := r_B) R)
        (qHandler2PC (r_B := r_B) R) (hHandler2PC (r_B := r_B) R) (abort2PC (r_B := r_B) R) p_B).length ≤ 2 ^ 198)
    (hDisp2_198 : advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B < 2 ^ 198) :
    ((mprimShcrProg2 P R p_B).map ramInstrBits).sum ≤
      512 * (p_B.map ramInstrBits).sum +
      135 * ((R.resumeP.map ramInstrBits).sum + (R.handlePostP.map ramInstrBits).sum +
        (R.finishP.map ramInstrBits).sum) + 200000 := by
  obtain ⟨hp_c0, hp_c1, hp_qf, _, _, hp_nc, _, _, _, _, _, _, hp_slb, hp_sqb, hp_si2, _, hp_slw⟩ :=
    mprimShcrParams_bounds P hw
  have hCommon := shcr_common_tail_bits_le P p_B hw hRr
    resPhase2PC (postRes2PC (r_B := r_B) R) 0
    (postPhase2PC (r_B := r_B) R) (postPost2PC (r_B := r_B) R) (KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length
    (finPhase2PC (r_B := r_B) R) (postFin2PC (r_B := r_B) R)
    ((KeyIndMPrimLink.rQuerySitesAux 0 R.resumeP).length + (KeyIndMPrimLink.rQuerySitesAux 0 R.handlePostP).length)
    (rQuerySub2PC (r_B := r_B) R) (abort2PC (r_B := r_B) R) (advBase2PC (r_B := r_B) R)
    (qHandler2PC (r_B := r_B) R) (hHandler2PC (r_B := r_B) R) R.resumeP R.handlePostP R.finishP
    ⟨by pc2_omega, by pc2_omega, by pc2_omega⟩ ⟨by pc2_omega, by pc2_omega, by pc2_omega⟩
    ⟨by pc2_omega, by pc2_omega, by pc2_omega⟩ (by pc2_omega) (by pc2_omega) rfl
    (by pc2_omega) (by pc2_omega) hEnd2_198
  have hBootH : ((clampCapCode (mCapReg (r_R := R.r) (r_B := r_B) 0) mRegTmp P.cap0 0 ++
      clampCapCode (mCapReg 1) mRegTmp P.cap1 3 ++ [ .const (mCapReg 2) 0, .const (mCapReg 3) 0 ] :
      RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 450 * 8 :=
    progSys198_sum_le (by dsimp only [clampCapCode]; split_sys <;> omega)
  have hEnt2 : ((segEntry2 (r_B := r_B) P R).map ramInstrBits).sum ≤ 450 * 39 :=
    progSys198_sum_le (by
      dsimp only [segEntry2, copyWordsCode, copyWordsLoop, copyDynWordsCode]
      dsimp only [advBase2PC, abort2PC, rQuerySub2PC, postFin2PC, finPhase2PC, finPrep2PC,
        resPhase2PC] at hAdv2Lt36 ⊢
      split_sys <;> omega)
  have hDeliv : ∀ base, base + 53 < 2 ^ 40 →
      ((deliverResp2Code (r_R := R.r) (r_B := r_B) P.nCap
        (advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B) base).map ramInstrBits).sum ≤ 450 * 8 + 140 * 45 := by
    intro base hB40
    have hCR := progSys40_sum_le (concatRespToACode_sys40 (r_R := R.r) (r_B := r_B) mRegRPtr (base + 7) (by simp [mRegRPtr, mSys]) (by omega))
    have h8 : (([ .copy mRegRPtr mRegROutR, .const mRegTmp P.nCap,
        .branch (.lt mRegTmp mRegRLen) (base + 4), .jump (base + 7),
        .copy mRegRPtr mRegStageRO, .store mRegStageRO mRegZero, .const mRegRLen 2,
        .jump (advMPrimDispBasePC .shifted (advBase2PC (r_B := r_B) R) p_B) ] :
        RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 450 * 8 :=
      progSys198_sum_le (by split_sys <;> first | exact hDisp2_198 | omega)
    dsimp only [deliverResp2Code]; simp only [concatRespToACode_length] at hCR
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h8 ⊢; omega
  have hPR2 := hDeliv (postRes2PC (r_B := r_B) R) (by pc2_omega)
  have hPP2 := hDeliv (postPost2PC (r_B := r_B) R) (by pc2_omega)
  have hQH2 : ((segQHandler2 (r_B := r_B) R).map ramInstrBits).sum ≤ 140 * 189 :=
    progSys40_sum_le (all_append.2 ⟨by
      dsimp only [advBase2PC, abort2PC, rQuerySub2PC, postFin2PC, finPhase2PC, finPrep2PC,
        hHandler2PC, postPost2PC, postPhase2PC, qHandler2PC] at hAdv2Lt36 ⊢
      split_sys <;> omega,
      prepKeyIndForRCode_sys40 _ _ _ (by pc2_omega) (by pc2_omega) (by pc2_omega)⟩)
  have hHH2 : (([ .load mRegW mRegAPtr, .bin .and mRegPaused mRegW mRegOne ] :
      RAMProgram (mprimRegs R.r r_B)).map ramInstrBits).sum ≤ 140 * 2 :=
    progSys40_sum_le (by split_sys <;> omega)
  have hFP2 : ((segFinPrep2 (r_B := r_B) R).map ramInstrBits).sum ≤ 140 * 300 := by
    rw [show (300 : ℕ) = (segFinPrep2 (r_B := r_B) R).length from (segFinPrep2_length R).symm]
    refine progSys40_sum_le ?_
    dsimp only [segFinPrep2]
    exact all_append.2 ⟨all_append.2 ⟨all_append.2 ⟨by
      dsimp only [advBase2PC, abort2PC, rQuerySub2PC, postFin2PC, finPhase2PC] at hAdv2Lt36 ⊢
      split_sys <;> omega,
      prependBit1Code_sys40 _ _ _ true _ (by simp [mRegSaveIn2Base, mSys]) (by simp [mRegIn2Len, mSys])
        (by simp [mRegRPtr, mSys]) (by pc2_omega)⟩,
      by dsimp only [advBase2PC, abort2PC, rQuerySub2PC, postFin2PC, finPhase2PC] at hAdv2Lt36 ⊢; split_sys; omega⟩,
      prependBit1Code_sys40 _ _ _ false _ (by simp [mRegSaveIn2Base, mSys]) (by simp [mRegIn2Len, mSys])
        (by simp [mRegRPtr, mSys]) (by pc2_omega)⟩
  dsimp only [mprimShcrProg2, segBoot2]; simp only [List.map_append, List.sum_append] at hBootH ⊢
  change _ ≤ _ at hCommon; dsimp only [rLeaves2] at *; omega

/-- **Unconditional `r_B`-unbounded `ramProgramBits` bound** for `(mprimShcrProg1, mprimShcrProg2)`. -/
theorem mprimShcrProg12_ramProgramBits_le (P : MPrimShcrParams) (R : TwoStageRAMTransducer)
    {r_B : ℕ} (p_B : RAMProgram r_B) {D_ki D_B : ℕ}
    (hw : RAMWordWindow P.w) (hDki : D_ki ≤ 2 ^ 38) (hRDesc : 256 * R.descBits ≤ D_ki)
    (hRr : R.r ≤ 256) (hDB_fit : Fits P.w D_B) (hBBits : ramProgramBits p_B + 1 ≤ D_B) :
    ramProgramBits (mprimShcrProg1 P R p_B) + ramProgramBits (mprimShcrProg2 P R p_B) +
      (BitCodec.encode ([] : Bytes)).length + (BitCodec.encode ([] : Bytes)).length ≤
      pqxdhDescH D_ki D_B := by
  have hPowW : 2 ^ P.w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw.2
  have hDesc30 : R.descBits ≤ 2 ^ 30 := by omega
  have hRLen_each : ∀ p_R : RAMProgram R.r, ramProgramBits p_R ≤ R.descBits →
      p_R.length ≤ 2 ^ 30 ∧ rPhaseCompiledLen (r_B := r_B) p_R ≤ 13 * 2 ^ 30 + 1 := fun p_R hle => by
    have := prog_length_le_bits p_R; unfold ramProgramBits at hle
    have := compileRPhase_length_le (r_B := r_B) 0 0 0 0 0 p_R
    exact ⟨by omega, by dsimp [rPhaseCompiledLen]; omega⟩
  have hDescUnf : R.descBits = ramProgramBits R.initP + ramProgramBits R.handlePreP +
      ramProgramBits R.chDoneP + ramProgramBits R.resumeP + ramProgramBits R.handlePostP +
      ramProgramBits R.finishP := rfl
  obtain ⟨hLI_p, hLI_c⟩ := hRLen_each R.initP (by omega)
  obtain ⟨hLPre_p, hLPre_c⟩ := hRLen_each R.handlePreP (by omega)
  obtain ⟨hLCD_p, hLCD_c⟩ := hRLen_each R.chDoneP (by omega)
  obtain ⟨hLRes_p, hLRes_c⟩ := hRLen_each R.resumeP (by omega)
  obtain ⟨hLPost_p, hLPost_c⟩ := hRLen_each R.handlePostP (by omega)
  obtain ⟨hLFin_p, hLFin_c⟩ := hRLen_each R.finishP (by omega)
  have hTreeLe : ∀ b1 b2 b3 (p1 p2 p3 : RAMProgram R.r), p1.length ≤ 2 ^ 30 → p2.length ≤ 2 ^ 30 → p3.length ≤ 2 ^ 30 →
      (contigByteTree (r_R := R.r) (r_B := r_B) 0 4 7 0 0
        (rPhaseDispLeaves b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3)).length ≤ 3 * (3 * 2 ^ 30) + 1 := by
    intro b1 b2 b3 p1 p2 p3 h1 h2 h3
    have hL := contigByteTree_length_le (r_R := R.r) (r_B := r_B) 0 4 7 0 0
      (rPhaseDispLeaves b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3)
    have hL' : (rPhaseDispLeaves (r_B := r_B) b1 p1 ++ rPhaseDispLeaves b2 p2 ++ rPhaseDispLeaves b3 p3).length =
        (KeyIndMPrimLink.rQuerySitesAux 0 p1).length + (KeyIndMPrimLink.rQuerySitesAux 0 p2).length +
        (KeyIndMPrimLink.rQuerySitesAux 0 p3).length := by simp [rPhaseDispLeaves]; omega
    rw [hL'] at hL
    have := rQuerySitesAux_length_le 0 p1; have := rQuerySitesAux_length_le 0 p2; have := rQuerySitesAux_length_le 0 p3; omega
  have hTree1Le : rSub1TreeLen (r_B := r_B) R ≤ 3 * (3 * 2 ^ 30) + 1 := hTreeLe _ _ _ _ _ _ hLI_p hLPre_p hLCD_p
  have hTree2Le : rSub2TreeLen (r_B := r_B) R ≤ 3 * (3 * 2 ^ 30) + 1 := hTreeLe _ _ _ _ _ _ hLRes_p hLPost_p hLFin_p
  have hAdv1Lt36 : advBase1PC (r_B := r_B) R < 2 ^ 36 := by pc1_omega
  have hAdv2Lt36 : advBase2PC (r_B := r_B) R < 2 ^ 36 := by pc2_omega
  have hpBLen : p_B.length < 2 ^ 192 := by
    have := prog_length_le_bits p_B; unfold Fits at hDB_fit; unfold ramProgramBits at hBBits; omega
  have hAdvBnd : ∀ adv qh hh ab, adv < 2 ^ 36 →
      adv + (compileAdvMPrim (r_R := R.r) .shifted adv qh hh ab p_B).length < 2 ^ 198 ∧
      advMPrimDispBasePC .shifted adv p_B < 2 ^ 198 := fun adv qh hh ab hA => by
    have hL := compileAdvMPrim_length_le (r_R := R.r) .shifted adv qh hh ab p_B
    have hQ := advQuerySitesAux_length_le 0 p_B; have hH := advHaltSitesAux_length_le 0 p_B
    dsimp [advMPrimDispBasePC, AdvMPrimMode.siteLen] at hL ⊢; omega
  obtain ⟨hEnd1_lt, hDisp1_198⟩ := hAdvBnd _ (qHandler1PC (r_B := r_B) R) (hHandler1PC (r_B := r_B) R) (abort1PC (r_B := r_B) R) hAdv1Lt36
  obtain ⟨hEnd2_lt, hDisp2_198⟩ := hAdvBnd _ (qHandler2PC (r_B := r_B) R) (hHandler2PC (r_B := r_B) R) (abort2PC (r_B := r_B) R) hAdv2Lt36
  have hSum1 := mprimShcrProg1_bits_sum_le P R p_B hw hRr hLI_p hLPre_p hLCD_p hAdv1Lt36 (by omega) hDisp1_198
  have hSum2 := mprimShcrProg2_bits_sum_le P R p_B hw hRr hLRes_p hLPost_p hLFin_p hAdv2Lt36 (by omega) hDisp2_198
  have hLen1Bits : natFieldBits (mprimShcrProg1 P R p_B).length ≤ 398 := by
    rw [(mprimShcrProg1_segments P R p_B).2.2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_of_lt_pow (k := 198) hEnd1_lt
  have hLen2Bits : natFieldBits (mprimShcrProg2 P R p_B).length ≤ 398 := by
    rw [(mprimShcrProg2_segments P R p_B).2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact natFieldBits_le_of_lt_pow (k := 198) hEnd2_lt
  have hRegBits := natFieldBits_mprimRegs_le (r_B := r_B) hRr
  have hRDescSum : (R.initP.map ramInstrBits).sum + (R.handlePreP.map ramInstrBits).sum +
      (R.chDoneP.map ramInstrBits).sum + (R.resumeP.map ramInstrBits).sum +
      (R.handlePostP.map ramInstrBits).sum + (R.finishP.map ramInstrBits).sum ≤ R.descBits := by
    rw [hDescUnf]; unfold ramProgramBits; omega
  have hPosL : 2 ≤ natFieldBits p_B.length := natFieldBits_pos_two p_B.length
  unfold ramProgramBits at hBBits ⊢; unfold pqxdhDescH ramLinkFactor ramComposeD
  rw [show (BitCodec.encode ([] : Bytes)).length = 1 from rfl]; omega

/-! ## §4. Atomic Machine-Step Execution Interface (`ShcrMPrimExecSound`) & `shcr_link` Assembly -/

/-- Build `MPrimShcrParams` for `(S, b, w, n, q_prim, cAdvK)`. -/
@[expose] def mkShcrParams (_S : Setup) (b : QueryBudget) (w n q_prim cAdvK : ℕ) : MPrimShcrParams where
  w := w; n := n; qFuel := b.q_total
  cnt0 := keyIndKindCounts b 0; cnt1 := keyIndKindCounts b 1
  q_prim := q_prim; cAdvK := cAdvK

/-- **Proto-1b-safe atomic 2-stage machine-step correspondence (`ShcrMPrimExecSound`).** -/
structure ShcrMPrimExecSound {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) : Prop where
  shcr_exec :
    LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    SetupFits32 S →
    ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
    ∀ (b : QueryBudget) (w n T_ki T_exec _D_B cAdvK c_exec W_exec : ℕ),
      let nIO := keyIndNIO n
      RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
      RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO →
      T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
      ∀ (B : BoundedAdv (KeyIndAdversary S) b)
        (g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
        {r_B : ℕ} (p_B : RAMProgram r_B) (dBOut : Bool) (Sp_B : ℕ),
        p_B.length < 2 ^ w →
        IsQueryBoundP g_B (fun q => q matches .inr (.inr _)) b.q_total →
        IsQueryBoundP g_B (fun q => q matches .inr (.inl _)) c_exec →
        RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec (b.q_total + c_exec) Sp_B
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
          (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
          (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) →
        RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
          (fun rawLen bs => match bs with
            | false :: _ => True
            | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
          p_B T_exec (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) →
        RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T_exec W_exec
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
          (RAMSnapshot.empty r_B) (BitCodec.encode ()) →
        eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
          (evalOracleRAM w RAMMacros.none p_B dBOut T_exec ()) g_B →
        B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B →
        MainSecurity.AllQueriesFit n B.1.run →
        ∀ {D_ki : ℕ} (R_shcr : TwoStageRAMTransducer),
          D_ki ≤ 2 ^ 38 →
          RAMRed2ForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b)
            ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr
            (fun _ => True) (KeyIndAdvOK S b) →
          let T_H := pqxdhTimeH S b b.q_ro T_ki nIO
          let P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
          let X_B := evalOracleRAM (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            p_B dBOut T_exec ()
          (∃ Sp : ℕ, ∀ x₁ : Bytes × Bytes, (BitCodec.encode x₁).length ≤ ramWireMin →
            RAMPhaseHaltsStepAt (MPrimGA ℓ Pt) w (mprimShcrProg1 P R_shcr p_B) T_H
              (primQueryBudget S b + cAdvK + cAdvK) Sp (mprimAnsBudget ℓ) (fun _ => True)
              (fun out σ =>
                (∃ c rem, BitCodec.decode (α := Bytes) out = some (c, rem)) ∧
                ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ ramWireMin →
                  RAMPhaseHaltsStepAt (MPrimGA ℓ Pt) w (mprimShcrProg2 P R_shcr p_B) T_H
                    (primQueryBudget S b + cAdvK + cAdvK) Sp (mprimAnsBudget ℓ) (fun _ => True)
                    (fun out' _ => ∃ y rem, BitCodec.decode (α := Bytes) out' = some (y, rem))
                    σ (BitCodec.encode x₂))
              (RAMSnapshot.empty _) (BitCodec.encode x₁)) ∧
          ∃ RelMach : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r →
              RAMSnapshot (mprimRegs R_shcr.r r_B) → Prop,
            (∀ ps : Bytes × Bytes,
              ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
              CoupPure (fun x y => x.1 = y.1 ∧ RelMach x.2 y.2)
                (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                  (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) X_B ps b.q_total))
                (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                  (mprimShcrChooseW ℓ Pt P R_shcr p_B T_H ps))) ∧
            (∀ (ps : Bytes × Bytes) (pk' : Bytes)
              (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r)
              (st : RAMSnapshot (mprimRegs R_shcr.r r_B)) (sc : Bytes × Bytes),
              ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
              ShcrIn₂Honest pk' sc → (BitCodec.encode sc).length ≤ ramWireMin →
              RelMach mid st →
              simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                  (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) mid sc b.q_total) =
                simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
                  (mprimShcrFindW ℓ Pt P R_shcr p_B T_H st sc))

private theorem narrow_ansBudget_words {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ w n T Q W_mp Sp r_B : ℕ}
    {p_B : RAMProgram r_B} {dBOut : Bool}
    {g : Unit → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hnMax : n ≤ ramWireMax)
    (hRun : ∀ x : Unit, (BitCodec.encode x).length ≤ 0 →
      RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T Q Sp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n (2 ^ 17)) (2 ^ 20)))
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
        (RAMSnapshot.empty r_B) (BitCodec.encode x) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
        (fun rawLen bs => match bs with
          | false :: _ => True
          | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
        p_B T (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n (2 ^ 17)) (2 ^ 20)))
        (RAMSnapshot.empty r_B) (BitCodec.encode x) ∧
      RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T W_mp
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n (2 ^ 17)) (2 ^ 20)))
        (RAMSnapshot.empty r_B) (BitCodec.encode x) ∧
      eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n (2 ^ 17)) (2 ^ 20)))
        (evalOracleRAM w RAMMacros.none p_B dBOut T x) (g x)) :
    RAMPhaseHaltsStepAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T Q Sp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (fun rawLen bs => match bs with
        | false :: _ => True
        | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
      p_B T (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
    RAMPhaseMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T W_mp
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (RAMSnapshot.empty r_B) (BitCodec.encode ()) ∧
    eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))
      (evalOracleRAM w RAMMacros.none p_B dBOut T ()) (g ()) := by
  let b₁ : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)
  let b₂ : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
    ansBudgetSum (mprimAnsBudget ℓ) (fun _ => min (max n (2 ^ 17)) (2 ^ 20))
  have hLe : ∀ q, b₁ q ≤ b₂ q := by
    rintro (_ | _); · exact le_rfl
    · dsimp [b₁, b₂, ansBudgetSum]; unfold ramWireMax at hnMax; omega
  have hSubSupp : ∀ {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α),
      supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) b₁ oa ⊆
        supportAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) b₂ oa := by
    intro α oa; induction oa using OracleComp.inductionOn with
    | pure _ => simp [supportAnsAt]
    | query_bind t mx ih =>
        intro y hy; dsimp only [supportAnsAt] at hy ⊢; rw [simulateQ_bind, simulateQ_spec_query] at hy ⊢
        rcases t with u | q
        · dsimp only [restrictAnsAt] at hy ⊢; rw [mem_support_bind_iff] at hy ⊢
          obtain ⟨v, hv, hyv⟩ := hy; exact ⟨v, hv, ih v hyv⟩
        · dsimp only [restrictAnsAt] at hy ⊢
          rw [map_eq_bind_pure_comp, bind_assoc, mem_support_bind_iff] at hy ⊢
          obtain ⟨⟨a, ha⟩, _, hya⟩ := hy; simp only [Function.comp_apply, pure_bind] at hya
          exact ⟨⟨a, Nat.le_trans ha (Nat.add_le_add_left (hLe q) _)⟩, by simp, ih a hya⟩
  obtain ⟨⟨c₀, hLoad, hHalt2⟩, hCanon2, hWords2, hEq2⟩ := hRun () (by decide)
  have hMonoWords : ∀ {fuel W_r : ℕ} {c : RAMCfg r_B},
      AbstractBridge.ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T b₂ fuel W_r c →
      AbstractBridge.ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T b₁ fuel W_r c := by
    intro fuel; induction fuel with
    | zero => intros; trivial
    | succ f ih =>
        intro W_r c hw2 st hst1; have hw' := hw2 st (hSubSupp _ hst1)
        cases st with
        | fault | halt _ _ => trivial
        | next c' =>
            cases hp : p_B[c.pc]? with
            | none => rw [hp] at hw'; exact ih hw'
            | some instr =>
                rw [hp] at hw'; cases instr with
                | query _ _ _ _ =>
                    dsimp only at hw' ⊢; split_ifs at hw' ⊢
                    · exact ⟨hw'.1, ih hw'.2⟩
                    · exact ih hw'
                | _ => exact ih hw'
  have hMonoHalt : ∀ {fuel : ℕ} {c : RAMCfg r_B},
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T Q Sp b₂
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c →
      ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p_B T Q Sp b₁
        (fun touched => ∀ a ∈ touched, a < 4 * 2 ^ (w - 4))
        (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem)) fuel c := by
    intro fuel; induction fuel with
    | zero => intro _ h; exact False.elim h
    | succ f ih =>
        intro c ⟨ht, hq, hsp, hm, hpre, hnext⟩
        exact ⟨ht, hq, hsp, hm, hpre, fun st hst => by
          cases st with
          | fault => exact hnext .fault (hSubSupp _ hst)
          | next c' => exact ih (hnext (.next c') (hSubSupp _ hst))
          | halt out c' => exact hnext (.halt out c') (hSubSupp _ hst)⟩
  have hMonoCanon : ∀ {fuel : ℕ} {c : RAMCfg r_B},
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
        (fun rawLen bs => match bs with
          | false :: _ => True
          | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
        p_B T b₂ fuel c →
      ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
        (fun rawLen bs => match bs with
          | false :: _ => True
          | _ => rawLen ≤ n + 1 ∧ ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq)
        p_B T b₁ fuel c := by
    intro fuel; induction fuel with
    | zero => intros; trivial
    | succ f ih =>
        intro c ⟨hcur, hnext⟩
        exact ⟨hcur, fun st hst => by cases st with | next c' => exact ih (hnext (.next c') (hSubSupp _ hst)) | _ => trivial⟩
  have hMonoEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) b₁
      (evalOracleRAM w RAMMacros.none p_B dBOut T ()) (g ()) := by
    let widen : QueryImpl (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₂)
        (OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₁))
      | .inl u => (query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₁) (.inl u) : OracleComp _ (unifSpec.Range u))
      | .inr q =>
          (fun x : { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₁ q a } =>
            (⟨x.1, Nat.le_trans x.2 (Nat.add_le_add_left (hLe q) _)⟩ :
              { a : (MPrimGA ℓ Pt + keyIndSpec S).Range q // ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₂ q a })) <$>
            (query (spec := unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) b₁) (.inr q) : OracleComp _ _)
    have hComp : ∀ {α : Type} (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α),
        simulateQ widen (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) b₂) oa) =
          simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) b₁) oa := fun oa => by
      rw [← QueryImpl.simulateQ_compose]
      refine congrArg (fun f => simulateQ f oa) (funext fun t => ?_)
      rcases t with u | q <;> simp [QueryImpl.compose, restrictAnsAt, widen, Functor.map_map]
    unfold eqOnAnsAt at hEq2 ⊢; rw [← hComp, ← hComp, hEq2]
  exact ⟨⟨c₀, hLoad, hMonoHalt hHalt2⟩, fun c₀' hL' => hMonoCanon (hCanon2 c₀' hL'),
    fun c₀' hL' => hMonoWords (hWords2 c₀' hL'), hMonoEq⟩

/-- **`KeyIndMPrimTransducerLinksSlack.shcr_link` from `ShcrMPrimExecSound`**. -/
theorem shcr_link_of_exec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] {D_ki : ℕ} (hDki : D_ki ≤ 2 ^ 38) {S : Setup} {ℓ : ℕ}
    (hExec : ShcrMPrimExecSound (Pt := Pt) S ℓ)
    (hLaw : LawfulBitCodec Pt) (hPt512 : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ)
    (hw : RAMWordWindow w) (hnMin : ramWireMin ≤ n) (hnMax : n ≤ ramWireMax)
    (hW : RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki (keyIndNIO n)) (keyIndNIO n))
    (hDB : Fits w D_B)
    (hTSlack : T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki)
    (hcLe : c_exec ≤ cAdvK)
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hBMPrim : KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run)
    (R_shcr : TwoStageRAMTransducer)
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S)) R_shcr
      (fun _ => True) (KeyIndAdvOK S b))
    (_hBounded : (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total (primQueryBudget S b)).Bounded) :
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (2 * pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n))
        (pqxdhDescH D_ki D_B) cAdvK shcrNat ∧
      KemShCr MP.P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total (primQueryBudget S b)) ≤
        KemShCr MP.P shcrNat := by
  obtain ⟨⟨g, hQ_ki, hQ_mp, ⟨Sp_B, r_B, p_B, dBOut, hBitsB0, hRunB0⟩, hSimB⟩, hFitB⟩ := hBMPrim
  have hBitsB : ramProgramBits p_B + 1 ≤ D_B := by
    rw [← show (BitCodec.encode dBOut).length = 1 by cases dBOut <;> rfl]; exact hBitsB0
  have hpBLt : p_B.length < 2 ^ w := by
    have := prog_length_le_bits p_B; have := natFieldBits_pos_two r_B
    have := natFieldBits_pos_two p_B.length; unfold Fits at hDB; unfold ramProgramBits at hBitsB; omega
  obtain ⟨hHaltB, hCanonB, hWordsB, hEqB⟩ := narrow_ansBudget_words hnMax hRunB0
  let T_H := pqxdhTimeH S b b.q_ro T_ki (keyIndNIO n)
  let P := mkShcrParams S b w n (primQueryBudget S b) cAdvK
  let shcrNat := mkMPrimShcrNat ℓ Pt MP.sP P R_shcr p_B T_H
  obtain ⟨⟨Sp, hHalts12⟩, ⟨RelMach, hStage1M, hStage2M⟩⟩ :=
    hExec.shcr_exec hLaw hPt512 hS MP hP hSpqr b w n T_ki T_exec D_B cAdvK c_exec W_exec
      hw hnMin hnMax hW hTSlack hcLe B (g ()) p_B dBOut Sp_B hpBLt
      (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hQ_ki)
      (isQueryBoundP_mono_pred _ (fun q hq => by rcases q with _ | (_ | _) <;> simp at hq ⊢) hQ_mp)
      hHaltB hCanonB hWordsB hEqB hSimB hFitB R_shcr hDki hRed
  obtain ⟨kPt, hkPtLe, hkPtEq⟩ := hPt512
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => by rw [hkPtEq p]; exact hkPtLe
  have hIdPair : (fun cs : Bytes × RAMSnapshot (mprimRegs R_shcr.r r_B) => (cs.1, cs.2)) = id :=
    funext fun cs => by cases cs; rfl
  refine ⟨shcrNat, ⟨mkMPrimShcrNat_bounded ℓ Pt MP.sP P R_shcr p_B T_H, le_rfl⟩,
    ⟨mprimShcrChooseW ℓ Pt P R_shcr p_B T_H, mprimShcrFindW ℓ Pt P R_shcr p_B T_H,
     isQueryBoundP_mprimShcrChooseW_sess ℓ Pt P (by dsimp [P, mkShcrParams]; have := hw.1; omega) R_shcr p_B T_H,
     isQueryBoundP_mprimShcrFindW_sess ℓ Pt P (by dsimp [P, mkShcrParams]; have := hw.1; omega) R_shcr p_B T_H,
     ⟨mprimRegs R_shcr.r r_B, mprimShcrProg1 P R_shcr p_B, mprimShcrProg2 P R_shcr p_B,
      ([] : Bytes), ([] : Bytes), id, T_H, T_H, Sp, by omega,
      mprimShcrProg12_ramProgramBits_le P R_shcr p_B hw hDki hRed.res.desc hRed.res.r_le hDB hBitsB,
      fun x₁ hx₁ => ⟨hHalts12 x₁ hx₁, by dsimp only [shcrNat, mkMPrimShcrNat, mprimShcrChooseW, P, mkShcrParams, eqOnAnsAt, id]; rw [hIdPair, id_map]⟩,
      fun st x₂ _ => by dsimp only [shcrNat, mkMPrimShcrNat, mprimShcrFindW, P, mkShcrParams, eqOnAnsAt, id]⟩,
     fun pk sk _ => by dsimp only [shcrNat, mkMPrimShcrNat]; rw [hIdPair, id_map], fun _ _ _ _ => rfl⟩,
    kemShCr_adv_le_of_mprimStage12 ℓ Pt hPt hP hSpqr B hFitB hEqB hSimB hRed
      (fun pk sk _ => by dsimp only [shcrNat, mkMPrimShcrNat]; rw [hIdPair, id_map]) (fun _ _ _ _ => rfl) RelMach hStage1M hStage2M⟩

/-- **Combine 1-stage `(sig_link, gdh_link)` with `shcr_link_of_exec`** to form
`KeyIndMPrimTransducerLinksSlack (Pt := Pt) D_ki S ℓ`. -/
theorem keyIndMPrimTransducerLinksSlack_of_oneStage {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {D_ki : ℕ} (hDki : D_ki ≤ 2 ^ 38)
    (S : Setup) (ℓ : ℕ)
    (hSig :
      LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SetupFits32 S →
      ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
      ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
        let nIO := keyIndNIO n
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
        T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
        ∀ (B : BoundedAdv (KeyIndAdversary S) b),
          KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
          ∀ R_sig : OracleRAMTransducer,
            RAMRedForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
              SigInHonest SigDdhAnsHonest sigChalPreds
              ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
              (sigWire (keyIndGame S)) R_sig (KeyIndAdvOK S b) →
            let sig := sigAdvOf w R_sig (keyIndGame S) B.1.run b.q_total
              (2 * min S.N_spk_tot S.N_recv) (gdhQueryBudget S b) (gdhPrimQueryBudget S b)
            sig.Bounded →
            ∃ sigNat : GapSigEufCmaAdv,
              (sigNat.Bounded ∧ sigNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                sigNat.q_ddh ≤ gdhQueryBudget S b ∧
                sigNat.q_prim ≤ gdhPrimQueryBudget S b + cAdvK) ∧
              GapSigMPrimRAMWithin ℓ Pt MP.sP w (pqxdhTimeH S b b.q_ro T_ki nIO)
                (pqxdhDescH D_ki D_B) cAdvK sigNat ∧
              GapSigEufCma MP.P MP.P.isValidDhTriple sig ≤
                GapSigEufCma MP.P MP.P.isValidDhTriple sigNat)
    (hGdh :
      LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SetupFits32 S →
      ∀ (MP : ModelPrimBundle ℓ Pt), CryptoWellFormedPrimitivesδ MP.P → SpqrOutBounded MP.P →
      ∀ (b : QueryBudget) (w n T_ki T_exec D_B cAdvK c_exec W_exec : ℕ),
        let nIO := keyIndNIO n
        RAMWordWindow w → ramWireMin ≤ n → n ≤ ramWireMax →
        RAMWidthOK w (16 * pqxdhAddrBudget S b T_ki nIO) nIO → Fits w D_B →
        T_exec + 64 * c_exec + 12 * W_exec ≤ T_ki → c_exec ≤ cAdvK →
        ∀ (B : BoundedAdv (KeyIndAdversary S) b),
          KeyIndMPrimRAMWithinWords ℓ S MP w n T_exec D_B b.q_total c_exec W_exec B.1.run →
          ∀ R_gdh : OracleRAMTransducer,
            RAMRedForAbstract D_ki S b w n nIO b.q_ro (keyIndKindCounts b) pqChalAnsBudget
              GdhInHonest SigDdhAnsHonest gdhChalPreds
              ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
              (gdhWire (keyIndGame S)) R_gdh (KeyIndAdvOK S b) →
            let gdh := gdhAdvOf w R_gdh (keyIndGame S) B.1.run b.q_total
              (gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv) (gdhPrimQueryBudget S b)
            gdh.Bounded →
            ∃ gdhNat : GapDhWithSignAdv,
              (gdhNat.Bounded ∧ gdhNat.q_ddh ≤ gdhQueryBudget S b ∧
                gdhNat.q_sig ≤ 2 * min S.N_spk_tot S.N_recv ∧
                gdhNat.q_prim ≤ gdhPrimQueryBudget S b + cAdvK) ∧
              GapDhMPrimRAMWithin ℓ Pt MP.sP w (pqxdhTimeH S b b.q_ro T_ki nIO)
                (pqxdhDescH D_ki D_B) cAdvK gdhNat ∧
              GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdh ≤
                GapDhWithSign MP.P MP.P.isValidDhTriple MP.P.pow8 gdhNat)
    (hExec : ShcrMPrimExecSound (Pt := Pt) S ℓ) :
    KeyIndMPrimTransducerLinksSlack (Pt := Pt) D_ki S ℓ :=
  ⟨hSig, hGdh, shcr_link_of_exec hDki hExec⟩

end Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimLink2
