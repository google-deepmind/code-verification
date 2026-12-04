/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileCodec2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.RamLib.Spec

/-!
# Unconditional `CompGameDesSer` Phase Wrappers, `PCCaps`, Layout & Width Closers (`HaltedPhaseWrappers`, D1)

Untrusted, proofs only (`Computational/Proofs/`), **zero new hypothesis bundles**.

Discharges unconditionally from `CompGameDesSer` (`26bf329b7b`) and `HaltedPCCapsChain` (`e57132b76f`)
across **both** Regime A (`w = 64`) and Regime B (`64 ≤ w ≤ 192`, including `n = 2 ^ 130`):

1. **Concrete `w = 64` & `w = 192` Layout & Time Parameters (§1):**
   * `compNatFB nIO := nIO + 8` and `compNatHB nIO := nIO + 756_000_016`:
     - `LayoutOK` holds unconditionally for all 3 phases of `Rk = haltedPureKindRedSat` (`dst = 3`)
       and all 6 phases of `Rp = haltedPurePrefixRed2Sat` (`dst ∈ {3, 4}`).
     - `InOK w (compNatHB nIO) bs` holds unconditionally for all `bs` with `bs.length ≤ nIO`
       (including `()`, `Bool`, and `Bool × Bool` boundary wire encodings).
     - `bhAnsBudgetTight_le_sessionIOBound` (`bhAnsBudgetTight S ℓ t ≤ sessionIOBound ℓ qep n`) and
       `two_pow_28_le_sessionIOBound` (`2 ^ 28 ≤ sessionIOBound ℓ qep n`).
   * `sR_fits_w` & `hb_add_modelRAMTime_lt_sR`: `Fits w S_R` (`S_R < 2 ^ w`) and
     `compNatHB nIO + modelRAMTime S ℓ qep b qStart qs nIO < S_R` unconditionally under
     `RAMWordWindow w` and `RAMWidthOK w (2 * (modelRAMTime + modelRAMTimeByKind)) nIO`.

2. **Unconditional `PCCaps (2 ^ 193) 16000` & `dst ≤ 2 ^ 192` for `compNatRC` and `compNatRC2SaveQ` (§2):**
   * `compNatRC_pccaps_193` and `compNatRC2SaveQ_pccaps_193`: prove `PCCaps (2 ^ 193) 16000` and
     `dst ≤ 2 ^ 192` on all 3 phases of `compNatRC` (applied to `Rk`) and all 6 phases of
     `compNatRC2SaveQ` (applied to `Rp`), at arbitrary `(xMax, tD, tS)` parameters.

3. **Unconditional `phaseOverhead` Linear Bounds (§3):**
   * `compNatRC_phaseOverhead_bounds` and `compNatRC2SaveQ_phaseOverhead_bounds` at concrete
     `tDI = w + 25`, `tSI = 10`, `tDS = bhQueryTD w nIO`, `tSS = 64 * (18 * ℓ + 2 ^ 26) + 38000`,
     `tDC = w + 50`, `tSC = 37210`, `tDR = w + 50`, `tDF = w + 90`, `tSF = 23`.

4. **Canonical Exact-Bit `DesSerOKG` & Flexible-`Δ` `finish` Wrappers (§4):**
   * `desSerOKG_mono_gsupp`: monotone postcondition strengthening on `gsupp`.
   * `compHandle_dsStep_canon` (`KindStepRelCanon`), `compHandle_dsPost_canon`,
     `compPreSaveQ_dsPre_canon` (`PreRelCanon` + `InvPQT`), `compResPair_dsRes_canon`,
     `compFinish_dsFin_flex`, and `compFin2_dsFin_flex` (avoiding any `(qTot + 2) * finish.cost`
     product so `NatWidthOK` holds at `w = 64` as well as `64 ≤ w ≤ 192`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt WireCodec nativeWire packBits ramLoad ramTime
  wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Env GameCodec Iface Ops Sig TwoStageCostedReduction
  Ty atomicPureOps atomicSig prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs PrefixCtx bhGame kindWire modelRAMTime
  modelRAMTimeByKind prefixWire)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (nativeWire_decodeOut_encode)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Compile.CompileCodec (blockAt_whole)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N InvPN desSerOKG_of_V
  upd2_apply)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampL concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameRepr Repr ValFitsW gsupp
  numRegs regFp regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  Repr_valFitsW desStore_facts fits_mono loadCfg ramLoad_eq regLen regOut regSt regX stStoreCode
  stStoreCode_safe writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer SafeAll execs)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR_L)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (InvPQT bhGame_decR_bhRespPairSer
  bhQueryDesCode bhQueryDesCode_length bhQueryDesLen bhQueryDes_desOK bhQueryTD bhQueryTD_mono
  bhRespPairSer bhRespPairSer_bits bhRespPairSer_bits_ne_nil bhRespPairSer_len_le
  bhRespPairSer_tS_le boolLayA boolLayA_layEnc boolLayA_layMaxK boolLayA_layOK boolLayA_noList
  boolLayA_phaseDesLen boolPairLayA boolPairLayA_layMaxK boolPairLayA_noList boolPairLayA_phaseDesLen
  boolSerA compCdPC compFin2PC compFin2_dsFin compFinishPC compFinish_dsFin compHandlePC
  compHandlePC_size_wide compHandle_dsPost_strong compHandle_dsStep_strong compInitPC compNatRC
  compNatRC2SaveQ compPreSaveQPC compPreSaveQPC_size_wide compPreSaveQ_dsPre_strong compPreSumSer
  compPreSumSer_inl_tS_le compPreSumSer_inr_tS_le compPreSumSer_len_le compResPairPC
  compResPairPC_size_wide compResPair_dsRes_strong lawful_prefixCtx
  natDesSerOK_haltVS natSerSufS pairQLoadCode pairQLoadCode_exec pairQLoadCode_safe
  pcCaps_of_bhPhase_wide pcCaps_of_resPair_wide preQLoadSaveCode preQLoadSaveCode_exec
  preQLoadSaveCode_safe prefixCtxSerA prefixCtxSerA_len_le resQGlue resQGlue_exec resQGlue_safe
  sp_boolSerA sp_prefixCtxSerA sp_unitSerA unitLayA unitLayA_layMaxK unitLayA_noList
  unitLayA_phaseDesLen unitSerA)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (ExtLSize QueryLOn
  compFullEMF_extBounds_193 compLen_concreteExtCodeC_le_nodes_size_on
  haltedPureKindRedCd_size_and_nodes_le haltedPurePrefixRed2Cd_size_and_nodes_le
  nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  PreRelCanon haltedPureKindRedSat_eq_cd haltedPurePrefixRed2Sat_eq_cd mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec TwoUncoveredInlineOps extraTblOfTwoOps extraTblOfTwoOps_len
  extraTblOfTwoOps_req extraTblOfTwoOps_w fits_and_succ_le_193_of_ramWidthOK queryLOn_of_queryL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
  (compReq_haltedPureKindRedSat_le compReq_haltedPurePrefixRed2Sat_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindSampCode
  e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesPhaseCode ndesPhaseCode_len_eq
  ndesPhase_desOK ndesSlopeTD layConst laySlope)
open Computational.Proofs.WordRAM.Native.Layout (LayOK)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK natCdPC natCdPC_size_wide
  natDesLen natFin2PC natFin2PC_size_wide natFinishPC natFinishPC_size_wide
  natInitPC natInitPC_size_wide ndesPhaseCode_len_natDesLen pcCaps_of_init_wide pcCaps_of_step_wide)

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Concrete `w = 64` & `w = 192` Layout, `InOK`, Answer-Budget, and `S_R` Width Bounds -/

/-- Frame base `nIO + 8`, strictly above any `ramLoad` input `[0 .. wordsFor w |bs|]` for `|bs| ≤ nIO`
across both Regime A (`w = 64`) and Regime B (`64 ≤ w ≤ 192`, including `n = 2 ^ 130`). -/
@[expose] def compNatFB (nIO : ℕ) : ℕ := nIO + 8

/-- Ghost heap base `nIO + 756_000_016` (`= compNatFB nIO + 8 + 7 * 108_000_000`), accommodating
both `Rk` (`compReq ≤ 7 * 50_000_000`) and `Rp` (`compReq ≤ 7 * 108_000_000`) frame windows. -/
@[expose] def compNatHB (nIO : ℕ) : ℕ := nIO + 756000016

/-- Concrete deserializer/serializer time budgets for `compNatRC` and `compNatRC2SaveQ`
(`tSS` depends on `ℓ`, NOT on `n`, keeping `0 * n` serializer slope in Regime B). -/
@[expose] def compNatTDI (w : ℕ) : ℕ := w + 25
@[expose] def compNatTSI : ℕ := 10
@[expose] def compNatTDS (w nIO : ℕ) : ℕ := bhQueryTD w nIO
@[expose] def compNatTSS (ℓ : ℕ) : ℕ := 64 * (18 * ℓ + 2 ^ 26) + 38000
@[expose] def compNatTDC (w : ℕ) : ℕ := w + 50
@[expose] def compNatTSC : ℕ := 37210
@[expose] def compNatTDR (w : ℕ) : ℕ := w + 50
@[expose] def compNatTSR (ℓ : ℕ) : ℕ := 64 * (18 * ℓ + 2 ^ 26) + 38000
@[expose] def compNatTDF (w : ℕ) : ℕ := w + 90
@[expose] def compNatTSF : ℕ := 23

theorem two_pow_28_le_sessionIOBound (ℓ qep n : ℕ) :
    2 ^ 28 + 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  dsimp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
  omega

theorem bhAnsBudgetTight_le_bound (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ t ≤ 18 * ℓ + 2 ^ 26 := by
  rcases t with (kq | cq) | ⟨_, (((_ | _) | _) | _) | _⟩ <;>
    dsimp only [bhAnsBudgetTight] <;> omega

theorem bhAnsBudgetTight_le_sessionIOBound (S : Setup) (ℓ qep n : ℕ) (t : (BhG S ℓ).Domain) :
    bhAnsBudgetTight S ℓ t ≤ sessionIOBound ℓ qep n := by
  have h1 := bhAnsBudgetTight_le_bound S ℓ t
  dsimp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
  omega

theorem compNatTSS_ge_37250 (ℓ : ℕ) : 37250 ≤ compNatTSS ℓ := by
  dsimp only [compNatTSS]; omega

theorem compNat_layoutOK_of_req_le (nIO dst room : ℕ) (hdst1 : 1 < dst) (hdst4 : dst ≤ 4)
    (hroom : room ≤ 7 * 108000000) :
    LayoutOK (compNatFB nIO) (compNatHB nIO) dst room := by
  refine ⟨hdst1, ?_, ?_⟩ <;> dsimp only [compNatFB, compNatHB] <;> omega

/-- Unconditional `LayoutOK` for all 3 phases of `Rk = haltedPureKindRedSat` (`dst = 3`). -/
theorem compNat_layoutOK_kind {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.init) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.handle) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rk.finish) := by
  intro nIO qDR qInst Rk E EC
  have r :=
    compReq_haltedPureKindRedSat_le S ℓ MP qep w n hWin b qStart qs hW twoOps qcs
  change compReq E EC Rk.init + compReq E EC Rk.handle + compReq E EC Rk.finish ≤ 7 * 50000000 at r
  exact ⟨compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega)⟩

/-- Unconditional `LayoutOK` for all 6 phases of `Rp = haltedPurePrefixRed2Sat` (`dst = 3` and
`dst = 4` on `resume`). -/
theorem compNat_layoutOK_prefix {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp.init) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp.handlePre) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp.chDone) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 4 (compReq E EC Rp.resume) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp.handlePost) ∧
    LayoutOK (compNatFB nIO) (compNatHB nIO) 3 (compReq E EC Rp.finish) := by
  intro nIO qDR qInst Rp E EC
  have r :=
    compReq_haltedPurePrefixRed2Sat_le S ℓ MP qep w n hWin b qStart qs hk hW twoOps qcs
  change compReq E EC Rp.init + compReq E EC Rp.handlePre + compReq E EC Rp.chDone +
      compReq E EC Rp.resume + compReq E EC Rp.handlePost + compReq E EC Rp.finish ≤
      7 * 108000000 at r
  exact ⟨compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 4 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega),
    compNat_layoutOK_of_req_le nIO 3 _ (by decide) (by decide) (by omega)⟩

/-- Unconditional `InOK w (compNatHB nIO) bs` whenever `Fits w nIO` and `bs.length ≤ nIO`. -/
theorem compNat_inOK {w nIO : ℕ} (hw : 0 < w) (hFits : Fits w nIO) {bs : List Bool}
    (hlen : bs.length ≤ nIO) :
    InOK w (compNatHB nIO) bs := by
  refine ⟨fits_mono hlen hFits, ?_⟩
  rw [packBits_length hw]
  have hwle : wordsFor w bs.length ≤ bs.length := wordsFor_le_self hw bs.length
  dsimp only [compNatHB]
  omega

private theorem fits_of_ramWidthOK {w T nIO : ℕ} (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w T nIO) :
    Fits w nIO ∧ Fits w (T + nIO + 2) := by
  have hw64 : 64 ≤ w := hWin.1
  have hLog : Nat.log 2 ((T + nIO + 1) * (w + 1)) < w := by
    unfold RAMWidthOK at hW; omega
  have hPos : (T + nIO + 1) * (w + 1) ≠ 0 := by positivity
  have hLtPow : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hPos).mp hLog
  have hSR_le : T + nIO + 2 ≤ (T + nIO + 1) * (w + 1) := by
    have : 2 * (T + nIO + 1) ≤ (T + nIO + 1) * (w + 1) := by nlinarith
    omega
  have hFitsSR : Fits w (T + nIO + 2) := lt_of_le_of_lt hSR_le hLtPow
  exact ⟨fits_mono (by omega) hFitsSR, hFitsSR⟩

private theorem thousand_nIO_le_modelRAMTime (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (nIO : ℕ) :
    1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
  dsimp only [modelRAMTime, ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
    _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]
  have : 1 * (nIO + 1) ≤
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k + 1) * (nIO + 1) :=
    Nat.mul_le_mul_right (nIO + 1) (by omega)
  omega

/-- Unconditional `Fits w S_R` (`S_R < 2 ^ w`) and `compNatHB nIO + modelRAMTime < S_R` under
`RAMWordWindow w` and `RAMWidthOK w (2 * (modelRAMTime + modelRAMTimeByKind)) nIO`. -/
theorem compNat_sR_fits_w (S : Setup) (ℓ qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let nIO := sessionIOBound ℓ qep n
    let T := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)
    let S_R := T + nIO + 2
    Fits w nIO ∧
    Fits w S_R ∧
    compNatHB nIO + modelRAMTime S ℓ qep b qStart qs nIO < S_R := by
  intro nIO T S_R
  obtain ⟨hFitsIO, hFitsSR⟩ := fits_of_ramWidthOK hWin hW
  have hn28 : 268435456 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h
    omega
  have hMR := thousand_nIO_le_modelRAMTime S ℓ qep b qStart qs nIO
  have hLt : ∀ (io mr mk : ℕ), 268435456 ≤ io → 1024 * (io + 1) ≤ mr →
      compNatHB io + mr < 2 * (mr + mk) + io + 2 := by
    intro io mr mk _ _; dsimp only [compNatHB]; omega
  exact ⟨hFitsIO, hFitsSR, hLt nIO _ _ hn28 hMR⟩

/-! ## §2. Unconditional `PCCaps (2 ^ 193) 16000` & `dst ≤ 2 ^ 192` for `compNatRC` & `compNatRC2SaveQ` -/

private theorem boolSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []).len = 13 := rfl

private theorem unitSerA_len_eq (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] :
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []).len = 0 := rfl

private theorem compInitPC_pccaps_193 {ℓ w FB HB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natInitPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB HB room xMax lB tD tS (unitLayA (ℓ := ℓ) (Pt := Pt)) trivial unitLayA_noList
    (by rw [unitLayA_layMaxK]; exact Nat.zero_le _)
    (unitSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o _ => sp_unitSerA [] o)
    (by rw [unitLayA_phaseDesLen, unitSerA_len_eq]; omega)
  rw [unitLayA_phaseDesLen, unitSerA_len_eq] at hsz
  have hlen := hsz.1
  exact pcCaps_of_init_wide hHB hFB (by dsimp only [compInitPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFinishPC_pccaps_193 {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFinishPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolLayA_phaseDesLen, boolSerA_len_eq]; omega)
  rw [boolLayA_phaseDesLen, boolSerA_len_eq] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFinishPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compCdPC_pccaps_193 {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compCdPC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsL := prefixCtxSerA_len_le (ℓ := ℓ) (w := w) (Pt := Pt) (π := []) (by simp)
  have hsz := natCdPC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolLayA (ℓ := ℓ) (Pt := Pt)) trivial boolLayA_noList
    (by rw [boolLayA_layMaxK]; norm_num)
    (prefixCtxSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_prefixCtxSerA [] o ho)
    (by rw [boolLayA_phaseDesLen]; omega)
  rw [boolLayA_phaseDesLen] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compCdPC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compFin2PC_pccaps_193 {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have h2 : 2 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hsz := natFin2PC_size_wide (S := atomicSig ℓ Pt) (N₀ := 2 ^ 193) (enc := aEnc ℓ Pt) hw
    h15 hwN FB room xMax lB tD tS (boolPairLayA (ℓ := ℓ) (Pt := Pt)) ⟨trivial, trivial⟩
    boolPairLayA_noList (by rw [boolPairLayA_layMaxK]; norm_num)
    (boolSerA (ℓ := ℓ) (Pt := Pt) w []) hdst (fun o ho => sp_boolSerA [] o ho)
    (by rw [boolPairLayA_phaseDesLen, boolSerA_len_eq]; omega)
  rw [boolPairLayA_phaseDesLen, boolSerA_len_eq] at hsz
  have hlen := hsz.1
  exact pcCaps_of_step_wide hFB (by dsimp only [compFin2PC]; omega) hsz.2.1 hsz.2.2 h2

private theorem compHandlePC_pccaps_193 (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compHandlePC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compPreSaveQPC_pccaps_193 (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw4 : 4 ≤ w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (h8ℓ : 8 * ℓ ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compPreSaveQPC S ℓ w Pt hw4 FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have h512 : 512 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := compPreSumSer_len_le S ℓ w Pt
  have hbhLen : bhQueryDesLen = 9034 := rfl
  have hsz := compPreSaveQPC_size_wide S ℓ w (2 ^ 193) Pt hw4 h512 hwN FB room xMax lB tD tS hdst
    (by rw [hbhLen]; omega)
  exact pcCaps_of_bhPhase_wide h15 hFB h8ℓ hsz.1 hsz.2.1 hsz.2.2.1

private theorem compResPairPC_pccaps_193 (S : Setup) {ℓ w FB room xMax lB tD tS dst : ℕ}
    (Pt : Type) [BitCodec Pt] (hw : 0 < w) (hw192 : w ≤ 192)
    (hFB : FB ≤ 2 ^ 193) (hdst : dst ≤ 2 ^ 193)
    (hlB : lB ≤ 16384 * 108000000 + 108000000) :
    PCCaps (2 ^ 193) 16000 (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) := by
  have h15 : 15 ≤ (2 : ℕ) ^ 193 := by norm_num
  have hwN : w ≤ 2 ^ 193 := hw192.trans (by norm_num)
  have hsL := bhRespPairSer_len_le S ℓ w Pt (π := []) (by simp)
  have hsz := compResPairPC_size_wide S ℓ w (2 ^ 193) Pt hw h15 hwN FB room xMax lB tD tS hdst
    (by omega)
  exact pcCaps_of_resPair_wide h15 hFB (by omega) hsz.2.1 hsz.2.2.1

private theorem fb_hb_le_193 {w nIO : ℕ} (hWin : RAMWordWindow w) (hFits : Fits w nIO) :
    compNatFB nIO ≤ 2 ^ 193 ∧ compNatHB nIO ≤ 2 ^ 193 := by
  have hw192 : w ≤ 192 := hWin.2
  have hpow : 2 ^ w ≤ (2 : ℕ) ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hn192 : nIO < 2 ^ 192 := lt_of_lt_of_le hFits hpow
  have hc1 : (8 : ℕ) < 2 ^ 192 := by norm_num
  have hc2 : (756000016 : ℕ) < 2 ^ 192 := by norm_num
  have htwo : (2 : ℕ) ^ 192 + 2 ^ 192 = 2 ^ 193 := by norm_num
  refine ⟨?_, ?_⟩
  · dsimp only [compNatFB]
    calc nIO + 8 ≤ 2 ^ 192 + 2 ^ 192 := Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc1)
      _ = 2 ^ 193 := htwo
  · dsimp only [compNatHB]
    calc nIO + 756000016 ≤ 2 ^ 192 + 2 ^ 192 :=
          Nat.add_le_add (Nat.le_of_lt hn192) (Nat.le_of_lt hc2)
      _ = 2 ^ 193 := htwo

private theorem size_nodes3_of_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut out : Ty S₀}
    {R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out} (hEq : R₁ = R₂)
    {B₁ B₂ : ℕ}
    (h : R₂.size ≤ B₁ ∧ compNodes R₂.init + compNodes R₂.handle + compNodes R₂.finish ≤ B₂) :
    R₁.size ≤ B₁ ∧ compNodes R₁.init + compNodes R₁.handle + compNodes R₁.finish ≤ B₂ :=
  hEq ▸ h

private theorem size_nodes6_of_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    {R₁ R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out} (hEq : R₁ = R₂)
    {B₁ B₂ : ℕ}
    (h : R₂.size ≤ B₁ ∧
      compNodes R₂.init + compNodes R₂.handlePre + compNodes R₂.chDone +
        compNodes R₂.resume + compNodes R₂.handlePost + compNodes R₂.finish ≤ B₂) :
    R₁.size ≤ B₁ ∧
      compNodes R₁.init + compNodes R₁.handlePre + compNodes R₁.chDone +
        compNodes R₁.resume + compNodes R₁.handlePost + compNodes R₁.finish ≤ B₂ :=
  hEq ▸ h

private theorem compNatRC_pccaps_of_size_nodes {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : I.Tag → Prop}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hEL : ExtLSize 16384 E) (hscL : SampL 16384 sc) (hqcL : QueryLOn 16384 P qc)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hU : RedQueriesIn P R)
    (hSz : R.size ≤ 108000000)
    (hNodes : compNodes R.init + compNodes R.handle + compNodes R.finish ≤ 108000000)
    {FB HB : ℕ} (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193)
    (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    (PCCaps (2 ^ 193) 16000
        (compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).init ∧
      PCCaps (2 ^ 193) 16000
        (compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).step ∧
      PCCaps (2 ^ 193) 16000
        (compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).fin) ∧
    ((compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).init.dst ≤
        2 ^ 192 ∧
      (compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).step.dst ≤
        2 ^ 192 ∧
      (compNatRC hw4 E (concreteExtCodeC sc qc) R FB HB xI xS xF tDI tSI tDS tSS tDF tSF).fin.dst ≤
        2 ^ 192) := by
  have hszEq : R.init.size + R.handle.size + R.finish.size = R.size := rfl
  have lI := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.init hU.init
  have lS := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handle hU.handle
  have lF := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.finish hU.finish
  have mI : 16384 * compNodes R.init ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have mS : 16384 * compNodes R.handle ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have mF : 16384 * compNodes R.finish ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have hdst3 : (3 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst193 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨⟨compInitPC_pccaps_193 Pt (by omega) hw192 hFB hHB hdst193 (le_trans lI (by omega)),
    compHandlePC_pccaps_193 S Pt hw4 hw192 hFB h8ℓ hdst193 (le_trans lS (by omega)),
    compFinishPC_pccaps_193 Pt (by omega) hw192 hFB hdst193 (le_trans lF (by omega))⟩,
    ⟨hdst3, hdst3, hdst3⟩⟩

private theorem compNatRC2SaveQ_pccaps_of_size_nodes {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : I.Tag → Prop}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (h8ℓ : 8 * ℓ ≤ 2 ^ 193)
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hEL : ExtLSize 16384 E) (hscL : SampL 16384 sc) (hqcL : QueryLOn 16384 P qc)
    (R : TwoStageCostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hU : RedQueriesIn2 P R)
    (hSz : R.size ≤ 108000000)
    (hNodes : compNodes R.init + compNodes R.handlePre + compNodes R.chDone +
      compNodes R.resume + compNodes R.handlePost + compNodes R.finish ≤ 108000000)
    {FB HB : ℕ} (hFB : FB ≤ 2 ^ 193) (hHB : HB ≤ 2 ^ 193)
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) :
    let rc := compNatRC2SaveQ hw4 E (concreteExtCodeC sc qc) R FB HB xI xP xC xR xO xF
      tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    (PCCaps (2 ^ 193) 16000 rc.init ∧
      PCCaps (2 ^ 193) 16000 rc.pre ∧
      PCCaps (2 ^ 193) 16000 rc.cd ∧
      PCCaps (2 ^ 193) 16000 rc.res ∧
      PCCaps (2 ^ 193) 16000 rc.post ∧
      PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧
      rc.pre.dst ≤ 2 ^ 192 ∧
      rc.cd.dst ≤ 2 ^ 192 ∧
      rc.res.dst ≤ 2 ^ 192 ∧
      rc.post.dst ≤ 2 ^ 192 ∧
      rc.fin.dst ≤ 2 ^ 192) := by
  have hszEq : R.init.size + R.handlePre.size + R.chDone.size +
      R.resume.size + R.handlePost.size + R.finish.size = R.size := rfl
  have l1 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.init hU.init
  have l2 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePre hU.handlePre
  have l3 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.chDone hU.chDone
  have l4 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.resume hU.resume
  have l5 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.handlePost hU.handlePost
  have l6 := compLen_concreteExtCodeC_le_nodes_size_on E sc qc (by decide : 104 ≤ 16384)
    hEL hscL hqcL R.finish hU.finish
  have m1 : 16384 * compNodes R.init ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m2 : 16384 * compNodes R.handlePre ≤ 16384 * 108000000 :=
    Nat.mul_le_mul_left 16384 (by omega)
  have m3 : 16384 * compNodes R.chDone ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m4 : 16384 * compNodes R.resume ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have m5 : 16384 * compNodes R.handlePost ≤ 16384 * 108000000 :=
    Nat.mul_le_mul_left 16384 (by omega)
  have m6 : 16384 * compNodes R.finish ≤ 16384 * 108000000 := Nat.mul_le_mul_left 16384 (by omega)
  have hdst3 : (3 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst4 : (4 : ℕ) ≤ 2 ^ 192 := by norm_num
  have hdst3_193 : (3 : ℕ) ≤ 2 ^ 193 := by norm_num
  have hdst4_193 : (4 : ℕ) ≤ 2 ^ 193 := by norm_num
  exact ⟨⟨compInitPC_pccaps_193 Pt (by omega) hw192 hFB hHB hdst3_193 (le_trans l1 (by omega)),
    compPreSaveQPC_pccaps_193 S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l2 (by omega)),
    compCdPC_pccaps_193 Pt (by omega) hw192 hFB hdst3_193 (le_trans l3 (by omega)),
    compResPairPC_pccaps_193 S Pt (by omega) hw192 hFB hdst4_193 (le_trans l4 (by omega)),
    compHandlePC_pccaps_193 S Pt hw4 hw192 hFB h8ℓ hdst3_193 (le_trans l5 (by omega)),
    compFin2PC_pccaps_193 Pt (by omega) hw192 hFB hdst3_193 (le_trans l6 (by omega))⟩,
    ⟨hdst3, hdst3, hdst3, hdst4, hdst3, hdst3⟩⟩

/-- **Unconditional 1-stage `PCCaps (2 ^ 193) 16000` + `dst ≤ 2 ^ 192`** for `compNatRC` applied
to `Rk = haltedPureKindRedSat` at `(compNatFB nIO, compNatHB nIO)` across **all** `w ∈ [64, 192]`. -/
theorem compNatRC_pccaps_193 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xI xS xF tDI tSI tDS tSS tDF tSF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let hw4 : 4 ≤ w := by have := hWin.1; omega
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc
    let rc := compNatRC hw4 E EC Rk (compNatFB nIO) (compNatHB nIO) xI xS xF
      tDI tSI tDS tSS tDF tSF
    (PCCaps (2 ^ 193) 16000 rc.init ∧
      PCCaps (2 ^ 193) 16000 rc.step ∧
      PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192) := by
  intro nIO qDR qInst hw4
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hw192 hW
  have h8ell : 8 * ℓ ≤ 2 ^ 193 := le_trans (by omega : 8 * ℓ ≤ 9 * ℓ + 2) h9ell
  have hFitsIO : Fits w nIO := (fits_and_succ_le_193_of_ramWidthOK hWin hW).1
  obtain ⟨hFB, hHB⟩ := fb_hb_le_193 hWin hFitsIO
  obtain ⟨_, hEL8, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hw64 hw192 h9ell
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps)
    (extraTblOfTwoOps_w twoOps)
  have hEL : ExtLSize 16384 (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) := hEL8.mono (by decide)
  have hscL : SampL 16384 (compKindSampCode S ℓ Pt MP w (hwPos hWin)) :=
    atomicSampCodeR_L (by omega) (by decide) rfl
  have hqcL : QueryLOn 16384 e2eActiveTag qcs.qc := queryLOn_of_queryL (by decide) qcs.qc_l
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ MP qep w hWin b qStart qDR qInst
  have hSzNodes := size_nodes3_of_eq
    (haltedPureKindRedSat_eq_cd S ℓ MP qep w hWin b qStart qDR qInst)
    (haltedPureKindRedCd_size_and_nodes_le S ℓ Pt MP qep w nIO hWin b qStart qs
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW)
  exact compNatRC_pccaps_of_size_nodes hw4 hw192 h8ell
    (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qcs.qc hEL hscL hqcL
    (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst) hU
    (le_trans hSzNodes.1 (by decide)) (le_trans hSzNodes.2 (by decide))
    hFB hHB xI xS xF tDI tSI tDS tSS tDF tSF

/-- **Unconditional 2-stage `PCCaps (2 ^ 193) 16000` + `dst ≤ 2 ^ 192`** for `compNatRC2SaveQ`
applied to `Rp = haltedPurePrefixRed2Sat` at `(compNatFB nIO, compNatHB nIO)` across **all**
`w ∈ [64, 192]`. -/
theorem compNatRC2SaveQ_pccaps_193 {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let hw4 : 4 ≤ w := by have := hWin.1; omega
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let rc := compNatRC2SaveQ hw4 E EC Rp (compNatFB nIO) (compNatHB nIO) xI xP xC xR xO xF
      tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF
    (PCCaps (2 ^ 193) 16000 rc.init ∧
      PCCaps (2 ^ 193) 16000 rc.pre ∧
      PCCaps (2 ^ 193) 16000 rc.cd ∧
      PCCaps (2 ^ 193) 16000 rc.res ∧
      PCCaps (2 ^ 193) 16000 rc.post ∧
      PCCaps (2 ^ 193) 16000 rc.fin) ∧
    (rc.init.dst ≤ 2 ^ 192 ∧
      rc.pre.dst ≤ 2 ^ 192 ∧
      rc.cd.dst ≤ 2 ^ 192 ∧
      rc.res.dst ≤ 2 ^ 192 ∧
      rc.post.dst ≤ 2 ^ 192 ∧
      rc.fin.dst ≤ 2 ^ 192) := by
  intro nIO qDR qInst hw4
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have h9ell : 9 * ℓ + 2 ≤ 2 ^ 193 := nine_ell_le_of_ramWidthOK hw192 hW
  have h8ell : 8 * ℓ ≤ 2 ^ 193 := le_trans (by omega : 8 * ℓ ≤ 9 * ℓ + 2) h9ell
  have hFitsIO : Fits w nIO := (fits_and_succ_le_193_of_ramWidthOK hWin hW).1
  obtain ⟨hFB, hHB⟩ := fb_hb_le_193 hWin hFitsIO
  obtain ⟨_, hEL8, _⟩ := compFullEMF_extBounds_193 ℓ Pt w hw64 hw192 h9ell
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_req twoOps) (extraTblOfTwoOps_len twoOps)
    (extraTblOfTwoOps_w twoOps)
  have hEL : ExtLSize 16384 (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) := hEL8.mono (by decide)
  have hscL : SampL 16384 (prefixSampCode ℓ Pt MP w (hwPos hWin)) :=
    atomicSampCodeR_L (by omega) (by decide) rfl
  have hqcL : QueryLOn 16384 e2eActiveTag qcs.qc := queryLOn_of_queryL (by decide) qcs.qc_l
  have hU := haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  have hSzNodes := size_nodes6_of_eq
    (haltedPurePrefixRed2Sat_eq_cd S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
    (haltedPurePrefixRed2Cd_size_and_nodes_le S ℓ Pt MP qep w nIO hWin b qStart qs hk
      (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW)
  exact compNatRC2SaveQ_pccaps_of_size_nodes hw4 hw192 h8ell
    (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc hEL hscL hqcL
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) hU
    hSzNodes.1 hSzNodes.2 hFB hHB
    xI xP xC xR xO xF tDI tSI tDP tSP tDC tSC tDR tSR tDO tSO tDF tSF

/-! ## §3. Unconditional `phaseOverhead` Bounds at Concrete Wrapper Time Parameters -/

private theorem phaseOverhead_compInitPC {ℓ w : ℕ} (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB HB room xMax lB tD tS dst : ℕ) :
    phaseOverhead (compInitPC ℓ w Pt hw FB HB room xMax lB tD tS dst) =
      (1 + (tD + 5)) + (7 + (2 + 2 * tS)) + xMax + 1 := rfl

private theorem phaseOverhead_compFinishPC {ℓ w : ℕ} (Pt : Type) [BitCodec Pt] (hw : 0 < w)
    (FB room xMax lB tD tS dst : ℕ) :
    phaseOverhead (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) =
      (tD + 5) + (3 + (2 + 2 * tS)) + xMax + 1 := rfl

private theorem phaseOverhead_compHandlePC (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (hw4 : 4 ≤ w) (FB room xMax lB tD tS dst : ℕ) :
    phaseOverhead (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) =
      (tD + 5) + (14 + (3 + 2 * tS)) + xMax + 1 := rfl

theorem compNatRC_phaseOverhead_bounds {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (hw4 : 4 ≤ w) (hw192 : w ≤ 192) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (qep n xI xS xF : ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let rc := compNatRC hw4 E EC R (compNatFB nIO) (compNatHB nIO) xI xS xF
      (compNatTDI w) compNatTSI (compNatTDS w nIO) (compNatTSS ℓ) (compNatTDF w) compNatTSF
    phaseOverhead rc.init + phaseOverhead rc.fin ≤ xI + xF + 592 ∧
    phaseOverhead rc.step ≤ xS + 2304 * ℓ + 247 * (nIO + 1) := by
  intro nIO rc
  have hn28 : 276824064 ≤ nIO := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    have h28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
    change 2 ^ 28 + 2 ^ 23 ≤ nIO at h
    omega
  have hi : phaseOverhead rc.init =
      (1 + (compNatTDI w + 5)) + (7 + (2 + 2 * compNatTSI)) + xI + 1 :=
    phaseOverhead_compInitPC Pt _ _ _ _ _ _ _ _ _
  have hf : phaseOverhead rc.fin =
      (compNatTDF w + 5) + (3 + (2 + 2 * compNatTSF)) + xF + 1 :=
    phaseOverhead_compFinishPC Pt _ _ _ _ _ _ _ _
  have hs : phaseOverhead rc.step =
      (compNatTDS w nIO + 5) + (14 + (3 + 2 * compNatTSS ℓ)) + xS + 1 :=
    phaseOverhead_compHandlePC S ℓ w Pt hw4 _ _ _ _ _ _ _
  rw [hi, hf, hs]
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  have hStepArith : ∀ io : ℕ, 276824064 ≤ io →
      (bhQueryTD w io + 5) + (14 + (3 + 2 * (64 * (18 * ℓ + 67108864) + 38000))) + xS + 1 ≤
        xS + 2304 * ℓ + 247 * (io + 1) := by
    intro io _; dsimp only [bhQueryTD]; omega
  refine ⟨by dsimp only [compNatTDI, compNatTSI, compNatTDF, compNatTSF]; omega, ?_⟩
  dsimp only [compNatTDS, compNatTSS]
  rw [h26]
  exact hStepArith nIO hn28

/-! ## §4. Canonical `DesSerOKG` Wrappers & Flexible-`Δ` `finish` Lemmas -/

private theorem addOracleSigma_encode_eq {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [OracleRangeCodec W₁] [OracleRangeCodec W₂]
    (h₁ : ∀ q (r : W₁.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r)
    (h₂ : ∀ q (r : W₂.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r) :
    ∀ q (r : (W₁ + W₂).Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q') =
        BitCodec.encode q ++
          @BitCodec.encode ((W₁ + W₂).Range q) (OracleRangeCodec.codec q) r
  | .inl q, r => by
      change false :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        (false :: BitCodec.encode q) ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r
      rw [h₁ q r, List.cons_append]
  | .inr q, r => by
      change true :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        (true :: BitCodec.encode q) ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r
      rw [h₂ q r, List.cons_append]

private theorem singleOracleSigma_encode_eq {Q R : Type} [BitCodec Q] [BitCodec R] [Inhabited R]
    (q : (Q →ₒ R).Domain) (r : (Q →ₒ R).Range q) :
    BitCodec.encode (⟨q, r⟩ : Σ q' : (Q →ₒ R).Domain, (Q →ₒ R).Range q') =
      BitCodec.encode q ++
        @BitCodec.encode ((Q →ₒ R).Range q) (OracleRangeCodec.codec q) r := rfl

private theorem codecSat_qenc_eq (S : Setup) (ℓ : ℕ) (Pt : Type) (w : ℕ) :
    (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
      (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl

private theorem sessG_sigma_encode_eq (ℓ : ℕ) :
    ∀ (sq : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain)
      (r : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq),
      BitCodec.encode (⟨sq, r⟩ : Σ q' : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain,
          (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range q') =
        BitCodec.encode sq ++
          @BitCodec.encode ((_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq)
            (OracleRangeCodec.codec sq) r :=
  addOracleSigma_encode_eq
    (addOracleSigma_encode_eq
      (addOracleSigma_encode_eq
        (addOracleSigma_encode_eq singleOracleSigma_encode_eq singleOracleSigma_encode_eq)
        singleOracleSigma_encode_eq)
      singleOracleSigma_encode_eq)
    singleOracleSigma_encode_eq

/-- Exact decomposition `encode ⟨t, r⟩ = encode t ++ encode r` on `BhG S ℓ`. -/
theorem bhG_sigma_encode_eq (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) (r : (BhG S ℓ).Range t) :
    BitCodec.encode (⟨t, r⟩ : Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) =
      BitCodec.encode t ++ @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t) r := by
  refine addOracleSigma_encode_eq (addOracleSigma_encode_eq (fun _ _ => rfl) singleOracleSigma_encode_eq)
    (fun ⟨i, sq⟩ r => ?_) t r
  change BitCodec.encode i ++ BitCodec.encode (⟨sq, r⟩ :
      Σ q' : (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Domain,
        (_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range q') =
    (BitCodec.encode i ++ BitCodec.encode sq) ++
      @BitCodec.encode ((_root_.CryptoVerification.E2E.RAM.SessG ℓ).Range sq)
        (OracleRangeCodec.codec sq) r
  rw [sessG_sigma_encode_eq ℓ sq r, List.append_assoc]

theorem encode_bhG_range_le_of_shortAnsAt {S : Setup} {ℓ : ℕ} {B : (BhG S ℓ).Domain → ℕ}
    (t : (BhG S ℓ).Domain) (r : (BhG S ℓ).Range t)
    (h : ShortAnsAt (BhG S ℓ) B t r) :
    (@BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t) r).length ≤ B t := by
  unfold ShortAnsAt at h
  rw [bhG_sigma_encode_eq S ℓ t r, List.length_append] at h
  omega

/-- Monotone postcondition strengthening on `DesSerOKG` with access to `v ∈ gsupp`. -/
theorem desSerOKG_mono_gsupp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {Ans : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : ℕ} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₁)
    (hImp : ∀ v ∈ gsupp I Ans (wireEval cm ρ), ∀ pr, Rel₁ pr (m v) → Rel₂ pr (m v)) :
    DesSerOKG I w M enc Ans pc p lB tB snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hbP, hfP, hbS, hexit⟩ := h
  refine ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hbP, hfP, hbS, ?_⟩
  intro tm htm v c' hpc hfd hv
  obtain ⟨hp1, hp2, hp3, hrel⟩ := hexit tm htm v c' hpc hfd hv
  exact ⟨hp1, hp2, hp3, hImp v hv _ hrel⟩

/-- **Canonical 1-stage `dsStep` (`KindStepRelCanon`)** from `CompGameDesSer.compHandle_dsStep_strong`
and `ShortAnsAt (bhAnsBudgetTight S ℓ) ∧ BhAnsWordWFSat` on `gsupp`. -/
theorem compHandle_dsStep_canon {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw0))
    (FB HB dst room Δ qFuel xMax lB tB tD tS : ℕ)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    {n : ℕ} (hn : n < qFuel) {snap : RAMSnapshot numRegs} {s : Rk.σ.denote}
    {t : (BhG S ℓ).Domain}
    (hAns : ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
        BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1))
    (htS_bound : compNatTSS ℓ ≤ tS)
    (hW : NatWidthOK w HB Δ qFuel tS) (hL : LayoutOK FB HB dst room) (hΔ : tD + tB ≤ Δ)
    (hinv : InvN w (@sEnc (atomicSig ℓ Pt) _) HB Δ qFuel Rk.σ (n + 1) snap s)
    (hin : InOK w HB ((bhGame S ℓ).encQ t))
    (htD : bhQueryTD w ((bhGame S ℓ).encQ t).length ≤ tD) :
    DesSerOKG (compKindIface S ℓ Pt MP w hw0) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
      (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst)
      (phaseProg (compHandlePC S ℓ w Pt hw4 FB room xMax lB tD tS dst) body) lB tB
      snap ((bhGame S ℓ).encQ t) Rk.handle
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
      (KindStepRelCanon S ℓ MP w hw0 Rk t
        (InvN w (@sEnc (atomicSig ℓ Pt) _) HB Δ qFuel Rk.σ n)) := by
  have hResp : ∀ v ∈ gsupp (compKindIface S ℓ Pt MP w hw0) A (wireEval Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS := by
    intro v hv
    have hSh := encode_bhG_range_le_of_shortAnsAt t _ (hAns v hv).1
    have hTight := bhAnsBudgetTight_le_bound S ℓ t
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt t v.1 (hSh.trans hTight)
    rw [codecSat_qenc_eq] at ht1
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    dsimp only [compNatTSS] at htS_bound
    rw [h26] at htS_bound ht1
    omega
  have hStrong := compHandle_dsStep_strong (I := compKindIface S ℓ Pt MP w hw0)
    hw4 RAMMacros.none A FB HB dst room Δ qFuel xMax lB tB tD tS body hlB Rk.handle hn
    hResp hW hL hΔ hinv hin htD
  refine desSerOKG_mono_gsupp hStrong (fun v hv p hp => ?_)
  obtain ⟨⟨hEnc0, hNe, hDec0⟩, hInv'⟩ := hp
  have hEnc : p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) := hEnc0
  have hDec : (bhGame S ℓ).decR t p.1 = (e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1 := hDec0
  obtain ⟨hSh0, hWF⟩ := hAns v hv
  have hSh := encode_bhG_range_le_of_shortAnsAt t _ hSh0
  have hSig : BitCodec.encode (⟨t, (e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1⟩ :
      Σ q : (BhG S ℓ).Domain, (BhG S ℓ).Range q) = BitCodec.encode t ++ p.1 := by
    rw [bhG_sigma_encode_eq S ℓ t _, ← hEnc]
  have hLen : p.1.length ≤ bhAnsBudgetTight S ℓ t := by rw [hEnc]; exact hSh
  exact ⟨hNe, hSig, hDec, hLen, hWF, hInv'⟩

/-- **Canonical 2-stage `dsRes` (`compResPair_dsRes_canon`)** from `InvPQT`, proving exact-bit
`p.1 = BitCodec.encode (decR t p.1)`, `decR t p.1 = z.1`, `respOK t z.1`, and `Inv2N`. -/
theorem compResPair_dsRes_canon {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop)
    (FB HB dst room Δ q₁ q₂ xMax lB tB tD tS : ℕ) {σ π : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ))
    {t : (BhG S ℓ).Domain} {pv : π.denote} {s : σ.denote} {y : Bool} {snap : RAMSnapshot numRegs}
    (hAns : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
          ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1) ∧
        respOK t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t v.1))
    (htS_bound : compNatTSR ℓ ≤ tS)
    (hW : NatWidthOK w HB Δ (q₁ + q₂ + 1) tS) (hL : LayoutOK FB HB dst room) (hdst : 3 < dst)
    (hΔ : tD + tB ≤ Δ) (htD : w + 50 ≤ tD)
    (hinv : InvPQT S ℓ w FB HB Δ q₁ q₂ Pt π σ t snap pv s)
    (hin : InOK w HB ((nativeWire false).encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compResPairPC S ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode y) cm (.cons s (.cons pv (.cons y .nil)) : Env [σ, π, .bool])
      (fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (z : (BhG S ℓ).Range t × σ.denote) =>
        p.1 = @BitCodec.encode ((BhG S ℓ).Range t) (OracleRangeCodec.codec t)
            ((bhGame S ℓ).decR t p.1) ∧
          (bhGame S ℓ).decR t p.1 = z.1 ∧
          respOK t z.1 ∧
          Inv2N w (aEnc ℓ Pt) HB Δ q₁ q₂ σ q₂ p.2 z.2) := by
  have hResp : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
        ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, v.1) + 5) ≤ tS := by
    intro v hG
    have hSh := encode_bhG_range_le_of_shortAnsAt t _ (hAns v hG).1
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt t v.1 (hSh.trans (bhAnsBudgetTight_le_bound S ℓ t))
    rw [codecSat_qenc_eq] at ht1
    have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
    dsimp only [compNatTSR] at htS_bound; rw [h26] at htS_bound ht1; omega
  have hStrong := compResPair_dsRes_strong hw M A FB HB dst room Δ q₁ q₂ xMax lB tB tD tS
    body hlB cm (nativeWire false) rfl hResp hW hL hdst hΔ htD hinv hin
  refine desSerOKG_mono_gsupp hStrong (fun v hv p hp => ?_)
  obtain ⟨⟨hEnc, -, hDec⟩, hInv'⟩ := hp
  exact ⟨by rw [hDec]; exact hEnc, hDec, (hAns v hv).2, hInv'⟩

/-- **Flexible-`Δ` 1-stage `finish` (`compFinish_dsFin_flex`)**: decouples `finish`'s one-shot body
time `tB` from the per-query step growth `Δ_loop` (`qFuel = 0` instantiation of `compFinish_dsFin`),
requiring only `Fits w (HB + 2 * max ((qFuel + 1) * Δ_loop) (tD + tB) + tS)` (never `(qFuel + 2) * tB`,
so `w = 64` Regime A holds unconditionally!). -/
theorem compFinish_dsFin_flex {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ_loop qFuel xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs}
    (hFits : Fits w (HB + 2 * max ((qFuel + 1) * Δ_loop) (tD + tB) + tS))
    (hL : LayoutOK FB HB dst room)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ_loop qFuel σ n snap s)
    (hin : InOK w HB ((nativeWire false).encode b)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b) cm (.cons s (.cons b .nil) : Env [σ, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (nativeWire false).decodeOut p.1 = o) := by
  let Δ_fin := max ((qFuel + 1) * Δ_loop) (tD + tB)
  have hinv' : InvN w (aEnc ℓ Pt) HB Δ_fin 0 σ 0 snap s := by
    obtain ⟨h1, h2, h3⟩ := hinv
    have hmul : (qFuel - n + 1) * Δ_loop ≤ (qFuel + 1) * Δ_loop :=
      Nat.mul_le_mul_right _ (by omega)
    have hle : (qFuel + 1) * Δ_loop ≤ Δ_fin := le_max_left _ _
    exact ⟨h1, by
      change snap.data.regs regHp ≤ HB + (0 - 0 + 1) * Δ_fin
      change snap.data.regs regHp ≤ HB + (qFuel - n + 1) * Δ_loop at h2
      omega, h3⟩
  have hW' : NatWidthOK w HB Δ_fin 0 tS := ⟨hw, hFits⟩
  exact compFinish_dsFin hw M A FB HB dst room Δ_fin 0 xMax lB tB tD tS body hlB cm
    (nativeWire false) (nativeWire false) rfl rfl (le_refl 0) hW' hL (le_max_right _ _) htD htS
    hinv' hin

/-- **Flexible-`Δ` 2-stage `finish` (`compFin2_dsFin_flex`)**: decouples `finish`'s one-shot body
time `tB` from the per-query step growth `Δ_loop` (`q₁ = 0, q₂ = 0` instantiation of
`compFin2_dsFin`), requiring only `Fits w (HB + 3 * max ((q₁ + q₂ + 2) * Δ_loop) (tD + tB) + tS)`
(never `(q₁ + q₂ + 3) * tB`, so `w = 64` Regime A holds unconditionally!). -/
theorem compFin2_dsFin_flex {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (M : RAMMacros) (A : AnsPred I)
    (FB HB dst room Δ_loop q₁ q₂ xMax lB tB tD tS : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool, .bool] .bool)
    {s : σ.denote} {b y : Bool} {n : ℕ} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs}
    (hFits : Fits w (HB + 3 * max ((q₁ + q₂ + 2) * Δ_loop) (tD + tB) + tS))
    (hL : LayoutOK FB HB dst room) (hdst : 2 < dst)
    (htD : w + 90 ≤ tD) (htS : 23 ≤ tS)
    (hinv : Inv2N w (aEnc ℓ Pt) HB Δ_loop q₁ q₂ σ n snap s)
    (hin : InOK w HB ((nativeWire false).encode b ++ (nativeWire false).encode y)) :
    DesSerOKG I w M (aEnc ℓ Pt) A
      (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst)
      (phaseProg (compFin2PC ℓ w Pt hw FB room xMax lB tD tS dst) body) lB tB
      snap ((nativeWire false).encode b ++ (nativeWire false).encode y) cm
      (.cons s (.cons b (.cons y .nil)) : Env [σ, .bool, .bool]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Bool) =>
        (nativeWire false).decodeOut p.1 = o) := by
  let Δ_fin := max ((q₁ + q₂ + 2) * Δ_loop) (tD + tB)
  have hinv' : Inv2N w (aEnc ℓ Pt) HB Δ_fin 0 0 σ 0 snap s := by
    obtain ⟨h1, h2, h3⟩ := hinv
    have hmul : (q₁ + q₂ + 1 - n + 1) * Δ_loop ≤ (q₁ + q₂ + 2) * Δ_loop :=
      Nat.mul_le_mul_right _ (by omega)
    have hle : (q₁ + q₂ + 2) * Δ_loop ≤ Δ_fin := le_max_left _ _
    exact ⟨h1, by
      change snap.data.regs regHp ≤ HB + (0 + 0 + 1 - 0 + 1) * Δ_fin
      change snap.data.regs regHp ≤ HB + (q₁ + q₂ + 1 - n + 1) * Δ_loop at h2
      omega, h3⟩
  have hW' : NatWidthOK w HB Δ_fin 1 tS := ⟨hw, hFits⟩
  exact compFin2_dsFin hw M A FB HB dst room Δ_fin 0 0 xMax lB tB tD tS body hlB cm
    (nativeWire false) (nativeWire false) (nativeWire false) rfl rfl rfl (le_refl 0)
    hW' hL hdst (le_max_right _ _) htD htS hinv' hin

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
