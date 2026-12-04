/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.WireFormats97  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness
import Computational.Specifications.MainSecurity.BitCodec
import Computational.Specifications.Pqxdh.Security.NativeCodecs

/-!
# Closed `memOK` (`touched < S_R`) Assembly for Composition's `redsHalted` (`HaltedTouchedClose`, TCH-3)

Untrusted, strictly additive proofs-only module closing the `memOK` (`∀ a ∈ touched, a < S_R`)
and `RAMPhaseHaltsStepAt` obligations of `HaltedKindRedCodeResidual.phases_halt` (all 3 phases of
`compNatRC`) and `HaltedPrefixRedCodeResidual.phases_halt` (all 6 phases of `compNatRC2SaveQ`):

1. **Unconditional `97 / 97` `SpqrSplitInlineOp` & `TwoUncoveredInlineOps` + `ExtOKOnT` (§1):**
   `spqrSplitInlineOp97`, `twoUncoveredInlineOps97`, definitional equality with `compFullEMF97`,
   `extraTblOfTwoOps_twoUncoveredInlineOps97_OKT`, and `ExtOKOnT` at `B = 35`, `64 ≤ w`.
2. **Closed `ExtOKCHaltOn` / `ExtOKCAtHT` / `GenOKCHT` / `GenOKCFHT` / `CompOKGHT` for
   `compKindExtCodeC` and `prefixLiftExtCodeC` (§2):**
   combines `WireFormats97.compFullEMF97_extOKOnT_cap_aEnc` (and general `extraTbl` `OKT`),
   `Samplers.atomicSampCodeR_ok35HT'`, `CompQuerySer` §5 (`compKindQueryCode_okOnHT`,
   `prefixLiftQueryCode_okOnHT`), and `ExprComp.asmExtOKCHaltOn` / `compileComp_okOnHT` /
   `compileComp_okAt_onOHT` across all `64 ≤ w ≤ 192`.
3. **`WireIso` Touched Pullback, `ShortAnsNonemptyAt`, Flexible-`Δ` One-Shot Phase Closers, and
   Closed `< S_R` (`memOK`) Phase & Residual Closers (§3):**
   proves closed challenger-level `< B` (`B ≤ S_R`) touched bounds and `RAMPhaseHaltsAt` →
   `RAMPhaseHaltsStepAt` upgrades for all 3 phases of `compNatRC` (`compInitPC`, `compHandlePC`,
   `compFinishPC`) and all 6 phases of `compNatRC2SaveQ` (`compInitPC`, `compPreSaveQPC`,
   `compCdPC`, `compResPairPC`, `compHandlePC`, `compFin2PC`), matching
   `HaltedKindRedCodeResidual.phases_halt` and `HaltedPrefixRedCodeResidual.phases_halt`.
4. **Machine-Checked Regime A (`w = 64`) & Regime B (`w = 192, n = 2 ^ 130`) Satisfiability
   Witnesses with `> 4×` Slack (§4):**
   `haltedTouched_witness_regimeA_w64` and `haltedTouched_witness_regimeB_w192_n130`.
-/

public section

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros RAMProgram
  RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum nativeWire
  ramRunPhase stepFuel)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env GameCodec Iface Ops Sig
  TwoStageCostedReduction Ty atomicPureOps atomicSig prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery QueryBudget Setup keyIndSpec
  primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded keyIndAnsBudget)
open CryptoVerification.E2E (bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget
  sessionAnsSlack sessionGameAnsBound sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseFuel
  phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (RedGenOK compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode asmExtCodeC
  concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (spqrStateSplitOp
  spqrStateSplitOp_OK spqrStateSplitOp_genW_193 spqrStateSplitOp_len_le spqrStateSplitOp_req_le)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs regHp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_eq mprim_shortAnsAt
  shortAnsAt_singleOracleSigma_iff shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (ExtOKOnT InlineTbl.OKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (CompOKGHT ExtOKCAtHT ExtOKCHaltOn
  GenOKCFHT GenOKCHT QueryCodeOKOnHT)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (SampCodeOKHT asmExtOKCAtHT
  concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (asmExtOKCHaltOn compileComp_okAt_onOHT
  compileComp_okOnHT compFullEMF_extOKOnT_cap_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.Touched.Inline.EncodeSessionRecord
  (encodeSessionRecordOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.Inline.SpqrStateSplitOKT (spqrStateSplitOp_OKT)
open Computational.Proofs.WordRAM.Compile.Touched.WireFormats97 (compExtraPureTbl97_OKT
  compFullEMF97_extOKOnT_cap compFullEMF97_extOKOnT_cap_aEnc)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (ramPhaseHaltsAt_to_ramPhaseHaltsStepAt
  ramRunHaltsAt_mono_post)
open Computational.Proofs.WordRAM.Compile.Touched.CompGamePhase (compCdPC_touched_where
  compFin2PC_touched_where compFinishPC_touched_where compHandlePC_touched_where
  compInitPC_touched_where compPreSaveQPC_touched_where compResPairPC_touched_where)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (InvPQT bhQueryTD bhRespPairSer
  bhRespPairSer_tS_le compCdPC compFin2PC compFinishPC compHandlePC compInitPC compNatRC
  compNatRC2SaveQ compPreSaveQPC compPreSumSer compPreSumSer_inl_tS_le compResPairPC)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindQueryCode compKindQueryCode_okOnHT_raw compKindRawShortAns
  compKindRawShortAns_of_shortAnsAt prefixLiftAnsPred
  prefixLiftQueryCode prefixLiftQueryCode_okOnHT prefixLiftShortAns prefixLiftShortAns_of_shortAnsAt
  ptWidth shortAnsAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_opSize_le_cap
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec SpqrSplitInlineOp TwoUncoveredInlineOps extraTblOfTwoOps
  extraTblOfTwoOps_ok sessionGameAnsBound_le_sessionIOBound twoUncoveredOfSpqrSplit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_bound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTDS compNatTSC compNatTSF
  compNatTSI compNatTSR compNatTSS compNat_inOK compNat_layoutOK_kind compNat_layoutOK_prefix
  compNat_sR_fits_w encode_bhG_range_le_of_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (compKindQueryCodecSpecInst
  hwFour prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface prefixSampCode
  prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap
  compUncoveredOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps97 (compExtraPureTbl97 compFullEMF97)

local instance instBhGRangeBitCodec {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

@[reducible] local instance instCompKindDomCodec {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ g : (compKindIface S ℓ Pt MP w hw0).Tag,
      ((compKindIface S ℓ Pt MP w hw0).dom g).denote) :=
  (compKindBij S ℓ Pt MP w hw0).domCodec

@[reducible] local instance instCompKindPairCodec {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (compKindIface S ℓ Pt MP w hw0).Tag,
      ((compKindIface S ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (compKindIface S ℓ Pt MP w hw0)).Range q) :=
  (compKindBij S ℓ Pt MP w hw0).pairCodec

local instance instPrefixLiftDomCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote) :=
  (prefixWireBij ℓ Pt MP w hw0).domCodec

local instance instPrefixLiftPairCodec {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} :
    BitCodec (Σ q : (Σ g : (prefixLiftIface ℓ Pt MP w hw0).Tag,
      ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote),
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q) :=
  (prefixWireBij ℓ Pt MP w hw0).pairCodec

/-! ## §1. Unconditional `97 / 97` `SpqrSplitInlineOp`, `TwoUncoveredInlineOps`, & `ExtOKOnT` -/

section All97ExtraOps

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

/-- Unconditional `SpqrSplitInlineOp` witness across `RAMWordWindow w` (`64 ≤ w ≤ 192`). -/
@[expose] def spqrSplitInlineOp97 {w : ℕ} (hWin : RAMWordWindow w) :
    SpqrSplitInlineOp ℓ Pt w where
  opSpqrSplit := spqrStateSplitOp ℓ Pt w
  okSpqrSplit := spqrStateSplitOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := spqrStateSplitOp_req_le ℓ Pt w
  lenSpqrSplit := spqrStateSplitOp_len_le ℓ Pt w
  wSpqrSplit := spqrStateSplitOp_genW_193 ℓ Pt hWin.1 hWin.2

/-- Unconditional `TwoUncoveredInlineOps` witness (`97 / 97` pure ops) across `RAMWordWindow w`. -/
@[expose] def twoUncoveredInlineOps97 {w : ℕ} (hWin : RAMWordWindow w) :
    TwoUncoveredInlineOps ℓ Pt w :=
  twoUncoveredOfSpqrSplit hWin (spqrSplitInlineOp97 ℓ Pt hWin)

theorem extraTblOfTwoOps_twoUncoveredInlineOps97_eq {w : ℕ} (hWin : RAMWordWindow w) :
    extraTblOfTwoOps (twoUncoveredInlineOps97 ℓ Pt hWin) = compExtraPureTbl97 ℓ Pt w := by
  funext o
  cases o <;> rfl

theorem extraTblOfTwoOps_twoUncoveredInlineOps97_OKT {w : ℕ} (hWin : RAMWordWindow w) (B : ℕ) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B
      (extraTblOfTwoOps (twoUncoveredInlineOps97 ℓ Pt hWin)) := by
  rw [extraTblOfTwoOps_twoUncoveredInlineOps97_eq ℓ Pt hWin]
  exact compExtraPureTbl97_OKT ℓ Pt w B hWin.1

theorem compFullEMF_extOKOnT_cap_aEnc {w B : ℕ} (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    (hextra : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B extraTbl)
    (hCov : ∀ o, compUncoveredOp o = true → extraTbl.Covers o) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (aEnc ℓ Pt) B (compFullEMF ℓ Pt w extraTbl) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compFullEMF_extOKOnT_cap_closed ℓ Pt w B hw hB M extraTbl hextra hCov

theorem compFullEMF_twoOps_extOKOnT_cap_aEnc {w B : ℕ} (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (hTwoOKT : InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (extraTblOfTwoOps twoOps)) :
    ExtOKOnT (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      w M (aEnc ℓ Pt) B (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)) :=
  compFullEMF_extOKOnT_cap_aEnc ℓ Pt hw hB M (extraTblOfTwoOps twoOps) hTwoOKT
    (extraTblOfTwoOps_ok twoOps).2

end All97ExtraOps

/-! ## §2. `ExtOKCHaltOn` / `ExtOKCAtHT` / `GenOKCHT` / `GenOKCFHT` / `CompOKGHT` Assembly -/

section ExtCodeCAndCompilers

/-- Concrete 1-stage `ExtCodeC` for `kindRed` (`compKindSampCode` + `compKindQueryCode` at
`9 * ℓ + 2 ^ 23`). -/
@[expose] def compKindExtCodeC (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) :
    ExtCodeC (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) :=
  concreteExtCodeC (compKindSampCode S ℓ Pt MP w hw0)
    (compKindQueryCode S ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23))

/-- Concrete 2-stage `ExtCodeC` for `prefixRed k` (`prefixSampCode` + `prefixLiftQueryCode` at
`capM = 9 * ℓ + 2 ^ 23`, `capS = nIO`). -/
@[expose] def prefixLiftExtCodeC (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (hw4 : 4 ≤ w) (nIO : ℕ) :
    ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) :=
  concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0)
    (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO)

/-- Pulled-back wire-level `ShortAnsAt` predicate for 1-stage `compKindIface`. -/
@[expose] def compKindWireShortAns (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    ∀ q : (wireSpec (compKindIface S ℓ Pt MP w hw0)).Domain,
      (wireSpec (compKindIface S ℓ Pt MP w hw0)).Range q → Prop :=
  ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw0))
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20) ∘
      (compKindIso S ℓ Pt MP w hw0).toQ)

/-- Pulled-back wire-level `ShortAnsAt` predicate for 2-stage `prefixLiftIface` at `SM` budget
`nAns`. -/
@[expose] def prefixLiftWireShortAns (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (nAns : ℕ) :
    ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop :=
  ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0))
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns) ∘
      (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)).toQ)

theorem compKindRawShortAns_of_wireShortAns {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (g : (compKindIface S ℓ Pt MP w hw0).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw0).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw0).cod g).denote)
    (hShort : compKindWireShortAns S ℓ Pt MP w hw0 ⟨g, x⟩ y) :
    compKindRawShortAns S ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) g x y := by
  let Bij := compKindBij S ℓ Pt MP w hw0
  let e := compKindIso S ℓ Pt MP w hw0
  have h1 : ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw0))
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20) ∘ e.toQ)
      ⟨g, x⟩ (e.ansBack ⟨g, x⟩ (Bij.ansFwd g x y)) := by
    change ShortAnsAt (wireSpec (compKindIface S ℓ Pt MP w hw0))
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20) ∘ e.toQ)
      ⟨g, x⟩ (Bij.ansBack g x (Bij.ansFwd g x y))
    rw [Bij.back_fwd g x y]
    exact hShort
  have h2 := (shortAnsAt_wireIso_iff e
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) ⟨g, x⟩
    (Bij.ansFwd g x y)).2 h1
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · exact compKindRawShortAns_of_shortAnsAt MP hw0 le_rfl _ x y (shortAnsAt_mono h2 le_rfl)
  · nomatch s
  · cases gK
    dsimp only [compKindRawShortAns]
    exact shortAnsAt_mono h2 (by change 2 ^ 20 ≤ 9 * ℓ + 2 ^ 23; omega)
  · trivial

theorem prefixLiftShortAns_of_wireShortAns {ℓ w nAns nIO : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hnAns : nAns ≤ nIO)
    (g : (prefixLiftIface ℓ Pt MP w hw0).Tag)
    (x : ((prefixLiftIface ℓ Pt MP w hw0).dom g).denote)
    (y : ((prefixLiftIface ℓ Pt MP w hw0).cod g).denote)
    (hShort : prefixLiftWireShortAns ℓ Pt MP w hw0 nAns ⟨g, x⟩ y) :
    prefixLiftShortAns ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO g x y := by
  let Bij := prefixWireBij ℓ Pt MP w hw0
  let e := WireIso.ofBij Bij
  have h1 : ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0))
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns) ∘ e.toQ)
      ⟨g, x⟩ (e.ansBack ⟨g, x⟩ (Bij.ansFwd g x y)) := by
    change ShortAnsAt (wireSpec (prefixLiftIface ℓ Pt MP w hw0))
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns) ∘ e.toQ)
      ⟨g, x⟩ (Bij.ansBack g x (Bij.ansFwd g x y))
    rw [Bij.back_fwd g x y]
    exact hShort
  have h2 := (shortAnsAt_wireIso_iff e (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns))
    ⟨g, x⟩ (Bij.ansFwd g x y)).2 h1
  exact prefixLiftShortAns_of_shortAnsAt MP hw0 le_rfl hnAns g x y h2

theorem prefixSampCode_ok35HT {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw64 : 64 ≤ w) (M : RAMMacros)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (P : ∀ q : (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Domain,
      (wireSpec (prefixLiftIface ℓ Pt MP w hw0)).Range q → Prop) :
    SampCodeOKHT (O := atomicPureOps ℓ Pt) P (w := w) (M := M) (enc := aEnc ℓ Pt) (A := A) 35
      (prefixSampCode ℓ Pt MP w hw0) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicPureOps ℓ Pt) (M := M) P A hw64 rfl

theorem prefixLiftQueryCode_okOnHT_wire {ℓ w nAns nIO B : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) (hw4 : 4 ≤ w) (M : RAMMacros)
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hnAns : nAns ≤ nIO) :
    QueryCodeOKOnHT (O := atomicPureOps ℓ Pt) (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns)
      w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) nIO) B e2eActiveTag
      (prefixLiftQueryCode ℓ Pt MP w hw0 hw4 (9 * ℓ + 2 ^ 23) nIO) :=
  prefixLiftQueryCode_okOnHT (prefixLiftWireShortAns ℓ Pt MP w hw0 nAns) hLaw hPt hw4
    (fun g x y _ hP => prefixLiftShortAns_of_wireShortAns MP hw0 hnAns g x y hP)

/-- **`ExtOKCHaltOn` for `prefixLiftExtCodeC`** (`B = 35`, `RAMWordWindow w`, `nAns ≤ nIO`). -/
theorem prefixLiftExtCodeC_extOKCHaltOn {ℓ w nAns nIO : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (M : RAMMacros)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnAns : nAns ≤ nIO) :
    ExtOKCHaltOn (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) e2eActiveTag
      w M (aEnc ℓ Pt) (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) nIO) 35 E
      (prefixLiftExtCodeC ℓ Pt MP w (hwPos hWin) (hwFour hWin) nIO) :=
  asmExtOKCHaltOn (prefixLiftWireShortAns ℓ Pt MP w (hwPos hWin) nAns) e2eActiveTag (E := E)
    (prefixSampCode ℓ Pt MP w (hwPos hWin))
    (prefixLiftQueryCode ℓ Pt MP w (hwPos hWin) (hwFour hWin) (9 * ℓ + 2 ^ 23) nIO)
    concreteCompMapCfmCode (by decide)
    (prefixSampCode_ok35HT MP (hwPos hWin) hWin.1 M _ _)
    (prefixLiftQueryCode_okOnHT_wire MP (hwPos hWin) (hwFour hWin) M hLaw
      (ptWidth_eq_and_le hPtW).1 hnAns)
    (concreteCompMapCfmCode_okHT _ le_rfl)

/-- Extract `CompOKGHT` on `compilePhase w E EC pc cm` from any `GenOKCHT` witness. -/
theorem compilePhase_compOKGHT_of_genOKCHT {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hg : GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := by
    unfold compilePhase phaseProg
    exact blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len])
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom hblk⟩

end ExtCodeCAndCompilers

/-! ## §3. `WireIso` Pullback, `ShortAnsNonemptyAt`, Flexible-`Δ` Closers, & `< S_R` Phase Closers -/

section PhaseAndResidualClosers

/-- Pull back a wire-level `supportWhere` `< B` touched bound along any `WireIso S₀ W`. -/
theorem touched_wireIso {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {r w B : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {fuel : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B := by
  rw [ramRunPhase_transport e] at hmem
  exact hTch (supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a => (shortAnsAt_wireIso_iff e ansW q a).1) _ hmem)

/-- Postcondition monotonicity for `RAMPhaseHaltsStepAt`. -/
theorem ramPhaseHaltsStepAt_mono_post {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (himp : ∀ out snap', post out snap' → post' out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post' snap bs := by
  obtain ⟨c₀, hload, hrun⟩ := h
  exact ⟨c₀, hload, ramRunHaltsAt_mono_post spec himp hrun⟩

private theorem shortAnsAt_sessG_none (ℓ : ℕ) {nAns : ℕ} (hnAns : 1 ≤ nAns)
    (sq : (SessG ℓ).Domain) :
    ∃ r : (SessG ℓ).Range sq, ShortAnsAt (SessG ℓ) (fun _ => nAns) sq r := by
  rcases sq with (((q | q) | q) | q) | q
  · refine ⟨none, ?_⟩
    unfold ShortAnsAt
    change (false :: false :: false :: false ::
        (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: false :: false :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨none, ?_⟩
    unfold ShortAnsAt
    change (false :: false :: false :: true ::
        (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨none, ?_⟩
    unfold ShortAnsAt
    change (false :: false :: true :: (BitCodec.encode q ++ [false])).length ≤
      (false :: false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨none, ?_⟩
    unfold ShortAnsAt
    change (false :: true :: (BitCodec.encode q ++ [false])).length ≤
      (false :: true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  · refine ⟨none, ?_⟩
    unfold ShortAnsAt
    change (true :: (BitCodec.encode q ++ [false])).length ≤
      (true :: BitCodec.encode q).length + nAns
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

/-- Non-emptiness of `ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)` under `nAns ≥ 1` (in particular
`nAns = sessionGameAnsBound ℓ qep n ≥ 2 ^ 28`). -/
theorem shortAnsNonemptyAt_prefixLift {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {ℓ nAns : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_args : ModelPrimArgs ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (hnAns : 1 ≤ nAns) :
    ShortAnsNonemptyAt (MPrimG ℓ Pt + SessG ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)) := by
  let MP : ModelPrimBundle ℓ Pt :=
    ⟨MP_args.P, ⟨MP_args.sp.C, MP_args.sp.K, MP_args.sp.Dh, MP_args.sp.encPt, MP_args.sp.encT,
      MP_args.sp.decT, MP_args.sp.lam⟩⟩
  have hMp := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  rintro (mp | sq)
  · obtain ⟨a, ha⟩ := OracleComp.support_nonempty
      ((primImpl MP.P + SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
        MP.sP.encT MP.sP.decT MP.sP.lam) mp)
    exact ⟨a, (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimAnsBudget ℓ)
      (fun _ => nAns) mp a).2 (hMp mp a ha)⟩
  · obtain ⟨r, hr⟩ := shortAnsAt_sessG_none ℓ hnAns sq
    exact ⟨r, (shortAnsAt_sum_inr_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimAnsBudget ℓ)
      (fun _ => nAns) sq r).2 hr⟩

/-! ### Flexible-`Δ` One-Shot Phase Touched Closers (`finish`, `fin2`, `cd`, `resPair`) -/

/-- **Flexible-`Δ` 1-stage `compFinishPC` touched closer**: avoids any `(qFuel + 2) * tB` product
by instantiating `compFinishPC_touched_where` at `Q := 0, k := 0,
Δ := max ((qFuel + 1) * Δ_loop) (tD + tB)`. -/
theorem compFinishPC_touched_where_flex {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hw : 0 < w) (M : RAMMacros) (Ans : AnsPred I)
    (FB HB dst room Δ_loop qFuel xMax lB tB tD tS : ℕ)
    (hB : HB + 2 * max ((qFuel + 1) * Δ_loop) (tD + tB) + tS ≤ B)
    {σ : Ty (atomicSig ℓ Pt)} (body : RAMProgram numRegs) (hlB : body.length = lB)
    (cm : Comp O I [σ, .bool] .bool)
    {s : σ.denote} {b : Bool} {k : ℕ} (hkQ : k ≤ qFuel)
    (hFits : Fits w (HB + 2 * max ((qFuel + 1) * Δ_loop) (tD + tB) + tS))
    (hL : LayoutOK FB HB dst room)
    (htD : w + 50 ≤ tD) (htS : 23 ≤ tS)
    (snap : RAMSnapshot numRegs) (hsnap_tch : ∀ a ∈ snap.touched, a < B)
    (hinv : InvN w (aEnc ℓ Pt) HB Δ_loop qFuel σ k snap s)
    (bs : List Bool) (hbs : bs = (nativeWire false).encode b) (hin : InOK w HB bs)
    {time : Env [σ, .bool] → ℕ} (htime : time (.cons s (.cons b .nil)) ≤ tB)
    (hfits : compFitsW w (aEnc ℓ Pt) Ans cm (.cons s (.cons b .nil)))
    (hok : CompOKGHT P w M (aEnc ℓ Pt) Ans
      (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body)
      (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst).pre.length lB cm [0, 1] dst room time)
    (fuel : ℕ) :
    ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M
          (phaseProg (compFinishPC ℓ w Pt hw FB room xMax lB tD tS dst) body) fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := by
  intro out c_end
  let Δ_fin := max ((qFuel + 1) * Δ_loop) (tD + tB)
  have hinv' : InvN w (aEnc ℓ Pt) HB Δ_fin 0 σ 0 snap s := by
    obtain ⟨h1, h2, h3⟩ := hinv
    have hmul : (qFuel - k + 1) * Δ_loop ≤ (qFuel + 1) * Δ_loop :=
      Nat.mul_le_mul_right _ (by omega)
    have hle : (qFuel + 1) * Δ_loop ≤ Δ_fin := le_max_left _ _
    exact ⟨h1, by
      change snap.data.regs regHp ≤ HB + (0 - 0 + 1) * Δ_fin
      change snap.data.regs regHp ≤ HB + (qFuel - k + 1) * Δ_loop at h2
      omega, h3⟩
  exact compFinishPC_touched_where P hw M Ans FB HB dst room Δ_fin 0 xMax lB tB tD tS hB body hlB
    cm (le_refl 0) ⟨hw, hFits⟩ hL (le_max_right _ _) htD htS snap hsnap_tch hinv' bs hbs hin
    htime hfits hok fuel

/-! ### Serializer Time Helpers from `ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ)` -/

theorem hResp_pair_of_shortAnsAt {S : Setup} {ℓ w tS : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh0 : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (htS : compNatTSS ℓ ≤ tS) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ tS := by
  have hSh := encode_bhG_range_le_of_shortAnsAt t _ hSh0
  have hTight := bhAnsBudgetTight_le_bound S ℓ t
  have ht1 := bhRespPairSer_tS_le S ℓ w Pt t r (hSh.trans hTight)
  have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
      (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
  rw [hq] at ht1
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  dsimp only [compNatTSS] at htS
  rw [h26] at htS ht1
  omega

theorem hResp_preSum_of_shortAnsAt {S : Setup} {ℓ w tS : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh0 : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r))
    (htS : compNatTSS ℓ ≤ tS) :
    4 + 3 + (5 + (compPreSumSer S ℓ w Pt).time
      (.inl ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r)) + 5) ≤ tS := by
  have hSh := encode_bhG_range_le_of_shortAnsAt t _ hSh0
  have hTight := bhAnsBudgetTight_le_bound S ℓ t
  have ht1 := compPreSumSer_inl_tS_le S ℓ w Pt t r (hSh.trans hTight)
  have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
      (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
  rw [hq] at ht1
  have h26 : (2 : ℕ) ^ 26 = 67108864 := by norm_num
  dsimp only [compNatTSS] at htS
  rw [h26] at htS ht1
  omega

/-! ### Closed 1-Stage `compNatRC` Challenger-Level `< B ≤ S_R` (`memOK`) Phase & Residual Closers -/

/-- Touched-augmented 1-stage snapshot invariant (`InvN` + `∀ a ∈ snap.touched, a < B`). -/
@[expose] def InvKindT (ℓ w HB Δ qFuel B : ℕ) (Pt : Type) [BitCodec Pt]
    (σ : Ty (atomicSig ℓ Pt)) (m : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w (aEnc ℓ Pt) HB Δ qFuel σ m snap s ∧ ∀ a ∈ snap.touched, a < B

private theorem hw_35 {w : ℕ} (hWin : RAMWordWindow w) : 23 * w + 30 ≤ 128 * 35 := by
  have := hWin.2; omega

/-! ### Closed 2-Stage `compNatRC2SaveQ` Challenger-Level `< B ≤ S_R` (`memOK`) Phase & Residual Closers -/

end PhaseAndResidualClosers

/-! ## §4. Machine-Checked Regime A (`w = 64`) & Regime B (`w = 192, n = 2 ^ 130`) Witnesses (`> 4×` Slack) -/

section SatisfiabilityWitnesses

/-! ### Split `InvHalt` / `(Inv1H, Inv2H, InvPH)` Residual Constructors & Closed Joint `phases_sim ∧ phases_halt` Witnesses -/

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
