/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2PW
import Computational.Proofs.WordRAM.Compile.CompileCodec3
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Session.WireBijIso

/-!
# Concrete Hole Discharges & Residual Instantiators for `redsHalted` (`HaltedNativeHolesInst`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Discharges all arithmetic, `RAMWidthOK`,
`sessionIOBound`, 2-op `extraTbl` (`compUncoveredOp` = `.spqrStateSplit` | `.encodeSessionRecord`),
`S_R`, `PausedT`, `QueryLOn`, and honest-answer (`honest_to_A`, `A_simHonest`, `mprim_shortAnsAt`)
obligations of `HaltedKindNativeHoles` and `HaltedPrefixNativeHolesPlus`, isolating clean,
`w = 64` & Regime-B-satisfiable boundaries matching:

1. **Inline 2-op table (`TwoUncoveredInlineOps`, §1):** `.spqrStateSplit` (`SpqrStateParse`) and
   `.encodeSessionRecord` (`InlineEncodeSessionRecord`), upgrading automatically to full
   `ExtraPureMFTblOK` + `(R = 7, L = 8192 + opSize, W = 190000 + 54 * opSize)`.
2. **Unconditional `MPrim` & honest-challenger `ShortAnsAt` / `MPrimSessHonest` bridges (§2):**
   `compKind_obs_shortAnsAt` and `prefixLift_simHonest_mprimSessHonest`.
3. **Post-`LAns` `CompQuerySer` query-codec specs (`CompKindQueryCodecSpec` &
   `PrefixLiftQueryCodecSpec`, §3):** automatically discharging `QueryW (2 ^ 193)`,
   `QueryLOn 16384`, `honest_to_A`, and `A_simHonest` at `cap = sessionIOBound ℓ qep n`.
4. **Minimal phase/codec residuals (`HaltedKindPhaseCodecResidual` &
   `HaltedPrefixPhaseCodecResidual`, §4) and master assembly specializations
   (`compiledHaltedKindForNative_of_residuals`, `compiledHaltedPrefixForNative_of_residuals`).**
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum evalRAMPhase restrictAnsAt stepFuel)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup
  keyIndSpec primImpl)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoGames.SM (RecvResult)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetByKindN bhKindCounts
  bhModelSmDefault bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelAdviceBudget mprimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelDflt
  modelRAMTime modelRAMTimeByKind modelWireMin prefixWire)
open _root_.ReductionDsl (AtomicPureOp Env Iface Sig atomicPureOps atomicSig bits recvResultDec)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprimTightBudget mprim_shortAnsAt
  mprim_tightShortAnsAt shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecLayoutOK CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (CodecLayoutOK2)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC)
open Computational.Proofs.WordRAM.Compile.CompileCodec2PW (codecRC2PW)
open Computational.Proofs.WordRAM.Compile.CompileCodec3 (SameCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG compileRedB phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord (encodeSessionRecordOp
  encodeSessionRecordOp_OK genW_encodeSessionRecord)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight restrictAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
  (CompiledHaltedKindForNative HaltedPrefixNativeHolesPlus compiledHaltedKindForNative_of_holes
    compiledHaltedPrefixForNative_of_holes)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (QueryLOn compCostAtL
  nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (HaltedKindNativeHoles
  HaltedPrefixNativeHoles KindStepRelCanon PreRelCanon RAMPhaseMPrimCountAt instCompKindDomCodec
  instCompKindPairCodec mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst (simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPurePrefixRed2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixSampCode prefixWireBij stageOneModelImpl)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative
  MPrimSessHonest SessAnsWordWF SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compUncoveredOp)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)

/-! ## §1. Arithmetic, `RAMWidthOK`, & 2-Op `extraTbl` Combiner -/

section ArithmeticAndExtraTbl

/-- From `RAMWordWindow w` and `RAMWidthOK w T nIO`, both `Fits w nIO` and `nIO + 1 ≤ 2 ^ 193`
hold unconditionally. -/
theorem fits_and_succ_le_193_of_ramWidthOK {w T nIO : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w T nIO) :
    Fits w nIO ∧ nIO + 1 ≤ 2 ^ 193 := by
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hlog : Nat.log 2 ((T + nIO + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (T + nIO + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have h1 : nIO + 1 ≤ (T + nIO + 1) * 1 := by omega
  have h2 : (T + nIO + 1) * 1 ≤ (T + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hpow : 2 ^ w ≤ (2 : ℕ) ^ 193 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by unfold Fits; omega, by omega⟩

theorem nine_ell_add_23_le_sessionIOBound (ℓ qep n : ℕ) :
    9 * ℓ + 2 ^ 23 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

theorem eight_ell_add_1024_le_sessionIOBound (ℓ qep n : ℕ) :
    8 * ℓ + 1024 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

theorem eighteen_ell_add_26_le_sessionIOBound (ℓ qep n : ℕ) :
    18 * ℓ + 2 ^ 26 ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
  omega

theorem sessionGameAnsBound_le_sessionIOBound (ℓ qep n : ℕ) :
    sessionGameAnsBound ℓ qep n ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound
  omega

theorem queryLOn_of_queryL {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {C₁ C₂ : ℕ} {U : I.Tag → Prop} {qc : QueryCode I}
    (hle : C₁ ≤ C₂) (h : QueryL C₁ qc) : QueryLOn C₂ U qc :=
  fun g _ => (h.len_le g).trans hle

/-- Single-op inline witness for the sole remaining pure op `.spqrStateSplit`
(`.encodeSessionRecord` is discharged unconditionally via `InlineEncodeSessionRecord`). -/
structure SpqrSplitInlineOp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  lenSpqrSplit :
    ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  wSpqrSplit :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)

/-- Exact 2-op inline witness for the two remaining `compUncoveredOp` constructors
(`.spqrStateSplit` and `.encodeSessionRecord`). -/
structure TwoUncoveredInlineOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  opSpqrSplit : InlineOp (atomicPureOps ℓ Pt) .spqrStateSplit
  opEncSR : InlineOp (atomicPureOps ℓ Pt) .encodeSessionRecord
  okSpqrSplit : opSpqrSplit.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  okEncSR : opEncSR.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  reqSpqrSplit : ∀ ra, opSpqrSplit.req ra ≤ ra + 7
  reqEncSR : ∀ ra, opEncSR.req ra ≤ ra + 7
  lenSpqrSplit :
    ∀ la, opSpqrSplit.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .spqrStateSplit
  lenEncSR :
    ∀ la, opEncSR.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord
  wSpqrSplit :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opSpqrSplit.code ga la) (opSpqrSplit.len la) (opSpqrSplit.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .spqrStateSplit) + La)
  wEncSR :
    ∀ ga la ra La, GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (opEncSR.code ga la) (opEncSR.len la) (opEncSR.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize .encodeSessionRecord) + La)

/-- Upgrade `SpqrSplitInlineOp` to `TwoUncoveredInlineOps` by discharging `.encodeSessionRecord`
unconditionally via `InlineEncodeSessionRecord` (`96/97` pure ops closed). -/
@[expose] def twoUncoveredOfSpqrSplit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (hWin : RAMWordWindow w) (sp : SpqrSplitInlineOp ℓ Pt w) :
    TwoUncoveredInlineOps ℓ Pt w where
  opSpqrSplit := sp.opSpqrSplit
  opEncSR := encodeSessionRecordOp ℓ Pt w
  okSpqrSplit := sp.okSpqrSplit
  okEncSR := encodeSessionRecordOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := sp.reqSpqrSplit
  reqEncSR := fun ra => by
    show max 2 (ra + 1) ≤ ra + 7
    omega
  lenSpqrSplit := sp.lenSpqrSplit
  lenEncSR := fun la => by
    show la + 4171 ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize .encodeSessionRecord
    omega
  wSpqrSplit := sp.wSpqrSplit
  wEncSR := fun ga la ra La hA => by
    have hwN : w ≤ 2 ^ 193 := hWin.2.trans (by norm_num)
    exact genW_mono_L
      (genW_encodeSessionRecord (N := 2 ^ 193) (w := w) (by norm_num) hwN ga la ra La hA)
      (by omega)

/-- `InlineTbl (atomicPureOps ℓ Pt)` assembled from `TwoUncoveredInlineOps`. -/
@[expose] def extraTblOfTwoOps {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) : InlineTbl (atomicPureOps ℓ Pt)
  | .spqrStateSplit => some T.opSpqrSplit
  | .encodeSessionRecord => some T.opEncSR
  | _ => none

theorem extraTblOfTwoOps_ok {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ExtraPureMFTblOK ℓ w (extraTblOfTwoOps T) := by
  refine ⟨fun o io h => ?_, fun o ho => ?_⟩
  · cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
    · subst h; exact T.okSpqrSplit
    · subst h; exact T.okEncSR
  · cases o <;> simp [compUncoveredOp, compMFOpB, InlineTbl.Covers, extraTblOfTwoOps] at ho ⊢

theorem extraTblOfTwoOps_req {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ra, io.req ra ≤ ra + 7 := by
  intro o io h ra
  cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.reqSpqrSplit ra
  · subst h; exact T.reqEncSR ra

theorem extraTblOfTwoOps_len {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io →
      ∀ la, io.len la ≤ la + 8192 + (atomicPureOps ℓ Pt).opSize o := by
  intro o io h la
  cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.lenSpqrSplit la
  · subst h; exact T.lenEncSR la

theorem extraTblOfTwoOps_w {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w : ℕ}
    (T : TwoUncoveredInlineOps ℓ Pt w) :
    ∀ o io, extraTblOfTwoOps T o = some io → ∀ ga la ra La,
      GenW (2 ^ 193) ga la ra La →
      GenW (2 ^ 193) (io.code ga la) (io.len la) (io.req ra)
        ((190000 + 54 * (atomicPureOps ℓ Pt).opSize o) + La) := by
  intro o io h ga la ra La hA
  cases o <;> simp only [extraTblOfTwoOps, reduceCtorEq, Option.some.injEq] at h
  · subst h; exact T.wSpqrSplit ga la ra La hA
  · subst h; exact T.wEncSR ga la ra La hA

end ArithmeticAndExtraTbl

/-! ## §2. Unconditional `MPrim` & Honest-Challenger `ShortAnsAt` / `MPrimSessHonest` Bridges -/

section HonestAnsBridges

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ
      (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query]
      exact bind_congr fun u => ih u

private theorem simulateQ_liftM_probComp {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'}
    (f : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (hf : ∀ u, f (.inl u) =
      (liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') (unifSpec.Range u)))
    {α : Type} (pc : ProbComp α) :
    simulateQ f (liftM pc : OracleComp (unifSpec + W) α) =
      (liftM pc : OracleComp (unifSpec + W') α) := by
  rw [← simulateQ_inl_eq_liftM W pc, ← simulateQ_inl_eq_liftM W' pc]
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, hf n]
      exact bind_congr fun u => ih u

private theorem support_liftM_probComp {ι' : Type} {W' : OracleSpec ι'} {α : Type}
    (pc : ProbComp α) :
    support (liftM pc : OracleComp (unifSpec + W') α) = support pc := by
  rw [← simulateQ_inl_eq_liftM W' pc]
  induction pc using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, support_bind, support_query, ih]

private theorem wireBij_impl_to_ans {S₀ : Sig} {ιW ιX : Type} {W : OracleSpec ιW}
    {X : OracleSpec ιX} {J : Iface S₀ (unifSpec + W)} (B : WireBij W J)
    (implX : QueryImpl (unifSpec + W) (OracleComp X)) (A : AnsPred J)
    (h : ∀ g z a, a ∈ support (implX (.inr (B.toQ g z))) → A g z (B.ansBack g z a))
    (g : J.Tag) (z : (J.dom g).denote) (u : (unifSpec + W).Range (J.enc g z))
    (hu : u ∈ support (implX (J.enc g z))) :
    A g z (J.dec g z u) := by
  have go : ∀ (q0 : (unifSpec + W).Domain) (hq : q0 = .inr (B.toQ g z))
      (f : (unifSpec + W).Range q0 → (J.cod g).denote) (hf : HEq f (B.ansBack g z))
      (v : (unifSpec + W).Range q0),
      v ∈ support (implX q0) → A g z (f v) := by
    rintro _ rfl f hf v hv
    cases eq_of_heq hf
    exact h g z v hv
  exact go (J.enc g z) (B.enc_eq g z) (J.dec g z) (B.dec_heq g z) u hu

private theorem mem_support_fmap {ι α β : Type} {S₀ : OracleSpec ι} (f : α → β)
    (oa : OracleComp S₀ α) {b : β} (hb : b ∈ support (f <$> oa)) :
    ∃ a ∈ support oa, f a = b := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff] at hb
  rcases hb with ⟨a, ha, hfa⟩
  simp only [Function.comp_apply, support_pure, Set.mem_singleton_iff] at hfa
  exact ⟨a, ha, hfa.symm⟩

/-- **Unconditional 1-stage honest-challenger `ShortAnsAt` bridge:** every answer in the support of
`(restrictAnsAt (keyIndAnsBudget S) ∘ₛ simMPrimAdv ℓ Pt MP (keyIndSpec S)) (.inr q)` satisfies
`ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))`. -/
theorem compKind_obs_shortAnsAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] {S : Setup} {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimG ℓ Pt + keyIndSpec S).Domain)
    (a : (MPrimG ℓ Pt + keyIndSpec S).Range q)
    (ha : a ∈ support ((restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
        simMPrimAdv ℓ Pt MP (keyIndSpec S)) (.inr q))) :
    ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S)) q a := by
  rw [QueryImpl.apply_compose] at ha
  have hFit := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  rcases q with (pq | sq) | kq
  · dsimp only [simMPrimAdv] at ha
    rw [simulateQ_liftM_probComp _ (fun _ => rfl), support_liftM_probComp] at ha
    have h0 : ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) (.inl pq) a := hFit (.inl pq) a ha
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (keyIndSpec S) (mprimTightBudget ℓ)
      (keyIndAnsBudget S) (.inl pq) a).2 h0
  · dsimp only [simMPrimAdv] at ha
    rw [simulateQ_liftM_probComp _ (fun _ => rfl), support_liftM_probComp] at ha
    have h0 : ShortAnsAt (MPrimGA ℓ Pt) (mprimTightBudget ℓ) (.inr sq) a := hFit (.inr sq) a ha
    exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (keyIndSpec S) (mprimTightBudget ℓ)
      (keyIndAnsBudget S) (.inr sq) a).2 h0
  · dsimp only [simMPrimAdv] at ha
    change a ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (liftM ((unifSpec + keyIndSpec S).query (.inr kq)))) at ha
    rw [simulateQ_spec_query] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := mem_support_fmap Subtype.val _ ha
    exact (shortAnsAt_sum_inr_iff (MPrimG ℓ Pt) (keyIndSpec S) (mprimTightBudget ℓ)
      (keyIndAnsBudget S) kq a').2 ha'

/-- **Unconditional 2-stage `SessHonestAns ∘ₛ MP_args.sim` → `MPrimSessHonest` bridge:** every
answer in the support of `(restrictAnsPred (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ)) (.inr q)`
satisfies `MPrimSessHonest ℓ q`. -/
theorem prefixLift_simHonest_mprimSessHonest {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_args : ModelPrimArgs ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (q : (MPrimG ℓ Pt + SessG ℓ).Domain)
    (a : (MPrimG ℓ Pt + SessG ℓ).Range q)
    (ha : a ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ
        MP_args.sim (SessG ℓ)) (.inr q))) :
    MPrimSessHonest ℓ q a := by
  let MP : ModelPrimBundle ℓ Pt :=
    ⟨MP_args.P, ⟨MP_args.sp.C, MP_args.sp.K, MP_args.sp.Dh, MP_args.sp.encPt, MP_args.sp.encT,
      MP_args.sp.decT, MP_args.sp.lam⟩⟩
  have hSimEq : MP_args.sim (SessG ℓ) = simMPrimAdv ℓ Pt MP (SessG ℓ) :=
    (simMPrimAdv_eq_sim MP (SessG ℓ)).symm
  rw [hSimEq, QueryImpl.apply_compose] at ha
  have hFit := mprim_tightShortAnsAt ℓ Pt hPt MP hP hSpqr
  rcases q with (pq | sq) | smq
  · dsimp only [simMPrimAdv] at ha
    rw [simulateQ_liftM_probComp _ (fun _ => rfl), support_liftM_probComp] at ha
    exact hFit (.inl pq) a ha
  · dsimp only [simMPrimAdv] at ha
    rw [simulateQ_liftM_probComp _ (fun _ => rfl), support_liftM_probComp] at ha
    exact hFit (.inr sq) a ha
  · dsimp only [simMPrimAdv] at ha
    change a ∈ support (simulateQ (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ))
      (liftM ((unifSpec + SessG ℓ).query (.inr smq)))) at ha
    rw [simulateQ_spec_query] at ha
    obtain ⟨⟨a', ha'⟩, _, rfl⟩ := mem_support_fmap Subtype.val _ ha
    exact ha'

end HonestAnsBridges

/-! ## §3. Post-`LAns` `CompQuerySer` Query-Codec Specifications -/

section QueryCodecSpecs

/-- Post-`LAns` 1-stage `CompQuerySer` specification on `compKindIface` (`compKindAnsPred`,
`compKindQueryCode`, `compKindQueryCode_okOn`, `compKindQueryCode_queryR`,
`compKindQueryCode_queryW`, `compKindQueryCode_queryL`, `compKindAnsPred_of_shortAnsAt`). -/
structure CompKindQueryCodecSpec {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (compKindIface S ℓ Pt MP_args w hw0)
  qc : QueryCode (compKindIface S ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
    A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 16000 qc
  A_of_shortAnsAt :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ g x y,
      ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S))
        ((compKindBij S ℓ Pt MP_args w hw0).toQ g x)
        ((compKindBij S ℓ Pt MP_args w hw0).ansFwd g x y) →
      A g x y

/-- Post-`LAns` 2-stage `CompQuerySer` specification on `prefixLiftIface` (`prefixLiftAnsPred`,
`prefixLiftQueryCode`, `prefixLiftQueryCode_okOn`, `prefixLiftQueryCode_queryR`,
`prefixLiftQueryCode_queryW`, `prefixLiftQueryCode_queryL`, `prefixLiftAnsPred_dflt`,
`prefixLiftAnsPred_stageOneModelImpl`, `prefixLiftAnsPred_of_shortAnsAt` + `rrFitsW_of_lt_33`). -/
structure PrefixLiftQueryCodecSpec {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP_args : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w) (cap : ℕ) where
  A : AnsPred (prefixLiftIface ℓ Pt MP_args w hw0)
  qc : QueryCode (prefixLiftIface ℓ Pt MP_args w hw0)
  qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
    A 35 e2eActiveTag qc
  qc_r : QueryR 7 qc
  qc_w : ∀ N, 512 ≤ N → w ≤ N → cap + 1 ≤ N → 8 * ℓ ≤ N → QueryW N qc
  qc_l : QueryL 6000 qc
  A_dflt :
    8 * ℓ + 1024 ≤ cap →
    ∀ g z, A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z
      (modelDflt ℓ Pt (SessG ℓ) bhModelSmDefault ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)))
  A_stage1 :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ g z u, u ∈ support (stageOneModelImpl MP_args ((prefixLiftIface ℓ Pt MP_args w hw0).enc g z)) →
      A g z ((prefixLiftIface ℓ Pt MP_args w hw0).dec g z u)
  A_of_shortAnsAt_lt33 :
    9 * ℓ + 2 ^ 23 ≤ cap →
    ∀ bSess, bSess ≤ cap →
    ∀ g x y,
      ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
        (ansBudgetSum (mprimTightBudget ℓ) (fun _ => bSess))
        ((prefixWireBij ℓ Pt MP_args w hw0).toQ g x)
        ((prefixWireBij ℓ Pt MP_args w hw0).ansFwd g x y) →
      (match g with
        | .inl (.inr (.inr .dl)) =>
            ∀ t i m, y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) =
              some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
        | .inl (.inr (.inr .ij)) =>
            ∀ t i m, y.map (recvResultDec (ℓ := ℓ) (Pt := Pt)) =
              some (RecvResult.accepted t i m) → t < 2 ^ 32 ∧ i < 2 ^ 33
        | _ => True) →
      A g x y

/-- Automatic derivation of `honest_to_A` for `HaltedKindNativeHoles` at `cap = sessionIOBound ℓ qep n`. -/
theorem CompKindQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ qep w n : ℕ} {MP : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n)) :
    let e := compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
    let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
      simMPrimAdv ℓ Pt MP (keyIndSpec S)
    ∀ g z a, a ∈ support (implObs (.inr (e.toQ ⟨g, z⟩))) → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e implObs g z a ha
  let B := compKindBij S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
  have hShort : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimTightBudget ℓ) (keyIndAnsBudget S)) (B.toQ g z) a :=
    compKind_obs_shortAnsAt hPt MP hP hSpqr (B.toQ g z) a ha
  refine qcs.A_of_shortAnsAt (nine_ell_add_23_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a) ?_
  rw [B.fwd_back g z a]
  exact hShort

/-- Automatic derivation of `honest_to_A` (`MPrimSessHonest`) for `HaltedPrefixNativeHoles` at
`cap = sessionIOBound ℓ qep n`. -/
theorem PrefixLiftQueryCodecSpec.honest_to_A_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP_args w hw0)
    ∀ g z a, MPrimSessHonest ℓ (e.toQ ⟨g, z⟩) a → qcs.A g z (e.ansBack ⟨g, z⟩ a) := by
  intro e g z a hHon
  let B := prefixWireBij ℓ Pt MP_args w hw0
  have hShort : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ)
      (ansBudgetSum (mprimTightBudget ℓ) (fun _ => 18 * ℓ + 2 ^ 26))
      (B.toQ g z) (B.ansFwd g z (B.ansBack g z a)) := by
    rw [B.fwd_back g z a]
    rcases g with (⟨o, ho⟩ | (s | gS)) | r
    · exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ)
        (fun _ => 18 * ℓ + 2 ^ 26) _ a).2 hHon
    · nomatch s
    · exact (shortAnsAt_sum_inr_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ)
        (fun _ => 18 * ℓ + 2 ^ 26) _ a).2
        (le_trans hHon.1 (Nat.add_le_add_left (ModelSessLeafLink.sessHonestAnsBudget_le ℓ _) _))
    · exact (shortAnsAt_sum_inl_iff (MPrimG ℓ Pt) (SessG ℓ) (mprimTightBudget ℓ)
        (fun _ => 18 * ℓ + 2 ^ 26) _ a).2 hHon
  refine qcs.A_of_shortAnsAt_lt33 (nine_ell_add_23_le_sessionIOBound ℓ qep n)
    (18 * ℓ + 2 ^ 26) (eighteen_ell_add_26_le_sessionIOBound ℓ qep n) g z (B.ansBack g z a)
    hShort ?_
  rcases g with (⟨o, ho⟩ | (s | gS)) | r
  · trivial
  · nomatch s
  · rcases gS with _ | _ | _ | _ | _
    · trivial
    · trivial
    · intro t i m hm
      have hfb : (B.ansBack (.inl (.inr (.inr .dl))) z a).map
          (recvResultDec (ℓ := ℓ) (Pt := Pt)) = a :=
        B.fwd_back (.inl (.inr (.inr .dl))) z a
      rw [hfb] at hm
      exact hHon.2 t i m hm
    · intro t i m hm
      have hfb : (B.ansBack (.inl (.inr (.inr .ij))) z a).map
          (recvResultDec (ℓ := ℓ) (Pt := Pt)) = a :=
        B.fwd_back (.inl (.inr (.inr .ij))) z a
      rw [hfb] at hm
      exact hHon.2 t i m hm
    · trivial
  · trivial

/-- Automatic derivation of `A_simHonest` (`SessHonestAns ∘ₛ MP_args.sim`) for
`HaltedPrefixNativeHolesPlus` at `cap = sessionIOBound ℓ qep n`. -/
theorem PrefixLiftQueryCodecSpec.simHonest_sessionIO {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_args : ModelPrimArgs ℓ Pt} (hw0 : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP_args.P) (hSpqr : SpqrOutBounded MP_args.P)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP_args w hw0 (sessionIOBound ℓ qep n)) :
    let J := prefixLiftIface ℓ Pt MP_args w hw0
    ∀ g z u,
      u ∈ support ((restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
        (J.enc g z)) →
        qcs.A g z (J.dec g z u) := by
  refine wireBij_impl_to_ans (prefixWireBij ℓ Pt MP_args w hw0)
    (restrictAnsPred (spec := SessG ℓ) (SessHonestAns ℓ) ∘ₛ MP_args.sim (SessG ℓ))
    qcs.A fun g z a ha => ?_
  exact qcs.honest_to_A_sessionIO hw0 g z a
    (prefixLift_simHonest_mprimSessHonest hPt MP_args hP hSpqr _ a ha)

end QueryCodecSpecs


end Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
