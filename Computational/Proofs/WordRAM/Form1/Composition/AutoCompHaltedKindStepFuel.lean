/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`redsHalted` in exported signatures)
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
-- proof-setup: allow-public-import (`X25519Pt` `BitCodec` and `adapterBaseMP` in exported Regime A/B witnesses)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (internal KiFuel definitions/theorems used in StepFuel signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKiFuel
-- proof-setup: allow-public-import (`mpArgsOfBundle` in exported `ansVF_spec17`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers  -- proof-setup: allow-public-import compNatHB/compNatTDS/compNatTSS appear in the exported statements
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import residual-shaped statements (DesSerOKG, KindStepRelCanon, compCostAtL)
-- proof-setup: allow-public-import (exported signature dependency)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst  -- proof-setup: allow-public-import kindNatRC/kindF0/kindF1 appear in the exported statements
-- proof-setup: allow-public-import (`prepB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK
-- proof-setup: allow-public-import (`TopFuel` … `FinFuel`, `GlueHyps`, `RecvTailCtPre`, `asmB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm
-- proof-setup: allow-public-import (`GlueHyps` in the exported statement)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue
-- proof-setup: allow-public-import (`negInitBudget17`, `dlArmBudget17`, `recvTailBudget`, `trackK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst
-- proof-setup: allow-public-import (`stepQepC` in the exported statement)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep
-- proof-setup: allow-public-import (`modelRAMTime`, `kindQTot`, `kindInvN`, `onlineClampedBudget` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
-- proof-setup: allow-public-import (`KindStepShp`, `KindStepSem` in exported statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import kindFS/kindΔ/kindInvN/kindReach appear in the exported statements
-- proof-setup: allow-public-import (`compKindQueryCode17` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`modelRAMTime`, `modelRAMTimeByKind` in the exported statement)
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi
import Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindFs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer

/-!
# Consolidated Spec17 StepFuel & Init/Step/Fin Fits Certificates (`AutoCompHaltedKindStepFuel`)

Untrusted, proofs only (`std3`). Consolidated internal StepFuel / KiFuel stack.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStepFuel

open scoped BigOperators
open OracleSpec
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy finishKindClampedE
  kiQueryOkClampedE prepStartSpkClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (eval_mkAtomicRevealSpkSkE
  eval_mkAtomicTestSessionE keyIndQdec_keyIndQenc mkAtomicRevealSpkSkE mkAtomicTestSessionE)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBKi (redsHalted_kindRed_handle_cost_ge_ki)
open Computational.Proofs.E2E.Dsl.RedsHaltedHandleCostLBPrepFin (finishStartSpkHaltedClampedCostAct
  redsHalted_kindRed_handle_cost_ge_prepFin)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp numRegs
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindFs (finishStartCert_spec17_true)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindKiFuel (KCOK.exists_pre
  KCOK.vacuous compKindQueryCode_XQ_pow8_tight drArm_kcok drArm_le_kindXS_xq17 finPairT
  haltedPureKindRedSat_roQuery_compCostAtL_le initKind_kindOK kiArm_kcok kiArm_kcok_ro
  kiArm_le_kindXS kiQueryOk_kindOK_dec kindHandleE kindHandle_kcok_of_arms pow8B' stTy
  startArm_kcok xq17_revealSpkSk_le xq17_testSession_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD bhQueryTD_mono)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred keyIndRespLay
  keyIndRespLay_layEnc keyIndRespLay_valFitsW shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compCostAtL_le_cost)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindStepRelCanon
  mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_queriesIn_active withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindP6Base (eighteen_ell_add_28_le_sessionIOBound
  haltedPureKindRedSat_handle_eq kindStepShp_of_parts pow8_enc_len pow8_isSome)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindChArmClose (chArmKCOK17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindF0 kindF1 kindNatRC
  kindXS le_stepFuel_two phaseFuel_step_le_kindF0)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed (drReceiveSemNF_full)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KEOK.conseq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGluePrepKEOK (prepB prepFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmAsm (RecvTailCtPre asmB
  haltedStepCertG_of_parts)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlue (FinFuel GlueHyps InlFuel
  PrepFuel TopFuel TrackFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueA (inlFuel topFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmGlueFin (finFuel)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmInst (dlArmBudget17
  negInitBudget17 recvTailKCOK_xq17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmPost (HaltedStepCertG)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmStep (RecvTailKCOK stepQepC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindH7AsmTrack (trackFuel trackK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindHandleKindOK (FinishStartCert
  HaltedStepCert haltedStepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindFitsFin
  KindFitsInit KindFitsStep KindStepFuel KindStepSem KindStepShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (exprFitsW_pureifyExpr
  finishKindClampedE_fits finishKindClampedE_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindQencFits (kindStep_envFitsW_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore (bhDomain_ki_encode_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindFS kindInvN kindQTot
  kindReach kindReach_base kindReach_gsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailCtPre (recvTailCtPre_holds)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindRecvTailKCOK (crArmBudget17
  ijArmBudget17 recvTailBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSendArmClose (sendArmHandleBudget)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (compXB_and_exactX_le_dynX_rkSiteD
  haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC lowerKindC_ret lowerKindE_pure rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KindReach
  compKindQueryCode17 compKindQueryCodecSpec17 xq17_keyInd_le xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSpqrNegInitQryWitness (spqrQryOK_negInit_xq17_sharp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepAnsParts (kindStepSem_of_ansReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepKCOK (ChArmKCOK TrArmKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepSem (kindQTot_lt144
  kindStepAnsReachSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindTrArmClose (trArmKCOK_17_cap17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps eighteen_ell_add_26_le_sessionIOBound extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compHandle_dsStep_canon
  compNatFB compNatHB compNatTDS compNatTSS compNat_inOK two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  compKindSampCode hwPos pureKindRedOf)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compFullEMF)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (NatWidthOK)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit bhQueryKind bhTargetGameSpec
  e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionAnsSlack sessionGameAnsBound
  sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs kindWire modelRAMTime modelRAMTimeByKind)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMSnapshot RAMWidthOK
  RAMWordWindow ShortAnsAt ramTime runnerIOK stepFuel)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (Comp CostedReduction E2EKeyIndTag Env Expr Iface Ops Sig Ty atomicE2EOps
  atomicPureOps atomicSig bits e2eKeyIndTargetIface keyIndQT keyIndQdec keyIndQenc keyIndRT
  keyIndRdec sidT)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)

section S_Spec17Fits

/-- `Fits w X` for every `X ≤ T` under `RAMWidthOK w T n`. -/
theorem fits_of_le_ramT {w T n X : ℕ} (hW : RAMWidthOK w T n) (hX : X ≤ T) : Fits w X := by
  unfold MainSecurity.RAMBound.RAMWidthOK at hW
  have hlog : Nat.log 2 ((T + n + 1) * (w + 1)) < w := Nat.lt_of_succ_le hW
  have hne : (T + n + 1) * (w + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hlt : (T + n + 1) * (w + 1) < 2 ^ w :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hne).mp hlog
  have h1 : T + n + 1 ≤ (T + n + 1) * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold Fits
  omega

section Width

variable (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

/-- The frozen P6 `T` is at least `2 ^ 26 * 25001 * (qTot + 1)`. -/
theorem qTot_lin_le_T :
    2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) ≤
      2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) := by
  have hcost : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001 ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ := by
    have hmfj : CryptoGames.LibsignalSession.maxForwardJumps = 25000 := rfl
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit]; rw [hmfj]
      exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ +
      1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]
    exact Nat.le_add_right _ _
  have hq : kindQTot b qStart qs = b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i := rfl
  rw [hq]
  have e : (2 : ℕ) ^ 26 * 25001 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) =
      2 ^ 16 * (2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * 25001) := by
    ring
  rw [e]
  have h16 := Nat.mul_le_mul_left (2 ^ 16) hcost
  refine le_trans h16 (le_trans (le_trans (Nat.le_add_right _ _) hM) ?_)
  omega

variable {S ℓ qep w n b qStart qs}

/-- **`hFqT`**: `Fits w qTot` from the P6 outer `hW`. -/
theorem spec17_fitsQTot
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    Fits w (kindQTot b qStart qs) := by
  refine fits_of_le_ramT hW (le_trans ?_ (qTot_lin_le_T S ℓ qep n b qStart qs))
  have : kindQTot b qStart qs ≤ kindQTot b qStart qs + 1 := Nat.le_succ _
  calc kindQTot b qStart qs ≤ 1 * (kindQTot b qStart qs + 1) := by omega
    _ ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) :=
        Nat.mul_le_mul_right _ (by norm_num)

/-- **`hFs` / `hFo`**: `Fits w (min (onlineClampedBudget b).q_total N)` from the P6 outer `hW`. -/
theorem spec17_fitsMinOnline (N : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    Fits w (min (onlineClampedBudget b).q_total N) := by
  refine fits_mono (spec17_fitsQTot hW) ?_
  have h1 : (onlineClampedBudget b).q_total = min b.q_on b.q_total := rfl
  have h2 : b.q_total ≤ kindQTot b qStart qs := by
    show b.q_total ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    omega
  rw [h1]
  exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) h2)

end Width

section Kind

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **`hQV`**: `EnvFitsW` of the handle environment `[s, Cd.qenc t]` under `kindInvN`, from the
P6 outer `hW` (any `twoOps`, `qcs`). -/
theorem spec17_hQV
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    ∀ k (snap : RAMSnapshot numRegs) s (t : (BhG S ℓ).Domain),
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
      kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) :=
  fun _ _ _ t ht hI =>
    kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hI

end Kind

end S_Spec17Fits

/-! ### StepFuelNumH -/

/-- `RAMWidthOK w T m` gives `(T + m + 1) * (w + 1) < 2 ^ w`. -/
private theorem ha_lt_of_ramWidthOK {w T m : ℕ} (h : RAMWidthOK w T m) :
    (T + m + 1) * (w + 1) < 2 ^ w := by
  unfold RAMWidthOK at h
  have hX : (T + m + 1) * (w + 1) < 2 ^ (Nat.log 2 ((T + m + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hle : 2 ^ (Nat.log 2 ((T + m + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) h
  exact lt_of_lt_of_le hX hle

/-- Pure arithmetic core of `stepFuelNumH` (`P = 2 ^ w`, `X = T + nIO + 1`; `omega` hits
    `maxRecDepth` on this context, so `linarith`). -/
private theorem ha_arith {w P X M K nIO Q qS qI sq ℓ : ℕ} (hX : X = 2 * (M + K) + nIO + 1)
    (hXP : X * (w + 1) < P) (hn28 : 276824064 ≤ nIO)
    (hM : 67108864 * (qI + ℓ + 1) + 1024 * ((Q + 1) * (nIO + 1)) ≤ M)
    (hqS : qS ≤ Q) (hSt : sq ≤ qI + 4) :
    qS + Q + 8589934592 < P ∧ 16 * w * (nIO + 4 * ℓ + 8388608) < P ∧
      ∀ k ≤ Q, qI + sq + k + 17179869184 < P := by
  have hQn : Q * 268435456 ≤ (Q + 1) * (nIO + 1) :=
    Nat.mul_le_mul (Nat.le_succ Q) (by linarith)
  have hn1 : nIO + 1 ≤ (Q + 1) * (nIO + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)
  generalize (Q + 1) * (nIO + 1) = R at hM hQn hn1
  have h16 : 16 * (nIO + 4 * ℓ + 8388608) ≤ X := by clear hXP; linarith
  have hw16 : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ (w + 1) * (16 * (nIO + 4 * ℓ + 8388608)) := by
    rw [Nat.mul_comm 16 w, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ w)
  have hY : 16 * w * (nIO + 4 * ℓ + 8388608) ≤ X * (w + 1) :=
    le_trans hw16 (by rw [Nat.mul_comm X]; exact Nat.mul_le_mul_left _ h16)
  have hXw : X ≤ X * (w + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
  generalize X * (w + 1) = Y at hXP hXw hY
  generalize 16 * w * (nIO + 4 * ℓ + 8388608) = Z at hY ⊢
  clear hw16 h16
  subst hX
  exact ⟨by linarith, by linarith, fun k hk => by linarith⟩

/-- **Numeric side conditions of `kindStepFuel_spec17_closed`** from the P6 width premise. -/
theorem stepFuelNumH {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ qep w n : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    GlueHyps (Pt := Pt) ℓ qep w n b qStart qs ∧ kindQTot b qStart qs ≤ 2 ^ 144 ∧
      ∀ k ≤ kindQTot b qStart qs,
        Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k +
          2 ^ 34) := by
  have hcost0 : 2 ^ 10 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
        ((Finset.range qStart).sup qs + ℓ + 1) ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ := by
    refine Nat.le_min.mpr ⟨?_, ?_⟩
    · simp only [bhE2ECostBudget]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_right _ _)
    · simp only [bhE2ECostBudgetSplit]
      exact le_trans (Nat.mul_le_mul (by omega) (by omega)) (Nat.le_add_right _ _)
  have hcost : 2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1) ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hcost0
  have hM : 2 ^ 16 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        ((Finset.range qStart).sup qs) qep ℓ +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, kindQTot, ramTime, ramTimeK, ramQueryIOK, ramTime0]
    exact Nat.le_add_right _ _
  have hM' : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) +
      1024 * ((kindQTot b qStart qs + 1) * (sessionIOBound ℓ qep n + 1)) ≤
      modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    refine le_trans ?_ hM
    have e : 67108864 * ((Finset.range qStart).sup qs + ℓ + 1) =
        2 ^ 16 * (2 ^ 10 * ((Finset.range qStart).sup qs + ℓ + 1)) := by ring
    rw [e]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hcost) _
  have hqS : qStart ≤ kindQTot b qStart qs :=
    Nat.le_add_right_of_le (Nat.le_add_left qStart b.q_total)
  have hSt : stepQepC ((Finset.range qStart).sup qs) qep ≤ (Finset.range qStart).sup qs + 4 :=
    Nat.min_le_right _ _
  have h144 := (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
  have hn28 : 276824064 ≤ sessionIOBound ℓ qep n := by
    have h := two_pow_28_le_sessionIOBound ℓ qep n
    norm_num at h
    exact h
  obtain ⟨hA, hB, hC⟩ := ha_arith rfl (ha_lt_of_ramWidthOK hW) hn28 hM' hqS hSt
  have e23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
  have e33 : (2 : ℕ) ^ 33 = 8589934592 := by norm_num
  have e34 : (2 : ℕ) ^ 34 = 17179869184 := by norm_num
  replace hA : Fits w (qStart + kindQTot b qStart qs + 2 ^ 33) := by unfold Fits; rw [e33]; exact hA
  replace hB : Fits w (16 * w * (sessionIOBound ℓ qep n + 4 * ℓ + 2 ^ 23)) := by
    unfold Fits; rw [e23]; exact hB
  replace hC : ∀ k ≤ kindQTot b qStart qs,
      Fits w ((Finset.range qStart).sup qs + stepQepC ((Finset.range qStart).sup qs) qep + k +
        2 ^ 34) := fun k hk => by unfold Fits; rw [e34]; exact hC k hk
  refine ⟨⟨fun p => ?_, hℓ, hA, hB⟩, h144, hC⟩
  obtain ⟨k, hk, hp⟩ := hPtW
  rw [hp p]
  exact le_trans hk (by norm_num)

section S_StepFuelShpSemH

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **`KindStepSem` from `RAMWidthOK`** (P6 instance, `compKindAnsPred … (2 ^ 17)`). -/
theorem kindStepSem_of_hW
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindStepSem S ℓ MP qep w n hWin b qStart qs :=
  kindStepSem_of_ansReach S ℓ MP qep w n hWin b qStart qs
    (kindStepAnsReachSem S ℓ MP qep w n hWin b qStart qs hW
      (drReceiveSemNF_full (S := S) (ℓ := ℓ) (Pt := Pt) (MP := mpArgsOfBundle MP)))

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **`KindStepShp` from `RAMWidthOK`** (P6 instance). -/
theorem kindStepShp_of_hW
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindStepShp S ℓ MP qep w n hWin b qStart qs :=
  kindStepShp_of_parts S ℓ MP qep w n hWin b qStart qs
    (kindQTot_lt144 S ℓ qep w n b qStart qs hWin hW).le
    (kindStepSem_of_hW S ℓ MP qep w n hWin b qStart qs hW)

end S_StepFuelShpSemH

section S_PhaseSimStepFuel

section Step

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- Kind-`1` queries of `BhG` are exactly the `.roQuery`s. -/
theorem bhQueryKind_eq_one {t : (BhG S ℓ).Domain} (h : bhQueryKind t = 1) :
    ∃ sec, t = .inl (.inl (.roQuery sec)) := by
  rcases t with ((q | q) | q)
  · cases q <;> simp_all [bhQueryKind]
  · simp [bhQueryKind] at h
  · simp [bhQueryKind] at h

/-- Pure arithmetic of the kind-`1` (`.roQuery`) fuel case. -/
theorem kindStep_roQuery_arith (nIO w ℓ c x B : ℕ) (hw : w ≤ 192)
    (hℓ : 18 * ℓ + 2 ^ 26 ≤ nIO) (hc : c ≤ 122 * B) (hx : x ≤ 107 * (nIO + 1)) (hB : 1610 ≤ B) :
    215 * nIO + w + 2200 + 5 + (35 * c + x) + (14 + (3 + 2 * (64 * (18 * ℓ + 2 ^ 26) + 38000))) + 1 ≤
      35 * (122 * B) + 60500 * B + 450 * (nIO + 1) := by
  generalize (2 : ℕ) ^ 26 = K at hℓ ⊢
  linarith

/-- `[f0, f1].getD 0 d = f0` (generic, cheap `rfl`). -/
theorem getD_two_zero (f0 f1 d : ℕ) : [f0, f1].getD 0 d = f0 := rfl

/-- `[f0, f1].getD 1 d = f1` (generic, cheap `rfl`). -/
theorem getD_two_one (f0 f1 d : ℕ) : [f0, f1].getD 1 d = f1 := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] [BitCodec Pt] in
/-- The kind tag of `kindWire` is `bhQueryKind`. -/
theorem kindWire_kind_eq (t : (BhG S ℓ).Domain) :
    (kindWire S ℓ Pt).game.kind t = (bhQueryKind t).val := rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- `tPre`/`tSuf` of the step phase code of `kindNatRC`. -/
theorem kindNatRC_step_tPre_tSuf :
    (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tPre =
        compNatTDS w (sessionIOBound ℓ qep n) + 5 ∧
      (kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs).step.tSuf =
        14 + (3 + 2 * compNatTSS ℓ) := ⟨rfl, rfl⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **Fuel conjunct of `phases_sim` (step)** at `fS := kindFS`: the dynamic step cost
`rc.step.tPre + (35 * compCostAtL Rk.handle ρ + XS ρ) + rc.step.tSuf + 1` is below
`stepFuel w (phaseFuel 35 rc.step Rk.handle) [kindF0, kindF1] ws.game t`, given the `XS` caps
`hXS : XS ρ ≤ rc.step.xMax` and, on `.roQuery` inputs, `hXS1 : XS ρ ≤ 107 * (nIO + 1)`. -/
theorem kindStep_dyn_le_kindFS
    (Reach : ℕ → (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote → Prop)
    (XS : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    (∀ m t s, Q_in t → m < qTot → Reach (m + 1) s →
      XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.step.xMax) →
    (∀ m s sec, Q_in (.inl (.inl (.roQuery sec))) → m < qTot → Reach (m + 1) s →
      XS (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 107 * (nIO + 1)) →
    ∀ m t s, Q_in t → m < qTot → Reach (m + 1) s →
      rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
          XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤
        kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs t := by
  intro nIO qDR qInst qTot Rk Cd rc Q_in hXS hXS1 m t s ht hm hR
  obtain ⟨hpre, hsuf⟩ := kindNatRC_step_tPre_tSuf S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hT : rc.step.tPre + (35 * compCostAtL Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) +
      XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ phaseFuel 35 rc.step Rk.handle := by
    have hc := compCostAtL_le_cost Rk.handle (.cons s (.cons (Cd.qenc t) .nil))
    have hx := hXS m t s ht hm hR
    unfold phaseFuel
    omega
  refine le_stepFuel_two w _ _ _ _ (kindWire S ℓ Pt).game t hT ?_
  rw [kindWire_kind_eq]
  by_cases h1 : bhQueryKind t = 1
  · obtain ⟨sec, rfl⟩ := bhQueryKind_eq_one S ℓ h1
    rw [h1, Fin.val_one, getD_two_one]
    have hc := haltedPureKindRedSat_roQuery_compCostAtL_le S ℓ (mpArgsOfBundle MP) qep w hWin b
      qStart qDR qInst s sec
    have hx := hXS1 m s sec ht hm hR
    have hℓ := eighteen_ell_add_26_le_sessionIOBound ℓ qep n
    rw [hpre, hsuf]
    unfold kindF1 compNatTDS compNatTSS bhQueryTD
    exact kindStep_roQuery_arith nIO w ℓ _ _ _ hWin.2 hℓ hc hx (by omega)
  · have h0 : (bhQueryKind t).val = 0 := by
      have hlt := (bhQueryKind t).isLt
      have hne : (bhQueryKind t).val ≠ 1 := fun h => h1 (Fin.ext h)
      omega
    rw [h0, getD_two_zero]
    exact hT.trans (phaseFuel_step_le_kindF0 S ℓ MP qep w n hWin b qStart qs twoOps qcs)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
/-- **H7** with `InvN` threaded into the two `XS` caps (needed for `EnvFitsW` of the handle
environment). -/
theorem kindStepFuel_of_xsCapsInv :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    let XS := exactX qcs.A E EC Rk.handle
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      XS (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.step.xMax) →
    (∀ m snap s sec, (BitCodec.encode ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      XS (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 107 * (nIO + 1)) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO qDR qInst Rk Cd E EC rc InvN Reach XS hXS hXS1 m t snap s ht hm hinv hR
  exact kindStep_dyn_le_kindFS S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (fun k s => ∃ snap, InvN k snap s ∧ Reach k s) XS
    (fun m t s ht hm ⟨snap, hi, hr⟩ => hXS m t snap s ht hm hi hr)
    (fun m s sec ht hm ⟨snap, hi, hr⟩ => hXS1 m snap s sec ht hm hi hr)
    m t s ht hm ⟨snap, hinv, hR⟩

end Step

end S_PhaseSimStepFuel

section S_StepFuelSpec17

section Dyn

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **H7 at Spec17 from handle `dynX` bounds.** `hQV` is the `EnvFitsW` premise of the handle
environment (discharged by `HaltedKindQencFits.kindStep_envFitsW`); `hDyn`/`hDyn1` are the
`SessOK.dyn` fields of a handle `KindOK` under preconditions `P`/`P1` that hold on every reachable
handle environment (`hP`/`hP1`). -/
theorem kindStepFuel_spec17_of_dyn
    {P P1 : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q] → Prop} {Bh B1 : ℕ} :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rk := haltedPureKindRedSat S ℓ MPa qep w hWin b qStart qDR qInst
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let A := compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17)
    let W := rkSiteD S ℓ Pt MPa w (hwPos hWin) (compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin))
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    (∀ k snap s (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO → InvN k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → dynX A W Rk.handle ρ ≤ Bh) →
    (∀ ρ, P1 ρ → EnvFitsW w (aEnc ℓ Pt) ρ → dynX A W Rk.handle ρ ≤ B1) →
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      P (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m snap s sec, (BitCodec.encode ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      P1 (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))) →
    Bh ≤ rc.step.xMax → B1 ≤ 107 * (nIO + 1) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qDR qInst Rk Cd twoOps qcs A W rc InvN Reach hQV hDyn hDyn1 hP hP1 hB hB1
  have hU := (haltedPureKindRedSat_queriesIn_active S ℓ MPa qep w hWin b qStart qDR qInst).handle
  have hX := (compXB_and_exactX_le_dynX_rkSiteD (cap := 2 ^ 17) MPa hWin hLaw
    (compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)) Rk.handle hU).2
  refine kindStepFuel_of_xsCapsInv S ℓ MP qep w n hWin b qStart qs twoOps qcs ?_ ?_
  · intro m t snap s ht hm hi hr
    have hE : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons (Cd.qenc t) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hQV (m + 1) snap s t ht hi
    exact (hX _).trans ((hDyn _ (hP m t snap s ht hm hi hr) hE).trans hB)
  · intro m snap s sec ht hm hi hr
    have hE : EnvFitsW w (aEnc ℓ Pt)
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) := by
      rw [← sEnc_eq_aEnc ℓ Pt]; exact hQV (m + 1) snap s _ ht hi
    exact (hX _).trans ((hDyn1 _ (hP1 m snap s sec ht hm hi hr) hE).trans hB1)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **H7 at Spec17 from handle `KCOK`s.** As `kindStepFuel_spec17_of_dyn`, with the two `dynX`
bounds read off `KCOK`s of the original handle `(redsHalted …).kindRed.handle` at
`qc := compKindQueryCode17` (`Rk.handle` is its `lowerKindC`, definitionally). -/
theorem kindStepFuel_spec17_of_kcok
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {P P1 : Env [(haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q] → Prop} {Bh B1 : ℕ}
    {Qh Qh1 : _} :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let R_orig := (redsHalted (Pt := Pt) S ℓ MPa.P MPa.sp.C MPa.sp.K qep MPa.sp.decT MPa.sp.encT
      b qStart qDR qInst).kindRed
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Reach := kindReach S ℓ MP qep w n hWin b qStart qs
    (∀ k snap s (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO → InvN k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons s (.cons (Cd.qenc t) .nil))) →
    KCOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom P R_orig.handle Qh Bh →
    KCOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom P1 R_orig.handle Qh1 B1 →
    (∀ m (t : (BhG S ℓ).Domain) snap s, (BitCodec.encode t).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      P (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m snap s sec, (BitCodec.encode ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO →
      m < kindQTot b qStart qs → InvN (m + 1) snap s → Reach (m + 1) s →
      P1 (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil))) →
    Bh ≤ rc.step.xMax → B1 ≤ 107 * (nIO + 1) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qDR qInst Cd twoOps qcs qc17 R_orig rc InvN Reach hQV hK hK1 hP hP1 hB hB1
  exact kindStepFuel_spec17_of_dyn S ℓ MP qep w n hWin b qStart qs hLaw hPtW hQV
    (fun ρ hp hρ => hK.sok.dyn ρ hp hρ) (fun ρ hp hρ => hK1.sok.dyn ρ hp hρ) hP hP1 hB hB1

end Dyn

end S_StepFuelSpec17

section S_StepFuelCerts

/-! ## §1. Query predicates -/

section Preds

variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w nIO : ℕ)

/-- Reachable game query: the encoding of an `nIO`-bounded domain element. -/
@[expose] def QInT (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
    (e2eTargetGameCodecSat S ℓ Pt w).qenc t = q

/-- Reachable `.roQuery` game query. -/
@[expose] def QInRo (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  ∃ sec, (BitCodec.encode ((.inl (.inl (.roQuery sec))) : (BhG S ℓ).Domain)).length ≤ nIO ∧
    (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec))) = q

omit [BitCodec Pt] in
theorem qInT_ki {kq'} (h : QInT S ℓ Pt w nIO (.inl (.inl kq'))) :
    (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq')).length ≤ nIO := by
  obtain ⟨t, ht, hq⟩ := h
  rcases t with (kq | c) | ⟨i, sq⟩
  · have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) kq = kq' := by
      simpa [e2eTargetGameCodecSat] using hq
    subst hkq
    rw [keyIndQdec_keyIndQenc]
    exact bhDomain_ki_encode_le kq ht
  · simp [e2eTargetGameCodecSat] at hq
  · simp [e2eTargetGameCodecSat] at hq

omit [BitCodec Pt] in
theorem qInRo_ki {kq'} (h : QInRo S ℓ Pt w nIO (.inl (.inl kq'))) :
    (∃ sec, keyIndQdec (ℓ := ℓ) (Pt := Pt) kq' = .roQuery sec) ∧
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq')).length ≤ nIO := by
  obtain ⟨sec, ht, hq⟩ := h
  have hkq : keyIndQenc (ℓ := ℓ) (Pt := Pt) (.roQuery sec) = kq' := by
    simpa [e2eTargetGameCodecSat] using hq
  subst hkq
  rw [keyIndQdec_keyIndQenc]
  exact ⟨⟨sec, rfl⟩, bhDomain_ki_encode_le _ ht⟩

omit [BitCodec Pt] in
theorem qInRo_not_start {sid} (h : QInRo S ℓ Pt w nIO (.inl (.inr sid))) : False := by
  obtain ⟨sec, -, hq⟩ := h
  simp [e2eTargetGameCodecSat] at hq

omit [BitCodec Pt] in
theorem qInRo_not_dr {y} (h : QInRo S ℓ Pt w nIO (.inr y)) : False := by
  obtain ⟨sec, -, hq⟩ := h
  simp [e2eTargetGameCodecSat] at hq

end Preds

/-! ## §2. Handle `KCOK`s -/

section Handle

variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (qep : ℕ) (b : QueryBudget) (qStart qInst nIO qTot : ℕ)

/-- Context of the `ki` arm (after the two `caseSum` binders). -/
abbrev kiCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  keyIndQT (ℓ := ℓ) (Pt := Pt) S ::
    .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
    [(e2eTargetGameCodec S ℓ Pt).Q]

/-- Context of the start arm's `prepStartSpk` call. -/
abbrev psCtx (S : Setup) (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  .prod (stTy S ℓ) (sidT (ℓ := ℓ) (Pt := Pt) S) :: sidT (ℓ := ℓ) (Pt := Pt) S ::
    .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S) :: stTy S ℓ ::
    [(e2eTargetGameCodec S ℓ Pt).Q]

/-- The `ki`-answer `ValFitsW` premise shape. -/
abbrev AnsVF (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hWin : RAMWordWindow w) : Prop :=
  ∀ x y, compKindAnsPred S ℓ Pt MP w (hwPos hWin) (2 ^ 17)
    (.inl (.inr (.inr E2EKeyIndTag.keyInd))) x y →
    ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod
      (.inl (.inr (.inr E2EKeyIndTag.keyInd)))) y

/-- **Handle `KCOK` on reachable queries.** -/
theorem handle_kcok_main (G : (stTy S ℓ (Pt := Pt)).denote → Prop) (hS : SetupFits32 S)
    {Bki Bq Bp Bq1 Bq2 Bf Bd : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot))
    (hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot))
    (hKI : ∀ m, KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QInT S ℓ Pt w nIO (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki)
    (hXQ : ∀ kq', QInT S ℓ Pt w nIO (.inl (.inl kq')) →
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bq ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq')
    (hPS : ∀ m, KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp)
    (hFS : FinishStartCert S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qTot Bf)
    (hXQ1 : ∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ))
    (hXQ2 : ∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.var (.succ .zero))).eval ρ))
    (hDR : HaltedStepCertG S ℓ w (2 ^ 17) Pt MP hWin qc Q_dom b nIO qStart qInst qep qTot G Bd)
    (hVF : AnsVF S ℓ w Pt MP hWin) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => ∃ m, m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
        QInT S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MP qep b qStart qInst) (fun _ _ => True)
      (max (max (Bki + (Bq + 0)) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0)) (Bd + 0)) :=
  KCOK.exists_pre (P := fun m ρ => m < qTot ∧
      (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
      QInT S ℓ Pt w nIO (ρ.get (.succ .zero))) fun m =>
    kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m (QInT S ℓ Pt w nIO) G
      (kiArm_kcok b qStart nIO qTot m hS
        (fun ρ => QInT S ℓ Pt w nIO (.inl (.inl (ρ.get .zero)))) hFq hFs hFo (hKI m)
        (fun _ h => hXQ _ h) (fun _ h => qInT_ki S ℓ Pt w nIO h) hVF)
      (startArm_kcok b qStart nIO qTot m
        (fun ρ => QInT S ℓ Pt w nIO (.inl (.inr (ρ.get .zero)))) (hPS m) hFS hXQ1 hXQ2 hVF)
      (drArm_kcok qep b qStart qInst nIO qTot m G hDR)

/-- **Handle `KCOK` on `.roQuery` queries** (start / DR arms vacuous). -/
theorem handle_kcok_ro (G : (stTy S ℓ (Pt := Pt)).denote → Prop) (hS : SetupFits32 S)
    {Bro : ℕ}
    (hFq : Fits w qTot) (hFs : Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot))
    (hFo : Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot))
    (hXQro : ∀ kq', QInRo S ℓ Pt w nIO (.inl (.inl kq')) →
      qc.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bro ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq')
    (hVF : AnsVF S ℓ w Pt MP hWin) :
    KCOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ => ∃ m, m < qTot ∧
        (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
        QInRo S ℓ Pt w nIO (ρ.get (.succ .zero)))
      (kindHandleE S ℓ MP qep b qStart qInst) (fun _ _ => True)
      (max (max (0 + (Bro + 0)) 0) 0) :=
  KCOK.exists_pre (P := fun m ρ => m < qTot ∧
      (KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero) ∧ G (ρ.get .zero)) ∧
      QInRo S ℓ Pt w nIO (ρ.get (.succ .zero))) fun m =>
    kindHandle_kcok_of_arms qep b qStart qInst nIO qTot m (QInRo S ℓ Pt w nIO) G
      (kiArm_kcok_ro b qStart nIO qTot m hS
        (fun ρ => QInRo S ℓ Pt w nIO (.inl (.inl (ρ.get .zero)))) hFq hFs hFo
        (fun _ h => (qInRo_ki S ℓ Pt w nIO h).1) (fun _ h => hXQro _ h)
        (fun _ h => (qInRo_ki S ℓ Pt w nIO h).2) hVF)
      (KCOK.vacuous _ _ _ fun _ h => qInRo_not_start S ℓ Pt w nIO h.2.2)
      (KCOK.vacuous _ _ _ fun _ h => qInRo_not_dr S ℓ Pt w nIO h.1.2.2)

end Handle

/-! ## §3. `KindStepFuel` at Spec17 from the certificates -/

section Final

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **H7 at Spec17 from the arm certificates.** -/
theorem kindStepFuel_spec17_of_certs
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {Bki Bq Bp Bq1 Bq2 Bf Bd Bro : ℕ} (G : (stTy S ℓ (Pt := Pt)).denote → Prop) :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    (∀ m s, kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s →
      KindReach S ℓ nIO b qStart qTot (m + 1) s ∧ G s) →
    SetupFits32 S →
    Fits w qTot → Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot) →
    Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot) →
    (∀ k snap s (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO → InvN k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QInT S ℓ Pt w nIO (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki) →
    (∀ kq', QInT S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bq ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp) →
    FinishStartCert S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qTot Bf →
    (∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ)) →
    (∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ)) →
    HaltedStepCertG S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qInst qep qTot G Bd →
    (∀ kq', QInRo S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bro ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    AnsVF S ℓ w Pt MPa hWin →
    max (max (Bki + (Bq + 0)) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0)) (Bd + 0) ≤
      rc.step.xMax →
    Bro ≤ 107 * (nIO + 1) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qInst qTot Cd twoOps qcs qc17 rc InvN hG hS hFq hFs hFo hQV hKI hXQ hPS hFS
    hXQ1 hXQ2 hDR hXQro hVF hB hB1
  refine kindStepFuel_spec17_of_kcok S ℓ MP qep w n hWin b qStart qs hLaw hPtW hQV
    (handle_kcok_main qep b qStart qInst nIO qTot G hS hFq hFs hFo hKI hXQ hPS hFS hXQ1 hXQ2
      hDR hVF)
    (handle_kcok_ro qep b qStart qInst nIO qTot G hS hFq hFs hFo hXQro hVF)
    (fun m t snap s ht hm _ hr => ⟨m, hm, hG m s hr, t, ht, rfl⟩)
    (fun m snap s sec ht hm _ hr => ⟨m, hm, hG m s hr, sec, ht, rfl⟩) hB ?_
  simp only [Nat.zero_add, Nat.add_zero, Nat.max_zero]
  exact hB1

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
/-- **H7 at Spec17 with `G := KindGsInv`** (B′): the `hG` premise is discharged by the
    strengthened `kindReach` (`kindReach_base`, `kindReach_gsInv`). -/
theorem kindStepFuel_spec17_of_certs_gsInv
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {Bki Bq Bp Bq1 Bq2 Bf Bd Bro : ℕ} :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    SetupFits32 S →
    Fits w qTot → Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot) →
    Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot) →
    (∀ k snap s (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO → InvN k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QInT S ℓ Pt w nIO (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki) →
    (∀ kq', QInT S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bq ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp) →
    FinishStartCert S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qTot Bf →
    (∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ)) →
    (∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ)) →
    HaltedStepCertG S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qInst qep qTot (KindGsInv S ℓ) Bd →
    (∀ kq', QInRo S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bro ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    AnsVF S ℓ w Pt MPa hWin →
    max (max (Bki + (Bq + 0)) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0)) (Bd + 0) ≤
      rc.step.xMax →
    Bro ≤ 107 * (nIO + 1) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qInst qTot Cd twoOps qcs qc17 rc InvN
  exact kindStepFuel_spec17_of_certs S ℓ MP qep w n hWin b qStart qs hLaw hPtW (KindGsInv S ℓ)
    (fun _ _ h => ⟨kindReach_base S ℓ MP qep w n hWin b qStart qs h,
      kindReach_gsInv S ℓ MP qep w n hWin b qStart qs h⟩)

end Final

end S_StepFuelCerts

section S_KeyIndXQ17

variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

/-! ## 1. Generic `.keyInd` bound in the decoded query length -/

omit [Inhabited Pt] in
/-- The `.keyInd` query is `true :: encode (keyIndQdec kq)`. -/
theorem toQ_keyInd_len
    (kq : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inr (.inr .keyInd))) kq)).length =
      (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length + 1 := by
  change (true :: BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length = _
  rfl

/-- **`.keyInd` `XQ17` from the decoded query length.** -/
theorem xq17_keyInd_of_qdec_le
    (kq : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote)
    {N : ℕ} (hN : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤ N) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq + 6 ≤ 97 * (N + 1) + 1320000000 := by
  have h1 := xq17_keyInd_le S ℓ w Pt MP hWin kq
  dsimp only at h1
  rw [toQ_keyInd_len S ℓ w Pt MP hWin kq] at h1
  omega

/-- **`.keyInd` `XQ17` at `nIO = sessionIOBound ℓ qep n`:** `XQ + 6 ≤ 102 * (nIO + 1)`. -/
theorem xq17_keyInd_of_qdec_le_nIO (qep n : ℕ)
    (kq : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inr (.inr .keyInd)))).denote)
    (hN : (BitCodec.encode (keyIndQdec (ℓ := ℓ) (Pt := Pt) kq)).length ≤
      sessionIOBound ℓ qep n) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq + 6 ≤ 102 * (sessionIOBound ℓ qep n + 1) := by
  have h1 := xq17_keyInd_of_qdec_le S ℓ w Pt MP hWin kq hN
  have h2 := eighteen_ell_add_28_le_sessionIOBound ℓ qep n
  have h28 : (2 : ℕ) ^ 28 = 268435456 := by norm_num
  rw [h28] at h2
  omega

/-! ## 2. The `hXQ` / `hXQ1` / `hXQ2` shapes -/

/-- **`hXQ` (XQ half):** every `QInT`-reachable `ki` query, `Bq = 102 * (nIO + 1)`. -/
theorem xq17_keyInd_hXQ (qep n : ℕ) :
    ∀ kq', QInT S ℓ Pt w (sessionIOBound ℓ qep n) (.inl (.inl kq')) →
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤
        102 * (sessionIOBound ℓ qep n + 1) :=
  fun kq' h => xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MP hWin qep n kq'
    (qInT_ki S ℓ Pt w _ h)

/-- **`hXQ1` (XQ half):** every start-arm `testSession` query, `Bq1 = 1,320,030,000`. -/
theorem xq17_keyInd_hXQ1 (hS : SetupFits32 S) :
    ∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ 1320030000 := by
  intro ρ
  rw [eval_mkAtomicTestSessionE]
  exact xq17_testSession_le MP hWin hS _

/-- **`hXQ2` (XQ half):** every start-arm `revealSpkSk` query, `Bq2 = 1,320,030,000`. -/
theorem xq17_keyInd_hXQ2 (hS : SetupFits32 S) :
    ∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) ::
        psCtx S ℓ Pt),
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (.var (.succ .zero))).eval ρ) + 6 ≤ 1320030000 := by
  intro ρ
  rw [eval_mkAtomicRevealSpkSkE]
  exact xq17_revealSpkSk_le MP hWin hS _

/-! ## 3. Regime A / B witnesses -/

end S_KeyIndXQ17

section S_KeyIndXQ17Ro

variable (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
  (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)

/-- **`hXQro` (XQ half):** every `QInRo`-reachable `ki` query, `Bro = 102 * (nIO + 1)`. -/
theorem xq17_keyInd_hXQro (qep n : ℕ) :
    ∀ kq', QInRo S ℓ Pt w (sessionIOBound ℓ qep n) (.inl (.inl kq')) →
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
        (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤
        102 * (sessionIOBound ℓ qep n + 1) :=
  fun kq' h => xq17_keyInd_of_qdec_le_nIO S ℓ w Pt MP hWin qep n kq'
    (qInRo_ki S ℓ Pt w _ h).2

/-- `hB1`: `Bro = 102 * (nIO + 1) ≤ 107 * (nIO + 1)`. -/
theorem bro_le_nIO (nIO : ℕ) : 102 * (nIO + 1) ≤ 107 * (nIO + 1) :=
  Nat.mul_le_mul_right _ (by norm_num)

end S_KeyIndXQ17Ro

/-! ### StepFuelAnsVF -/

/-! ## §1. Unconditional `AnsVF` (`ansVF_of_ramWordWindow`, `ansVF_spec17`) -/

/-- **Unconditional `AnsVF`** for any `[BitCodec Pt]`, `MP : ModelPrimArgs ℓ Pt`, and
`hWin : RAMWordWindow w` (`cap = 2 ^ 17 < 2 ^ 64 ≤ 2 ^ w`). -/
theorem ansVF_of_ramWordWindow (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) :
    AnsVF S ℓ w Pt MP hWin := by
  intro x y hA
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  dsimp only [compKindAnsPred] at hA
  have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
  have hlen : (layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y).length < 2 ^ w := by
    have hEq : layEnc (aEnc ℓ Pt) (keyIndRespLay ℓ Pt) y = BitCodec.encode (keyIndRdec y) :=
      keyIndRespLay_layEnc ℓ Pt y
    rw [hEq]
    exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide : 2 ^ 17 < 2 ^ 64) h2pow)
  exact keyIndRespLay_valFitsW ℓ w Pt y hlen

/-- **`AnsVF` at `mpArgsOfBundle MP`**, matching the `AnsVF S ℓ w Pt (mpArgsOfBundle MP) hWin`
premise of `kindStepFuel_spec17_closed` and `kindStepFuel_spec17_of_certs_gsInv`. -/
theorem ansVF_spec17 (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimBundle ℓ Pt) (hWin : RAMWordWindow w) :
    AnsVF S ℓ w Pt (mpArgsOfBundle MP) hWin :=
  ansVF_of_ramWordWindow S ℓ w Pt (mpArgsOfBundle MP) hWin

/-! ## §2. Zero-Hypothesis Regime A / Regime B (`ℓ = 999999`) `X25519Pt` Witnesses -/

section S_StepFuelClosed

section Closed

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

omit [DecidableEq Pt] [SampleableType Pt] in
/-- **H7 at Spec17, closed down to the arms** (`G := KindGsInv`): `HaltedStepCertG` from H-B's
    step assembly; `hGs` by definitional equality, `hFw` from `GlueHyps`. -/
theorem kindStepFuel_spec17_closed
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {Bki Bq Bp Bq1 Bq2 Bf Bro Btop Bprep Binl Btrk Bfin : ℕ}
    {BTr BCh : ℕ → ℕ → ℕ → ℕ} {BRt : ℕ → ℕ → ℕ → ℕ → ℕ} :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let InvN := kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs
    SetupFits32 S →
    Fits w qTot → Fits w (min (onlineClampedBudget b).q_total S.N_spk_tot) →
    Fits w (min (onlineClampedBudget b).q_total S.N_opk_tot) →
    (∀ k snap s (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO → InvN k snap s →
      EnvFitsW w (@sEnc (atomicSig ℓ Pt) _) (.cons s (.cons (Cd.qenc t) .nil))) →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < qTot ∧
        KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ (.succ .zero))) ∧
        QInT S ℓ Pt w nIO (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst .v2) .v0)
      (fun _ _ => True) Bki) →
    (∀ kq', QInT S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bq ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    (∀ m, KEOK S ℓ w (2 ^ 17) MPa hWin qc17 Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
        (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b)
        qStart (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp) →
    FinishStartCert S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qTot Bf →
    (∀ ρ : Env (finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ) + 6 ≤ Bq1 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicTestSessionE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.snd (.var (.succ .zero)))).eval ρ)) →
    (∀ ρ : Env (keyIndRT (ℓ := ℓ) (Pt := Pt) :: finPairT (S := S) (ℓ := ℓ) (Pt := Pt) :: psCtx S ℓ Pt),
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ) + 6 ≤ Bq2 ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd)))
          ((mkAtomicRevealSpkSkE
            (O := atomicE2EOps ℓ MPa.P MPa.sp.C MPa.sp.K MPa.sp.decT MPa.sp.encT)
            (.var (.succ .zero))).eval ρ)) →
    KindStepShp S ℓ MP qep w n hWin b qStart qs →
    KindStepSem S ℓ MP qep w n hWin b qStart qs →
    TopFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Btop →
    PrepFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Bprep →
    InlFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Binl →
    TrackFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Btrk →
    FinFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Bfin →
    TrArmKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BTr →
    ChArmKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BCh →
    RecvTailKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BRt →
    GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
    RecvTailCtPre S ℓ MP qep w n b qStart qs (KindGsInv S ℓ) →
    qTot ≤ 2 ^ 144 →
    (∀ k ≤ qTot, Fits w (qInst + stepQepC qInst qep + k + 2 ^ 34)) →
    (∀ kq', QInRo S ℓ Pt w nIO (.inl (.inl kq')) →
      qc17.XQ (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq' + 6 ≤ Bro ∧
        Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq') →
    AnsVF S ℓ w Pt MPa hWin →
    max (max (Bki + (Bq + 0)) (0 + (Bp + (Bq1 + (Bq2 + (6 + Bf)))) + 0)) (asmB Btop Bprep Binl Btrk Bfin (BTr ℓ qInst (stepQepC qInst qep))
      (BCh ℓ qInst (stepQepC qInst qep)) (BRt ℓ qInst (stepQepC qInst qep) nIO) + 0) ≤
      rc.step.xMax →
    Bro ≤ 107 * (nIO + 1) →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qInst qTot Cd twoOps qcs qc17 rc InvN hS hFqT hFs hFo hQV hKI hXQ hPS hFS hXQ1
    hXQ2 hShp hSem hTop hPrep hInl hTrk hFin hTrA hChA hRtA hH hCt hk hFq hXQro hVF hB hB1
  exact kindStepFuel_spec17_of_certs_gsInv S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hFqT hFs
    hFo hQV hKI hXQ hPS hFS hXQ1 hXQ2
    (haltedStepCertG_of_parts S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) hShp hSem
      hTop hPrep hInl hTrk hFin hTrA hChA hRtA hH (fun _ h => h) hCt hk hFq hH.2.2.2)
    hXQro hVF hB hB1

end Closed

end S_StepFuelClosed

/-! ### StepFuelHKIDec -/

/-- `.pow8` `XQ + 6 ≤ pow8B' w N` on `compKindQueryCode17` (any `Pt` / `MP`) for byte arguments
of length `≤ N`. -/
theorem pow8_XQ_le17' (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (N : ℕ) (x : List UInt8)
    (hx : x.length ≤ N) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨_, pow8_isSome (S := S) MP⟩)) x + 6 ≤ pow8B' w N := by
  rw [xq17_op_eq S ℓ w (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin)
    ⟨_, pow8_isSome (S := S) MP⟩ x]
  have h1 := compKindQueryCode_XQ_pow8_tight S ℓ w (2 ^ 17) Pt MP (hwPos hWin) (hwFour hWin)
    (pow8_isSome (S := S) MP) x
  have h2 := pow8_enc_len (S := S) MP w (hwPos hWin) x
  dsimp only at h1
  have h3 : 49 * (9 * x.length + 15) ≤ 49 * (9 * N + 15) := by omega
  unfold pow8B'
  omega

/-- **Tight `hKI` at Spec17**: the `ki`-arm `KEOK` premise of `kindStepFuel_spec17_of_certs`, from
`kiQueryOk_kindOK_dec` at `Lk := 14563`, `N := nIO`, `Nb := nIO / 9 + 1`, `Bk := pow8B' w 14563`,
`Bb := pow8B' w (nIO / 9 + 1)`. `Q_dom` is arbitrary, required only on `.pow8` queries. -/
theorem hKI_spec17' {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    (hQd : ∀ x : List UInt8,
      Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) (mpArgsOfBundle MP)⟩)) x)
    (hℓ : ℓ < 10 ^ 6) (hK : Fits w (onlineClampedBudget b).q_total)
    (hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
    (hNid : S.N_id ≤ 2 ^ 32) (hNrecv : S.N_recv ≤ 2 ^ 32) (hNopk : S.N_opk ≤ 2 ^ 32)
    (hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (sessionIOBound ℓ qep n + 31) / 32 + 5))) :
    ∀ m, KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin
      (compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)) Q_dom
      (Γ := kiCtx S ℓ Pt)
      (fun ρ => m < kindQTot b qStart qs ∧
        KindReach S ℓ (sessionIOBound ℓ qep n) b qStart (kindQTot b qStart qs) (m + 1)
          (ρ.get (.succ (.succ .zero))) ∧
        QInT S ℓ Pt w (sessionIOBound ℓ qep n) (Sum.inl (Sum.inl (ρ.get .zero))))
      (kiQueryOkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := (mpArgsOfBundle MP).P)
        (C := (mpArgsOfBundle MP).sp.C) (K := (mpArgsOfBundle MP).sp.K)
        (decT := (mpArgsOfBundle MP).sp.decT) (encT := (mpArgsOfBundle MP).sp.encT)
        (onlineClampedBudget b) qStart (.fst .v2) .v0)
      (fun _ _ => True)
      ((onlineClampedBudget b).q_total * (pow8B' w 14563 + 900000) +
        (pow8B' w (sessionIOBound ℓ qep n / 9 + 1) + 840000) +
        9600 * min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) := by
  intro m
  have hio := two_pow_28_le_sessionIOBound ℓ qep n
  exact kiQueryOk_kindOK_dec
    (onlineClampedBudget b) qStart (.fst .v2) .v0 rfl rfl 14563 (pow8B' w 14563)
    (sessionIOBound ℓ qep n) (sessionIOBound ℓ qep n / 9 + 1)
    (pow8B' w (sessionIOBound ℓ qep n / 9 + 1)) (by omega) (by omega)
    hℓ (by decide) hK hKi hNid hNrecv hNopk hFop
    (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt _ hWin _ x hx, hQd x⟩)
    (fun x hx => ⟨pow8_XQ_le17' S ℓ w Pt _ hWin _ x hx, hQd x⟩)
    (fun ρ h =>
      Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachCore.KindReach.prin_pk_le
        h.2.1)
    (fun ρ h => qInT_ki S ℓ Pt w _ h.2.2)

section S_StepFuelHPS

variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
  {nIO qStart qTot : ℕ} {b : QueryBudget}

/-- **`hPS`** at any `Bp ≥ 27200 * cost`. -/
theorem hPS_of_fits {Bp : ℕ} (hS : SetupFits32 S) (hqF : Fits w (min b.q_on b.q_total))
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hB : 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost ≤ Bp) :
    ∀ m, KEOK S ℓ w cap MP hWin qc Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True) Bp :=
  fun _ => KEOK.conseq
    (Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindPrepStart.prepStartSpk_kindOK
      hS hqF hFio hPtW hB)
    (fun (.cons _ _) h _ => h) (fun _ _ _ _ h => h) le_rfl

/-- **`hPS`** at the exact budget `Bp := 27200 * cost`. -/
theorem hPS_of_fits_exact (hS : SetupFits32 S) (hqF : Fits w (min b.q_on b.q_total))
    (hFio : Fits w (w * (nIO + 2 ^ 20)))
    (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ m, KEOK S ℓ w cap MP hWin qc Q_dom (Γ := psCtx S ℓ Pt)
      (fun ρ => m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get .zero).1)
      (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (.fst (.fst (.var .zero))) (.snd (.var .zero)))
      (fun _ _ => True)
      (27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost) :=
  hPS_of_fits hS hqF hFio hPtW le_rfl

end S_StepFuelHPS

section S_StepFuelOfHW

section OfHW

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] [BitCodec Pt] in
/-- `Fits w (min b.q_on b.q_total + 1)` from the P6 outer `hW` (feeds `hq` of the `hFS` walker). -/
theorem spec17_fitsMinQ1
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    Fits w (min b.q_on b.q_total + 1) := by
  refine fits_of_le_ramT hW (le_trans ?_ (qTot_lin_le_T S ℓ qep n b qStart qs))
  have h2 : b.q_total ≤ kindQTot b qStart qs := by
    show b.q_total ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    omega
  have h3 : min b.q_on b.q_total + 1 ≤ kindQTot b qStart qs + 1 :=
    Nat.succ_le_succ (le_trans (min_le_right _ _) h2)
  calc min b.q_on b.q_total + 1 ≤ 1 * (kindQTot b qStart qs + 1) := by omega
    _ ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) := Nat.mul_le_mul_right _ (by norm_num)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] [BitCodec Pt] in
include hWin in
/-- `Fits w (4 * (w * (nIO + 2 ^ 20)))` from the P6 outer `hW` (feeds `canon_fsH4S_w`). -/
theorem spec17_fitsNIO
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n)) :
    Fits w (4 * (w * (sessionIOBound ℓ qep n + 2 ^ 20))) := by
  refine fits_of_le_ramT hW ?_
  have hA := qTot_lin_le_T S ℓ qep n b qStart qs
  have hM : 1024 * ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) *
      (sessionIOBound ℓ qep n + 1)) ≤ modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
    simp only [modelRAMTime, MainSecurity.RAMBound.ramTime, MainSecurity.RAMBound.ramTimeK,
      MainSecurity.RAMBound.ramQueryIOK, MainSecurity.RAMBound.ramTime0]
    omega
  have hN : sessionIOBound ℓ qep n + 1 ≤
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i + 1) * (sessionIOBound ℓ qep n + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hw : w * (sessionIOBound ℓ qep n + 2 ^ 20) ≤ 192 * (sessionIOBound ℓ qep n + 2 ^ 20) :=
    Nat.mul_le_mul_right _ hWin.2
  have hq1 : 1 ≤ kindQTot b qStart qs + 1 := by omega
  have hB : 2 ^ 26 * 25001 * 1 ≤ 2 ^ 26 * 25001 * (kindQTot b qStart qs + 1) :=
    Nat.mul_le_mul_left _ hq1
  omega

omit [SampleableType Pt] in
/-- **H7 at Spec17 from the P6 width hypothesis, given a `FinishStartCert`** (`G := KindGsInv`): `kindStepFuel_spec17_closed`
    with every width, reach, `hCt`, `AnsVF`, `hKI` and `hPS` premise discharged. -/
theorem kindStepFuel_spec17_of_hW_cert
    {Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop}
    {Bf Btop Bprep Binl Btrk Bfin : ℕ}
    {BTr BCh : ℕ → ℕ → ℕ → ℕ} {BRt : ℕ → ℕ → ℕ → ℕ → ℕ} :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := kindQTot b qStart qs
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
    let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
    let Bki := (onlineClampedBudget b).q_total * (pow8B' w 14563 + 900000) +
      (pow8B' w (nIO / 9 + 1) + 840000) +
      9600 * min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
    let Bp := 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
      (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
      (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    (∀ x : List UInt8, Q_dom (.inl (.inl ⟨_, pow8_isSome (S := S) MPa⟩)) x) →
    S.N_id ≤ 2 ^ 32 →
    Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) →
    Fits w (w * (nIO + 2 ^ 20)) →
    (∀ kq, Q_dom (.inl (.inr (.inr E2EKeyIndTag.keyInd))) kq) →
    FinishStartCert S ℓ w (2 ^ 17) Pt MPa hWin qc17 Q_dom b nIO qStart qTot Bf →
    TopFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Btop →
    PrepFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Bprep →
    InlFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Binl →
    TrackFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Btrk →
    FinFuel S ℓ MP qep w n hWin b qStart qs qc17 Q_dom (KindGsInv S ℓ) Bfin →
    TrArmKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BTr →
    ChArmKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BCh →
    RecvTailKCOK S ℓ Pt MPa w hWin (2 ^ 17) qc17 Q_dom BRt →
    max (max (Bki + (102 * (nIO + 1) + 0)) (0 + (Bp + (1320030000 + (1320030000 + (6 + Bf)))) + 0)) (asmB Btop Bprep Binl Btrk Bfin (BTr ℓ qInst (stepQepC qInst qep))
      (BCh ℓ qInst (stepQepC qInst qep)) (BRt ℓ qInst (stepQepC qInst qep) nIO) + 0) ≤
      rc.step.xMax →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa qInst qTot twoOps qcs qc17 rc Bki Bp hS hW hℓ hQd hNid hFop hFio
    hQdK hFS hTop hPrep hInl hTrk hFin hTrA hChA hRtA hB
  have hQ1 := spec17_fitsMinQ1 S ℓ qep w n b qStart qs hW
  have hqF : Fits w (min b.q_on b.q_total) := fits_mono hQ1 (Nat.le_succ _)
  have hK : Fits w (onlineClampedBudget b).q_total := hqF
  have hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨hH, hk, hFq⟩ := stepFuelNumH S ℓ qep w n b qStart qs hWin hℓ hPtW hW
  exact kindStepFuel_spec17_closed S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS
    (spec17_fitsQTot hW) (spec17_fitsMinOnline _ hW) (spec17_fitsMinOnline _ hW)
    (spec17_hQV S ℓ MP qep w n hWin b qStart qs twoOps qcs hW)
    (hKI_spec17' S ℓ MP qep w n hWin b qStart qs hQd hℓ hK hKi hNid hS.2.1 hS.2.2.1 hFop)
    (fun kq h => ⟨xq17_keyInd_hXQ S ℓ w Pt MPa hWin qep n kq h, hQdK _⟩)
    (hPS_of_fits_exact hS hqF hFio hPtW) hFS
    (fun ρ => ⟨xq17_keyInd_hXQ1 S ℓ w Pt MPa hWin hS ρ, hQdK _⟩)
    (fun ρ => ⟨xq17_keyInd_hXQ2 S ℓ w Pt MPa hWin hS ρ, hQdK _⟩)
    (kindStepShp_of_hW S ℓ MP qep w n hWin b qStart qs hW)
    (kindStepSem_of_hW S ℓ MP qep w n hWin b qStart qs hW)
    hTop hPrep hInl hTrk hFin hTrA hChA hRtA hH
    (recvTailCtPre_holds S ℓ MP qep w n b qStart qs (KindGsInv S ℓ)) hk hFq
    (fun kq h => ⟨xq17_keyInd_hXQro S ℓ w Pt MPa hWin qep n kq h, hQdK _⟩)
    (ansVF_spec17 S ℓ w Pt MP hWin) hB (bro_le_nIO _)

end OfHW

end S_StepFuelOfHW

/-! ### FitsInitFin -/

/-- **H4a (`KindFitsInit`) at Spec17**: unconditional `compFitsW` on `Rk.init` at
`qcs := compKindQueryCodecSpec17`. -/
theorem kindFitsInit_spec17 {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    KindFitsInit S ℓ MP qep w n hWin b qStart qs
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) := by
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  dsimp only [KindFitsInit]
  obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ (mpArgsOfBundle MP) qep w
    hWin b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)
  rw [sEnc_eq_aEnc ℓ Pt,
    show qcs.A = compKindAnsPred S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (2 ^ 17) from rfl, hI]
  exact (initKind_kindOK S ℓ w (sessionIOBound ℓ qep n) (mpArgsOfBundle MP) hWin b qStart
    (kindQTot b qStart qs) qcs.qc (fun _ _ => True)).sok.fits (.cons () .nil) trivial
    ⟨trivial, trivial⟩

/-- Inductive wrapper around `compFitsW` so `whnf` stops at the head without unfolding `compFitsW`
on `Rk.finish`. -/
private structure CompFitsWBox {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O I Γ t) (ρ : Env Γ) : Prop where
  run : compFitsW w enc A c ρ

private theorem unbox7 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {σ : Ty S₀} (c : Comp O I [σ, .bool] .bool)
    (P₁ : ℕ → Prop) (P₂ : ℕ → RAMSnapshot numRegs → σ.denote → Prop)
    (P₃ : ℕ → σ.denote → Prop)
    (h : ∀ ρ, CompFitsWBox w enc A c ρ) :
    ∀ m snap s bOut, P₁ m → P₂ m snap s → P₃ m s →
      compFitsW w enc A c (.cons s (.cons bOut .nil)) :=
  fun _ _ s bOut _ _ _ => (h (.cons s (.cons bOut .nil))).run

private theorem withCodecSat_pureKindRedOf_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A (lowerKindC S ℓ MP w hw R_orig.finish) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (withCodecSat w (pureKindRedOf S ℓ Pt MP w hw R_orig)).finish ρ :=
  h

private theorem redsHalted_kindRed_finish_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart qDR qInst : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (h : ∀ ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool],
      CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
        (lowerKindC S ℓ MP w hw
          (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
            (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (onlineClampedBudget b) qStart
            (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ) :
    ∀ ρ, CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw
        (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
          b qStart qDR qInst).kindRed.finish) ρ :=
  h

private theorem lowerKindC_finishKindClampedE_fitsBox {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (b : QueryBudget) (qStart : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    (hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))
    (ρ : Env [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) :
    CompFitsWBox w (@sEnc (atomicSig ℓ Pt) _) A
      (lowerKindC S ℓ MP w hw
        (.ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P)
          (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (onlineClampedBudget b) qStart
          (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1))) ρ := by
  refine ⟨?_⟩
  have h0 := finishKindClampedE_noOps (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C)
    (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) S (onlineClampedBudget b) qStart
  have hpure : ExprOps IsPureE2EOp
      (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart
        (Γ := [.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) :=
    ExprOps.mono (fun _ hf => hf.elim) _ h0
  rw [lowerKindC_ret, lowerKindE_pure _ _ _ _ _ _ hpure]
  exact (exprFitsW_pureifyExpr _ hpure _).2
    (finishKindClampedE_fits S (onlineClampedBudget b) qStart w _ hKi ρ)

/-- **H4b (`KindFitsFin`)**: `compFitsW` on `Rk.finish`, generic in `twoOps` and `qcs`, from the
outer `RAMWidthOK` hypothesis. -/
theorem kindFitsFin {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    KindFitsFin S ℓ MP qep w n hWin b qStart qs twoOps qcs :=
  let hQ1 := spec17_fitsMinQ1 S ℓ qep w n b qStart qs hW
  let hK : Fits w (onlineClampedBudget b).q_total := fits_mono hQ1 (Nat.le_succ _)
  let hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  @unbox7 (atomicSig ℓ Pt) (atomicPureOps ℓ Pt) _ _
    (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    w (@sEnc (atomicSig ℓ Pt) _) qcs.A
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).finish
    (fun m => m ≤ kindQTot b qStart qs)
    (kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs)
    (kindReach S ℓ MP qep w n hWin b qStart qs)
    (withCodecSat_pureKindRedOf_finish_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin)
      (redsHalted (Pt := Pt) S ℓ (mpArgsOfBundle MP).P (mpArgsOfBundle MP).sp.C
        (mpArgsOfBundle MP).sp.K qep (mpArgsOfBundle MP).sp.decT (mpArgsOfBundle MP).sp.encT
        b qStart (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).kindRed
      qcs.A
      (redsHalted_kindRed_finish_fitsBox S ℓ (mpArgsOfBundle MP) qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) qcs.A
        (lowerKindC_finishKindClampedE_fitsBox S ℓ (mpArgsOfBundle MP) w (hwPos hWin) b qStart
          qcs.A hKi)))

section S_FitsStepSpec17

section FitsStep

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

/-- **H3 (`KindFitsStep`) at Spec17**: handle `compFitsW` at `twoOps := compTwoOpsInst` and
`qcs := compKindQueryCodecSpec17` from `SetupFits32 S`, the P6 outer `RAMWidthOK` hypothesis, and
`ℓ < 10 ^ 6`. -/
theorem kindFitsStep_spec17_true [SampleableType Pt] :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindFitsStep S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  let qTot := kindQTot b qStart qs
  let qInst := Finset.sup (Finset.range qStart) qs
  let qc17 := compKindQueryCode17 S ℓ Pt MPa w (hwPos hWin) (hwFour hWin)
  have hℓ' : ℓ ≤ 999999 := by norm_num at hℓ; omega
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hk'⟩ := hPtW
    intro p; rw [hk' p]; omega
  have hQ1 := spec17_fitsMinQ1 S ℓ qep w n b qStart qs hW
  have hqF : Fits w (min b.q_on b.q_total) := fits_mono hQ1 (Nat.le_succ _)
  have hK : Fits w (onlineClampedBudget b).q_total := hqF
  have hKi : Fits w (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) :=
    fits_mono hK (le_trans (min_le_right _ _) (min_le_left _ _))
  obtain ⟨hH, hk, hFq⟩ := stepFuelNumH S ℓ qep w n b qStart qs hWin hℓ hPtW hW
  have hN4 := spec17_fitsNIO S ℓ qep w n hWin b qStart qs hW
  have hFio : Fits w (w * (nIO + 2 ^ 20)) := fits_mono hN4 (Nat.le_mul_of_pos_left _ (by norm_num))
  have hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by
    refine fits_mono hN4 ?_
    have h1 : 16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5) ≤ 4 * (nIO + 2 ^ 20) := by omega
    calc 16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)
        = w * (16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by ring
      _ ≤ w * (4 * (nIO + 2 ^ 20)) := Nat.mul_le_mul_left _ h1
      _ = 4 * (w * (nIO + 2 ^ 20)) := by ring
  have hFS := finishStartCert_spec17_true S ℓ w Pt MPa hWin b nIO qStart qTot hS hk hQ1 hFio hℓ hPt
  have hDR := haltedStepCertG_of_parts S ℓ MP qep w n hWin b qStart qs qc17 (fun _ _ => True)
    (KindGsInv S ℓ)
    (kindStepShp_of_hW S ℓ MP qep w n hWin b qStart qs hW)
    (kindStepSem_of_hW S ℓ MP qep w n hWin b qStart qs hW)
    (topFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (prepFuel S ℓ MP qep w n hWin b qStart qs _ _ _ hS)
    (inlFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trackFuel S ℓ MP qep w n hWin b qStart qs _ _ _ negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MPa hWin))
    (finFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trArmKCOK_17_cap17 S ℓ Pt MPa w hWin hℓ hPt)
    (chArmKCOK17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' (by norm_num) hPt)
    (recvTailKCOK_xq17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' le_rfl hPt)
    hH (fun _ h => h)
    (recvTailCtPre_holds S ℓ MP qep w n b qStart qs (KindGsInv S ℓ)) hk hFq hH.2.2.2
  have hMain := handle_kcok_main qep b qStart qInst nIO qTot (KindGsInv S ℓ) hS
    (spec17_fitsQTot hW) (spec17_fitsMinOnline _ hW) (spec17_fitsMinOnline _ hW)
    (hKI_spec17' S ℓ MP qep w n hWin b qStart qs (fun _ => trivial) hℓ hK hKi hS.1 hS.2.1 hS.2.2.1 hFop)
    (fun kq h => ⟨xq17_keyInd_hXQ S ℓ w Pt MPa hWin qep n kq h, trivial⟩)
    (hPS_of_fits_exact hS hqF hFio hPtW) hFS
    (fun ρ => ⟨xq17_keyInd_hXQ1 S ℓ w Pt MPa hWin hS ρ, trivial⟩)
    (fun ρ => ⟨xq17_keyInd_hXQ2 S ℓ w Pt MPa hWin hS ρ, trivial⟩)
    hDR (ansVF_spec17 S ℓ w Pt MP hWin)
  dsimp only [KindFitsStep]
  intro m t snap s ht hm hI hR
  rw [show qcs.A = compKindAnsPred S ℓ Pt MPa w (hwPos hWin) (2 ^ 17) from rfl,
    haltedPureKindRedSat_handle_eq]
  exact hMain.sok.fits _ ⟨m, hm, hR, t, ht, rfl⟩
    (kindStep_envFitsW_of_ramWidthOK S ℓ MP qep w n hWin b qStart qs twoOps qcs hW t ht hI)

end FitsStep

end S_FitsStepSpec17

section S_StepFuelOfHWTrue

section OfHWTrue

/-- FS-arm numeric closer at the `kindHandle_startArm_kcok17` query extras
(`1320030000 + 1320030000 + 6`): `fsJoinBulk + Kops + Bq ≤ 285 * (nIO + 1)` has ample slack for
`Kops ≤ 2 ^ 35` and `nIO ≥ 2 ^ 28 + 2 ^ 23`. -/
private theorem fsArm_core (Bf Cprep Cfin Kops Bp h nIO : ℕ) (hPF : Cprep + Cfin ≤ h)
    (hFS : Bf ≤ 27200 * Cfin + (5100000000 + Kops)) (hOps : Kops ≤ 2 ^ 35)
    (hBp : Bp = 27200 * Cprep) (hnIO : 2 ^ 28 + 2 ^ 23 ≤ nIO) :
    0 + (Bp + (1320030000 + (1320030000 + (6 + Bf)))) + 0 ≤ kindXS h nIO := by
  have e28 : (2 : ℕ) ^ 28 + 2 ^ 23 = 276824064 := by norm_num
  have e35 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  rw [e28] at hnIO
  rw [e35] at hOps
  have hL : 51000 * Cprep + 51000 * Cfin ≤ 51000 * h := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 51000 hPF
  unfold kindXS
  omega

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)

/-- **H7 at Spec17, `Q_dom := True`**: `kindStepFuel_spec17_of_hW` with every fuel, both send
    arms (`trArmKCOK_17_cap17`, `chArmKCOK17`), `RecvTailKCOK` and the budget bound discharged
    (`drArm_le_kindXS_xq17` for the assembly arm). The FS certificate comes from P4a's `_of_ok`,
    with the walk `.ok` from `gWalk_fsTree_ok_canon_16000_wqO` at `epMax := 0`; the remaining
    premises are `hS`, `hW` and `hℓ`. -/
theorem kindStepFuel_spec17_true :
    let nIO := sessionIOBound ℓ qep n
    let MPa := mpArgsOfBundle MP
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n MPa hWin hLaw hPtW
    SetupFits32 S →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO →
    ℓ < 10 ^ 6 →
    KindStepFuel S ℓ MP qep w n hWin b qStart qs twoOps qcs := by
  intro nIO MPa twoOps qcs hS hW hℓ
  let qTot := kindQTot b qStart qs
  let qInst := Finset.sup (Finset.range qStart) qs
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  have hℓ' : ℓ ≤ 999999 := by norm_num at hℓ; omega
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := by
    obtain ⟨k, hk, hk'⟩ := hPtW
    intro p; rw [hk' p]; omega
  obtain ⟨_, hk, _⟩ := stepFuelNumH S ℓ qep w n b qStart qs hWin hℓ hPtW hW
  have hQ1 := spec17_fitsMinQ1 S ℓ qep w n b qStart qs hW
  have hN4 := spec17_fitsNIO S ℓ qep w n hWin b qStart qs hW
  have hFio : Fits w (w * (nIO + 2 ^ 20)) := fits_mono hN4 (Nat.le_mul_of_pos_left _ (by norm_num))
  have hFop : Fits w (16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by
    refine fits_mono hN4 ?_
    have h1 : 16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5) ≤ 4 * (nIO + 2 ^ 20) := by omega
    calc 16 * w * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)
        = w * (16 * ((2 ^ 14 + 31) / 32 + (nIO + 31) / 32 + 5)) := by ring
      _ ≤ w * (4 * (nIO + 2 ^ 20)) := Nat.mul_le_mul_left _ h1
      _ = 4 * (w * (nIO + 2 ^ 20)) := by ring
  let Bki := (onlineClampedBudget b).q_total * (pow8B' w 14563 + 900000) +
    (pow8B' w (nIO / 9 + 1) + 840000) +
    9600 * min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
  let Bp := 27200 * (prepStartSpkClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := MPa.P) (C := MPa.sp.C)
    (K := MPa.sp.K) (decT := MPa.sp.decT) (encT := MPa.sp.encT) (onlineClampedBudget b) qStart
    (Γ := psCtx S ℓ Pt) (.fst (.fst (.var .zero))) (.snd (.var .zero))).cost
  let Bf := 27200 * finishStartSpkHaltedClampedCostAct S (onlineClampedBudget b) qStart + 6000000000
  have hKi : Bki + (102 * (nIO + 1) + 0) ≤ rc.step.xMax :=
    kiArm_le_kindXS (by have := hWin.1; omega) (le_trans (min_le_right _ _) (min_le_left _ _))
      le_rfl (two_pow_28_le_sessionIOBound ℓ qep n)
      (redsHalted_kindRed_handle_cost_ge_ki S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b
        qStart (∑ i ∈ Finset.range qStart, qs i) qInst)
  have hFSa : 0 + (Bp + (1320030000 + (1320030000 + (6 + Bf)))) + 0 ≤ rc.step.xMax :=
    fsArm_core Bf _ _ 900000000 Bp _ _
      (redsHalted_kindRed_handle_cost_ge_prepFin S ℓ MPa.P MPa.sp.C MPa.sp.K qep MPa.sp.decT
        MPa.sp.encT b qStart (∑ i ∈ Finset.range qStart, qs i) qInst (Γ₀ := (psCtx S ℓ Pt).tail))
      (by dsimp only [Bf]; omega) (by norm_num) rfl (two_pow_28_le_sessionIOBound ℓ qep n)
  have hFS := finishStartCert_spec17_true S ℓ w Pt MPa hWin b nIO qStart qTot hS hk hQ1 hFio hℓ hPt
  have hAsm : asmB 0 (prepB b nIO) 0 (2 * negInitBudget17 + trackK) 0
      (sendArmHandleBudget ℓ qInst (stepQepC qInst qep))
      (sendArmHandleBudget ℓ qInst (stepQepC qInst qep)) (recvTailBudget (dlArmBudget17 w ℓ)
        ijArmBudget17 crArmBudget17 ℓ qInst (stepQepC qInst qep) nIO) + 0 ≤ rc.step.xMax :=
    (Nat.add_zero _).le.trans (drArm_le_kindXS_xq17 S ℓ MP qep w n b qStart qs
      (by have := hWin.1; omega) hℓ' le_rfl le_rfl)
  exact kindStepFuel_spec17_of_hW_cert S ℓ MP qep w n hWin b qStart qs hLaw hPtW hS hW hℓ
    (fun _ => trivial) hS.1 hFop hFio (fun _ => trivial) hFS
    (topFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (prepFuel S ℓ MP qep w n hWin b qStart qs _ _ _ hS)
    (inlFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trackFuel S ℓ MP qep w n hWin b qStart qs _ _ _ negInitBudget17
      (spqrQryOK_negInit_xq17_sharp S ℓ w Pt MPa hWin))
    (finFuel S ℓ MP qep w n hWin b qStart qs _ _ _)
    (trArmKCOK_17_cap17 S ℓ Pt MPa w hWin hℓ hPt)
    (chArmKCOK17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' (by norm_num) hPt)
    (recvTailKCOK_xq17 S ℓ Pt MPa w hWin (2 ^ 17) hℓ' le_rfl hPt)
    (max_le (max_le hKi hFSa) hAsm)

end OfHWTrue

end S_StepFuelOfHWTrue

end Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedKindStepFuel
