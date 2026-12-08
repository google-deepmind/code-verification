/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import HaltedTargetAdvPerInstanceBounded appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase -- proof-setup: allow-public-import hndlKindWrapTransducer appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, deqOnAnsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compTwoOpsInst appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes -- proof-setup: allow-public-import hndlKindRes17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import KindP6Obligations appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import compKindQueryCodecSpec17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapChain
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapObs
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# HNDL Stage-2 Kind Transducer Kernel Coupling & Bundle (`HndlKindWrap`)

Combines `HndlKindWrapChain.hndlKindWrap_chain` and `HndlKindWrapObs.hndlKindWrap_eval_and_obs`
with the §4 kernel coupling (`eqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` between `R_wrap.evalKernel`
and `hndlWrapKindRed (reSampR ... Re.kindRed) B_A`), exporting `hndlKindWrapTransducer_bundle`
ready for `HndlKindRam`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMMacros RAMProgram RAMSnapshot OracleRAMTransducer
  AllGameQueriesFit RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum evalRAMPhase runRAMHandleLoop
  ramTime restrictAnsAt eqOnAnsAt decodeOrDefault stepFuel)
open _root_.ReductionDsl (Env e2eKeyIndTargetIface smQenc)
open _root_.SignalPqxdh (Setup QueryBudget Primitives KeyIndQuery KeyIndResponse KeyIndAdversary
  CryptoWellFormedPrimitivesδ keyIndSpec QueryBounded)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget SpqrOutBounded SetupFits32)
open _root_.CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhKindCounts keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget simMPrimAdv sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame modelWireMin modelRAMTime
  modelRAMTimeByKind kindWire)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound hndlKeyIndAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (hndlKeyIndAnsBudget_eq_classic_of_ne
  HndlKindChainWithin HndlKindObsChain evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery
  hndlWrapKindImpl hndlWrapKindRed deqOnAnsAt_hndlWrapKindRed_reSampR
  hndlWrapKindRed_redsHalted_queryBounded hndlWrapKindRed_redsHalted_allQueriesFit)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapChain (hndlKindWrap_chain)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapObs (hndlKindWrap_eval_and_obs)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase (hndlKindWrapBaseTransducer
  hndlKindWrapTransducer compKindExactBuf_noRevDh_imp_ne rBase_noRevDh_canon
  support_restrictAnsAt_eq_of_noBadQuery eval_lowerKindC_sim wireEval_compKindIso_eq_eval
  reSampC_haltedStepLocalSmGenC_eval_of_ge_loc reSampC_kindHandleHalted_eval_sm_loc
  mem_supportWhere_evalRAMPhase_of_simMPrim evalRAMPhase_post_of_haltsStepAt
  mem_gsupp_of_answersIn_loc isRight_bound_of_bhTargetAdvPerInstanceBounded_loc)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (proj8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (unproj8 proj8_unproj8)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval wireSpec numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (compTwoOpsInst haltedKindWideBaseTransducer ramPhaseHaltsStepAt_with_memOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  e2eTargetGameCodecSat e2eTargetGameCodecSat_qenc_inr_eq_of_le e2eTargetGameCodecSat_qenc_inr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes (hndlKindRes17 hndlKindRes17_Reach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC
  haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC_ret lowerKindE_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindIso hwPos)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (finishKindClampedE)
open Computational.Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

set_option maxHeartbeats 1200000 in
/-- **Master HNDL Stage-2 Transducer Bundle (`hndlKindWrapTransducer_bundle`):**
proves `R_wrap.r ≤ 256`, `relocTransducer1BitsTight R_wrap ≤ 341_000_000`, phase-length sum
`≤ 600_300`, `S_R`, `T_R_wrap`, `c_R_exec`, `W_R_exec` satisfying the EXACT same slack bound
`2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min`
as `haltedKindWideTransducer_bundle`, `HndlKindChainWithin`, `HndlKindObsChain`, AND exact
`eqOnAnsAt (hndlKeyIndAnsBudget S bK)` coupling of `R_wrap.evalKernel` to
`hndlWrapKindRed (reSampR ... Re.kindRed) B_A` (plus `deqOnAnsAt` to `hndlWrapKindRed Re.kindRed B_A`,
`QueryBounded` at `b_ki`, and `AllGameQueriesFit n_h`). -/
theorem hndlKindWrapTransducer_bundle {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P)
    (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hObl : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations.KindP6Obligations
      S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w (hndlCliWireBound S b qStart n) hWin
      b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w (hndlCliWireBound S b qStart n)
        (mpArgsOfBundle ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩) hWin hLaw hPtWidth)) :
    let n_h := hndlCliWireBound S b qStart n
    let nIO := sessionIOBound ℓ qep n_h
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let res := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
    ∃ (S_R T_R_wrap c_R_exec W_R_exec : ℕ),
      R_wrap.r ≤ 256 ∧
      relocTransducer1BitsTight R_wrap ≤ 341000000 ∧
      R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length ≤ 600300 ∧
      S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
      c_R_exec ≤ c_min ∧
      2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart w nIO qTot (cnt 0) (cnt 1)
        S_R T_R_wrap c_R_exec W_R_exec R_wrap ∧
      HndlKindObsChain S ℓ MP b b_ki qStart w nIO qTot (cnt 0) (cnt 1) R_wrap ∧
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.HaltedTargetAdvPerInstanceBounded B_A b qStart qs →
        AllGameQueriesFit nIO B_A →
        Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit S ℓ n_h B_A →
        ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool,
          QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki ∧
          AllGameQueriesFit n_h oa_resamp ∧
          eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) oa_resamp
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (R_wrap.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) ∧
          deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
            (hndlWrapKindRed Re.kindRed B_A) oa_resamp := by
  intro n_h nIO qDR qInst qTot cnt c_min MP b_ki Re res R_wrap
  obtain ⟨hrWrap, hRelocWrap, hLenWrap, hBudWrap, hChainWrap⟩ :=
    hndlKindWrap_chain S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr _hSess
      b qStart qs w n hWin hnMin hW hObl
  obtain ⟨hObsWrap, hInitOK, hStepOK_canon, hFinOK, hAnsObs, hEvalInitWrap, hEvalFinWrap,
      hEvalHandleNoRevWrap, hEvalHandleRevWrap⟩ :=
    hndlKindWrap_eval_and_obs S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh hP hSpqr _hSess
      b qStart qs w n hWin hnMin hW hObl
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let T_R_wrap := ramTime c_min qTot nIO + qTot * (nIO + 1)
  let c_R_exec := c_min
  let W_R_exec := 21800 * c_min + 32 * (qTot * (nIO + 1))
  refine ⟨S_R, T_R_wrap, c_R_exec, W_R_exec, hrWrap, hRelocWrap, hLenWrap, le_rfl, le_rfl,
    hBudWrap, hChainWrap, hObsWrap, ?_⟩
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le hPtWidth).2.2
  let hw0 : 0 < w := hwPos hWin
  let MP_args := mpArgsOfBundle MP
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n_h MP_args hWin hLaw hPtWidth
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n_h hWin b qStart qs
    (compTwoOpsInst ℓ Pt w hWin) qcs res
  let R_wrapBase := hndlKindWrapBaseTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
  let eW := compKindIso S ℓ Pt MP_args w hw0
  let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
    simMPrimAdv ℓ Pt MP (keyIndSpec S)
  have hLawW : LawfulBitCodec W_chal.Domain :=
    lawfulBitCodec_sum (Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful.lawful_mPrimG_domain (ℓ := ℓ) (Pt := Pt) hLaw)
      (lawful_keyIndQuery S)
  have hSuppLiftProb : ∀ {α : Type} (pc : ProbComp α) (a : α),
      a ∈ support (liftM pc : OracleComp (unifSpec + keyIndSpec S) α) → a ∈ support pc := by
    intro α pc
    induction pc using OracleComp.inductionOn with
    | pure x => intro a ha; simpa using ha
    | query_bind u mx ih =>
        intro a ha
        change a ∈ support ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α)) at ha
        simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and] at ha ⊢
        rcases ha with ⟨v, hv⟩
        exact ⟨v, ih v a hv⟩
  have hShortMPrim : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a := by
    intro mq a ha
    have hFitM := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
    rcases mq with p | p
    · exact hFitM (.inl p) a (hSuppLiftProb _ a (by simpa [simMPrimAdv] using ha))
    · exact hFitM (.inr p) a (hSuppLiftProb _ a (by simpa [simMPrimAdv] using ha))
  have hKiLe20 : ∀ kq : KeyIndQuery S, keyIndAnsBudget S kq ≤ 2 ^ 20 := fun kq => by
    unfold keyIndAnsBudget; omega
  have hKiEqHndl : ∀ kq : KeyIndQuery S, kq ≠ .revealDhSecrets →
      keyIndAnsBudget S kq = hndlKeyIndAnsBudget S b_ki kq := fun kq hne =>
    (hndlKeyIndAnsBudget_eq_classic_of_ne S b_ki hne).symm
  obtain ⟨hHInit, hHStep, hHFin⟩ := res.phases_halt
  obtain ⟨hRinit, hRstep⟩ := res.reach_ok
  obtain ⟨hCanInit0, hCanStepNoRev, hCanFin0⟩ :=
    rBase_noRevDh_canon S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hW res
  intro B_A hBh hFitIO hFitKi
  let fSamp := atomicSampFn ℓ Pt w hw0
  let R_rs := reSampR (I := e2eKeyIndTargetIface S ℓ Pt)
    fSamp Re.kindRed
  let oa_resamp := hndlWrapKindRed R_rs B_A
  have hDeqRe : deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (hndlWrapKindRed Re.kindRed B_A) oa_resamp :=
    (deqOnAnsAt_hndlWrapKindRed_reSampR fSamp (atomicSampFn_deq ℓ Pt w hw0)
      Re.kindRed B_A (hndlKeyIndAnsBudget S b_ki)).symm
  have hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki :=
    (Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase.hndlWrapKindRed_reSampR_queryBounded_iff
      fSamp (atomicSampFn_deq ℓ Pt w hw0) Re.kindRed B_A b_ki).mpr
      (hndlWrapKindRed_redsHalted_queryBounded S ℓ P C K qep decT encT
        hP.toWellFormedPrimitivesδ b qStart qs B_A hBh)
  have hFit_res : AllGameQueriesFit n_h oa_resamp :=
    (Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase.hndlWrapKindRed_reSampR_allQueriesFit_iff
      fSamp (atomicSampFn_deq ℓ Pt w hw0) Re.kindRed B_A n_h).mpr
      (hndlWrapKindRed_redsHalted_allQueriesFit S ℓ P C K qep decT encT
        hP.toWellFormedPrimitivesδ b qStart qs
        (by
          unfold _root_.SignalPqxdh.Security.Abstract.ramWireMin
          unfold modelWireMin at hnMin
          dsimp only [n_h, hndlCliWireBound]
          omega)
        hS B_A hBh hFitKi)
  refine ⟨oa_resamp, hQB_res, hFit_res, ?_, hDeqRe⟩
  -- Cast `Coup` across `castAnsImpl` (`specAnsAt keyIndAnsBudget` → `specAnsAt hndlKeyIndAnsBudget`)
  let spec1 := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) (keyIndAnsBudget S)
  let spec2 := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
  let castKi : QueryImpl spec1 (OracleComp spec2)
    | .inl u => query (spec := spec2) (.inl u)
    | .inr kq =>
        if h : kq = .revealDhSecrets then
          pure ⟨KeyIndResponse.noneResp,
            Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase.shortAnsAt_keyInd_noneResp S kq⟩
        else
          query (spec := spec2) (.inr kq) >>= fun x =>
            pure (⟨x.1, by have hEq := hKiEqHndl kq h; unfold ShortAnsAt at *; rw [hEq]; exact x.2⟩ :
              { a // ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) kq a })
  have hSuppCast : ∀ {γ : Type} (c : OracleComp spec1 γ) (x : γ),
      x ∈ support (simulateQ castKi c) → x ∈ support c := by
    intro γ c
    induction c using OracleComp.inductionOn with
    | pure a => intro x hx; simpa using hx
    | query_bind t mx ih =>
        intro x hx
        simp only [simulateQ_query_bind, mem_support_bind_iff] at hx ⊢
        rcases hx with ⟨a, _, hx⟩
        exact ⟨a, by rw [support_query]; trivial, ih a x hx⟩
  have hCastRestrict : ∀ {γ : Type} (c : OracleComp (unifSpec + keyIndSpec S) γ),
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) c).IsQueryBoundP
        (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 →
      simulateQ castKi (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) c) =
        simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)) c := by
    intro γ c
    induction c using OracleComp.inductionOn with
    | pure a => intro _; simp
    | query_bind t mx ih =>
        intro hNB
        rcases t with u | kq
        · have hL : ∀ ans : KeyIndQuery S → ℕ,
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ans)
                (liftM ((unifSpec + keyIndSpec S).query (.inl u)) >>= mx) =
              (liftM ((unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans).query (.inl u)) :
                  OracleComp _ _) >>=
                fun v => simulateQ (restrictAnsAt (spec := keyIndSpec S) ans) (mx v) := fun ans => by
            rw [simulateQ_query_bind]; rfl
          rw [hL (keyIndAnsBudget S), hL (hndlKeyIndAnsBudget S b_ki)]
          rw [hL (keyIndAnsBudget S)] at hNB
          rw [simulateQ_query_bind]
          change (liftM (spec2.query (.inl u)) : OracleComp spec2 _) >>= _ = _
          refine bind_congr fun v => ih v ?_
          have hq := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
          simpa [HndlKindBase.badSumPred] using hq.2 v
        · have hR : ∀ ans : KeyIndQuery S → ℕ,
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ans)
                (liftM ((unifSpec + keyIndSpec S).query (.inr kq)) >>= mx) =
              (liftM ((unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ans).query (.inr kq)) :
                  OracleComp _ _) >>=
                fun a => simulateQ (restrictAnsAt (spec := keyIndSpec S) ans) (mx a.1) := fun ans => by
            rw [simulateQ_query_bind]; simp [restrictAnsAt, bind_map_left]
          rw [hR (keyIndAnsBudget S), hR (hndlKeyIndAnsBudget S b_ki)]
          rw [hR (keyIndAnsBudget S)] at hNB
          have hq1 := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
          have hNotRev : kq ≠ .revealDhSecrets := by
            rcases hq1.1 with hF | hPos
            · intro hb; exact hF (by simp [HndlKindBase.badSumPred, hb])
            · omega
          rw [simulateQ_query_bind]
          change (castKi (.inr kq)) >>=
            (fun u => simulateQ castKi (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)) (mx u.1))) = _
          dsimp only [castKi]
          simp only [hNotRev, ↓reduceDIte, bind_assoc, pure_bind]
          refine bind_congr fun a => ih a.1 ?_
          have ha1 : ShortAnsAt (keyIndSpec S) (keyIndAnsBudget S) kq a.1 := by
            have hEq := hKiEqHndl kq hNotRev; unfold ShortAnsAt at *; rw [hEq]; exact a.2
          simpa [HndlKindBase.badSumPred, hNotRev] using hq1.2 ⟨a.1, ha1⟩
  have hCoupLift : ∀ {α β : Type} {R : α → β → Prop}
      {m₁ : OracleComp spec1 α} {m₂ : OracleComp spec1 β},
      Coup R (OptionT.lift m₁) (OptionT.lift m₂) →
      Coup R (OptionT.lift (simulateQ castKi m₁)) (OptionT.lift (simulateQ castKi m₂)) := by
    intro α β R m₁ m₂ ⟨J, hJ1, hJ2, hJR⟩
    refine ⟨OptionT.mk (simulateQ castKi J.run), ?_, ?_, ?_⟩
    · apply OptionT.ext
      have h1 := congrArg OptionT.run hJ1
      simp only [OptionT.run_map, OptionT.run_lift] at h1 ⊢
      rw [map_eq_bind_pure_comp] at h1 ⊢
      have h1' := congrArg (simulateQ castKi) h1
      simpa only [OptionT.run_mk, simulateQ_bind, simulateQ_pure, Function.comp_def] using h1'
    · apply OptionT.ext
      have h2 := congrArg OptionT.run hJ2
      simp only [OptionT.run_map, OptionT.run_lift] at h2 ⊢
      rw [map_eq_bind_pure_comp] at h2 ⊢
      have h2' := congrArg (simulateQ castKi) h2
      simpa only [OptionT.run_mk, simulateQ_bind, simulateQ_pure, Function.comp_def] using h2'
    · intro p hp
      exact hJR p (hSuppCast J.run (some p) hp)
  have hCoupNoBad : ∀ {α β : Type} {R : α → β → Prop}
      {m₁ : OracleComp spec1 α} {m₂ : OracleComp spec1 β},
      Coup R (OptionT.lift m₁) (OptionT.lift m₂) →
      m₁.IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 →
      m₂.IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 := by
    intro α β R m₁ m₂ ⟨J, hJ1, hJ2, _⟩ hNB1
    have h1 := congrArg OptionT.run hJ1
    have h2 := congrArg OptionT.run hJ2
    simp only [OptionT.run_map, OptionT.run_lift] at h1 h2
    have hBindPureIff : ∀ {γ δ : Type} (f : γ → δ) (oa : OracleComp spec1 γ),
        (oa >>= fun x => pure (f x)).IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 ↔
        oa.IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 := fun f oa => by
      induction oa using OracleComp.inductionOn with
      | pure a => simp
      | query_bind t mx ih =>
          simp only [bind_assoc, isQueryBoundP_query_bind_iff]
          have hSub0 : (if HndlKindBase.badSumPred (· = .revealDhSecrets) t then (0 : ℕ) - 1 else 0) = 0 := by
            split <;> rfl
          rw [hSub0]
          exact and_congr_right fun _ => forall_congr' fun a => ih a
    rw [map_eq_bind_pure_comp] at h1 h2
    have hJ_nb : J.run.IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 := by
      rw [← hBindPureIff (Option.map Prod.fst) J.run]
      change (J.run >>= pure ∘ Option.map Prod.fst).IsQueryBoundP _ 0
      rw [h1, hBindPureIff]
      exact hNB1
    rw [← hBindPureIff some m₂, ← h2]
    change (J.run >>= fun x => pure (Option.map Prod.snd x)).IsQueryBoundP _ 0
    rw [hBindPureIff]
    exact hJ_nb
  have hCoupMapL : ∀ {α α' β : Type} {R : α → β → Prop} {R' : α' → β → Prop}
      (f : α → α') {m₁ : OracleComp spec2 α} {m₂ : OracleComp spec2 β},
      Coup R (OptionT.lift m₁) (OptionT.lift m₂) →
      (∀ a b, R a b → a ∈ support m₁ → b ∈ support m₂ → R' (f a) b) →
      Coup R' (OptionT.lift (f <$> m₁)) (OptionT.lift m₂) := by
    intro α α' β R R' f m₁ m₂ ⟨J, hJ1, hJ2, hJR⟩ hImp
    refine ⟨(fun q => (f q.1, q.2)) <$> J, ?_, ?_, ?_⟩
    · apply OptionT.ext
      have h1 := congrArg OptionT.run hJ1
      simp only [OptionT.run_map, OptionT.run_lift] at h1 ⊢
      rw [Functor.map_map]
      have hEq1 : (fun a => Option.map Prod.fst (Option.map (fun q : α × β => (f q.1, q.2)) a)) =
          (fun a => Option.map f (Option.map Prod.fst a)) := by
        funext o; cases o <;> rfl
      rw [hEq1, ← Functor.map_map, h1]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Option.map_some]
    · apply OptionT.ext
      have h2 := congrArg OptionT.run hJ2
      simp only [OptionT.run_map, OptionT.run_lift] at h2 ⊢
      rw [Functor.map_map]
      have hEq2 : (fun a => Option.map Prod.snd (Option.map (fun q : α × β => (f q.1, q.2)) a)) =
          Option.map Prod.snd := by
        funext o; cases o <;> rfl
      rw [hEq2, h2]
    · intro p hp
      simp only [OptionT.run_map, support_map, Set.mem_image] at hp
      rcases hp with ⟨o, ho, hEq⟩
      cases o with
      | none => cases hEq
      | some q =>
          injection hEq with hq; subst hq
          have hMem1 : q.1 ∈ support m₁ := by
            have h1 := congrArg OptionT.run hJ1
            simp only [OptionT.run_map, OptionT.run_lift] at h1
            have hin : some q.1 ∈ support (Option.map Prod.fst <$> J.run) := by
              rw [support_map]; exact ⟨some q, ho, rfl⟩
            rw [h1, mem_support_bind_iff] at hin
            rcases hin with ⟨x, hx, hxEq⟩
            simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hxEq
            rwa [hxEq]
          have hMem2 : q.2 ∈ support m₂ := by
            have h2 := congrArg OptionT.run hJ2
            simp only [OptionT.run_map, OptionT.run_lift] at h2
            have hin : some q.2 ∈ support (Option.map Prod.snd <$> J.run) := by
              rw [support_map]; exact ⟨some q, ho, rfl⟩
            rw [h2, mem_support_bind_iff] at hin
            rcases hin with ⟨x, hx, hxEq⟩
            simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hxEq
            rwa [hxEq]
          exact hImp q.1 q.2 (hJR q ho) hMem1 hMem2
  have hCoupEqLiftBool : ∀ {m₁ m₂ : OracleComp spec2 Bool},
      Coup (· = ·) (OptionT.lift m₁) (OptionT.lift m₂) → m₁ = m₂ := by
    intro m₁ m₂ ⟨J, hJ1, hJ2, hJR⟩
    have h1 := congrArg OptionT.run hJ1
    have h2 := congrArg OptionT.run hJ2
    simp only [OptionT.run_map, OptionT.run_lift] at h1 h2
    have hSame : Option.map Prod.fst <$> J.run = Option.map Prod.snd <$> J.run := by
      simp only [map_eq_bind_pure_comp]
      refine bind_congr_of_forall_mem_support _ fun o ho => ?_
      cases o with
      | none => rfl
      | some p => simp [hJR p ho]
    have hSome : (m₁ >>= fun x => pure (some x)) = (m₂ >>= fun x => pure (some x)) :=
      h1.symm.trans (hSame.trans h2)
    have hGet := congrArg (fun c => c >>= fun o : Option Bool => pure (o.getD false)) hSome
    simpa only [bind_assoc, pure_bind, Option.getD_some, bind_pure] using hGet
  -- Helper: `OptionT.lift` distributes over `bind`
  have hLiftBind : ∀ {α β : Type} (m : OracleComp spec2 α) (f : α → OracleComp spec2 β),
      (OptionT.lift m >>= fun a => OptionT.lift (f a)) = OptionT.lift (m >>= f) := by
    intro α β m f
    apply OptionT.ext
    simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Option.elim, bind_assoc, pure_bind]
  -- Helper: `simulateQ (liftImpl impl) oa = OptionT.lift (simulateQ impl oa)`
  have hLiftImpl : ∀ {ι₁ ι₂ : Type} {sp₁ : OracleSpec ι₁} {sp₂ : OracleSpec ι₂} {α : Type}
      (impl : QueryImpl sp₁ (OracleComp sp₂)) (oa : OracleComp sp₁ α),
      simulateQ (liftImpl impl) oa = OptionT.lift (simulateQ impl oa) := by
    intro ι₁ ι₂ sp₁ sp₂ α impl oa
    induction oa using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind t mx ih =>
        apply OptionT.ext
        rw [simulateQ_query_bind, simulateQ_query_bind]
        change (OptionT.lift (impl t) >>= fun a => simulateQ (liftImpl impl) (mx a)).run =
          (OptionT.lift (impl t >>= fun a => simulateQ impl (mx a))).run
        simp only [OptionT.run_bind, OptionT.run_lift, Option.elimM, Option.elim, bind_assoc, pure_bind]
        refine bind_congr fun a => ?_
        have h := congrArg OptionT.run (ih a)
        simpa [OptionT.run_lift] using h
  -- Helpers for transporting `evalRAMPhase` and `wireEval` across `eW`
  have hSimPhase : ∀ (p : RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool),
      simulateQ (implObs ∘ₛ eW.impl)
        (evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP_args w hw0)) w RAMMacros.none p fuel snap bs) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none p fuel snap bs)) := fun p fuel snap bs => by
    rw [QueryImpl.simulateQ_compose,
      ← Computational.Proofs.WordRAM.Session.WireTransport.evalRAMPhase_transport eW]
    simp only [implObs, QueryImpl.simulateQ_compose]
  have hSimWirePhase : ∀ {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt))}
      {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
      (cm : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt)
        (compKindIface S ℓ Pt MP_args w hw0) Γ t) (ρ : Env Γ),
      simulateQ (implObs ∘ₛ eW.impl) (id <$> wireEval cm ρ) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (MP_args.sim (keyIndSpec S)) (cm.eval ρ)) := fun cm ρ => by
    rw [id_map, QueryImpl.simulateQ_compose]
    dsimp only [implObs]
    rw [QueryImpl.simulateQ_compose]
    rw [← QueryImpl.simulateQ_compose (simMPrimAdv ℓ Pt MP (keyIndSpec S)) eW.impl]
    exact congrArg (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)))
      (wireEval_compKindIso_eq_eval S ℓ MP w hw0 cm ρ)
  -- Helper: `withCodecSat` equality on a single `handle` step under `res.Reach (m + 1) s`
  have hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2) :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.nInst_succ_le_two_pow_of_ramWidthOK
      hWin hW
  have hHandleSatEq : ∀ (m : ℕ) (s : Rk.σ.denote) (gq : (BhGA S ℓ).Domain),
      res.Reach (m + 1) s →
      (reSampC fSamp Re.kindRed.handle).eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) =
        (reSampC fSamp Re.kindRed.handle).eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)) := by
    intro m s gq hR
    rcases gq with (kq | cq) | ⟨i, sq⟩
    · rfl
    · rfl
    · by_cases hi : i ≤ 2 ^ (w - 2)
      · rw [e2eTargetGameCodecSat_qenc_inr_eq_of_le S ℓ Pt w hi sq]
      · rw [e2eTargetGameCodecSat_qenc_inr]
        let b0 := onlineClampedBudget b
        let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
        have hR' : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst.kindReach
            S ℓ MP qep w n_h hWin b qStart qs (m + 1) s := by
          rwa [hndlKindRes17_Reach] at hR
        have hLenLe : s.1.2.2.2.1.length ≤ nInst + 1 :=
          le_trans hR'.1.2.1.2.2.2.1.1 (Nat.min_le_left _ _)
        have hi1 : s.1.2.2.2.1.length ≤ min i (2 ^ (w - 2)) := by
          rw [Nat.min_eq_right (Nat.le_of_not_le hi)]; exact hLenLe.trans hwInst
        have hi2 : s.1.2.2.2.1.length ≤ i := hi1.trans (Nat.min_le_left _ _)
        have hSm1 := reSampC_haltedStepLocalSmGenC_eval_of_ge_loc
          (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl fSamp
          b0 qStart qInst qep .v1 (.fst .v0) (.snd .v0)
          (.cons (min i (2 ^ (w - 2)), smQenc sq)
            (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc
              (.inr (min i (2 ^ (w - 2)), sq))) .nil)))
          (by dsimp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v1,
            _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.fst, Env.get]; exact hi1)
        have hSm2 := reSampC_haltedStepLocalSmGenC_eval_of_ge_loc
          (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
          (e2eKeyIndTargetIface S ℓ Pt) rfl fSamp
          b0 qStart qInst qep .v1 (.fst .v0) (.snd .v0)
          (.cons (i, smQenc sq)
            (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)))
          (by dsimp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v1,
            _root_.ReductionDsl.Expr.v0, _root_.ReductionDsl.Expr.fst, Env.get]; exact hi2)
        exact congrArg (fun m => m >>= fun v =>
          pure ((.inr v.1 : (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R.denote), v.2))
          (hSm1.trans hSm2.symm)
  -- Structural induction on `B_A` proving `Coup (· = ·)` between `R_wrapBase` loop and `hndlWrapKindImpl R_rs`
  have hLoopCoup : ∀ (C_adv : OracleComp (unifSpec + BhG S ℓ) Bool) (m : ℕ)
      (snap : RAMSnapshot R_wrapBase.r) (s : Rk.σ.denote),
      m ≤ qTot →
      C_adv.IsQueryBoundP (fun q => q.isRight = true) m →
      AllGameQueriesFit nIO C_adv →
      memOK snap.touched → res.InvN m (proj8 snap) s → res.Reach m s →
      Coup (· = ·)
        (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (do let p ← runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                  (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                  (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut C_adv m snap
                let fout ← evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP
                  R_wrapBase.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1)
                pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1)))))
        (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
          (do let p ← (simulateQ (hndlWrapKindImpl R_rs) C_adv).run s
              R_rs.finish.eval (.cons p.2 (.cons p.1 .nil))))) := by
    intro C_adv
    induction C_adv using OracleComp.inductionOn with
    | pure b_out =>
        intro m snap s hm _ _ hM hI hR
        have hRunPure : runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
            (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
            (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut (pure b_out) m snap =
            pure (b_out, snap) := rfl
        rw [hRunPure]
        simp only [simulateQ_pure, pure_bind]
        obtain ⟨regs_s, hEqFinW⟩ := hEvalFinWrap m snap s b_out hm hI hR hM
        unfold eqOnAnsAt at hEqFinW
        simp only [simulateQ_bind, simulateQ_pure]
        have hMapFin :
            (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP R_wrapBase.tFin
                  snap ((kindWire S ℓ Pt).cAOut.encode b_out))) >>=
              fun fout => pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1)) =
            (fun p : List Bool × RAMSnapshot numRegs => (kindWire S ℓ Pt).cOut.decodeOut p.1) <$>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin
                    (proj8 snap) (BitCodec.encode b_out))) := by
          rw [show (kindWire S ℓ Pt).cAOut.encode b_out = BitCodec.encode b_out from rfl]
          rw [hEqFinW, simulateQ_map]
          simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
          rfl
        rw [hMapFin]
        have hC1 := Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup w RAMMacros.none
          (@sEnc _ _) qcs.A R_base.finishP R_base.tFin (proj8 snap)
          ((kindWire S ℓ Pt).cAOut.encode b_out) Rk.finish (.cons s (.cons b_out .nil)) id
          (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o) (hFinOK m (proj8 snap) s b_out hm hI hR)
          (implObs ∘ₛ eW.impl) hAnsObs
        rw [hLiftImpl, hLiftImpl] at hC1
        have hSimBase : simulateQ (implObs ∘ₛ eW.impl)
            (evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP_args w hw0)) w RAMMacros.none
              R_base.finishP R_base.tFin (proj8 snap) ((kindWire S ℓ Pt).cAOut.encode b_out)) =
            simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin
                  (proj8 snap) (BitCodec.encode b_out))) :=
          hSimPhase R_base.finishP R_base.tFin (proj8 snap) (BitCodec.encode b_out)
        have hSimWire : simulateQ (implObs ∘ₛ eW.impl)
            (id <$> wireEval Rk.finish (.cons s (.cons b_out .nil))) =
            simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
              (R_rs.finish.eval (.cons s (.cons b_out .nil))) := by
          rw [hSimWirePhase]
          obtain ⟨-, -, hF⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP_args qep w hWin b qStart qDR qInst
          rw [hF]
          exact congrArg (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)))
            (eval_lowerKindC_sim S ℓ MP_args w hw0 _ _)
        have hC1' := Eq.mp (congrArg₂ (Coup _) (congrArg OptionT.lift hSimBase)
          (congrArg OptionT.lift hSimWire)) hC1
        have hNB_fin : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin
                (proj8 snap) (BitCodec.encode b_out)))).IsQueryBoundP
            (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
          evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery hLawW MP hKiLe20 hShortMPrim
            (fun _ _ hf => False.elim hf) (hCanFin0 m (proj8 snap) s b_out hm hI hR)
        have hNB_wire : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
            (R_rs.finish.eval (.cons s (.cons b_out .nil)))).IsQueryBoundP
            (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
          hCoupNoBad hC1' hNB_fin
        have hC2 := Eq.mp (congrArg₂ (Coup _)
          (congrArg OptionT.lift (hCastRestrict _ hNB_fin))
          (congrArg OptionT.lift (hCastRestrict _ hNB_wire))) (hCoupLift hC1')
        exact hCoupMapL (fun p : List Bool × RAMSnapshot numRegs => (kindWire S ℓ Pt).cOut.decodeOut p.1)
          hC2 (fun _ _ hRel _ _ => hRel)
    | query_bind t mx ih =>
        intro m snap s hm hQb hFit hM hI hR
        rcases t with u | gq
        · have hRunInl : runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
              (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut
              (liftM ((unifSpec + BhG S ℓ).query (.inl u)) >>= mx) m snap =
              (query (spec := unifSpec + W_chal) (.inl u) : OracleComp (unifSpec + W_chal) _) >>=
                fun v => runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                  (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                  (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut (mx v) m snap := by
            simp [runRAMHandleLoop]
          have hQ1 : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (query (spec := unifSpec + W_chal) (.inl u)) =
              query (spec := unifSpec + keyIndSpec S) (.inl u) := by
            simp [simMPrimAdv, OracleSpec.query]
          have hQ2 : simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
              (query (spec := unifSpec + keyIndSpec S) (.inl u)) =
              query (spec := spec2) (.inl u) := by
            simp [restrictAnsAt, OracleSpec.query]
          have hLHS_inl :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (do let p ← runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                        (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                        (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut
                        (liftM ((unifSpec + BhG S ℓ).query (.inl u)) >>= mx) m snap
                      let fout ← evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP
                        R_wrapBase.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1)
                      pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1))) =
              (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u)) >>= fun v =>
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (do let p ← runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                          (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                          (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut (mx v) m snap
                        let fout ← evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP
                          R_wrapBase.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1)
                        pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1))) := by
            rw [hRunInl]
            simp only [bind_assoc, simulateQ_bind, simulateQ_pure]
            rw [hQ1, hQ2]
            rfl
          have hRHS_inl :
              simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                (do let p ← (simulateQ (hndlWrapKindImpl R_rs)
                      (liftM ((unifSpec + BhG S ℓ).query (.inl u)) >>= mx)).run s
                    R_rs.finish.eval (.cons p.2 (.cons p.1 .nil))) =
              (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u)) >>= fun v =>
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (do let p ← (simulateQ (hndlWrapKindImpl R_rs) (mx v)).run s
                      R_rs.finish.eval (.cons p.2 (.cons p.1 .nil))) := by
            rw [simulateQ_query_bind]
            change simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
              (((query (spec := unifSpec + keyIndSpec S) (.inl u) >>=
                  fun v => (simulateQ (hndlWrapKindImpl R_rs) (mx v)).run s)) >>= _) = _
            simp only [bind_assoc, simulateQ_bind]
            rw [hQ2]
            rfl
          rw [hLHS_inl, hRHS_inl]
          have hQb' : ∀ v, (mx v).IsQueryBoundP (fun q => q.isRight = true) m := fun v => by
            have := (isQueryBoundP_query_bind_iff _ _ _ _).mp hQb
            simpa using this.2 v
          have hFit' : ∀ v, AllGameQueriesFit nIO (mx v) := fun v => hFit v
          have hStep : Coup (· = ·)
              (OptionT.lift (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u)))
              (OptionT.lift (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u))) :=
            Coup.refl _
          have hBind := hStep.bind fun v₁ v₂ (hv : v₁ = v₂) => by
            subst hv
            exact ih v₁ m snap s hm (hQb' v₁) (hFit' v₁) hM hI hR
          rwa [hLiftBind, hLiftBind] at hBind
        · have hQb_split := (isQueryBoundP_query_bind_iff _ _ _ _).mp hQb
          have hmPos : 0 < m := by
            rcases hQb_split.1 with hF | hP
            · simp at hF
            · exact hP
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hQb' : ∀ a, (mx a).IsQueryBoundP (fun q => q.isRight = true) m' := fun a => by
            simpa using hQb_split.2 a
          have hFitGq : (BitCodec.encode gq).length ≤ nIO := hFit.1
          have hFit' : ∀ a, AllGameQueriesFit nIO (mx a) := fun a => hFit.2 a
          have hRunInr : runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
              (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut
              (liftM ((unifSpec + BhG S ℓ).query (.inr gq)) >>= mx) (m' + 1) snap =
              evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
                (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq)
                snap ((kindWire S ℓ Pt).game.encQ gq) >>= fun out =>
                  runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                    (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                    (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut
                    (mx ((kindWire S ℓ Pt).game.decR gq out.1)) m' out.2 := by
            simp [runRAMHandleLoop]
          rw [hRunInr]
          have hSimInr : (simulateQ (hndlWrapKindImpl R_rs)
              (liftM ((unifSpec + BhG S ℓ).query (.inr gq)) >>= mx)).run s =
              (hndlWrapKindImpl R_rs (.inr gq)).run s >>= fun a =>
                (simulateQ (hndlWrapKindImpl R_rs) (mx a.1)).run a.2 := by
            rw [simulateQ_query_bind]; rfl
          rw [hSimInr]
          simp only [bind_assoc]
          by_cases hRev : gq = .inl (.inl .revealDhSecrets)
          · subst hRev
            obtain ⟨snapOf, hPostRev, hEqRev⟩ := hEvalHandleRevWrap m' snap s (by omega) hI hR hM
            unfold eqOnAnsAt at hEqRev
            have hQRev : simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets)) =
                Subtype.val <$> query (spec := spec2) (.inr .revealDhSecrets) := by
              simp [restrictAnsAt, OracleSpec.query]
            have hLHS_eq :
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
                      (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) (.inl (.inl .revealDhSecrets)))
                      snap ((kindWire S ℓ Pt).game.encQ (.inl (.inl .revealDhSecrets))) >>= fun out =>
                        runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                          (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                          (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut
                          (mx ((kindWire S ℓ Pt).game.decR (.inl (.inl .revealDhSecrets)) out.1)) m' out.2 >>= fun p =>
                            evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP
                              R_wrapBase.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1) >>= fun fout =>
                                pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1))) =
                (query (spec := spec2) (.inr .revealDhSecrets) >>= fun a =>
                  simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                      (do let p ← runRAMHandleLoop (W_chal := W_chal) w RAMMacros.none R_wrapBase.handleP
                            (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ))
                            (kindWire S ℓ Pt).game (kindWire S ℓ Pt).cAOut (mx a.1) m' (snapOf a.1)
                          let fout ← evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP
                            R_wrapBase.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1)
                          pure ((kindWire S ℓ Pt).cOut.decodeOut fout.1)))) := by
              simp only [simulateQ_bind]
              rw [show (kindWire S ℓ Pt).game.encQ (.inl (.inl .revealDhSecrets)) =
                  BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) from rfl]
              rw [hEqRev]
              simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
              rw [hQRev, bind_map_left]
              refine bind_congr fun a => ?_
              have hDec : (kindWire S ℓ Pt).game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode a.1) = a.1 := by
                change decodeOrDefault _ (BitCodec.encode a.1) = a.1
                unfold decodeOrDefault
                have hL := lawful_keyIndResponse a.1 []
                simp only [List.append_nil] at hL; rw [hL]
              rw [hDec]
            have hRHS_eq :
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  ((hndlWrapKindImpl R_rs (.inr (.inl (.inl .revealDhSecrets)))).run s >>= fun a =>
                    (simulateQ (hndlWrapKindImpl R_rs) (mx a.1)).run a.2 >>= fun p =>
                      R_rs.finish.eval (.cons p.2 (.cons p.1 .nil))) =
                (query (spec := spec2) (.inr .revealDhSecrets) >>= fun a =>
                  simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                    ((simulateQ (hndlWrapKindImpl R_rs) (mx a.1)).run s >>= fun p =>
                      R_rs.finish.eval (.cons p.2 (.cons p.1 .nil)))) := by
              change simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                (((query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) >>= fun kr => pure (kr, s)) >>=
                  fun a => (simulateQ (hndlWrapKindImpl R_rs) (mx a.1)).run a.2 >>= fun p =>
                    R_rs.finish.eval (.cons p.2 (.cons p.1 .nil)))) = _
              simp only [bind_assoc, pure_bind, simulateQ_bind]
              rw [hQRev, bind_map_left]
              rfl
            rw [hLHS_eq, hRHS_eq]
            have hQStep : Coup (· = ·)
                (OptionT.lift (query (spec := spec2) (.inr .revealDhSecrets) :
                  OracleComp spec2 { a // ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) .revealDhSecrets a }))
                (OptionT.lift (query (spec := spec2) (.inr .revealDhSecrets))) :=
              Coup.refl _
            have hBind := hQStep.bind fun a₁ a₂ (ha : a₁ = a₂) => by
              subst ha
              obtain ⟨hM', hI', hR'⟩ := hPostRev a₁.1 a₁.2
              exact ih a₁.1 m' (snapOf a₁.1) s (by omega) (hQb' a₁.1) (hFit' a₁.1) hM' hI' hR'
            rwa [hLiftBind, hLiftBind] at hBind
          · -- Non-`.revealDhSecrets` query `gq`: couple `R_wrapBase.handleP` → `R_base.handleP` → `wireEval Rk.handle` → `R_rs.handle`
            obtain ⟨regs_s, hEqW⟩ := hEvalHandleNoRevWrap m' snap s gq (by omega) hI hR hFitGq hM hRev
            unfold eqOnAnsAt at hEqW
            have hC1 := Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup w RAMMacros.none
              (@sEnc _ _) qcs.A R_base.handleP
              (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
              (proj8 snap) ((kindWire S ℓ Pt).game.encQ gq) Rk.handle
              (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) id
              (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
                S ℓ MP_args w hw0 Rk gq (res.InvN m'))
              (hStepOK_canon m' gq (proj8 snap) s (by omega) hFitGq hI hR)
              (implObs ∘ₛ eW.impl) hAnsObs
            rw [hLiftImpl, hLiftImpl] at hC1
            have hSimBase : simulateQ (implObs ∘ₛ eW.impl)
                (evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP_args w hw0)) w RAMMacros.none
                  R_base.handleP (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                  (proj8 snap) ((kindWire S ℓ Pt).game.encQ gq)) =
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                      (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                      (proj8 snap) (BitCodec.encode gq))) :=
              hSimPhase R_base.handleP
                (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                (proj8 snap) (BitCodec.encode gq)
            have hSimWire : simulateQ (implObs ∘ₛ eW.impl)
                (id <$> wireEval Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) =
                simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  (R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc gq) .nil))) := by
              rw [hSimWirePhase]
              obtain ⟨-, hH, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP_args qep w hWin b qStart qDR qInst
              rw [hH]
              exact congrArg (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)))
                ((eval_lowerKindC_sim S ℓ MP_args w hw0 _ _).trans (hHandleSatEq m' s gq hR))
            have hC1' := Eq.mp (congrArg₂ (Coup _) (congrArg OptionT.lift hSimBase)
              (congrArg OptionT.lift hSimWire)) hC1
            have hNB_step : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                  (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                    (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                    (proj8 snap) (BitCodec.encode gq)))).IsQueryBoundP
                (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
              evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery hLawW MP hKiLe20 hShortMPrim
                (fun rawLen bs hbuf => by
                  obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne S ℓ w MP_args hw0 hbuf
                  exact ⟨q, hbs, fun kq hk hEq => hqne (by rw [hk, hEq])⟩)
                (hCanStepNoRev m' (proj8 snap) s gq (by omega) hI hR hFitGq hRev)
            have hNB_wire : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                (R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)))).IsQueryBoundP
                (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
              hCoupNoBad hC1' hNB_step
            have hC2 := Eq.mp (congrArg₂ (Coup _)
              (congrArg OptionT.lift (hCastRestrict _ hNB_step))
              (congrArg OptionT.lift (hCastRestrict _ hNB_wire))) (hCoupLift hC1')
            have hC_step : Coup
                (fun (p : List Bool × RAMSnapshot R_wrapBase.r)
                     (v : ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R.denote × Rk.σ.denote)) =>
                  (kindWire S ℓ Pt).game.decR gq p.1 =
                    (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).rdec gq v.1 ∧
                  memOK p.2.touched ∧ res.InvN m' (proj8 p.2) v.2 ∧ res.Reach m' v.2)
                (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
                      (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq)
                      snap ((kindWire S ℓ Pt).game.encQ gq)))))
                (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc gq) .nil))))) := by
              rw [show (kindWire S ℓ Pt).game.encQ gq = BitCodec.encode gq from rfl]
              rw [hEqW, simulateQ_map]
              refine hCoupMapL (fun p : List Bool × RAMSnapshot numRegs => (p.1, unproj8 regs_s p.2)) hC2 ?_
              intro a v hRel hMem1 hMem2
              have hMem1' := Eq.mp (congrArg (a ∈ ·)
                (support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB_step)) hMem1
              have hM' : memOK (unproj8 regs_s a.2).touched := by
                have hHBaseM := ramPhaseHaltsStepAt_with_memOK
                  (hHStep m' (proj8 snap) s gq (by omega) hI hR hFitGq hM).1
                have hSuppSub := mem_supportWhere_evalRAMPhase_of_simMPrim
                  hShortMPrim (fun kq => hKiLe20 kq) hMem1'
                exact (evalRAMPhase_post_of_haltsStepAt hHBaseM hSuppSub).1
              have hR' : res.Reach m' v.2 := by
                have hMem2' : v ∈ support (simulateQ (implObs ∘ₛ eW.impl)
                    (wireEval Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))) := by
                  rw [← id_map (wireEval Rk.handle _), hSimWire]
                  exact Eq.mp (congrArg (v ∈ ·) (support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB_wire)) hMem2
                have hInG : v ∈ gsupp (compKindIface S ℓ Pt MP_args w hw0) qcs.A
                    (wireEval Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) :=
                  mem_gsupp_of_answersIn_loc
                    (implObs ∘ₛ eW.impl) qcs.A hAnsObs _ v hMem2'
                exact hRstep m' s (by omega) hR gq hFitGq v hInG
              exact ⟨hRel.2.2.1, hM',
                Eq.mp (congrArg (fun x => res.InvN m' x v.2) (proj8_unproj8 regs_s a.2).symm) hRel.2.2.2.2.2,
                hR'⟩
            have hImplNe : (hndlWrapKindImpl R_rs (.inr gq)).run s =
                (R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)) >>=
                  fun v => pure ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).rdec gq v.1, v.2)) := by
              rcases gq with (kq | cq) | sm
              · cases kq with
                | revealDhSecrets => exact absurd rfl hRev
                | _ => rfl
              · rfl
              · rfl
            rw [hImplNe]
            simp only [bind_assoc, pure_bind, simulateQ_bind]
            rw [← hLiftBind, ← hLiftBind]
            exact hC_step.bind fun p v ⟨hDecEq, hM', hI', hR'⟩ => by
              rw [hDecEq]
              simpa only [simulateQ_bind] using ih ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).rdec gq v.1)
                m' p.2 v.2 (by omega) (hQb' _) (hFit' _) hM' hI' hR'
  -- Finally couple `initP` + `hLoopCoup` and conclude `eqOnAnsAt`!
  have hQBRight : B_A.IsQueryBoundP (fun q => q.isRight = true) qTot :=
    isRight_bound_of_bhTargetAdvPerInstanceBounded_loc hBh
  have hC_init1 := Computational.Proofs.WordRAM.Compile.Transducer.phaseOK_coup w RAMMacros.none
    (@sEnc _ _) qcs.A R_base.initP R_base.tInit (RAMSnapshot.empty numRegs)
    ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
    (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ res.InvN qTot p.2 q.2)
    hInitOK (implObs ∘ₛ eW.impl) hAnsObs
  rw [hLiftImpl, hLiftImpl] at hC_init1
  have hSimInitBase : simulateQ (implObs ∘ₛ eW.impl)
      (evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP_args w hw0)) w RAMMacros.none
        R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ())) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
            (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) :=
    hSimPhase R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ())
  have hSimInitWire : simulateQ (implObs ∘ₛ eW.impl)
      (id <$> wireEval Rk.init (.cons () .nil)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (R_rs.init.eval (.cons () .nil)) := by
    rw [hSimWirePhase]
    obtain ⟨hI, -, -⟩ := haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP_args qep w hWin b qStart qDR qInst
    rw [hI]
    exact congrArg (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)))
      (eval_lowerKindC_sim S ℓ MP_args w hw0 _ _)
  have hC_init1' := Eq.mp (congrArg₂ (Coup _) (congrArg OptionT.lift hSimInitBase)
    (congrArg OptionT.lift hSimInitWire)) hC_init1
  have hNB_init : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
          (RAMSnapshot.empty numRegs) (BitCodec.encode ())))).IsQueryBoundP
      (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
    evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery hLawW MP hKiLe20 hShortMPrim
      (fun _ _ hf => False.elim hf) hCanInit0
  have hNB_initW : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (R_rs.init.eval (.cons () .nil))).IsQueryBoundP
      (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
    hCoupNoBad hC_init1' hNB_init
  have hC_init2 := Eq.mp (congrArg₂ (Coup _)
    (congrArg OptionT.lift (hCastRestrict _ hNB_init))
    (congrArg OptionT.lift (hCastRestrict _ hNB_initW))) (hCoupLift hC_init1')
  have hC_initWrap : Coup
      (fun (p : List Bool × RAMSnapshot R_wrapBase.r) (q : Unit × Rk.σ.denote) =>
        memOK p.2.touched ∧ res.InvN qTot (proj8 p.2) q.2 ∧ res.Reach qTot q.2)
      (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.initP R_wrapBase.tInit
            (RAMSnapshot.empty R_wrapBase.r) ((kindWire S ℓ Pt).cIn.encode ())))))
      (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
        (R_rs.init.eval (.cons () .nil)))) := by
    rw [show (kindWire S ℓ Pt).cIn.encode () = BitCodec.encode () from rfl]
    unfold eqOnAnsAt at hEvalInitWrap
    rw [hEvalInitWrap, simulateQ_map]
    refine hCoupMapL
      (fun p : List Bool × RAMSnapshot numRegs =>
        (p.1, unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs p.2)) hC_init2 ?_
    intro a q hRel hMem1 hMem2
    have hMem1' := Eq.mp (congrArg (a ∈ ·)
      (support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB_init)) hMem1
    have hM₀ : memOK (unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs a.2).touched := by
      have hHInitM := ramPhaseHaltsStepAt_with_memOK hHInit.1
      have hSuppSub := mem_supportWhere_evalRAMPhase_of_simMPrim
        hShortMPrim (fun kq => hKiLe20 kq) hMem1'
      exact (evalRAMPhase_post_of_haltsStepAt hHInitM hSuppSub).1
    have hR₀ : res.Reach qTot q.2 := by
      have hMem2' : q ∈ support (simulateQ (implObs ∘ₛ eW.impl)
          (wireEval Rk.init (.cons () .nil))) := by
        rw [← id_map (wireEval Rk.init _), hSimInitWire]
        exact Eq.mp (congrArg (q ∈ ·) (support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB_initW)) hMem2
      exact hRinit q (mem_gsupp_of_answersIn_loc
        (implObs ∘ₛ eW.impl) qcs.A hAnsObs _ q hMem2')
    exact ⟨hM₀,
      Eq.mp (congrArg (fun x => res.InvN qTot x q.2)
        (proj8_unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs a.2).symm) hRel.2,
      hR₀⟩
  have hFinalCoup := hC_initWrap.bind fun p q ⟨hM₀, hI₀, hR₀⟩ =>
    hLoopCoup B_A qTot p.2 q.2 le_rfl hQBRight hFitIO hM₀ hI₀ hR₀
  have hEqBase :
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (R_wrapBase.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)) oa_resamp := by
    refine hCoupEqLiftBool ?_
    rw [hLiftBind, hLiftBind] at hFinalCoup
    simp only [simulateQ_bind] at hFinalCoup
    unfold OracleRAMTransducer.evalKernel
    dsimp only [oa_resamp, hndlWrapKindRed]
    simp only [simulateQ_bind]
    exact hFinalCoup
  have hKernelZero :
      R_wrap.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot =
        R_wrapBase.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.zeroStepAtZero_evalKernel
      qTot w RAMMacros.none R_wrapBase (kindWire S ℓ Pt) (fun _ => B_A) ()
  unfold eqOnAnsAt
  rw [hKernelZero, hEqBase]


end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap
