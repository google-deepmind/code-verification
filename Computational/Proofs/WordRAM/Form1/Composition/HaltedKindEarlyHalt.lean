/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMPhaseHaltsAt`, `ShortAnsAt`, `WireIso`, `WCost` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
-- proof-setup: allow-public-import (`RAMPhaseMPrimWordsAt`, `compKindExactBuf` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindWordsPerTag
-- proof-setup: allow-public-import (`compKindExtCodeC`, `compKindWireShortAns`, `InvKindT` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompListLoop
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.Basic
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Form1.PhaseOKHalts
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run

/-!
# Early-Halt Phase & `WCost` Bridge Without `hPA` (`HaltedKindEarlyHalt`, D1)

Untrusted, proofs only (`Computational/Proofs/`). Closes the Catch-C gap on `R_base.handleP` where
challenger answers satisfy `ShortAnsAt W_chal ansChal` (`mprimAnsBudget ℓ = 9 * ℓ + 2 ^ 23`) while
`qcs.A = compKindAnsPred` guards `MPrimG` answers at `e2eOpGuardCap ℓ o` (so `zeroLenGuardBlk`
halts cleanly with `out = []` on over-cap answers):

1. **Universal `ramRunWithin` invariants & `CleanExit` / `BlockExitsClean` (§1):**
   * `ramRunPhase_time_and_queries_le` (`c_end.time ≤ fuel ∧ c_end.queries ≤ fuel`) and
     `touched_card_le_of_lt` (`(∀ a ∈ s, a < S_R) → s.card ≤ S_R`).
   * `CleanExit`, `BlockExitsClean`, `ramRunWithin_runInOrHalt_sim`, `blockExitsClean_of_spec_total`,
     `blockExitsClean_seq`, `blockExitsClean_ite`, `blockExitsClean_loop`, and
     `blockExitsClean_midLoop`.

2. **`AlreadyGuarded` (`guardRun I A oa = oa`) & `WCost` without `hPA` (§2):**
   * Preservation of `guardRun I A oa = oa` across `pure`, `obind`, `map`, `NoInrQ`,
     `JSpec.queryThen`, `loopN`, `loopMdl`, `midLoopN`, and `cfmLoopModel`.
   * `wireQueriesWithin_imp_wCost` and `wCost_ramRunWithin_of_runIn` (bounding `WCost P` on
     `ramRunPhase` directly from `GuardedQueriesWithin I A` and `guardRun I A (F c) = F c` with
     **zero** `P → A` assumption).

3. **Compiler lift `CompOKGClean` / `GenOKCClean` / `GenOKCFClean` at `compCostAtL` (§3):**
   * Lifts `BlockExitsClean` + `AlreadyGuarded` across all 12 `Comp` constructors (`B = 35`),
     `zeroLenGuardBlk`, `queryPrimOKN_stk_clean`, and `compKindQueryCode_cleanOn_wire`.

4. **1-shot `DesSerOKG` + `GenOKCFClean` phase closer & `WireIso` transport (§4):**
   * Produces `WCost` (hence `RAMPhaseMPrimCountAt` and `RAMPhaseMPrimWordsAt`) and
     `RAMPhaseHaltsAt` (with `outBits ≠ [] → ...`) on `W_chal = MPrimGA ℓ Pt + keyIndSpec S`
     without `hPA`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt
  packBits ramInstrPreCost ramLoad ramRunPhase ramRunWithin ramStep ramStepWithin supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty anyML consumeFirstML
  findML foldML iterM keyIndQdec keyIndRdec mapML)
open _root_.SignalPqxdh (KeyIndQuery Setup keyIndSpec)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc adv_time condHolds goto goto_data goto_pc
  goto_time queryCfg queryIn queryOK ramStep_bin ramStep_branch ramStep_const ramStep_jump
  ramStep_query)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_obind
  mem_support_ramStep_of_ramStepWithin obind obind_congr obind_pure_none
  obind_pure_some ramInstrPreCost_le_of_next ramRunWithin_succ ramRunWithin_zero runIn
  runIn_deadline runIn_out runIn_step)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW ansGuard exprFitsW guardRun gsupp numRegs regFp regHp wireCoins wireEval wireEvalA
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regC regLen regOut regT regX)
open Computational.Proofs.WordRAM.Compile.PhaseSim (codeSpec_ramRunWithin_eq_sim haltOut haltSnap
  ramLoad_pc ramLoad_time ramRunWithin_halt support_simulateQ_subset)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs execs_pc execs_time
  loadSlot straight_spec storeSlot)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid disc_repr pre_of_mid
  repr_keep seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits CompOKG CompOKGAt CompOKG_ret
  JSpec guardRun_obind guardRun_pure obind_map obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length fits_one
  pre_fits r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm framePre_congr
  iteHead iteHead_facts iteHead_length iteHead_safe payloadCopy payloadCopy_length
  payloadCopy_spec repr_opt_some repr_sum_inl repr_sum_inr sumHead sumHead_facts sumHead_length
  sumHead_safe)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel bind_keyK caseGenModel caseOptModel
  caseSumModel fits_bind iteModel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (SampOK codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode QueryCode SampCode
  SampCodeOK asmExtCodeC concreteCompMapCfmCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit condHolds_goto loopT)
open Computational.Proofs.WordRAM.Compile.CompIter (CompOKG_iter_of IterInv JSpec_loopN codeIter
  fits_iter iterDec iterDec_length iterInit iterInit_length iterInit_safe iterRound
  iterRound_JSpec iter_bodyPre iter_init iter_step loopN loopT_const mul_sub_le mul_sub_succ)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt ChainAt.stable ChainAt.uncons
  chain_keep cntDec cntDec_facts cntDec_length cntDec_safe drop_sub_succ listLoopInit
  listLoopInit_chain listLoopInit_length loopT_loopX roundTime stepCursor stepCursor_chain
  stepCursor_length)
open Computational.Proofs.WordRAM.Compile.CompFoldM (CompOKG_foldM_of FoldInv codeFoldM
  fits_foldM foldMLen foldMReq foldRound_JSpec foldStep fold_bodyFits fold_init fold_post_step
  fold_pre_body fold_pre_z)
open Computational.Proofs.WordRAM.Compile.CompLoops (CompOKG_anyM_of CompOKG_findM_of LoopMInv
  anyMModel bodyT codeAnyM codeFindM codeLoopM codeLoopM_blocks findMModel loopMModel loopM_body
  loopM_bodyIn loopM_bodyPre loopM_init loopM_step loopM_time_le loopMdl loopPost loopPost_length
  loopPre loopPre_length rN rOne stepFB)
open Computational.Proofs.WordRAM.Compile.CompMapM (CompOKG_mapM_of JSpec_midLoopN MapInv MapPreJ
  codeMapM fits_mapM mapMExitCode mapMInitPre mapMInitPre_length mapMLen mapMModel mapMPostA
  mapMPostA_length mapMPre mapMPre_length mapMPre_safe mapMPushTail mapMPushTail_length
  mapMRound_JSpec mapMReq mapM_bodyPre mapM_exit_spec mapM_init mapM_postA mapM_push mapRound
  map_sum_le_add midLoopN)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (CfmSearchInv CompOKG_consumeFirstM_of
  FoundTailPre cfmCopyInit cfmCopyInit_facts cfmCopyInit_length cfmCopyInit_safe cfmListTime
  cfmListTime_le cfmLoopModel cfmSearchTime cfm_falseNext cfm_stepPre child_framePre
  codeConsumeFirstM consumeFirstMLen consumeFirstMModel consumeFirstMReq expr_cost_pos foundTail
  foundTail_spec listLoopInit_r4 nfCore nfCore_length nfCore_post nfCore_safe)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin
  WireQueriesWithin run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CanonQueries (NoInrQ ansGuard_run_of_noInrQ
  guardRun_of_noInrQ noInrQ_map_iff noInrQ_of_guardRun noInrQ_wireCoins)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (isSimpleAll)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit
  mem_supportWhere_map mem_supportWhere_obind mem_supportWhere_runInOrHalt_inl_iff
  none_mem_supportWhere_runIn_of_inr ramInstrPreCost_pos ramStepWithin_ge_maxTime runInOrHalt
  runInOrHaltK runInOrHalt_branch runInOrHalt_deadline runInOrHalt_jump runInOrHalt_out
  runInOrHalt_simple_tail runInOrHalt_step runInOrHalt_sub runIn_eq_map_runInOrHalt)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPost TailPre envHead envHead_cons
  framePre_head guardRun_queryThen mem_gsupp_query qEnc queryCfg_regs_ne queryCfg_regs_outLen regD
  regQ runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords writeWords_below)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N qSeg3N_exec qSeg3N_safe)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rD rX)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind
  supportWhere supportWhere_eq_support_simulateQ supportWhere_mono supportWhere_pure
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Form1.PhaseOKHalts (mem_support_sim_map_some
  none_mem_support_sim_map)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardOKAt NSerS SerFSPost
  SerFSPre codeQueryNS codeQueryNS_length compKindAnsPred compKindBij_sigma_split
  compKindQueryCode compKindRawShortAns compKindRawShortAns_of_ansPred desFOKN_drop_fits
  dynLenGuardBlk dynLenGuardBlk_length
  dynLenGuardOKAt e2eOpCod_adm e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_rawExt e2eOpRawExt
  e2eOpSer e2eOpSer_bits instBitCodecCompKindDom instBitCodecCompKindPair isDynAnsE2EOp
  isPow8E2EOp isPow8E2EOp_eq_iff keyIndChalSer keyIndChalSer_bits keyIndRespDesCode_length
  keyIndRespLay keyIndResp_desFOKN kindWireAnsEnc mem_eq_writeWords_self nwSerCodeS
  nwSerCodeS_length nwSer_serFSOK_of optBaseTailDesCode_length optBaseTailTD optBaseTailTD_mono
  optBaseTail_desFOKN pqxdhOp_layEnc ptWidth qSeg1S qSeg1S_exec qSeg1S_length qSeg1S_safe
  queryPrimOKN_stk queryTailN_at sLayKDesCode_length sLayK_desFOKN_of_fits shortAnsAt_kindWire_iff
  shortAnsAt_mono
  wordBaseDesCode_length wordBaseTD wordBaseTD_mono wordBase_desFOKN_cap17 zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (GenOKF compCostAtL
  compCostAtL_le_cost compileExpr_okAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  mem_supportWhere_query_inr_bind wCost_map_iff wCost_mono wCost_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
  (compKindRawShortAns_of_wireShortAns compKindWireShortAns)

/-! ## §1. Universal `ramRunWithin` Time/Query Bounds, `CleanExit`, & `BlockExitsClean` -/

section CoreClean

theorem touched_card_le_of_lt {s : Finset ℕ} {S_R : ℕ} (h : ∀ a ∈ s, a < S_R) :
    s.card ≤ S_R := by
  have hsub : s ⊆ Finset.range S_R := fun a ha => Finset.mem_range.mpr (h a ha)
  exact (Finset.card_le_card hsub).trans (by simp)

theorem ramLoad_queries_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (h : ramLoad w snap bs = some c) : c.queries = 0 := by
  unfold ramLoad at h
  dsimp only at h
  split_ifs at h
  cases h; rfl

private theorem ramStep_queries_le_time {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r} (hq : c.queries ≤ c.time) :
    ∀ s ∈ support (ramStep (spec := spec) w M p c),
      (∀ c', s = .next c' → c'.queries ≤ c'.time) ∧
      (∀ out c', s = .halt out c' → c'.queries ≤ c'.time) := by
  intro s hs
  unfold ramStep at hs
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; subst hs
    exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · simp only [hp] at hs
    have hFault : s = .fault →
        (∀ c', s = .next c' → c'.queries ≤ c'.time) ∧
        (∀ out c', s = .halt out c' → c'.queries ≤ c'.time) := by
      rintro rfl
      exact ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    have hNext : ∀ c', s = .next c' → c'.queries ≤ c'.time →
        (∀ c'', s = .next c'' → c''.queries ≤ c''.time) ∧
        (∀ out c'', s = .halt out c'' → c''.queries ≤ c''.time) := by
      rintro c' rfl hle
      exact ⟨(fun _ h => by cases h; exact hle), (fun _ _ h => nomatch h)⟩
    cases instr with
    | const _ _ | bin _ _ _ _ =>
      dsimp only at hs
      split_ifs at hs
      · simp at hs; exact hNext _ hs (by dsimp only; omega)
      · simp at hs; exact hFault hs
    | load _ _ | store _ _ | copy _ _ | branch _ _ | jump _ =>
      simp at hs; exact hNext _ hs (by dsimp only; omega)
    | halt _ _ =>
      dsimp only at hs
      split_ifs at hs
      · simp at hs; subst hs
        exact ⟨(fun _ h => nomatch h), (fun _ _ h => by cases h; dsimp only; omega)⟩
      · simp at hs; exact hFault hs
    | rand _ _ =>
      rw [mem_support_bind_iff] at hs
      obtain ⟨_, -, hs⟩ := hs
      split_ifs at hs
      · simp at hs; exact hNext _ hs (by dsimp only; omega)
      · simp at hs; exact hFault hs
    | query ptr len out outLen =>
      dsimp only at hs
      split_ifs at hs with hf
      · rcases hd : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, _⟩
        · simp [hd] at hs; exact hFault hs
        · simp only [hd] at hs
          rw [mem_support_bind_iff] at hs
          obtain ⟨ans, -, hs⟩ := hs
          split_ifs at hs
          · simp at hs; exact hNext _ hs (by dsimp only; omega)
          · simp at hs; exact hFault hs
      · simp at hs; exact hFault hs
    | «macro» _ _ =>
      dsimp only at hs
      split_ifs at hs with hf
      · rw [mem_support_bind_iff] at hs
        obtain ⟨o, -, hs⟩ := hs
        rcases o with _ | _
        · simp at hs; exact hFault hs
        · dsimp only at hs
          split_ifs at hs
          · simp at hs; exact hNext _ hs (by dsimp only; omega)
          · simp at hs; exact hFault hs
      · simp at hs; exact hFault hs

theorem ramRunWithin_time_and_queries_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (M : RAMMacros) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (F : ℕ) (c : RAMCfg r) {out : List Bool} {c_end : RAMCfg r},
      c.queries ≤ c.time →
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w M p maxTime F c) →
      c_end.time ≤ maxTime ∧ c_end.queries ≤ c_end.time
  | 0, _, _, _, _, hm => by rw [ramRunWithin_zero] at hm; simp at hm
  | F + 1, c, out, c_end, hq, hm => by
    rw [ramRunWithin_succ, mem_support_bind_iff] at hm
    obtain ⟨s, hs, hk⟩ := hm
    unfold ramStepWithin at hs
    rcases hp : p[c.pc]? with _ | instr
    · simp [hp] at hs; subst hs; simp at hk
    · simp only [hp] at hs
      split_ifs at hs with hpre
      · rw [mem_support_bind_iff] at hs
        obtain ⟨s0, hs0, hs1⟩ := hs
        have hsq := ramStep_queries_le_time hq s0 hs0
        cases s0 with
        | next c₁ =>
          dsimp only at hs1
          split_ifs at hs1 with ht1
          · simp at hs1; subst hs1
            exact ramRunWithin_time_and_queries_le M p maxTime F c₁ (hsq.1 c₁ rfl) hk
          · simp at hs1; subst hs1; simp at hk
        | halt out₁ c₁ =>
          dsimp only at hs1
          split_ifs at hs1 with ht1
          · simp at hs1; subst hs1
            simp at hk; obtain ⟨rfl, rfl⟩ := hk
            exact ⟨ht1, hsq.2 out c_end rfl⟩
          · simp at hs1; subst hs1; simp at hk
        | fault => simp at hs1; subst hs1; simp at hk
      · simp at hs; subst hs; simp at hk

theorem ramRunPhase_time_and_queries_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) {out : List Bool} {c_end : RAMCfg r}
    (hm : some (out, c_end) ∈ support (ramRunPhase (spec := spec) w M p fuel snap bs)) :
    c_end.time ≤ fuel ∧ c_end.queries ≤ fuel := by
  unfold ramRunPhase at hm
  rcases hload : ramLoad w snap bs with _ | c₀
  · simp [hload] at hm
  · rw [hload] at hm
    have hq0 : c₀.queries ≤ c₀.time := by
      rw [ramLoad_queries_zero hload, ramLoad_time hload]
    obtain ⟨ht, hq⟩ := ramRunWithin_time_and_queries_le M p fuel fuel c₀ hq0 hm
    exact ⟨ht, hq.trans ht⟩

/-- Outcome of `runInOrHalt` is clean: never `none` (no fault or deadline miss), every normal
`.inl c'` exit lands at `pc_exit` within `t_exit`, and every internal `.inr (out, _)` halt outputs
`[]`. -/
@[expose] def CleanExit {r : ℕ} (pc_exit t_exit : ℕ) : Option (HaltOrExit r) → Prop
  | none => False
  | some (.inl c') => c'.pc = pc_exit ∧ c'.time ≤ t_exit
  | some (.inr (out, _)) => out = []

/-- Halt-clean block contract on `[o, o + len)` within `t` steps under `supportWhere P`. -/
@[expose] def BlockExitsClean {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (o len : ℕ)
    (Pre : RAMCfg r → Prop) (t : ℕ) : Prop :=
  ∀ (T : ℕ) (c : RAMCfg r), c.pc = o → Pre c → c.time + t ≤ T →
    ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + len) T c),
      CleanExit (o + len) (c.time + t) o_res

section CleanCombinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
  {P : ∀ q : spec.Domain, spec.Range q → Prop}
  {w : ℕ} {M : RAMMacros} {p : RAMProgram r}

theorem CleanExit.mono_time {pc_exit t₁ t₂ : ℕ} {o_res : Option (HaltOrExit r)}
    (h : CleanExit pc_exit t₁ o_res) (ht : t₁ ≤ t₂) : CleanExit pc_exit t₂ o_res := by
  rcases o_res with _ | (c' | ⟨out, _⟩)
  · exact h
  · exact ⟨h.1, h.2.trans ht⟩
  · exact h

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
theorem cleanExit_obind {pc₁ t₁ pc₂ t₂ : ℕ}
    {X : OracleComp (unifSpec + spec) (Option (HaltOrExit r))}
    {K : HaltOrExit r → OracleComp (unifSpec + spec) (Option (HaltOrExit r))}
    (hX : ∀ o_res ∈ supportWhere P X, CleanExit pc₁ t₁ o_res)
    (hInl : ∀ c₁, some (.inl c₁) ∈ supportWhere P X → c₁.pc = pc₁ → c₁.time ≤ t₁ →
      ∀ o_res ∈ supportWhere P (K (.inl c₁)), CleanExit pc₂ t₂ o_res)
    (hInr : ∀ oc, K (.inr oc) = pure (some (.inr oc))) :
    ∀ o_res ∈ supportWhere P (obind X K), CleanExit pc₂ t₂ o_res := by
  intro o_res hm
  unfold obind at hm
  obtain ⟨r₁, hr₁, hk⟩ := (mem_supportWhere_bind P).1 hm
  have hc₁ := hX r₁ hr₁
  rcases r₁ with _ | (c₁ | ⟨out, c_end⟩)
  · exact False.elim hc₁
  · exact hInl c₁ hr₁ hc₁.1 hc₁.2 o_res hk
  · dsimp only [Option.elimM] at hk
    rw [hInr, supportWhere_pure, Set.mem_singleton_iff] at hk
    subst hk; exact hc₁

theorem BlockExitsClean.mono {o len t t' : ℕ} {Pre Pre' : RAMCfg r → Prop}
    (h : BlockExitsClean (spec := spec) P w M p o len Pre t)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (ht : t ≤ t') :
    BlockExitsClean (spec := spec) P w M p o len Pre' t' :=
  fun T c hpc hc hT o_res hm =>
    (h T c hpc (hPre c hpc hc) (by omega) o_res hm).mono_time (by omega)

theorem BlockExitsClean.mono' {o len t t' : ℕ} {Pre Pre' : RAMCfg r → Prop}
    (h : BlockExitsClean (spec := spec) P w M p o len Pre t)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (ht : ∀ c, Pre' c → t ≤ t') :
    BlockExitsClean (spec := spec) P w M p o len Pre' t' :=
  fun T c hpc hc hT o_res hm =>
    have htc := ht c hc
    (h T c hpc (hPre c hpc hc) (by omega) o_res hm).mono_time (by omega)

/-- Any `BlockSpec` whose model avoids `none` on `supportWhere P` is `BlockExitsClean`. -/
theorem blockExitsClean_of_spec_total {o len t : ℕ} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t f)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (f c)) :
    BlockExitsClean (spec := spec) P w M p o len Pre t := by
  intro T c hpc hc hT o_res hm
  obtain ⟨hpre', hnn⟩ := hPre c hpc hc
  rcases o_res with _ | (c' | oc)
  · apply hnn
    rw [← hSpec.run c ⟨hpc, hpre'⟩ T hT, runIn_eq_map_runInOrHalt, mem_supportWhere_map]
    exact ⟨none, hm, rfl⟩
  · have hc' := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) T c c').1 hm)
    rw [hSpec.run c ⟨hpc, hpre'⟩ T hT] at hc'
    have hp := hSpec.post c ⟨hpc, hpre'⟩ c' hc'
    exact ⟨hp.1.1, hp.2⟩
  · exfalso
    apply hnn
    rw [← hSpec.run c ⟨hpc, hpre'⟩ T hT]
    exact none_mem_supportWhere_runIn_of_inr P w M p o (o + len) T c hm

/-- Deterministic `BlockSpec` (`pure (some (g c))`) ⇒ `BlockExitsClean P` for every `P`. -/
theorem blockExitsClean_of_det {o len t : ℕ} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t (fun c => pure (some (g c))))
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c) :
    BlockExitsClean (spec := spec) P w M p o len Pre t :=
  blockExitsClean_of_spec_total hSpec (fun c hpc hc => ⟨hPre c hpc hc, by simp⟩)

/-- Sequential composition of `BlockExitsClean` (needs `BlockSpec` only on prefix `A`!). -/
theorem blockExitsClean_seq {o la lb tA tB : ℕ} {PreA PreA' PreB : RAMCfg r → Prop}
    {PostA : RAMCfg r → RAMCfg r → Prop}
    {fA : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hSA : BlockSpec (spec := spec) w M p o la PreA' PostA tA fA)
    (hCA : BlockExitsClean (spec := spec) P w M p o la PreA tA)
    (hCB : BlockExitsClean (spec := spec) P w M p (o + la) lb PreB tB)
    (hPreA : ∀ c, c.pc = o → PreA c → PreA' c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la →
      some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁) :
    BlockExitsClean (spec := spec) P w M p o (la + lb) PreA (tA + tB) := by
  intro T c hpc hc hT o_res hm
  rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hm
  refine cleanExit_obind (hCA T c hpc hc (by omega))
    (fun c₁ hr₁ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
  have hc₁_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + la) T c c₁).1 hr₁
  rw [hSA.run c ⟨hpc, hPreA c hpc hc⟩ T (by omega)] at hc₁_w
  obtain ⟨⟨_, hpA⟩, -⟩ :=
    hSA.post c ⟨hpc, hPreA c hpc hc⟩ c₁ (supportWhere_subset_support P _ hc₁_w)
  have hpreB := hmid c c₁ hpc hc hpc₁ hc₁_w hpA
  dsimp only at hm₂
  rw [runInOrHalt_sub (spec := spec) w M p (a := o + la) (b := o + la + lb) T
    ⟨by omega, by omega⟩ c₁] at hm₂
  refine cleanExit_obind (hCB T c₁ hpc₁ hpreB (by omega))
    (fun c₂ _ hpc₂ htm₂ o_res₃ hm₃ => ?_) (fun _ => rfl) o_res₂ hm₂
  dsimp only at hm₃
  rw [runInOrHalt_out w M p o (o + (la + lb)) T c₂ (by simp only [InR]; omega),
    supportWhere_pure, Set.mem_singleton_iff] at hm₃
  subst hm₃; exact ⟨by omega, by omega⟩

/-- If-then-else combinator for `BlockExitsClean` (needs zero `BlockSpec` on `T`/`E`!). -/
theorem blockExitsClean_ite {o le lt tT tE t : ℕ} (cnd : RAMCond r)
    {Pre PreT PreE : RAMCfg r → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hCT : BlockExitsClean (spec := spec) P w M p (o + le + 2) lt PreT tT)
    (hCE : BlockExitsClean (spec := spec) P w M p (o + 1) le PreE tE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ tT + 1 ≤ t)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ tE + 2 ≤ t) :
    BlockExitsClean (spec := spec) P w M p o (le + 2 + lt) Pre t := by
  intro T c hpc hc hT o_res hm
  have hR : InR o (o + (le + 2 + lt)) c.pc := by simp only [InR]; omega
  cases hcnd : condHolds c cnd
  · obtain ⟨hpreE, htE⟩ := hPE c hpc hc hcnd
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr), hcnd] at hm
    simp only [Bool.false_eq_true, ↓reduceIte, hpc] at hm
    rw [runInOrHalt_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) T
      ⟨by omega, by omega⟩ _] at hm
    refine cleanExit_obind
      (hCE T (goto c (o + 1)) rfl hpreE (by simp [goto_time]; omega))
      (fun c₁ _ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
    simp only [goto_time] at htm₁
    have hR₁ : InR o (o + (le + 2 + lt)) c₁.pc := by simp only [InR]; omega
    dsimp only at hm₂
    rw [runInOrHalt_jump w M p hR₁ (by omega) (hpc₁ ▸ hj),
      runInOrHalt_out w M p o (o + (le + 2 + lt)) T _ (by simp only [InR, goto_pc]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm₂
    subst hm₂; exact ⟨rfl, by simp only [goto_time]; omega⟩
  · obtain ⟨hpreT, htT⟩ := hPT c hpc hc hcnd
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr), hcnd] at hm
    simp only [↓reduceIte, hpc] at hm
    have hhi : o + (le + 2 + lt) = (o + le + 2) + lt := by omega
    rw [hhi, runInOrHalt_sub (spec := spec) w M p (a := o + le + 2) (b := (o + le + 2) + lt) T
      ⟨by omega, le_rfl⟩ _] at hm
    refine cleanExit_obind
      (hCT T (goto c (o + le + 2)) rfl hpreT (by simp [goto_time]; omega))
      (fun c₁ _ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
    simp only [goto_time] at htm₁
    dsimp only at hm₂
    rw [runInOrHalt_out w M p o ((o + le + 2) + lt) T c₁ (by simp only [InR]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm₂
    subst hm₂; exact ⟨by omega, by omega⟩

private theorem loopT_pos (tB : ℕ → ℕ) : ∀ k, 1 ≤ loopT tB k
  | 0 => by simp [loopT]
  | k + 1 => by simp [loopT]; omega

/-- Counted / guarded loop combinator for `BlockExitsClean`, matching `CompLoop.JSpec_loop`. -/
theorem blockExitsClean_loop {σ : Type} {o lb K : ℕ} (cnd : RAMCond r)
    {Inv : ℕ → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : ℕ → ℕ}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s))
    (hB_clean : ∀ k s, BlockExitsClean (spec := spec) P w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (tB k)) :
    BlockExitsClean (spec := spec) P w M p o (lb + 2) (fun c => Inv K (s0 c) c) (loopT tB K) := by
  suffices hcore : ∀ k (s : σ) (T : ℕ) (c : RAMCfg r),
      c.pc = o → Inv k s c → c.time + loopT tB k ≤ T →
      ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + (lb + 2)) T c),
        CleanExit (o + (lb + 2)) (c.time + loopT tB k) o_res from
    fun T c hpc hc hT => hcore K (s0 c) T c hpc hc hT
  intro k
  induction k with
  | zero =>
    intro s T c hpc hI hT o_res hm
    simp only [loopT] at hT ⊢
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr), h0 s c hI] at hm
    simp only [↓reduceIte] at hm
    rw [runInOrHalt_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto_pc]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm
    subst hm; exact ⟨by simp [goto]; omega, by simp [goto_time]⟩
  | succ k ih =>
    intro s T c hpc hI hT o_res hm
    simp only [loopT] at hT ⊢
    have hpos := loopT_pos tB k
    have hR : InR o (o + (lb + 2)) c.pc := by simp only [InR]; omega
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr)] at hm
    cases hcnd : condHolds c cnd
    · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpc] at hm
      have hpre : Inv (k + 1) s (goto c (o + 1)) ∧ condHolds (goto c (o + 1)) cnd = false :=
        ⟨hInvData _ _ c _ rfl hI, by rw [condHolds_goto]; exact hcnd⟩
      rw [runInOrHalt_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + lb) T
        ⟨by omega, by omega⟩ _] at hm
      refine cleanExit_obind
        (hB_clean k s T (goto c (o + 1)) rfl hpre (by simp [goto_time]; omega))
        (fun c₁ hr₁ _ _ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
      have hc₁_r := supportWhere_subset_support P _
        ((mem_supportWhere_runInOrHalt_inl_iff P w M p (o + 1) (o + 1 + lb) T _ c₁).1 hr₁)
      rw [(hB_spec k s).run (goto c (o + 1)) rfl hpre T (by simp [goto_time]; omega),
        support_map] at hc₁_r
      obtain ⟨o', ho', he⟩ := hc₁_r
      rcases o' with _ | ⟨s', c₁'⟩
      · cases he
      · have heq : c₁' = c₁ := Option.some.inj he; subst c₁'
        obtain ⟨hpc₁, htm₁, hIk⟩ := (hB_spec k s).post (goto c (o + 1)) rfl hpre s' c₁ ho'
        simp only [goto_time] at htm₁
        have hR₁ : InR o (o + (lb + 2)) c₁.pc := by simp only [InR]; omega
        have hj' : p[c₁.pc]? = some (.jump o) := by
          rw [show c₁.pc = o + lb + 1 by omega]; exact hjmp
        dsimp only at hm₂
        rw [runInOrHalt_jump w M p hR₁ (by omega) hj'] at hm₂
        exact (ih s' T (goto c₁ o) rfl (hInvData _ _ c₁ _ rfl hIk)
          (by simp [goto_time]; omega) o_res₂ hm₂).mono_time (by simp [goto_time]; omega)
    · simp only [hcnd, ↓reduceIte] at hm
      rw [runInOrHalt_out w M p o (o + (lb + 2)) T _ (by simp only [InR, goto_pc]; omega),
        supportWhere_pure, Set.mem_singleton_iff] at hm
      subst hm; exact ⟨by simp [goto]; omega, by simp [goto_time]; omega⟩

/-- Shared-prefix counted loop combinator for `BlockExitsClean`, matching `CompMapM.JSpec_midLoopN`. -/
theorem blockExitsClean_midLoop {σ : Type} {o lP lb K : ℕ} (cnd : RAMCond r)
    {PreJ Inv : ℕ → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {gP : RAMCfg r → RAMCfg r}
    {tB : ℕ → ℕ}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hP_spec : ∀ k s, BlockSpec (spec := spec) w M p o lP (PreJ k s)
      (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2))))
    (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hcnd : ∀ k s c, Inv (k + 1) s c → condHolds c cnd = false)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => PreJ k s' c') (tB k) (FB s))
    (hB_clean : ∀ k s, BlockExitsClean (spec := spec) P w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (tB k)) :
    BlockExitsClean (spec := spec) P w M p o (lP + lb + 2)
      (fun c => PreJ K (s0 c) c) (lP + loopT (fun k => tB k + lP) K) := by
  suffices hcore : ∀ k (s : σ) (T : ℕ) (c : RAMCfg r),
      c.pc = o → PreJ k s c → c.time + (lP + loopT (fun k => tB k + lP) k) ≤ T →
      ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + (lP + lb + 2)) T c),
        CleanExit (o + (lP + lb + 2)) (c.time + (lP + loopT (fun k => tB k + lP) k)) o_res from
    fun T c hpc hc hT => hcore K (s0 c) T c hpc hc hT
  intro k
  induction k with
  | zero =>
    intro s T c hpc hPre hT o_res hm
    simp only [loopT] at hT ⊢
    have hPC := blockExitsClean_of_det (P := P) (hP_spec 0 s) (fun _ _ h => h)
    rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + lP) T ⟨le_rfl, by omega⟩ c] at hm
    refine cleanExit_obind (hPC T c hpc hPre (by omega))
      (fun cP hrP _ htmP o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
    have hcP_r := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + lP) T c cP).1 hrP)
    rw [(hP_spec 0 s).run c ⟨hpc, hPre⟩ T (by omega)] at hcP_r
    obtain ⟨⟨hpcP, -, hI⟩, -⟩ := (hP_spec 0 s).post c ⟨hpc, hPre⟩ cP hcP_r
    have hRP : InR o (o + (lP + lb + 2)) cP.pc := by simp only [InR]; omega
    dsimp only at hm₂
    rw [runInOrHalt_branch w M p hRP (by omega) (hpcP ▸ hbr), h0 s cP hI] at hm₂
    simp only [↓reduceIte] at hm₂
    rw [runInOrHalt_out w M p o (o + (lP + lb + 2)) T _ (by simp only [InR, goto_pc]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm₂
    subst hm₂; exact ⟨rfl, by simp [goto_time]; omega⟩
  | succ k ih =>
    intro s T c hpc hPre hT o_res hm
    simp only [loopT] at hT ⊢
    have hpos := loopT_pos (fun k => tB k + lP) k
    have hPC := blockExitsClean_of_det (P := P) (hP_spec (k + 1) s) (fun _ _ h => h)
    rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + lP) T ⟨le_rfl, by omega⟩ c] at hm
    refine cleanExit_obind (hPC T c hpc hPre (by omega))
      (fun cP hrP _ htmP o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
    have hcP_r := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + lP) T c cP).1 hrP)
    rw [(hP_spec (k + 1) s).run c ⟨hpc, hPre⟩ T (by omega)] at hcP_r
    obtain ⟨⟨hpcP, -, hI⟩, -⟩ := (hP_spec (k + 1) s).post c ⟨hpc, hPre⟩ cP hcP_r
    have hRP : InR o (o + (lP + lb + 2)) cP.pc := by simp only [InR]; omega
    have hcndF := hcnd k s cP hI
    dsimp only at hm₂
    rw [runInOrHalt_branch w M p hRP (by omega) (hpcP ▸ hbr), hcndF] at hm₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hm₂
    have hpreB : Inv (k + 1) s (goto cP (o + lP + 1)) ∧
        condHolds (goto cP (o + lP + 1)) cnd = false :=
      ⟨hInvData _ _ cP _ rfl hI, by rw [condHolds_goto]; exact hcndF⟩
    rw [hpcP] at hm₂
    rw [runInOrHalt_sub (spec := spec) w M p (a := o + lP + 1) (b := (o + lP + 1) + lb) T
      ⟨by omega, by omega⟩ _] at hm₂
    refine cleanExit_obind
      (hB_clean k s T (goto cP (o + lP + 1)) rfl hpreB (by simp [goto_time]; omega))
      (fun c₁ hr₁ _ _ o_res₃ hm₃ => ?_) (fun _ => rfl) o_res₂ hm₂
    have hc₁_r := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p (o + lP + 1) ((o + lP + 1) + lb) T _ c₁).1 hr₁)
    rw [(hB_spec k s).run (goto cP (o + lP + 1)) rfl hpreB T (by simp [goto_time]; omega),
      support_map] at hc₁_r
    obtain ⟨o', ho', he⟩ := hc₁_r
    rcases o' with _ | ⟨s', c₁'⟩
    · cases he
    · have heq : c₁' = c₁ := Option.some.inj he; subst c₁'
      obtain ⟨hpc₁, htm₁, hPreNext⟩ :=
        (hB_spec k s).post (goto cP (o + lP + 1)) rfl hpreB s' c₁ ho'
      simp only [goto_time] at htm₁
      have hR₁ : InR o (o + (lP + lb + 2)) c₁.pc := by simp only [InR]; omega
      have hj' : p[c₁.pc]? = some (.jump o) := by
        rw [show c₁.pc = o + lP + 1 + lb by omega]; exact hjmp
      dsimp only at hm₃
      rw [runInOrHalt_jump w M p hR₁ (by omega) hj'] at hm₃
      exact (ih s' T (goto c₁ o) rfl (hPreData _ _ c₁ _ rfl hPreNext)
        (by simp [goto_time]; omega) o_res₃ hm₃).mono_time (by simp [goto_time]; omega)

/-- Simulated `ramRunWithin` split across `runInOrHalt` (extending `PhaseSim.ramRunWithin_runIn_sim`
to allow internal `.halt` exits inside `[lo, hi)`). -/
theorem ramRunWithin_runInOrHalt_sim {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi T maxTime K : ℕ)
    (hmax : T ≤ maxTime) {β : Type}
    (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) :
    ∀ (c : RAMCfg r) (F : ℕ), T - c.time + K ≤ F →
      none ∉ support (simulateQ impl (runInOrHalt (spec := spec) w M p lo hi T c)) →
      (∀ c', some (.inl c') ∈
          support (simulateQ impl (runInOrHalt (spec := spec) w M p lo hi T c)) →
        ∀ F', K ≤ F' → simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F' c') =
          simulateQ impl (g c')) →
      simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F c) =
        simulateQ impl (obind (runInOrHalt w M p lo hi T c) (fun res => match res with
          | .inl c' => g c'
          | .inr oc => pure (φ (some oc)))) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    intro F hF hnn hg
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        have hstep := runInOrHalt_step (spec := spec) w M p lo hi T c hR hT
        rw [hstep] at hnn hg
        rw [ramRunWithin_succ, hstep]
        unfold obind ramStepWithin at *
        rcases hp : p[c.pc]? with _ | instr
        · exfalso; apply hnn; simp [hp, runInOrHaltK]
        · simp only [hp] at hnn hg ⊢
          by_cases hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T
          · have hpM : c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by omega
            simp only [hpT, hpM, ite_true, bind_assoc, map_bind, simulateQ_bind] at hnn hg ⊢
            refine bind_congr_of_forall_mem_support _ fun s hs => ?_
            cases s with
            | next c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp only [hc₁T, hc₁M, ite_true, pure_bind, runInOrHaltK, simulateQ_pure]
                have hnn' : none ∉ support (simulateQ impl
                    (if c.time < c₁.time then runInOrHalt w M p lo hi T c₁ else pure none)) :=
                  fun hc => hnn (by
                    rw [mem_support_bind_iff]
                    exact ⟨.next c₁, hs, by
                      dsimp only
                      simp only [hc₁T, ite_true, pure_bind, runInOrHaltK, simulateQ_pure]
                      exact hc⟩)
                split_ifs at hnn' ⊢ with ht
                · have hsub := ih (T - c₁.time) (by omega) c₁ rfl F (by omega) hnn'
                    (fun c' hc' => hg c' (by
                      rw [mem_support_bind_iff]
                      exact ⟨.next c₁, hs, by
                        dsimp only
                        simp only [hc₁T, ite_true, pure_bind, runInOrHaltK, simulateQ_pure, ht]
                        exact hc'⟩))
                  simpa [obind] using hsub
                · simp at hnn'
              · exfalso; apply hnn
                rw [mem_support_bind_iff]
                exact ⟨.next c₁, hs, by simp [hc₁T, runInOrHaltK]⟩
            | halt out c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp [hc₁T, hc₁M, runInOrHaltK]
              · exfalso; apply hnn
                rw [mem_support_bind_iff]
                exact ⟨.halt out c₁, hs, by simp [hc₁T, runInOrHaltK]⟩
            | fault =>
              exfalso; apply hnn
              rw [mem_support_bind_iff]
              exact ⟨.fault, hs, by simp [runInOrHaltK]⟩
          · exfalso; apply hnn; simp [hpT, runInOrHaltK]
      · rw [runInOrHalt_deadline w M p lo hi T c hR hT] at hnn; simp at hnn
    · rw [runInOrHalt_out w M p lo hi T c hR] at hg ⊢
      rw [obind_pure_some]
      exact hg c (by simp) F (by omega)

end CleanCombinators
end CoreClean

/-! ## §2. `AlreadyGuarded` (`guardRun I A oa = oa`) & `WCost` Without `hPA` -/

section AlreadyGuardedSec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem guardRun_map_eq {A : AnsPred I} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (Option.map f <$> oa) = Option.map f <$> guardRun I A oa := by
  rw [← obind_pure_comp f oa, guardRun_obind]
  simp only [guardRun_pure, obind_pure_comp]

theorem guardRun_obind_eq {A : AnsPred I} {α β : Type}
    {x : OracleComp (unifSpec + wireSpec I) (Option α)}
    {g : α → OracleComp (unifSpec + wireSpec I) (Option β)}
    (hx : guardRun I A x = x)
    (hg : ∀ a, guardRun I A (g a) = g a) :
    guardRun I A (obind x g) = obind x g := by
  rw [guardRun_obind, hx]
  exact obind_congr _ fun a _ => hg a

open Classical in
theorem guardRun_queryThen_eq {A : AnsPred I} {β : Type}
    (g : I.Tag) (x : (I.dom g).denote)
    (FK : (I.cod g).denote → OracleComp (unifSpec + wireSpec I) (Option β))
    (hFK : ∀ a, A g x a → guardRun I A (FK a) = FK a) :
    guardRun I A
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A g x a then FK a else pure none) =
      ((query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
          OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
        if A g x a then FK a else pure none) := by
  have hq : (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
      OracleComp (unifSpec + wireSpec I) (I.cod g).denote) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) := by simp
  unfold guardRun
  rw [hq, run_simulateQ_ansGuard_inr, bind_assoc]
  refine bind_congr fun a => ?_
  by_cases ha : A g x a
  · simp only [ha, ↓reduceIte]
    exact hFK a ha
  · simp [ha]

theorem guardRun_loopN_eq {A : AnsPred I} {σ : Type} (o lb : ℕ)
    (FB : σ → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (σ × RAMCfg numRegs)))
    (hFB : ∀ s c, guardRun I A (FB s c) = FB s c) :
    ∀ k s c, guardRun I A (loopN (spec := wireSpec I) o lb FB k s c) = loopN o lb FB k s c
  | 0, s, c => by simp [loopN]
  | k + 1, s, c => by
    simp only [loopN]
    exact guardRun_obind_eq (hFB s _) fun sc => guardRun_loopN_eq o lb FB hFB k sc.1 _

theorem guardRun_midLoopN_eq {A : AnsPred I} {σ : Type} (o lP lb : ℕ)
    (gP : RAMCfg numRegs → RAMCfg numRegs)
    (FB : σ → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (σ × RAMCfg numRegs)))
    (hFB : ∀ s c, guardRun I A (FB s c) = FB s c) :
    ∀ k s c, guardRun I A (midLoopN (spec := wireSpec I) o lP lb gP FB k s c) =
      midLoopN o lP lb gP FB k s c
  | 0, s, c => by simp [midLoopN]
  | k + 1, s, c => by
    simp only [midLoopN]
    exact guardRun_obind_eq (hFB s _) fun sc => guardRun_midLoopN_eq o lP lb gP FB hFB k sc.1 _

theorem guardRun_loopMdl_eq {A : AnsPred I} {α : Type} (o lb : ℕ)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (post : RAMCfg numRegs → RAMCfg numRegs)
    (hFp : ∀ x c, guardRun I A (Fp x c) = Fp x c) :
    ∀ (xs : List α) c,
      guardRun I A (loopMdl (spec := wireSpec I) o lb Fp post xs c) =
        loopMdl o lb Fp post xs c
  | [], c => by simp [loopMdl]
  | x :: xs, c => by
    simp only [loopMdl]
    refine guardRun_obind_eq (hFp x _) fun bc => ?_
    cases bc.1
    · exact guardRun_loopMdl_eq o lb Fp post hFp xs _
    · simp

theorem guardRun_cfmLoopModel_eq {A : AnsPred I} {α : Type} (dst o_loop lp lm : ℕ)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : α → RAMCfg numRegs → RAMCfg numRegs) (mark : α → α)
    (hFp : ∀ u c, guardRun I A (Fp u c) = Fp u c) :
    ∀ (xs : List α) (pref : List α) (y : α) (c : RAMCfg numRegs),
      guardRun I A (cfmLoopModel dst o_loop lp lm Fp gM mark pref y xs c) =
        cfmLoopModel dst o_loop lp lm Fp gM mark pref y xs c
  | [], pref, y, c => by
    simp only [cfmLoopModel]
    refine guardRun_obind_eq (hFp y _) fun bc => ?_
    cases bc.1 <;> simp
  | z :: zs, pref, y, c => by
    simp only [cfmLoopModel]
    refine guardRun_obind_eq (hFp y _) fun bc => ?_
    cases bc.1
    · exact guardRun_cfmLoopModel_eq dst o_loop lp lm Fp gM mark hFp zs (pref ++ [y]) z _
    · simp

/-- `WireQueriesWithin` implies `WCost P` for **every** answer filter `P` (zero `P → A` needed!). -/
theorem wireQueriesWithin_imp_wCost {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ}
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, WireQueriesWithin I Q wt oa rem → WCost P (fun q => wt q.1) oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t mx ih =>
    intro rem h
    simp only [WireQueriesWithin, construct_query_bind] at h
    simp only [WCost, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v rem (h v)
    · exact ⟨h.1, fun y _ => ih y _ (h.2.2 y)⟩

/-- Additive congruence/monotonicity of `WCost` across `bind` along `supportWhere Ok`. -/
theorem wCost_bind_add_where {ι' : Type} {spec' : OracleSpec ι'}
    {Ok : ∀ q : spec'.Domain, spec'.Range q → Prop} {wt : spec'.Domain → ℕ}
    {α β γ : Type} (oa : OracleComp (unifSpec + spec') α)
    (f : α → OracleComp (unifSpec + spec') β)
    (g : α → OracleComp (unifSpec + spec') γ) (rem₂ : ℕ)
    (hfg : ∀ a ∈ supportWhere Ok oa, ∀ r, WCost Ok wt (f a) r → WCost Ok wt (g a) (r + rem₂)) :
    ∀ rem₁, WCost Ok wt (oa >>= f) rem₁ → WCost Ok wt (oa >>= g) (rem₁ + rem₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro rem₁ h
    exact hfg a (by simp [supportWhere]) rem₁ (by simpa using h)
  | query_bind t mx ih =>
    intro rem₁ h
    rw [bind_assoc] at h ⊢
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · intro v
      refine ih v (fun a ha => hfg a ?_) rem₁ (h v)
      simp only [supportWhere, construct_query_bind, Set.mem_iUnion]
      exact ⟨v, ha⟩
    · have hwt : wt q ≤ rem₁ := h.1
      refine ⟨by omega, fun y hy => ?_⟩
      have hsub : rem₁ + rem₂ - wt q = (rem₁ - wt q) + rem₂ := by omega
      rw [hsub]
      refine ih y (fun a ha => hfg a ?_) (rem₁ - wt q) (h.2 y hy)
      simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop]
      exact ⟨y, hy, ha⟩

/-- Transfer `WCost` from `runIn` on `[lo, hi)` (`rem₁`) plus tail `ramRunWithin` on normal exits
(`rem₂`) to `ramRunWithin` (`rem₁ + rem₂`). -/
theorem wCost_ramRunWithin_of_runIn_add {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)] {r : ℕ}
    (Ok : ∀ q : spec'.Domain, spec'.Range q → Prop) (wt : spec'.Domain → ℕ)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi maxTime : ℕ) :
    ∀ (F : ℕ) (c : RAMCfg r) (rem₁ rem₂ : ℕ),
      WCost Ok wt (runIn (spec := spec') w M p lo hi maxTime c) rem₁ →
      (∀ c₁, some c₁ ∈ supportWhere Ok (runIn (spec := spec') w M p lo hi maxTime c) →
        ∀ F', WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F' c₁) rem₂) →
      WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F c) (rem₁ + rem₂)
  | 0, _, rem₁, rem₂, _, _ => by rw [ramRunWithin_zero]; exact wCost_pure none (rem₁ + rem₂)
  | F + 1, c, rem₁, rem₂, hRun, hTail => by
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < maxTime
      · rw [ramRunWithin_succ]
        rw [runIn_step w M p lo hi maxTime c hR hT] at hRun hTail
        refine wCost_bind_add_where (ramStepWithin w M maxTime p c) _ _ rem₂
          (fun s hs r hr => ?_) rem₁ hRun
        cases s with
        | fault => exact wCost_pure none (r + rem₂)
        | halt out c' => exact wCost_pure (some (out, c')) (r + rem₂)
        | next c₁ =>
          have hs_raw := supportWhere_subset_support Ok _ hs
          obtain ⟨hst, -⟩ := mem_support_ramStep_of_ramStepWithin w M maxTime p c c₁ hs_raw
          have hlt : c.time < c₁.time := by
            rcases hp : p[c.pc]? with _ | instr
            · simp [ramStep, hp] at hst
            · have hpre := ramInstrPreCost_le_of_next w M p hp hst
              have hpos := ramInstrPreCost_pos w M instr c.data.regs
              omega
          dsimp only [Computational.Proofs.WordRAM.RamLib.Run.runInK] at hr
          rw [ite_eq_left hlt] at hr
          exact wCost_ramRunWithin_of_runIn_add Ok wt w M p lo hi maxTime F c₁ r rem₂ hr
            (fun c₂ hc₂ F' => hTail c₂ ((mem_supportWhere_bind Ok).2
              ⟨.next c₁, hs, by
                simpa only [Computational.Proofs.WordRAM.RamLib.Run.runInK, ite_eq_left hlt]
                  using hc₂⟩) F')
      · rw [ramRunWithin_succ, ramStepWithin_ge_maxTime w M maxTime p c hT, pure_bind]
        exact wCost_pure none (rem₁ + rem₂)
    · rw [runIn_out w M p lo hi maxTime c hR] at hTail
      exact wCost_mono (hTail c (by simp [supportWhere]) (F + 1)) (Nat.le_add_left rem₂ rem₁)

/-- Transfer `WCost` from `runIn` on `[lo, hi)` to `ramRunWithin` whenever normal exits `c₁` of
`runIn` spend `0` query weight in `ramRunWithin`. -/
theorem wCost_ramRunWithin_of_runIn {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)] {r : ℕ}
    (Ok : ∀ q : spec'.Domain, spec'.Range q → Prop) (wt : spec'.Domain → ℕ)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi maxTime F : ℕ) (c : RAMCfg r) (rem : ℕ)
    (hRun : WCost Ok wt (runIn (spec := spec') w M p lo hi maxTime c) rem)
    (hTail : ∀ c₁, some c₁ ∈ supportWhere Ok (runIn (spec := spec') w M p lo hi maxTime c) →
      ∀ F', WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F' c₁) 0) :
    WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F c) rem := by
  simpa only [Nat.add_zero] using
    wCost_ramRunWithin_of_runIn_add Ok wt w M p lo hi maxTime F c rem 0 hRun hTail

end AlreadyGuardedSec

/-! ## §3. Compiler Lift `CompOKGClean` / `GenOKCClean` / `GenOKCFClean` (`compCostAtL`) -/

section CompilerClean

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Halt-clean + `AlreadyGuarded` strengthened computation contract. -/
@[expose] def CompOKGClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : ℕ) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : ℕ) (time : Env Γ → ℕ) : Prop :=
  (∀ ρ hb, ∃ F, (∀ c, guardRun I A (F c) = F c) ∧
    CompOKGAt w M enc A p o len cm offs dst room time ρ hb F) ∧
  ∀ ρ hb, BlockExitsClean (spec := wireSpec I) P w M p o len
    (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ) (time ρ)

/-- `GenOKCF` upgraded to `CompOKGClean P`. -/
@[expose] def GenOKCFClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (F : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGClean P w M enc A p o len cm offs dst room time

/-- `GenOKC` upgraded to `CompOKGClean P`. -/
abbrev GenOKCClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (X : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  GenOKCFClean P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

/-- `PrimOKC` upgraded to `CompOKGClean P`. -/
@[expose] def PrimOKCClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {d u : Ty S} (g : Gen) (len req : ℕ)
    (cm : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ (Δ : List (Ty S)), ∃ time : Env (d :: Δ) → ℕ, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGClean P w M enc A p o len (cm Δ) offs dst room time

/-- Tag-relativized `QueryCode` clean contract. -/
@[expose] def QueryCodeCleanOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : ℕ) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKCClean (O := O) P w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

section CleanRules

variable (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

theorem CompOKGClean.toCompOKG {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompOKGClean P' w M enc A p o len cm offs dst room time) :
    CompOKG w M enc A p o len cm offs dst room time :=
  fun ρ hb => let ⟨F, _, hAt⟩ := h.1 ρ hb; ⟨F, hAt⟩

theorem CompOKGClean.mono_time {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time time' : Env Γ → ℕ}
    (h : CompOKGClean P' w M enc A p o len cm offs dst room time)
    (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompOKGClean P' w M enc A p o len cm offs dst room time' := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨F, hAG, hEq, hJ⟩ := h.1 ρ hb
    refine ⟨F, hAG, hEq, hJ.mono (fun c hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) ?_ (ht ρ)⟩
    rintro c v c' - ⟨hd, hv⟩
    exact ⟨(Mid.ofDisc hd).discipline (ht ρ) hd.2.2.2.1, hv⟩
  · exact (h.2 ρ hb).mono (fun c _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) (ht ρ)

theorem GenOKCFClean.mono {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : ℕ} {F F' : Env Γ → ℕ} {cm : Comp O I Γ t}
    (h : GenOKCFClean P' w M enc A g len req F cm) (hF : ∀ ρ, F ρ ≤ F' ρ) :
    GenOKCFClean P' w M enc A g len req F' cm :=
  ⟨h.1, let ⟨tm, hb, ok⟩ := h.2; ⟨tm, fun ρ => (hb ρ).trans (hF ρ), ok⟩⟩

theorem PrimOKCClean.mono_time {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {g : Gen} {len req : ℕ}
    {cm : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → ℕ}
    (h : PrimOKCClean P' w M enc A g len req cm Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCClean P' w M enc A g len req cm Y' :=
  ⟨h.1, fun Δ => let ⟨tm, hb, ok⟩ := h.2 Δ; ⟨tm, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩

theorem CompOKGClean.congr {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} {cm₁ cm₂ : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompOKGClean P' w M enc A p o len cm₁ offs dst room time)
    (hW : ∀ ρ, wireEval cm₁ ρ = wireEval cm₂ ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm₂ ρ → compFitsW w enc A cm₁ ρ) :
    CompOKGClean P' w M enc A p o len cm₂ offs dst room time := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨F, hAG, hEq, hJ⟩ := h.1 ρ hb
    refine ⟨F, hAG, fun c => by simp only [wireEvalA, ← hW ρ]; exact hEq c, ?_⟩
    refine hJ.mono (fun c hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩) ?_ le_rfl
    rintro c v c' - ⟨hd, hv⟩
    exact ⟨hd, by rwa [← hW ρ]⟩
  · exact (h.2 ρ hb).mono (fun c _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩) le_rfl

/-- Any `CompOKG` block whose `wireEval` has `NoInrQ` (`ret`, `sample`, etc.) is automatically
`CompOKGClean P` for **every** `P`! -/
theorem compOKGClean_of_compOKG_noInrQ {Γ : List (Ty S)} {t : Ty S} {o len : ℕ}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (hok : CompOKG w M enc A p o len cm offs dst room time)
    (hno : ∀ ρ, NoInrQ (spec := wireSpec I) (wireEval cm ρ)) :
    CompOKGClean P w M enc A p o len cm offs dst room time := by
  have hAux : ∀ ρ hb, ∃ F, (∀ c, guardRun I A (F c) = F c) ∧
      (∀ c, none ∉ support (F c)) ∧
      CompOKGAt w M enc A p o len cm offs dst room time ρ hb F := by
    intro ρ hb
    obtain ⟨F, hEq, hJ⟩ := hok ρ hb
    have hW : wireEvalA I A cm ρ = some <$> wireEval cm ρ := by
      unfold wireEvalA; exact ansGuard_run_of_noInrQ I _ (hno ρ)
    have hNoF : ∀ c, NoInrQ (spec := wireSpec I) (F c) := by
      intro c
      have h1 : NoInrQ (spec := wireSpec I) (Option.map Prod.fst <$> guardRun I A (F c)) := by
        rw [hEq c, hW]; exact (noInrQ_map_iff some _).2 (hno ρ)
      exact noInrQ_of_guardRun I _ ((noInrQ_map_iff (Option.map Prod.fst) _).1 h1)
    have hAG : ∀ c, guardRun I A (F c) = F c := fun c => guardRun_of_noInrQ I _ (hNoF c)
    refine ⟨F, hAG, fun c hn => ?_, hEq, hJ⟩
    have hm : none ∈ support (Option.map Prod.fst <$> guardRun I A (F c)) := by
      rw [hAG c, support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq c, hW, support_map] at hm
    obtain ⟨_, -, he⟩ := hm; cases he
  refine ⟨fun ρ hb => let ⟨F, hAG, _, hAt⟩ := hAux ρ hb; ⟨F, hAG, hAt⟩, fun ρ hb => ?_⟩
  obtain ⟨F, _, hnn, _, hJ⟩ := hAux ρ hb
  exact blockExitsClean_of_spec_total hJ.toBlockSpec fun c _ hc =>
    ⟨hc, fun hn => by
      have hn' := supportWhere_subset_support P _ hn
      rw [support_map] at hn'
      obtain ⟨o', ho', he⟩ := hn'
      rcases o' with _ | _
      · exact hnn c ho'
      · cases he⟩

theorem CompOKGClean_ret {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} (e : Expr O Γ t)
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : ExprOK w M enc p o len e offs dst room time) :
    CompOKGClean P w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time :=
  compOKGClean_of_compOKG_noInrQ P (CompOKG_ret e h) (fun _ => trivial)

private theorem copyFin_exitsClean {o : ℕ} (src dst : ℕ)
    (hfin : BlockAt p o (copyFin src dst)) (hb : ℕ)
    (hsrc_lt : ∀ c : RAMCfg numRegs, c.data.regs regFp + src < hb →
      c.data.regs regFp + dst < hb → hb ≤ c.data.regs regHp → Fits w (c.data.regs regHp + 6) →
      SafeAll w (copyFin src dst) c) :
    BlockExitsClean (spec := wireSpec I) P w M p o 6
      (fun c => c.data.regs regFp + src < hb ∧ c.data.regs regFp + dst < hb ∧
        hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + 6)) 6 := by
  have hS := straight_det (spec := wireSpec I) (w := w) (M := M) (copyFin src dst) hfin
  rw [copyFin_length] at hS
  exact blockExitsClean_of_det hS (fun c _ ⟨h1, h2, h3, h4⟩ => hsrc_lt c h1 h2 h3 h4)

private theorem copyFin_safe_of_hb (src dst hb : ℕ) (c : RAMCfg numRegs)
    (hs : c.data.regs regFp + src < hb) (hd : c.data.regs regFp + dst < hb)
    (hbh : hb ≤ c.data.regs regHp) (hfit : Fits w (c.data.regs regHp + 6)) :
    SafeAll w (copyFin src dst) c := by
  simp only [regFp] at hs hd
  simp [copyFin, loadSlot, storeSlot, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
    r2, r4, regFp]
  exact ⟨fits_mono hfit (by omega), fits_mono hfit (by omega),
    fits_mono hfit (by omega), fits_mono hfit (by omega)⟩

theorem CompOKGClean_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) (offs : Slots) (dst room o lc lk : ℕ)
    (tc : Env Γ → ℕ) (tk : Env (t :: Γ) → ℕ) (tK : Env Γ → ℕ) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKGClean P w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hk : CompOKGClean P w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk)
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompOKGClean P w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨Fc, hAGc, hAtc⟩ := hc.1 ρ hb
    choose Fk hAGk hAtk using fun x : t.denote => hk.1 (.cons x ρ) hb
    refine ⟨bindModel dst Fc Fk, fun c₀ => ?_,
      CompOKG_bind_of c k offs dst room o lc lk tc tk tK hroom htk ρ hb hAtc hAtk hfin⟩
    unfold bindModel
    exact guardRun_obind_eq (hAGc c₀) fun xc =>
      guardRun_obind_eq (hAGk xc.1 xc.2) fun _ => guardRun_pure A _
  · obtain ⟨Fc, _, _, hJc⟩ := hc.1 ρ hb
    have hfin' : BlockAt p ((o + lc) + lk) (copyFin (dst + 2) dst) := by
      simpa [Nat.add_assoc] using hfin
    have hFinC := copyFin_exitsClean P (M := M) (dst + 2) dst hfin' hb
      (copyFin_safe_of_hb (w := w) (dst + 2) dst hb)
    let PreK : RAMCfg numRegs → Prop := fun c₁ =>
      ∃ x ∈ gsupp I A (wireEval c ρ),
        FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk (.cons x ρ)) c₁ ∧
        compFitsW w enc A k (.cons x ρ) ∧
        Fits w (c₁.data.regs regHp + (tk (.cons x ρ) + 6))
    have hKF : BlockExitsClean (spec := wireSpec I) P w M p (o + lc) (lk + 6) PreK (tK ρ + 6) := by
      intro T c₁ hpc₁ ⟨x, hx, hP₁, hfit₁, hfit_hp₁⟩ hT
      obtain ⟨Fk, _, _, hJk⟩ := hk.1 (.cons x ρ) hb
      have hSeq := blockExitsClean_seq
        (PreA := fun d => FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
          (tk (.cons x ρ)) d ∧ compFitsW w enc A k (.cons x ρ) ∧
          Fits w (d.data.regs regHp + (tk (.cons x ρ) + 6)))
        hJk.toBlockSpec
        ((hk.2 (.cons x ρ) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
        hFinC
        (fun _ _ h => ⟨h.1, h.2.1⟩)
        (fun d c₂ _ ⟨hPk, _, hFhp⟩ _ _ ⟨_, _, hdk, _⟩ => by
          have hfp_eq := hdk.1
          have hhp_le := hdk.2.1
          have hhp_ub := hdk.2.2.1
          have hwin := hPk.2.2.2.1
          have hbh' := hPk.2.2.2.2.1
          exact ⟨by omega, by omega, by omega, fits_mono hFhp (by omega)⟩)
      exact (hSeq.mono (fun _ _ h => h) (by have := htk ρ x hx; omega))
        T c₁ hpc₁ ⟨hP₁, hfit₁, hfit_hp₁⟩ hT
    have hAll := blockExitsClean_seq
      (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧
        compFitsW w enc A (Comp.bind c k) ρ)
      hJc.toBlockSpec
      ((hc.2 ρ hb).mono
        (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
          (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
          (fits_bind.1 h.2).1⟩) le_rfl)
      hKF
      (fun c₀ _ h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega),
        (fits_bind.1 h.2).1⟩)
      (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
        have hv := (fits_bind.1 hfit₀).2 a hga
        have htka := htk ρ a hga
        have hP₁ := bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP₀ hdc hv.1
        have hhp_ub := hdc.2.2.1
        exact ⟨a, hga, hP₁, hv.2, fits_mono hP₀.2.2.2.2.2.1 (by omega)⟩)
    simpa [Nat.add_assoc] using hAll

theorem genCFClean_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) {gc gk : Gen} {lc lk rc rk : ℕ}
    {Fc : Env Γ → ℕ} {Fk : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hC : GenOKCFClean P w M enc A gc lc rc Fc c)
    (hK : GenOKCFClean P w M enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenOKCFClean P w M enc A (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeLet] at hblk
  have h1 := hblk.left.left
  have h2 := blockAt_cast (o + lc) hblk.left.right (by rw [hlC])
  have h3 := blockAt_cast (o + lc + lk) hblk.right
    (by simp only [List.length_append, hlC, hlK]; omega)
  exact CompOKGClean_bind P c k offs dst room o lc lk tc tk Y (by omega)
    (fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx))
    (okC p offs (dst + 1) (room - 1) o (by omega) h1)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2) h3

theorem genCClean_bind {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) {gc gk : Gen} {lc lk rc rk : ℕ}
    {Xc : Env Γ → ℕ} {Xk : Env (t :: Γ) → ℕ} {X : Env Γ → ℕ}
    (hC : GenOKCClean P w M enc A B gc lc rc Xc c)
    (hK : GenOKCClean P w M enc A B gk lk rk Xk k)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ)
    (hB6 : 6 ≤ B) :
    GenOKCClean P w M enc A B (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) X (Comp.bind c k) := by
  refine (genCFClean_bind P c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) hC hK
    (fun ρ x hx => by have := (hX ρ).2 x hx; omega)).mono ?_
  intro ρ
  have := (hX ρ).1
  simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
  omega

/-- Generic binder arm (`payloadCopy dst i 2` + `s` + `copyFin (dst + 3) dst`) for `caseOpt` /
`caseSum`. -/
private theorem armBindC_exitsClean {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (hb : ℕ)
    (v : t.denote) (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o i ls T : ℕ) (tS : Env (t :: Γ) → ℕ)
    (Q : RAMCfg numRegs → Prop) (hroom : 4 ≤ room) (hi : i ≤ 1)
    (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hQ : ∀ c, Q c → c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem t v
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hs : ∀ c, Q c → compFitsW w enc A cm ρ → compFitsW w enc A s (.cons v ρ))
    (hpc : BlockAt p o (payloadCopy dst i 2))
    (hS : CompOKGClean P w M enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst)) :
    BlockExitsClean (spec := wireSpec I) P w M p o (9 + ls + 6)
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c) T := by
  have keyPC : ∀ c, FramePre w enc ρ offs hb dst room T c → Q c →
      SafeAll w (payloadCopy dst i 2) c ∧ Mid dst room 0 c (execs (payloadCopy dst i 2) c) ∧
      Repr w enc hb ((execs (payloadCopy dst i 2) c).data.regs regHp)
        (execs (payloadCopy dst i 2) c).data.mem t v
        ((execs (payloadCopy dst i 2) c).data.mem
          ((execs (payloadCopy dst i 2) c).data.regs regFp + (dst + 2))) := by
    intro c hF hq
    have hpf := pre_fits hF
    obtain ⟨_, hrx⟩ := hQ c hq
    exact payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1
      hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
      (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
  have hP0 := straight_det (spec := wireSpec I) (w := w) (M := M) (payloadCopy dst i 2) hpc
  rw [payloadCopy_length] at hP0
  have hPSpec : BlockSpec (spec := wireSpec I) w M p o 9
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (fun c c' => c' = execs (payloadCopy dst i 2) c ∧
        Mid dst room 0 c c' ∧ Repr w enc hb (c'.data.regs regHp) c'.data.mem t v
          (c'.data.mem (c'.data.regs regFp + (dst + 2))))
      9 (fun c => pure (some (execs (payloadCopy dst i 2) c))) :=
    block_mono hP0 (fun c _ h => (keyPC c h.1 h.2.2).1)
      (fun c _ _ h _ ⟨hc', _⟩ => by subst hc'; exact ⟨rfl, (keyPC c h.1 h.2.2).2⟩) le_rfl
  obtain ⟨Fs, _, _, hJs⟩ := hS.1 (.cons v ρ) hb
  have hfin' : BlockAt p ((o + 9) + ls) (copyFin (dst + 3) dst) := by
    simpa [Nat.add_assoc] using hfin
  have hFinC := copyFin_exitsClean P (M := M) (dst + 3) dst hfin' hb
    (copyFin_safe_of_hb (w := w) (dst + 3) dst hb)
  have hSF : BlockExitsClean (spec := wireSpec I) P w M p (o + 9) (ls + 6)
      (fun c₁ => FramePre w enc (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3)
        (tS (.cons v ρ)) c₁ ∧ compFitsW w enc A s (.cons v ρ) ∧
        Fits w (c₁.data.regs regHp + (tS (.cons v ρ) + 6)))
      (tS (.cons v ρ) + 6) :=
    blockExitsClean_seq hJs.toBlockSpec
      ((hS.2 (.cons v ρ) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
      hFinC
      (fun _ _ h => ⟨h.1, h.2.1⟩)
      (fun c₁ c₂ _ ⟨hP₁, _, hFhp⟩ _ _ ⟨_, _, hds, _⟩ => by
        have hfp_eq := hds.1
        have hhp_le := hds.2.1
        have hhp_ub := hds.2.2.1
        have hwin := hP₁.2.2.2.1
        have hbh1 := hP₁.2.2.2.2.1
        exact ⟨by omega, by omega, by omega, fits_mono hFhp (by omega)⟩)
  have hAll := blockExitsClean_seq hPSpec
    (blockExitsClean_of_det hPSpec fun _ _ h => h)
    hSF (fun _ _ h => h)
    (fun c c₁ _ ⟨hF, hfit, hq⟩ _ _ ⟨hc₁, hm, hr⟩ => by
      subst hc₁
      have hP' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hF hm (by omega) (by omega)
        (by omega)
      obtain ⟨-, ho, -, -, -, hfit_hp0, henv0⟩ := hF
      obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
      have hFP1 : FramePre w enc (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3)
          (tS (.cons v ρ)) (execs (payloadCopy dst i 2) c) := by
        refine ⟨⟨hr, hF1⟩, ?_, hb1, hw1, hbh1, ?_, ⟨hv c hq hfit henv0, henv1⟩⟩
        · intro o' ho'
          rcases List.mem_cons.mp ho' with rfl | ho'
          · omega
          · have := ho o' ho'; omega
        · unfold Fits at hfit1 ⊢; exact Nat.lt_of_le_of_lt (by omega) hfit1
      exact ⟨hFP1, hs c hq hfit, fits_mono hfit_hp0 (by have := hm.2.2.1; omega)⟩)
  have hAll' : BlockExitsClean (spec := wireSpec I) P w M p o (9 + ls + 6)
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (9 + (tS (.cons v ρ) + 6)) := by
    simpa [Nat.add_assoc] using hAll
  exact hAll'.mono (fun _ _ h => h) (by omega)

/-- Generic two-way case (`e` + `head` + `branch (.lt r3 r2)` + else/then arms) for
`BlockExitsClean P`. -/
private theorem caseGenC_clean {Γ : List (Ty S)} {ts t : Ty S} (cm : Comp O I Γ t)
    (e : Expr O Γ ts) (bsel : Env Γ → Bool) (head : List (RAMInstr numRegs))
    (dec : (ℕ → ℕ) → ℕ → ℕ) (offs : Slots) (dst room o ls hl le lt : ℕ)
    (tS tArm : Env Γ → ℕ) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, compFitsW w enc A cm ρ → exprFitsW w enc e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hdec : ∀ (ρ : Env Γ) (hb : ℕ) (c : RAMCfg numRegs),
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      (0 < dec c.data.mem (c.data.regs regFp) ↔ bsel ρ = true))
    (hsafe : ∀ (ρ : Env Γ) (hb : ℕ) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : ℕ), bsel ρ = false →
      BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (tArm ρ))
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : ℕ), bsel ρ = true →
      BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        (tArm ρ)) :
    ∀ ρ hb, BlockExitsClean (spec := wireSpec I) P w M p o (ls + hl + (le + 2 + lt))
      (fun c => FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧
        compFitsW w enc A cm ρ)
      (tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb
  obtain ⟨gS, hSSpec⟩ := hS ρ hb (spec := wireSpec I)
  have hPreS : ∀ c : RAMCfg numRegs,
      FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ compFitsW w enc A cm ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ :=
    fun c h => ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfits ρ h.2⟩
  have hSSpec' := block_mono
    (Pre' := fun c => FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧
      compFitsW w enc A cm ρ)
    hSSpec (fun c _ h => hPreS c h) (fun _ _ _ _ _ h => h) le_rfl
  have hHSpec := straight_det (spec := wireSpec I) (w := w) (M := M) head hhead
  rw [hhl] at hHSpec
  let PreH := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (hl + (tArm ρ + 2)) c₁ ∧ compFitsW w enc A cm ρ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem ts (e.eval ρ)
      (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))
  have hHSpec' : BlockSpec (spec := wireSpec I) w M p (o + ls) hl PreH
      (fun c₁ c₂ => c₂ = execs head c₁ ∧ PreH c₁) hl
      (fun c₁ => pure (some (execs head c₁))) :=
    block_mono hHSpec
      (fun c₁ _ hc₁ => hsafe ρ hb c₁ (FramePre.mono_head hc₁.1 (by omega)) hc₁.2.2)
      (fun _ _ _ h _ hq => ⟨hq.1, h⟩) le_rfl
  let PreArm (want : Bool) := fun c : RAMCfg numRegs =>
    bsel ρ = want ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
      (c.data.mem (c.data.regs regFp + (dst + 1)))
  have hCE : BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + 1) le
      (PreArm false) (tArm ρ) :=
    fun T' c hpc hc hTm => (hE ρ hb hc.1) T' c hpc hc.2 hTm
  have hCT : BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + le + 2) lt
      (PreArm true) (tArm ρ) :=
    fun T' c hpc hc hTm => (hT ρ hb hc.1) T' c hpc hc.2 hTm
  let PreBr := fun c₂ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (tArm ρ + 2) c₂ ∧ compFitsW w enc A cm ρ ∧
    Repr w enc hb (c₂.data.regs regHp) c₂.data.mem ts (e.eval ρ)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) ∧
    c₂.data.regs r3 = 0 ∧ c₂.data.regs r2 = dec c₂.data.mem (c₂.data.regs regFp)
  have hBrEx := blockExitsClean_ite (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (o := o + (ls + hl)) (le := le) (lt := lt) (tT := tArm ρ) (tE := tArm ρ) (t := tArm ρ + 2)
    (.lt r3 r2) (Pre := PreBr) hbr hj hCT hCE
    (fun c₂ _ ⟨hF, hfit, hr, h3c, h2c⟩ hcnd => by
      have hd := hdec ρ hb c₂ hr
      simp only [condHolds, h3c, h2c, decide_eq_true_eq] at hcnd
      exact ⟨⟨hd.1 hcnd, FramePre.mono_head hF (by omega), hfit, hr⟩, by omega⟩)
    (fun c₂ _ ⟨hF, hfit, hr, h3c, h2c⟩ hcnd => by
      have hd := hdec ρ hb c₂ hr
      simp only [condHolds, h3c, h2c, decide_eq_false_iff_not] at hcnd
      have hbs : bsel ρ = false := by
        cases h : bsel ρ
        · rfl
        · exact absurd (hd.2 h) hcnd
      exact ⟨⟨hbs, FramePre.mono_head hF (by omega), hfit, hr⟩, by omega⟩)
  have hBrEx' : BlockExitsClean (spec := wireSpec I) P w M p ((o + ls) + hl)
      (le + 2 + lt) PreBr (tArm ρ + 2) := by
    simpa [Nat.add_assoc] using hBrEx
  have hHB : BlockExitsClean (spec := wireSpec I) P w M p (o + ls) (hl + (le + 2 + lt))
      PreH (hl + (tArm ρ + 2)) :=
    blockExitsClean_seq hHSpec' (blockExitsClean_of_det hHSpec' fun _ _ h => h) hBrEx'
      (fun _ _ h => h)
      (fun _ c₂ _ ⟨hF₁, hfit₁, hr₁⟩ _ _ ⟨hc₂, _⟩ => by
        subst hc₂
        refine ⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) hF₁) (by omega),
          hfit₁, ?_, h3 _, ?_⟩
        · rw [hhp, hmem, hfp]; exact hr₁
        · rw [h2, hmem, hfp])
  have hAll := blockExitsClean_seq hSSpec' (blockExitsClean_of_det hSSpec' fun _ _ h => h) hHB
    (fun _ _ h => h)
    (fun c c₁ _ ⟨hP, hfit⟩ _ _ ⟨hc₁, _, hdS⟩ => by
      subst hc₁
      have hm := (Mid.ofDisc hdS).widen (dst := dst) (room := room) (by omega) (by omega)
      exact ⟨FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega),
        hfit, disc_repr hdS⟩)
  simpa [Nat.add_assoc] using hAll

theorem CompOKGClean_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (a b : Comp O I Γ t)
    (offs : Slots) (dst room o lc la lb : ℕ) (tC tA tB : Env Γ → ℕ) (hroom : 2 ≤ room)
    (hC : ExprOK w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : CompOKGClean P w M enc A p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : CompOKGClean P w M enc A p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    CompOKGClean P w M enc A p o (lc + 4 + (lb + 2 + la)) (Comp.ite x a b) offs dst room
      (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) := by
  have hCore : CompOKGClean P w M enc A p o (lc + 4 + (lb + 2 + la)) (Comp.ite x a b) offs dst room
      (fun ρ => tC ρ + (4 + ((if x.eval ρ then tA ρ else tB ρ) + 2))) := by
    refine ⟨fun ρ hb => ?_, ?_⟩
    · obtain ⟨gX, hgX⟩ := hC ρ hb (spec := wireSpec I)
      obtain ⟨FA, hAGA, hAtA⟩ := hA.1 ρ hb
      obtain ⟨FB, hAGB, hAtB⟩ := hB.1 ρ hb
      have hAt0 := CompOKG_ite_of x a b offs dst room o lc la lb tC tA tB hroom ρ hb
        hgX hhead hbr hAtB hj hAtA
      refine ⟨iteModel dst o lc la lb (x.eval ρ) gX FA FB, fun c => ?_, ?_⟩
      · unfold iteModel
        cases x.eval ρ
        · exact guardRun_obind_eq (hAGB _) fun _ => guardRun_pure A _
        · exact hAGA _
      · refine ⟨hAt0.1, hAt0.2.mono (fun c hc => ⟨FramePre.mono_head hc.1 (by dsimp only; omega),
          hc.2⟩) ?_ (by dsimp only; omega)⟩
        rintro c v c' - ⟨hd, hv⟩
        exact ⟨(Mid.ofDisc hd).discipline (by dsimp only; omega) hd.2.2.2.1, hv⟩
    · exact caseGenC_clean P (Comp.ite x a b) x (fun ρ => x.eval ρ) (iteHead dst)
        (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
        (fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom (fun _ h => h.1) hC hhead
        (iteHead_length dst)
        (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
        (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
        (fun c => (iteHead_facts dst c).2.2.2.1)
        (fun ρ _ c hr => by
          cases hx : x.eval ρ <;> rw [hx] at hr <;>
            simp [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr <;> simp [hr])
        (fun _ _ c hF _ => by
          have hpf := pre_fits hF
          exact iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
            (by have := fits_one hF; unfold Fits at this ⊢; omega))
        hbr
        (fun ρ hb hx => (hB.2 ρ hb).mono
          (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hfit.2⟩)
          (by simp [hx]))
        hj
        (fun ρ hb hx => (hA.2 ρ hb).mono
          (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hfit.2⟩)
          (by simp [hx]))
  exact hCore.mono_time fun _ => by omega

theorem CompOKGClean_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : ℕ)
    (tE tN : Env Γ → ℕ) (tSo : Env (t :: Γ) → ℕ) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : CompOKGClean P w M enc A p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : CompOKGClean P w M enc A p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs)
      (dst + 3) (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    CompOKGClean P w M enc A p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Comp.caseOpt e n s) offs
      dst room (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) := by
  refine ⟨fun ρ hb => ?_, ?_⟩
  · obtain ⟨gS, hgS⟩ := hS ρ hb (spec := wireSpec I)
    obtain ⟨FN, hAGN, hAtN⟩ := hN.1 ρ hb
    choose FB hAGB hAtB using fun v : t.denote => hB.1 (.cons v ρ) hb
    refine ⟨caseOptModel dst o ls ln lsb (e.eval ρ) gS FN FB, fun c => ?_,
      CompOKG_caseOpt_of e n s offs dst room o ls ln lsb tE tN tSo hroom ρ hb hgS hhead hbr hAtN
        hj hpc hAtB hfin⟩
    unfold caseOptModel caseGenModel armBindModel
    rcases e.eval ρ with _ | v
    · dsimp only [Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact guardRun_obind_eq (hAGN _) fun _ => guardRun_pure A _
    · dsimp only [Option.isSome]
      simp only [↓reduceIte]
      exact guardRun_obind_eq (hAGB v _) fun _ => guardRun_pure A _
  · exact caseGenC_clean P (Comp.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst)
      (fun mem fp => mem (fp + (dst + 1))) offs dst room o ls 4 ln (9 + lsb + 6) tE
      (caseOptArm e tN tSo) (by omega) (fun _ h => h.1) hS hhead (iteHead_length dst)
      (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
      (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
      (fun c => (iteHead_facts dst c).2.2.2.1)
      (fun ρ _ c hr => by
        rcases hev : e.eval ρ with _ | v
        · rw [hev] at hr; have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr; simp [this]
        · rw [hev] at hr; have := (repr_opt_some hr).1; simp [this])
      (fun _ _ c hF _ => by
        have hpf := pre_fits hF
        exact iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
          (by have := fits_one hF; unfold Fits at this ⊢; omega))
      hbr
      (fun ρ hb hx => by
        rcases hev : e.eval ρ with _ | v
        · exact (hN.2 ρ hb).mono
            (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [caseOptArm, hev] using hF,
              by simp only [compFitsW, hev] at hfit; exact hfit.2⟩)
            (by simp [caseOptArm, hev])
        · simp [hev] at hx)
      hj
      (fun ρ hb hx => by
        rcases hev : e.eval ρ with _ | v
        · simp [hev] at hx
        · exact armBindC_exitsClean P ρ hb v (Comp.caseOpt e n s) s offs dst room
            (o + (ls + 4) + ln + 2) 0 lsb (caseOptArm e tN tSo ρ) tSo
            (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
            hroom (Nat.zero_le _) (by simp [caseOptArm, hev]; omega)
            (fun _ hq => by
              obtain ⟨-, -, hxh, hrx⟩ := repr_opt_some hq
              exact ⟨by omega, by simpa using hrx⟩)
            (fun _ _ hfit henv => by
              have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
            hpc hB hfin)

theorem CompOKGClean_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (offs : Slots)
    (dst room o ls ll lr : ℕ) (tE : Env Γ → ℕ) (tL : Env (t :: Γ) → ℕ)
    (tR : Env (u :: Γ) → ℕ) (hroom : 4 ≤ room)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : CompOKGClean P w M enc A p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : CompOKGClean P w M enc A p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    CompOKGClean P w M enc A p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Comp.caseSum e l r)
      offs dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) := by
  refine ⟨fun ρ hb => ?_, ?_⟩
  · obtain ⟨gS, hgS⟩ := hS ρ hb (spec := wireSpec I)
    choose FL hAGL hAtL using fun a : t.denote => hL.1 (.cons a ρ) hb
    choose FR hAGR hAtR using fun b : u.denote => hR.1 (.cons b ρ) hb
    refine ⟨caseSumModel dst o ls ll lr (e.eval ρ) gS FL FR, fun c => ?_,
      CompOKG_caseSum_of e l r offs dst room o ls ll lr tE tL tR hroom ρ hb hgS hhead hbr hpcL
        hAtL hfinL hj hpcR hAtR hfinR⟩
    unfold caseSumModel caseGenModel armBindModel
    rcases e.eval ρ with a | b
    · dsimp only [Sum.isRight]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact guardRun_obind_eq (guardRun_obind_eq (hAGL a _) fun _ => guardRun_pure A _)
        fun _ => guardRun_pure A _
    · dsimp only [Sum.isRight]
      simp only [↓reduceIte]
      exact guardRun_obind_eq (hAGR b _) fun _ => guardRun_pure A _
  · exact caseGenC_clean P (Comp.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst)
      (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst room o ls 7 (9 + ll + 6) (9 + lr + 6) tE
      (caseSumArm e tL tR) (by omega) (fun _ h => h.1) hS hhead (sumHead_length dst)
      (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
      (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
      (fun c => (sumHead_facts dst c).2.2.2.1)
      (fun ρ _ c hr => by
        rcases hev : e.eval ρ with a | b
        · rw [hev] at hr; have := (repr_sum_inl hr).2.2.2.1; simp [this]
        · rw [hev] at hr; have := (repr_sum_inr hr).2.2.2.1; simp [this])
      (fun ρ _ c hF hr => by
        have hpf := pre_fits hF
        have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
          rcases hev : e.eval ρ with a | b
          · rw [hev] at hr; exact (repr_sum_inl hr).2.2.1
          · rw [hev] at hr; exact (repr_sum_inr hr).2.2.1
        exact sumHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
          (by have := fits_one hF; unfold Fits at this ⊢; omega)
          (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega))
      hbr
      (fun ρ hb hx => by
        rcases hev : e.eval ρ with a | b
        · exact armBindC_exitsClean P ρ hb a (Comp.caseSum e l r) l offs dst room
            (o + (ls + 7) + 1) 1 ll (caseSumArm e tL tR ρ) tL
            (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl a)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
            hroom le_rfl (by simp only [caseSumArm, hev]; omega)
            (fun _ hq => by obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inl hq; exact ⟨by omega, hrx⟩)
            (fun _ _ hfit henv => by
              have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
            hpcL hL hfinL
        · simp [hev] at hx)
      hj
      (fun ρ hb hx => by
        rcases hev : e.eval ρ with a | b
        · simp [hev] at hx
        · exact armBindC_exitsClean P ρ hb b (Comp.caseSum e l r) r offs dst room
            (o + (ls + 7) + (9 + ll + 6) + 2) 1 lr (caseSumArm e tL tR ρ) tR
            (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr b)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
            hroom le_rfl (by simp only [caseSumArm, hev]; omega)
            (fun _ hq => by obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inr hq; exact ⟨by omega, hrx⟩)
            (fun _ _ hfit henv => by
              have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2)
            hpcR hR hfinR)

theorem genCFClean_ite_at {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ}
    {Fb Fc Fd : Env Γ → ℕ}
    (hBc : GenOKF w M enc gb lb rb Fb b)
    (hC : GenOKCFClean P w M enc A gc lc rc Fc c)
    (hD : GenOKCFClean P w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCFClean P w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B)
      (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeIte] at hblk
  have hB' := hblk.left.left.left.left.left
  have hH := blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB])
  have hbr := BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right
    (by simp only [List.length_append, hlB, iteHead_length]))
  have hD' := blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega))
  have hC' := blockAt_cast (o + (lb + 4) + ld + 2) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlB, hlD,
      iteHead_length]; omega)
  exact CompOKGClean_ite P b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) hB') hH hbr
    (okD p offs dst room _ (by omega) hD') hj (okC p offs dst room _ (by omega) hC')

theorem genCClean_ite {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ}
    {Xb Xc Xd : Env Γ → ℕ}
    (hBc : GenOK w M enc B gb lb rb Xb b)
    (hC : GenOKCClean P w M enc A B gc lc rc Xc c)
    (hD : GenOKCClean P w M enc A B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GenOKCClean P w M enc A B (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d) := by
  refine (genCFClean_ite_at P (B := B) b c d hBc hC hD hB6).mono fun ρ => ?_
  have h1 := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
  have h2 := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
  simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
  cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem genCFClean_caseOpt_at {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {ge gn gs : Gen}
    {le ln ls re rn rs : ℕ} {Fe Fn : Env Γ → ℕ} {Fs : Env (t :: Γ) → ℕ}
    (hE : GenOKF w M enc ge le re Fe e)
    (hN : GenOKCFClean P w M enc A gn ln rn Fn n)
    (hS : GenOKCFClean P w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCFClean P w M enc A (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseOptArm e tN tS ρ ≤
        Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
      unfold caseOptArm
      cases e.eval ρ with
      | none => have := hbN ρ; simp only [Option.elim]; omega
      | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
    have := hbE ρ; dsimp only; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt] at hblk
  have hE' := hblk.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 4))
    hblk.left.left.left.left.left.right (by simp only [List.length_append, hlE, iteHead_length]))
  have hN' := blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, iteHead_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega))
  have hpc := blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length]; omega)
  have hS' := blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN,
      iteHead_length, payloadCopy_length]; omega)
  have hfin := blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlN, hlS,
      iteHead_length, payloadCopy_length]; omega)
  exact CompOKGClean_caseOpt P e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr
    (okN p offs dst room _ (by omega) hN') hj hpc
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS') hfin

theorem genCClean_caseOpt {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {ge gn gs : Gen}
    {le ln ls re rn rs : ℕ} {Xe Xn : Env Γ → ℕ} {Xs : Env (t :: Γ) → ℕ}
    (hE : GenOK w M enc B ge le re Xe e)
    (hN : GenOKCClean P w M enc A B gn ln rn Xn n)
    (hS : GenOKCClean P w M enc A B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOKCClean P w M enc A B (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s) := by
  refine (genCFClean_caseOpt_at P (B := B) e n s hE hN hS hB21).mono fun ρ => ?_
  have h1 := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
  have h2 := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
  simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
  cases e.eval ρ <;> simp only [Option.elim] <;> omega

theorem genCFClean_caseSum_at {B : ℕ} {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : ℕ} {Fe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ}
    (hE : GenOKF w M enc ge le re Fe e)
    (hL : GenOKCFClean P w M enc A gl ll rl Fl l)
    (hR : GenOKCFClean P w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCFClean P w M enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ + Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]
      try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)), fun ρ => ?_, ?_⟩
  · have harm : caseSumArm e tL tR ρ ≤
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
      unfold caseSumArm
      cases e.eval ρ with
      | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
      | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
    have := hbE ρ; dsimp only; omega
  intro p offs dst room o hr hblk
  simp only [codeCaseSum] at hblk
  have hE' := hblk.left.left.left.left.left.left.left.left.left
  have hH := blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 7))
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlE, sumHead_length]))
  have hpcL := blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length]; omega)
  have hL' := blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, sumHead_length,
      payloadCopy_length]; omega)
  have hfinL := blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length]; omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6))
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega))
  have hpcR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hR' := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  have hfinR := blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlL, hlR,
      sumHead_length, payloadCopy_length, copyFin_length]; omega)
  exact CompOKGClean_caseSum P e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hE') hH hbr hpcL
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL') hfinL hj hpcR
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR') hfinR

theorem genCClean_caseSum {B : ℕ} {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : ℕ} {Xe : Env Γ → ℕ}
    {Xl : Env (t :: Γ) → ℕ} {Xr : Env (u :: Γ) → ℕ}
    (hE : GenOK w M enc B ge le re Xe e)
    (hL : GenOKCClean P w M enc A B gl ll rl Xl l)
    (hR : GenOKCClean P w M enc A B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOKCClean P w M enc A B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r) := by
  refine (genCFClean_caseSum_at P (B := B) e l r hE hL hR hB24).mono fun ρ => ?_
  have h1 := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
  have h2 := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
  simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
  cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

theorem genCClean_prim {B : ℕ} {Γ : List (Ty S)} {d u : Ty S} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : ℕ} {XE X : Env Γ → ℕ} {Y : d.denote → ℕ}
    (hE : GenOK w M enc B gE lE rE XE e)
    (hP : PrimOKCClean P w M enc A gP lP rP cmP Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKCClean P w M enc A B (codePrim gE lE gP) (lE + lP + 6)
      (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlP, hPΓ⟩ := hP
  obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6, fun ρ => ?_, ?_⟩
  · have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ
    show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ
    omega
  intro p offs dst room o hr hblk
  simp only [codePrim] at hblk
  have hE' := hblk.left.left
  have hP' := blockAt_cast (o + lE) hblk.left.right (by rw [hlE])
  have hfin := blockAt_cast (o + lE + lP) hblk.right
    (by simp only [List.length_append, hlE, hlP]; omega)
  refine CompOKGClean.congr ?_ hW hfit
  exact CompOKGClean_bind P (Comp.ret e) (cmP Γ) offs dst room o lE lP tE tP
    (fun ρ => tP (.cons (e.eval ρ) ρ)) (by omega)
    (fun _ _ hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKGClean_ret P e (okE p offs (dst + 1) (room - 1) o (by omega) hE'))
    (okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by omega) hP') hfin

/-- Any `SampCodeOK` automatically satisfies `PrimOKCClean P` (zero sampler inspection needed!). -/
theorem genCClean_sample {B : ℕ} {sc : SampCode I}
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    {Γ : List (Ty S)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {ge : Gen}
    {le re : ℕ} {Xe : Env Γ → ℕ}
    (hE : GenOK w M enc B ge le re Xe e) :
    GenOKCClean P w M enc A B (codePrim ge le (sc.gS s)) (le + sc.lS s + 6)
      (max 3 (max (re + 1) (sc.rS s + 2)))
      (fun ρ => Xe ρ + (sc.XS s (e.eval ρ) + 6)) (Comp.sample s e) := by
  have hPs : PrimOKCClean (O := O) P w M enc A (sc.gS s) (sc.lS s) (sc.rS s)
      (fun _ => Comp.sample s (.var .zero)) (fun x => B * I.smp.sCost s + sc.XS s x) := by
    obtain ⟨hl, hΔ⟩ := hsc s
    refine ⟨hl, fun Δ => ?_⟩
    obtain ⟨tm, hb, ok⟩ := hΔ Δ
    exact ⟨tm, hb, fun p offs dst room o hr hblk =>
      compOKGClean_of_compOKG_noInrQ P (ok p offs dst room o hr hblk)
        (fun _ => noInrQ_wireCoins I _)⟩
  refine genCClean_prim P e (fun _ => Comp.sample s (.var .zero)) _ hE hPs
    (fun _ => by simp [wireEval, Expr.eval]) ?_
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

theorem genCClean_query_on {B : ℕ} {U : I.Tag → Prop} {qc : QueryCode I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : ℕ} {Xe : Env Γ → ℕ}
    (hQ : QueryCodeCleanOn (O := O) P w M enc A B U qc) (hg : U g)
    (hE : GenOK w M enc B ge le re Xe e) :
    GenOKCClean P w M enc A B (codePrim ge le (qc.gQ g)) (le + qc.lQ g + 6)
      (max 3 (max (re + 1) (qc.rQ g + 2)))
      (fun ρ => Xe ρ + (qc.XQ g (e.eval ρ) + 6)) (Comp.query g e) := by
  refine genCClean_prim P e (fun _ => Comp.query g (.var .zero)) _ hE (hQ g hg)
    (fun _ => by simp only [wireEval, Expr.eval]; rfl) ?_
    (fun _ => by simp only [Comp.cost, Nat.mul_add]; omega)
  intro ρ he ⟨hx, hs⟩
  refine ⟨hx, fun x hxs => ?_⟩
  obtain rfl := eq_of_mem_gsupp_ret hxs
  exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩

/-! ### Loop templates (`iter`, `foldM`, `findM`, `anyM`, `mapM`, `consumeFirstM`) -/

theorem CompOKGClean_iter {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : ℕ)
    (tE : Env Γ → ℕ) (tb : Env (t :: Γ) → ℕ) (tK : Env Γ → ℕ) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hE : ExprOK w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKGClean P w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGClean P w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨gE, hgE⟩ := hE ρ hb (spec := wireSpec I)
    choose Fb hAGb hAtb using fun s : t.denote => hB.1 (.cons s ρ) hb
    have hOf := CompOKG_iter_of n e body offs dst room o le lb tE tb tK hroom htk ρ hb hgE
      hinit hbr hAtb hstp hjmp hfin
    refine ⟨_, fun c => ?_, hOf.1⟩
    exact guardRun_obind_eq (guardRun_loopN_eq (o + (le + 5)) (lb + 15) (iterRound dst Fb)
      (fun s d => guardRun_obind_eq (hAGb s d) fun _ => guardRun_pure A _) n _ _)
      fun _ => guardRun_pure A _
  · intro T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT
    dsimp only at hP₀ hT
    set Ttot := tE ρ + n * (tK ρ + 17) + 12
    obtain ⟨gE, hgE⟩ := hE ρ hb (spec := wireSpec I)
    choose Fb _ hAtb using fun s : t.denote => hB.1 (.cons s ρ) hb
    have hIterOf := CompOKG_iter_of n e body offs dst room o le lb tE tb tK hroom htk ρ hb hgE
      hinit hbr hAtb hstp hjmp hfin
    obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit₀
    let fsem := fun a : t.denote => wireEval body (.cons a ρ)
    have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    have hESpec := block_mono (Pre' := fun c => c = c₀) hgE
      (fun c _ hc => by subst hc; exact ⟨hPe, hfe⟩) (fun _ _ _ _ _ h => h) le_rfl
    have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit
    rw [iterInit_length] at hInSpec
    have hInSpec' := block_mono (Pre' := fun c₁ => c₁ = gE c₀) hInSpec
      (fun c₁ _ hc₁ => by
        subst hc₁
        obtain ⟨⟨-, -, -, hd⟩, -⟩ := hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)
        exact (iter_init (A := A) fsem (X := tK ρ + 17) hroom (by simp only [Ttot]; omega)
          hn hP₀ hd).1)
      (fun _ _ _ _ _ h => h) le_rfl
    have hPreSpec := seq_det hESpec hInSpec' (fun _ _ hc _ => by subst hc; rfl)
    have hRoundSpec := iterRound_JSpec n e body offs dst room o le lb tE tb tK hroom htk hstp
      ρ hb c₀ hP₀ hfit₀ hAtb
    have hRoundClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (o + (le + 5) + 1)
        (lb + 15)
        (fun c => IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧
          condHolds c (.eq r2 r3) = false)
        (tK ρ + 15) := by
      intro k s
      let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
      have hstp' : BlockAt p ((o + (le + 5) + 1) + lb) stp := by
        simpa [stp, Nat.add_assoc] using hstp
      have hStpRaw := straight_det (spec := wireSpec I) (w := w) (M := M) stp hstp'
      have hlen_stp : stp.length = 15 := by simp [stp]
      rw [hlen_stp] at hStpRaw
      have hPreB : ∀ c : RAMCfg numRegs,
          IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧
            condHolds c (.eq r2 r3) = false →
          FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3)
            (tb (.cons s ρ)) c ∧ compFitsW w enc A body (.cons s ρ) ∧ tb (.cons s ρ) ≤ tK ρ := by
        intro c ⟨hI, _⟩
        obtain ⟨hk, hs, -⟩ := id hI
        obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by omega) s hs
        exact ⟨iter_bodyPre (X := tK ρ + 17) hroom (by simp only [Ttot]; omega)
          (htk ρ _ (by omega) s hs |> fun _ => by have := htk ρ _ (by omega) s hs; omega)
          hP₀ hI hvs, hcs, htk ρ _ (by omega) s hs⟩
      exact (blockExitsClean_seq (hAtb s).2.toBlockSpec
        ((hB.2 (.cons s ρ) hb).mono (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩) le_rfl)
        (blockExitsClean_of_det hStpRaw fun _ _ h => h)
        (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩)
        (fun c c₂ _ h _ _ ⟨v, _, hd, hv⟩ => by
          have hk := h.1.1
          have hs := h.1.2.1
          have htb := htk ρ _ (by omega) s hs
          exact (iter_step fsem (X := tK ρ + 17) hroom (by simp only [Ttot]; omega) (by omega)
            hn hP₀ h.1 (hPreB c h).1 hd hv).1)).mono' (fun _ _ h => h)
        (fun c h => by have := (hPreB c h).2.2; omega)
    have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := o + (le + 5)) (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
      (Inv := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀)
      (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb)
      hbr hjmp (fun _ _ _ _ hc h => IterInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun _ _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hRoundSpec
    have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
      (p := p) (o := o + (le + 5)) (lb := lb + 15) (K := n) (.eq r2 r3)
      (Inv := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀)
      (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb)
      hbr hjmp (fun _ _ _ _ hc h => IterInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hRoundSpec hRoundClean
    have hfin' : BlockAt p ((o + (le + 5)) + (lb + 15 + 2)) (copyFin (dst + 1) dst) := by
      simpa [Nat.add_assoc] using hfin
    have hFinC := copyFin_exitsClean P (M := M) (dst + 1) dst hfin' hb
      (copyFin_safe_of_hb (w := w) (dst + 1) dst hb)
    have hLoopFin := blockExitsClean_seq hLoopSpec.toBlockSpec hLoopClean hFinC
      (fun _ _ h => h)
      (fun _ c_ex _ _ _ _ ⟨_, _, k_l, c_l, hI_l, _, hc_ex⟩ => by
        subst hc_ex
        simp only [goto_data]
        have hm := hI_l.2.2.2.2.2.2
        have hmul := mul_sub_le n k_l (tK ρ + 17)
        have hwin := hP₀.2.2.2.1
        have hbh0 := hP₀.2.2.2.2.1
        have hfit0 := hP₀.2.2.2.2.2.1
        exact ⟨by rw [hm.1]; omega, by rw [hm.1]; omega, by have := hm.2.1; omega,
          fits_mono hfit0 (by have := hm.2.2.1; simp only [Ttot] at *; omega)⟩)
    have hAll := blockExitsClean_seq hPreSpec
      (blockExitsClean_of_det hPreSpec fun _ _ h => h) hLoopFin
      (fun _ _ h => h)
      (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by subst c hc₁; exact hIterOf.2 c₀ hpc₀ hP₀ hfit₀)
    have ht_eq : (tE ρ + 5) + (loopT (fun _ => tK ρ + 15) n + 6) = Ttot := by
      rw [loopT_const, show tK ρ + 15 + 2 = tK ρ + 17 by omega]
      simp only [Ttot]; omega
    have hlen_eq : (le + 5) + ((lb + 15 + 2) + 6) = le + lb + 28 := by omega
    rw [hlen_eq, ht_eq] at hAll
    exact hAll T c₀ hpc₀ rfl hT

theorem genCClean_iter {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : ℕ} {Xe : Env Γ → ℕ}
    {Xb : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hE : GenOK w M enc B ge le re Xe e)
    (hB : GenOKCClean P w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenOKCClean P w M enc A B (codeIter n ge le gb lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + n * ((B * body.cost + Y ρ) + 17) + 12, fun ρ => ?_, ?_⟩
  · have := hbE ρ
    have hn : n * ((B * body.cost + Y ρ) + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
    have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
      simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk
  simp only [codeIter] at hblk
  have hlI := iterInit_length n dst
  have hA := hblk.left.left.left.left.left.left
  have hI := blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE])
  have hbr := BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right
    (by simp only [List.length_append, hlE, hlI]))
  have hBd := blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI]; try omega)
  have hS := blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB]
        try omega)
  have hj := BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega))
  have hF := blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlE, hlI, hlB,
          copyFin_length, iterDec_length]
        try omega)
  exact CompOKGClean_iter P n e body offs dst room o le lb tE tb (fun ρ => B * body.cost + Y ρ)
    (by omega) (fun ρ j hj' a ha => by
      have h1 := hbB (.cons a ρ); dsimp only at h1 ⊢; have h2 := hY ρ j hj' a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hA) hI hbr
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) hBd) hS hj hF

theorem CompOKGClean_foldM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (offs : Slots)
    (dst room o ll lz lf : ℕ) (tL tZ : Env Γ → ℕ) (tf : Env (t :: u :: Γ) → ℕ)
    (tK : Env Γ → ℕ) (hroom : 6 ≤ room)
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hZ : ExprOK w M enc p (o + ll) lz z offs (dst + 2) (room - 2) tZ)
    (hinit : BlockAt p (o + (ll + lz)) (listLoopInit K (dst + 1) (dst + 3)))
    (hbr : p[o + (ll + lz + 15)]? =
      some (.branch (.eq r2 r3) (o + (ll + lz + 15) + (11 + lf + 13) + 2)))
    (hpre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)))
    (hF : CompOKGClean P w M enc A p (o + (ll + lz + 15) + 12) lf f
      ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) tf)
    (hstp : BlockAt p (o + (ll + lz + 15) + 12 + lf)
      (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
    (hjmp : p[o + (ll + lz + 15) + (11 + lf + 13) + 1]? = some (.jump (o + (ll + lz + 15))))
    (hfin : BlockAt p (o + (ll + lz + 15) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst)) :
    CompOKGClean P w M enc A p o (ll + lz + lf + 47) (Comp.foldM K l z f) offs dst room
      (fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    obtain ⟨gZ, hgZ⟩ := hZ ρ hb (spec := wireSpec I)
    choose Fb hAGb hAtb using fun (x : t.denote) (acc : u.denote) =>
      hF.1 (.cons x (.cons acc ρ)) hb
    have hOf := CompOKG_foldM_of K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk ρ hb
      hgL hgZ hinit hbr hpre hAtb hstp hjmp hfin
    refine ⟨_, fun c => ?_, hOf.1⟩
    refine guardRun_obind_eq
      (guardRun_loopN_eq (o + (ll + lz + 15)) (11 + lf + 13) (foldStep Fb _ _)
        (fun s d => ?_) _ _ _)
      fun _ => guardRun_pure A _
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · exact guardRun_pure A none
    · exact guardRun_obind_eq (hAGb x acc _) fun _ => guardRun_pure A _
  · intro T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT
    dsimp only at hP₀ hT
    set L := (l.eval ρ).take K
    set Ttot := tL ρ + tZ ρ + L.length * (tK ρ + 26) + 22
    obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    obtain ⟨gZ, hgZ⟩ := hZ ρ hb (spec := wireSpec I)
    choose Fb _ hAtb using fun (x : t.denote) (acc : u.denote) =>
      hF.1 (.cons x (.cons acc ρ)) hb
    have hFoldOf := CompOKG_foldM_of K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk ρ hb
      hgL hgZ hinit hbr hpre hAtb hstp hjmp hfin
    obtain ⟨hK_fit, hfl, hfz, -⟩ := fits_foldM.1 hfit₀
    let fsem : t.denote → u.denote → OracleComp (unifSpec + wireSpec I) u.denote :=
      fun x acc => wireEval f (.cons x (.cons acc ρ))
    have hPl : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    obtain ⟨⟨hpc1, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc₀, hPl, hfl⟩ (gL c₀) (by simp)
    have hPz := fold_pre_z (tZ := tZ ρ) hroom (by simp only [Ttot]; omega) hP₀ hdL
    obtain ⟨⟨_, -, -, hdZ⟩, -⟩ := hgZ.post (gL c₀) ⟨hpc1, hPz, hfz⟩ (gZ (gL c₀)) (by simp)
    have hLSpec := block_mono (Pre' := fun c => c = c₀) hgL
      (fun c _ hc => by subst hc; exact ⟨hPl, hfl⟩) (fun _ _ _ _ _ h => h) le_rfl
    have hZSpec := block_mono (Pre' := fun c₁ => c₁ = gL c₀) hgZ
      (fun c₁ _ hc₁ => by subst hc₁; exact ⟨hPz, hfz⟩) (fun _ _ _ _ _ h => h) le_rfl
    have hLZSpec := seq_det hLSpec hZSpec (fun _ _ hc _ => by subst hc; rfl)
    have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M)
      (listLoopInit K (dst + 1) (dst + 3)) hinit
    rw [listLoopInit_length] at hInSpec
    have hInSpec' := block_mono (Pre' := fun c₂ => c₂ = gZ (gL c₀)) hInSpec
      (fun c₂ _ hc₂ => by
        subst hc₂
        exact (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK_fit
          (by simp only [Ttot, L]; omega) hP₀ hdL hdZ).1)
      (fun _ _ _ _ _ h => h) le_rfl
    have hPreSpec := seq_det hLZSpec hInSpec' (fun _ _ hc _ => by subst hc; rfl)
    have hRoundSpec := foldRound_JSpec K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk
      hpre hstp ρ hb c₀ hP₀ hfit₀ hAtb
    have hRoundClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (o + (ll + lz + 15) + 1)
        (11 + lf + 13)
        (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀
          (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
        (11 + tK ρ + 13) := by
      intro k s
      rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
      · intro _ c _ ⟨hI, _⟩ _ _ _
        exfalso
        have hd_eq := drop_sub_succ L hI.1
        have hxs := hI.2.1
        dsimp only at hxs
        rw [hd_eq] at hxs
        cases hxs
      · have hStepRaw := straight_det (spec := wireSpec I) (w := w) (M := M)
          (stepCursor (dst + 1) (dst + 4)) hpre
        rw [stepCursor_length] at hStepRaw
        let stp := copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)
        have hstp' : BlockAt p ((o + (ll + lz + 15) + 12) + lf) stp := by
          simpa [stp, Nat.add_assoc] using hstp
        have hStpRaw := straight_det (spec := wireSpec I) (w := w) (M := M) stp hstp'
        have hlen_stp : stp.length = 13 := by simp [stp]
        rw [hlen_stp] at hStpRaw
        have hStepFacts : ∀ c,
            FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀
              (k + 1) (acc, x :: xs) c →
            let c₁ := execs (stepCursor (dst + 1) (dst + 4)) c
            SafeAll w (stepCursor (dst + 1) (dst + 4)) c ∧
            FramePre w enc (.cons x (.cons acc ρ)) ((dst + 4) :: (dst + 2) :: offs) hb (dst + 5)
              (room - 5) (tf (.cons x (.cons acc ρ))) c₁ ∧
            compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
            tf (.cons x (.cons acc ρ)) ≤ tK ρ ∧
            ∀ v c₂, FrameDiscipline w enc u hb (dst + 5) (room - 5) (tf (.cons x (.cons acc ρ)))
                c₁ v c₂ →
              v ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))) →
              SafeAll w stp c₂ := by
          intro c hI
          obtain ⟨hvx, hvacc, hcf, htf_le⟩ := fold_bodyFits htk hP₀ hfit₀ hI
          obtain ⟨hsafe1, hFP1, _, _, _⟩ :=
            fold_pre_body (tf_val := tf (.cons x (.cons acc ρ))) hroom
              (by simp only [Ttot]; omega) (by omega) hP₀ hI hvx hvacc
          refine ⟨hsafe1, hFP1, hcf, htf_le, fun v c₂ hdf hv => ?_⟩
          exact (fold_post_step fsem (X := tK ρ + 26) hroom hK_fit (by simp [L])
            (by simp only [Ttot]; omega) (by omega) hP₀ hI hvx hvacc hdf hv).1
        have hScSpec := block_mono
          (Pre' := fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ)
            (tK ρ + 26) c₀ (k + 1) (acc, x :: xs) c ∧ condHolds c (.eq r2 r3) = false)
          (Post' := fun c c₁ => c₁ = execs (stepCursor (dst + 1) (dst + 4)) c ∧
            FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ)
              (tK ρ + 26) c₀ (k + 1) (acc, x :: xs) c)
          hStepRaw (fun c _ h => (hStepFacts c h.1).1)
          (fun _ _ _ h _ hq => ⟨hq.1, h.1⟩) le_rfl
        have hFStp : BlockExitsClean (spec := wireSpec I) P w M p (o + (ll + lz + 15) + 12)
            (lf + 13)
            (fun c₁ => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 4) :: (dst + 2) :: offs) hb
              (dst + 5) (room - 5) (tf (.cons x (.cons acc ρ))) c₁ ∧
              compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
              tf (.cons x (.cons acc ρ)) ≤ tK ρ ∧
              ∀ v c₂, FrameDiscipline w enc u hb (dst + 5) (room - 5)
                  (tf (.cons x (.cons acc ρ))) c₁ v c₂ →
                v ∈ gsupp I A (wireEval f (.cons x (.cons acc ρ))) → SafeAll w stp c₂)
            (tK ρ + 13) :=
          (blockExitsClean_seq (hAtb x acc).2.toBlockSpec
            ((hF.2 (.cons x (.cons acc ρ)) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
            (blockExitsClean_of_det hStpRaw fun _ _ h => h)
            (fun _ _ h => ⟨h.1, h.2.1⟩)
            (fun _ c₂ _ h _ _ ⟨v, _, hdf, hv⟩ => h.2.2.2 v c₂ hdf hv)).mono'
            (fun _ _ h => h) (fun _ h => by have := h.2.2.1; omega)
        have hSeq := blockExitsClean_seq hScSpec
          (blockExitsClean_of_det hScSpec fun _ _ h => h)
          (by simpa [Nat.add_assoc] using hFStp)
          (fun _ _ h => h)
          (fun c _ _ _ _ _ ⟨hc₁, hI⟩ => by
            subst hc₁
            have hf := hStepFacts c hI
            exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩)
        simpa [Nat.add_assoc] using hSeq
    have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (cnd := .eq r2 r3)
      (Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀)
      (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + tK ρ + 13)
      (FB := foldStep Fb (execs (stepCursor (dst + 1) (dst + 4)))
        (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3))))
      hbr hjmp (fun _ _ _ _ hc h => FoldInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun _ _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hRoundSpec
    have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
      (p := p) (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (.eq r2 r3)
      (Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀)
      (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + tK ρ + 13)
      (FB := foldStep Fb (execs (stepCursor (dst + 1) (dst + 4)))
        (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3))))
      hbr hjmp (fun _ _ _ _ hc h => FoldInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hRoundSpec hRoundClean
    have hfin' : BlockAt p ((o + (ll + lz + 15)) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst) := by
      simpa [Nat.add_assoc] using hfin
    have hFinC := copyFin_exitsClean P (M := M) (dst + 2) dst hfin' hb
      (copyFin_safe_of_hb (w := w) (dst + 2) dst hb)
    have hLoopFin := blockExitsClean_seq hLoopSpec.toBlockSpec hLoopClean hFinC
      (fun _ _ h => h)
      (fun _ c_ex _ _ _ _ ⟨_, _, k_l, c_l, hI_l, _, hc_ex⟩ => by
        subst hc_ex
        simp only [goto_data]
        have hm := hI_l.2.2.2.2.2.2.2.2
        have hmul := mul_sub_le L.length k_l (tK ρ + 26)
        have hwin := hP₀.2.2.2.1
        have hbh0 := hP₀.2.2.2.2.1
        have hfit0 := hP₀.2.2.2.2.2.1
        exact ⟨by rw [hm.1]; omega, by rw [hm.1]; omega, by have := hm.2.1; omega,
          fits_mono hfit0 (by have := hm.2.2.1; simp only [Ttot] at *; omega)⟩)
    have hPreSpec' : BlockSpec (spec := wireSpec I) w M p o (ll + lz + 15) (fun c => c = c₀)
        (fun _ c₂ => c₂ = execs (listLoopInit K (dst + 1) (dst + 3)) (gZ (gL c₀)))
        (tL ρ + tZ ρ + 15)
        (fun c => pure (some (execs (listLoopInit K (dst + 1) (dst + 3)) (gZ (gL c))))) := by
      simpa [Nat.add_assoc] using
        block_mono hPreSpec (fun _ _ h => h)
          (fun _ _ _ hc _ ⟨hc₂, _⟩ => by subst hc hc₂; rfl) le_rfl
    have hAll := blockExitsClean_seq hPreSpec'
      (blockExitsClean_of_det hPreSpec' fun _ _ h => h) hLoopFin
      (fun _ _ h => h)
      (fun c _ _ hc _ _ hc₂ => by
        subst c hc₂
        exact (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK_fit
          (by simp only [Ttot, L]; omega) hP₀ hdL hdZ).2)
    have ht_eq : (tL ρ + tZ ρ + 15) + (loopT (fun _ => 11 + tK ρ + 13) L.length + 6) = Ttot := by
      rw [loopT_const, show 11 + tK ρ + 13 + 2 = tK ρ + 26 by omega]
      simp only [Ttot]; omega
    have hlen_eq : (ll + lz + 15) + ((11 + lf + 13 + 2) + 6) = ll + lz + lf + 47 := by omega
    rw [hlen_eq, ht_eq] at hAll
    exact hAll T c₀ hpc₀ rfl hT

theorem genCClean_foldM {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {gl gz gf : Gen}
    {ll rl lz rz lf rf : ℕ} {Xl Xz : Env Γ → ℕ} {Xf : Env (t :: u :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hZ : GenOK w M enc B gz lz rz Xz z)
    (hF : GenOKCClean P w M enc A B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
    (hB26 : 26 ≤ B) :
    GenOKCClean P w M enc A B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf)
      (foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ
  obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeFoldM, foldMLen, hlL, hlZ, hlF, copyFin_length]; omega,
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) + 22,
    fun ρ => ?_, ?_⟩
  · have := hbL ρ; have := hbZ ρ
    have hlen : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hmul : ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) ≤
        K * (B * f.cost + B) + K * Y ρ := by
      calc ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26)
          ≤ K * ((B * f.cost + Y ρ) + 26) := Nat.mul_le_mul_right _ hlen
        _ ≤ K * ((B * f.cost + B) + Y ρ) := Nat.mul_le_mul_left K (by omega)
        _ = K * (B * f.cost + B) + K * Y ρ := Nat.mul_add _ _ _
    have key : B * (Comp.foldM K l z f).cost =
        B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
    beta_reduce; omega
  intro p offs dst room o hr hblk
  simp only [codeFoldM, foldMReq] at hr hblk
  have hBL := hblk.left.left.left.left.left.left.left.left
  have hBZ := blockAt_cast (o + ll) hblk.left.left.left.left.left.left.left.right (by rw [hlL])
  have hBI := blockAt_cast (o + (ll + lz)) hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlL, hlZ])
  have hBbr := BlockAt.singleton (blockAt_cast (o + (ll + lz + 15))
    hblk.left.left.left.left.left.right
    (by simp only [List.length_append, hlL, hlZ, listLoopInit_length]))
  have hBpre := blockAt_cast (o + (ll + lz + 15) + 1) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlZ,
          listLoopInit_length]; try omega)
  have hBF := blockAt_cast (o + (ll + lz + 15) + 12) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlZ,
          listLoopInit_length, stepCursor_length]; try omega)
  have hBstp := blockAt_cast (o + (ll + lz + 15) + 12 + lf) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlZ, hlF,
          listLoopInit_length, stepCursor_length]; try omega)
  have hBjmp := BlockAt.singleton (blockAt_cast (o + (ll + lz + 15) + (11 + lf + 13) + 1)
    hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlZ, hlF,
          listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length]; try omega))
  have hBfin := blockAt_cast (o + (ll + lz + 15) + (11 + lf + 13 + 2)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlZ, hlF,
          listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length]; try omega)
  simpa only [foldMLen] using
    CompOKGClean_foldM P K l z f offs dst room o ll lz lf tL tZ tf (fun ρ => B * f.cost + Y ρ)
      (by omega)
      (fun ρ j hj x hx acc hacc => by
        have h1 := hbF (.cons x (.cons acc ρ)); dsimp only at h1 ⊢
        have h2 := hY ρ j hj x hx acc hacc; omega)
      (okL p offs (dst + 1) (room - 1) o (by omega) hBL)
      (okZ p offs (dst + 2) (room - 2) (o + ll) (by omega) hBZ)
      hBI hBbr hBpre
      (okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5)
        (o + (ll + lz + 15) + 12) (by omega) hBF)
      hBstp hBjmp hBfin

private theorem loopM_blockExitsClean {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (K : ℕ) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    (offs : Slots) (dst room o ll lp : ℕ)
    (tl : Env Γ → ℕ) (tq : Env (t :: Γ) → ℕ) (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGClean P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21))))
    (ρ : Env Γ) (hb : ℕ) :
    let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
    BlockExitsClean (spec := wireSpec I) P w M p o (ll + lp + 47)
      (fun c => FramePre w enc ρ offs hb dst room Td c ∧
        (Fits w K ∧ exprFitsW w enc l ρ ∧
          ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A q (.cons x ρ)))
      Td := by
  dsimp only
  let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  let Lt := (l.eval ρ).take K
  let tp0 : t.denote → ℕ := fun x => tq (.cons x ρ)
  let f : t.denote → OracleComp (unifSpec + wireSpec I) Bool := fun x => wireEval q (.cons x ρ)
  let oL := o + (ll + 21)
  let lb := lp + 24
  intro T c₀ hpc₀ ⟨hP0, hK, hfl, hfq⟩ hT
  have hTd_sum : tl ρ + (Lt.map tp0).sum ≤ Td := by
    have := Computational.Proofs.WordRAM.Compile.CompLoops.sum_map_le_add tp0 26 Lt
    dsimp only [Td, Lt, loopX, tp0, Ty.denote] at this ⊢; omega
  have hKLt : Lt.length ≤ K := by simp [Lt]
  have hvLt : ∀ x ∈ Lt, ValFitsW w enc t x :=
    fun x hx => (exprFitsW_val w enc l ρ hP0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  choose Fq _ hAtq using fun x : t.denote => hQ.1 (.cons x ρ) hb
  have hJq := fun x => (hAtq x).2
  have hPre_l : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tl ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP0
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  have hLSpec := block_mono (Pre' := fun c => c = c₀) hgL
    (fun c _ hc => by subst hc; exact ⟨hPre_l, hfl⟩) (fun _ _ _ _ _ h => h) le_rfl
  have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (loopPre K dst) hpre
  rw [loopPre_length] at hPreRaw
  let PreLoop1 : RAMCfg numRegs → Prop := fun c₁ =>
    c₁ = gL c₀ ∧ FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c₀ (l.eval ρ) c₁
  have hPreSpec := block_mono (Pre' := PreLoop1)
    (Post' := fun _ c₂ => c₂ = execs (loopPre K dst) (gL c₀) ∧
      FrameDiscipline w enc (.list t) hb (dst + 1) (room - 1) (tl ρ) c₀ (l.eval ρ) (gL c₀))
    hPreRaw
    (fun _ _ ⟨_, hdL⟩ => (loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).1)
    (fun _ _ _ h _ hq => by obtain ⟨rfl, hdL⟩ := h; exact ⟨hq.1, hdL⟩) le_rfl
  let Inv := LoopMInv w enc A isFind f Lt tp0 hb dst room (tl ρ) c₀
  have hBodySpec := loopM_body isFind K q ρ offs Lt tp0 hroom hTd_sum hK hKLt hP0 hvLt hfq hJq hpost
  have hPostRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (loopPost isFind dst) hpost
  rw [loopPost_length] at hPostRaw
  have hBodyClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (oL + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c (.lt rN rOne) = false)
      (bodyT tp0 Lt k) := by
    intro k s
    rcases s with ⟨xs, r⟩
    rcases r with _ | a
    · rcases xs with _ | ⟨x, xs'⟩
      · intro _ _ _ ⟨hI, _⟩ _ _ _; exfalso; have := hI.1; simp at this
      · let PreB0 : RAMCfg numRegs → Prop := fun c =>
          Inv (k + 1) (x :: xs', none) c ∧ condHolds c (.lt rN rOne) = false
        have hxLt : ∀ c, PreB0 c → x ∈ Lt ∧ bodyT tp0 Lt k = tp0 x + 24 := fun c h => by
          obtain ⟨x', xs'', he, hx, hbt⟩ := loopM_bodyIn h.1 h.2
          simp only [Prod.mk.injEq, List.cons.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, -⟩ := he; exact ⟨hx, hbt⟩
        have hPreQ : ∀ c, PreB0 c →
            FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5) (tp0 x) c ∧
              compFitsW w enc A q (.cons x ρ) :=
          fun c h => ⟨loopM_bodyPre hroom hTd_sum hP0 h.1 (hvLt x (hxLt c h).1),
            hfq x (hxLt c h).1⟩
        have hSeq := blockExitsClean_seq (PreA := PreB0) (hJq x).toBlockSpec
          ((hQ.2 (.cons x ρ) hb).mono (fun c _ h => hPreQ c h) le_rfl)
          (blockExitsClean_of_det hPostRaw fun _ _ h => h)
          (fun c _ h => hPreQ c h)
          (fun c _ _ h _ _ ⟨b, _, hd, hg⟩ =>
            (loopM_step isFind f tp0 hroom hTd_sum hK hKLt hP0 h.1 hd hg).1)
        exact hSeq.mono' (fun _ _ h => h) (fun c h => by rw [(hxLt c h).2])
    · intro _ c _ ⟨hI, hcnd⟩ _ _ _
      obtain ⟨-, -, ho1, hrN, -⟩ := hI
      simp [condHolds, hrN, ho1] at hcnd
  have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (o := oL) (lb := lb) (K := Lt.length) (.lt rN rOne)
    (Inv := Inv) (s0 := fun _ => (Lt, none)) (tB := bodyT tp0 Lt)
    (FB := stepFB Fq (execs (loopPost isFind dst)))
    hbr hjmp (fun _ _ _ _ hc h => LoopMInv.data hc h)
    (fun s c h => by
      rcases s with ⟨_, _ | _⟩ <;> (obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]))
    hBodySpec hBodyClean
  have hS2 := blockExitsClean_seq hPreSpec
    (blockExitsClean_of_det hPreSpec fun _ _ h => h) hLoopClean
    (fun _ _ h => h)
    (fun _ _ _ ⟨hc₁, _⟩ _ _ ⟨hc₂, hdL⟩ => by
      subst hc₁ hc₂
      exact (loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL).2)
  have hS1 := blockExitsClean_seq hLSpec
    (blockExitsClean_of_det hLSpec fun _ _ h => h) hS2
    (fun _ _ h => h)
    (fun _ _ _ hc _ _ ⟨hc₁, _, hdL⟩ => by subst hc hc₁; exact ⟨rfl, hdL⟩)
  have ht_eq : tl ρ + (21 + loopT (bodyT tp0 Lt) Lt.length) = Td := by
    rw [Computational.Proofs.WordRAM.Compile.CompLoops.loopT_bodyT]
    simp only [Td, Lt, loopX, tp0]; omega
  have hlen_eq : ll + (21 + (lb + 2)) = ll + lp + 47 := by simp only [lb]; omega
  rw [hlen_eq, ht_eq] at hS1
  exact hS1 T c₀ hpc₀ rfl hT

theorem CompOKGClean_findM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : ℕ)
    (tl : Env Γ → ℕ) (tq : Env (t :: Γ) → ℕ) (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGClean P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost true dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGClean P w M enc A p o (ll + lp + 47) (Comp.findM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) := by
  refine ⟨fun ρ hb => ?_, loopM_blockExitsClean P true K l q offs dst room o ll lp tl tq hroom hL
    hpre hbr hQ hpost hjmp⟩
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  choose Fq hAGq hAtq using fun x : t.denote => hQ.1 (.cons x ρ) hb
  refine ⟨findMModel K dst o ll lp ((l.eval ρ).take K) gL Fq, fun c => ?_,
    CompOKG_findM_of K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hAtq hpost hjmp⟩
  unfold findMModel loopMModel
  exact guardRun_loopMdl_eq _ _ Fq _ hAGq _ _

theorem CompOKGClean_anyM {Γ : List (Ty S)} {t : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (q : Comp O I (t :: Γ) .bool) (offs : Slots) (dst room o ll lp : ℕ)
    (tl : Env Γ → ℕ) (tq : Env (t :: Γ) → ℕ) (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGClean P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost false dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21)))) :
    CompOKGClean P w M enc A p o (ll + lp + 47) (Comp.anyM K l q) offs dst room
      (fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)) := by
  refine ⟨fun ρ hb => ?_, loopM_blockExitsClean P false K l q offs dst room o ll lp tl tq hroom hL
    hpre hbr hQ hpost hjmp⟩
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  choose Fq hAGq hAtq using fun x : t.denote => hQ.1 (.cons x ρ) hb
  refine ⟨anyMModel K dst o ll lp ((l.eval ρ).take K) gL Fq, fun c => ?_,
    CompOKG_anyM_of K l q offs dst room o ll lp tl tq hroom ρ hb hgL hpre hbr hAtq hpost hjmp⟩
  unfold anyMModel loopMModel
  rw [guardRun_map_eq, guardRun_loopMdl_eq _ _ Fq _ hAGq]

theorem genCClean_findM {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) {gl gp : Gen}
    {ll rl lp rp : ℕ} {Xl : Env Γ → ℕ} {Xq : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hQ : GenOKCClean P w M enc A B gp lp rp Xq q)
    (hB26 : 26 ≤ B) :
    GenOKCClean P w M enc A B (codeFindM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ)))
      (Comp.findM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlQ, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeFindM, codeLoopM, hlL, hlQ]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, ?_⟩
  intro p offs dst room o hr hblk
  obtain ⟨bL, bpre, bbr, bQ, bpost, bjmp⟩ := codeLoopM_blocks hlL hlQ hblk
  exact CompOKGClean_findM P K l q offs dst room o ll lp tl tq (by omega)
    (okL p offs (dst + 1) (room - 1) o (by omega) bL) bpre bbr
    (okQ p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ)
    bpost bjmp

theorem genCClean_anyM {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) {gl gp : Gen}
    {ll rl lp rp : ℕ} {Xl : Env Γ → ℕ} {Xq : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hQ : GenOKCClean P w M enc A B gp lp rp Xq q)
    (hB26 : 26 ≤ B) :
    GenOKCClean P w M enc A B (codeAnyM K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ)))
      (Comp.anyM K l q) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlQ, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeAnyM, codeLoopM, hlL, hlQ]; try omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, ?_⟩
  intro p offs dst room o hr hblk
  obtain ⟨bL, bpre, bbr, bQ, bpost, bjmp⟩ := codeLoopM_blocks hlL hlQ hblk
  exact CompOKGClean_anyM P K l q offs dst room o ll lp tl tq (by omega)
    (okL p offs (dst + 1) (room - 1) o (by omega) bL) bpre bbr
    (okQ p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ)
    bpost bjmp

theorem CompOKGClean_mapM {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ll lf : ℕ) (tl : Env Γ → ℕ)
    (tf : Env (t :: Γ) → ℕ) (hroom : 4 ≤ room)
    (hL : ExprOK w M enc p o ll l offs dst room tl)
    (hinit : BlockAt p (o + ll) (mapMInitPre K dst))
    (hpush : BlockAt p (o + (ll + 15)) mapMPushTail)
    (hbr : p[o + (ll + 15) + 8]? = some (.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))))
    (hpre : BlockAt p (o + (ll + 15) + 9) mapMPre)
    (hF : CompOKGClean P w M enc A p (o + (ll + 15) + 11) lf f ((dst + 3) :: offs) (dst + 4)
      (room - 4) tf)
    (hpost : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst))
    (hjmp : p[o + (ll + 15) + 9 + (2 + lf + 14)]? = some (.jump (o + (ll + 15))))
    (hexit : BlockAt p (o + (ll + 15) + (lf + 26)) (mapMExitCode (o + (ll + 15) + (lf + 26)))) :
    CompOKGClean P w M enc A p o (ll + lf + 52) (Comp.mapM K l f) offs dst room
      (fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length +
        loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    choose Fb hAGb hAtb using fun x : t.denote => hF.1 (.cons x ρ) hb
    have hOf := CompOKG_mapM_of K l f offs dst room o ll lf tl tf hroom ρ hb hgL hinit hpush hbr
      hpre hAtb hpost hjmp hexit
    refine ⟨mapMModel K dst o ll lf ((l.eval ρ).take K) gL Fb, fun c => ?_, hOf.1⟩
    unfold mapMModel
    refine guardRun_obind_eq
      (guardRun_midLoopN_eq _ 8 _ _ (mapRound dst Fb) (fun s d => ?_) _ _ _)
      fun _ => guardRun_pure A _
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · exact guardRun_pure A none
    · exact guardRun_obind_eq (hAGb x _) fun _ => guardRun_pure A _
  · intro T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT
    dsimp only at hP₀ hT
    set L := (l.eval ρ).take K
    set n := L.length
    set fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote :=
      fun x => wireEval f (.cons x ρ)
    set tfM : t.denote → ℕ := fun x => tf (.cons x ρ)
    set Ttot := tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35
    change c₀.time + Ttot ≤ T at hT
    have hT_bound : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot := by
      simp only [Ttot, n, L, loopX]; omega
    set oJ := o + (ll + 15)
    set lb := (2 + lf) + 14
    set oE := oJ + (8 + lb + 2)
    have hoE_eq : o + (ll + 15) + (lf + 26) = oE := by simp only [oE, oJ, lb]; omega
    obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    choose Fb _ hAtb using fun x : t.denote => hF.1 (.cons x ρ) hb
    have hMapOf := CompOKG_mapM_of K l f offs dst room o ll lf tl tf hroom ρ hb hgL hinit hpush hbr
      hpre hAtb hpost hjmp hexit
    obtain ⟨hK_fit, hfl, _⟩ := fits_mapM.1 hfit₀
    have hPl : FramePre w enc ρ offs hb dst room (tl ρ) c₀ := FramePre.mono_head hP₀ (by omega)
    obtain ⟨⟨_, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc₀, hPl, hfl⟩ (gL c₀) (by simp)
    have hLSpec := block_mono (Pre' := fun c => c = c₀) hgL
      (fun c _ hc => by subst hc; exact ⟨hPl, hfl⟩) (fun _ _ _ _ _ h => h) le_rfl
    have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (mapMInitPre K dst) hinit
    rw [mapMInitPre_length] at hInSpec
    have hInSpec' := block_mono (Pre' := fun c₁ => c₁ = gL c₀) hInSpec
      (fun c₁ _ hc₁ => by
        subst hc₁
        exact (mapM_init (A := A) (u := u) fM tfM hroom (by omega) hK_fit hP₀ hdL).1)
      (fun _ _ _ _ _ h => h) le_rfl
    have hPreSpec := seq_det hLSpec hInSpec' (fun _ _ hc _ => by subst hc; rfl)
    have hPushRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPushTail hpush
    rw [mapMPushTail_length] at hPushRaw
    have hPushB : ∀ k s, BlockSpec (spec := wireSpec I) w M p oJ 8
        (MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s)
        (fun c c' => c' = execs mapMPushTail c ∧
          MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ k s c')
        8 (fun c => pure (some (execs mapMPushTail c))) := by
      intro k s
      exact block_mono hPushRaw
        (fun c _ h => (mapM_push hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ h).1)
        (fun c _ _ h _ hq => ⟨hq.1, hq.1 ▸ (mapM_push hroom
          (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ h).2⟩) le_rfl
    have hBodySpec := mapMRound_JSpec K l f offs dst room o ll lf tl tf hroom hpre hpost ρ hb c₀
      hP₀ hfit₀ hAtb
    have hBodyClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (oJ + 8 + 1) lb
        (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) s c ∧
          condHolds c (.eq r2 r3) = false)
        (roundTime L tfM 16 k) := by
      intro k s
      rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
      · intro _ _ _ ⟨hI, _⟩ _ _ _
        exfalso
        have hd_eq := drop_sub_succ L hI.1
        have hxs := hI.2.2.1
        dsimp only at hxs
        rw [hd_eq] at hxs
        cases hxs
      · have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPre
          (blockAt_cast (oJ + 8 + 1) hpre (by simp only [oJ]))
        rw [mapMPre_length] at hPreRaw
        have hPreRSpec : BlockSpec (spec := wireSpec I) w M p (oJ + 8 + 1) 2
            (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c ∧
              condHolds c (.eq r2 r3) = false)
            (fun c c₁ => c₁ = execs mapMPre c ∧
              MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c)
            2 (fun c => pure (some (execs mapMPre c))) :=
          block_mono hPreRaw (fun c _ _ => mapMPre_safe c)
            (fun _ _ _ h _ hq => ⟨hq.1, h.1⟩) le_rfl
        have hpost' : BlockAt p ((o + (ll + 15) + 11) + lf) (mapMPostA dst) :=
          blockAt_cast _ hpost (by omega)
        have hPostRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (mapMPostA dst) hpost'
        rw [mapMPostA_length] at hPostRaw
        have hFPost : BlockExitsClean (spec := wireSpec I) P w M p ((oJ + 8 + 1) + 2) (lf + 14)
            (fun c₁ => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4)
              (tfM x) c₁ ∧ compFitsW w enc A f (.cons x ρ) ∧
              (∀ v c₂, FrameDiscipline w enc u hb (dst + 4) (room - 4) (tfM x) c₁ v c₂ →
                v ∈ gsupp I A (wireEval f (.cons x ρ)) → SafeAll w (mapMPostA dst) c₂))
            (tfM x + 14) := by
          have ho_eq : (oJ + 8 + 1) + 2 = o + (ll + 15) + 11 := by simp only [oJ]
          rw [ho_eq]
          exact blockExitsClean_seq (hAtb x).2.toBlockSpec
            ((hF.2 (.cons x ρ) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) le_rfl)
            (blockExitsClean_of_det hPostRaw fun _ _ h => h)
            (fun _ _ h => ⟨h.1, h.2.1⟩)
            (fun _ c₂ _ h _ _ ⟨v, _, hdf, hv⟩ => h.2.2 v c₂ hdf hv)
        have hAllR := blockExitsClean_seq hPreRSpec
          (blockExitsClean_of_det hPreRSpec fun _ _ h => h) hFPost
          (fun _ _ h => h)
          (fun c _ _ _ _ _ ⟨hc₁, hI⟩ => by
            subst hc₁
            obtain ⟨_, _, hFP_b, hcf_b, hm1, _, hcnt1, hch1, hrc1⟩ :=
              mapM_bodyPre hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ hfit₀ hI
            refine ⟨hFP_b, hcf_b, fun v c₂ hdf hv => ?_⟩
            exact (mapM_postA fM hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ hI hm1
              hcnt1 hch1 hrc1 hdf hv).1)
        have hAllR' : BlockExitsClean (spec := wireSpec I) P w M p (oJ + 8 + 1) lb
            (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c ∧
              condHolds c (.eq r2 r3) = false)
            (2 + (tfM x + 14)) := by
          simpa [lb, Nat.add_assoc] using hAllR
        refine hAllR'.mono' (fun _ _ h => h) (fun _ ⟨hI, _⟩ => ?_)
        have hd_eq := drop_sub_succ L hI.1
        have hlt_idx : L.length - (k + 1) < L.length := by have := hI.1; omega
        have hx_eq : x = L[L.length - (k + 1)]'hlt_idx := by
          have hxs := hI.2.2.1
          dsimp only at hxs
          rw [hd_eq] at hxs
          exact (List.cons.inj hxs).1
        simp only [roundTime, hd_eq, ← hx_eq]; omega
    have hbr' : p[oJ + 8]? = some (.branch (.eq r2 r3) (oJ + (8 + lb + 2))) := by
      simpa only [oJ, oE, hoE_eq] using hbr
    have hjmp' : p[oJ + 8 + 1 + lb]? = some (.jump oJ) := by
      have heq : o + (ll + 15) + 9 + (2 + lf + 14) = oJ + 8 + 1 + lb := by simp only [oJ, lb]
      exact heq ▸ hjmp
    have hLoopSpec := JSpec_midLoopN (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := oJ) (lP := 8) (lb := lb) (K := n) (cnd := .eq r2 r3)
      (PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀)
      (Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀)
      (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16)
      (FB := mapRound dst Fb)
      hPushB hbr' hjmp'
      (fun _ _ _ _ hc h => MapPreJ.data hc h)
      (fun _ _ _ _ hc h => MapInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun _ _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hBodySpec
    have hLoopClean := blockExitsClean_midLoop (spec := wireSpec I) (P := P) (w := w) (M := M)
      (p := p) (o := oJ) (lP := 8) (lb := lb) (K := n) (.eq r2 r3)
      (PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀)
      (Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀)
      (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16)
      (FB := mapRound dst Fb)
      hPushB hbr' hjmp'
      (fun _ _ _ _ hc h => MapPreJ.data hc h)
      (fun _ _ _ _ hc h => MapInv.data hc h)
      (fun _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      (fun _ _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
      hBodySpec hBodyClean
    have hexit' : BlockAt p oE (mapMExitCode oE) := hoE_eq ▸ hexit
    have hExitClean : BlockExitsClean (spec := wireSpec I) P w M p oE 11
        (fun c_e => ∃ s : List u.denote × List t.denote,
          MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ 0 s c_e)
        (9 * n + 11) := by
      intro T' c_e hpc_e ⟨s_e, hI0⟩ hT'
      have hExS := mapM_exit_spec (I := I) (M := M) (A := A) (fM := fM) (p := p) (oE := oE)
        (acc := s_e.1) (xs := s_e.2) hroom hT_bound hP₀ hexit'
      exact (blockExitsClean_of_det (P := P) hExS (fun _ _ h => h)) T' c_e hpc_e hI0 hT'
    have hLoopExit := blockExitsClean_seq hLoopSpec.toBlockSpec hLoopClean hExitClean
      (fun _ _ h => h)
      (fun _ _ _ _ _ _ ⟨s_e, _, c₁, hI0, hc_e⟩ => by
        subst hc_e
        exact ⟨s_e, MapInv.data (goto_data c₁ oE).symm hI0⟩)
    have hAll := blockExitsClean_seq hPreSpec
      (blockExitsClean_of_det hPreSpec fun _ _ h => h) hLoopExit
      (fun _ _ h => h)
      (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by subst c hc₁; exact hMapOf.2 c₀ hpc₀ hP₀ hfit₀)
    have hrt_eq : (fun k => roundTime L tfM 16 k + 8) = roundTime L tfM 24 := by
      funext k; unfold roundTime; split <;> omega
    have hloop_tm : loopT (fun k => roundTime L tfM 16 k + 8) n =
        1 + n * 26 + loopX K (l.eval ρ) tfM := by
      rw [hrt_eq]; exact loopT_loopX K (l.eval ρ) tfM 24
    have hlen_eq : (ll + 15) + ((8 + lb + 2) + 11) = ll + lf + 52 := by simp only [lb]; omega
    rw [hlen_eq] at hAll
    change ∀ o_res ∈ _, CleanExit _ (c₀.time + Ttot) o_res
    exact (hAll.mono (fun _ _ h => h) (by rw [hloop_tm]; simp only [Ttot]; omega)) T c₀ hpc₀ rfl hT

theorem genCClean_mapM {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (K : ℕ) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : ℕ}
    {Xl : Env Γ → ℕ} {Xf : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hF : GenOKCClean P w M enc A B gf lf rf Xf f)
    (hB35 : 35 ≤ B) :
    GenOKCClean P w M enc A B (codeMapM K gl ll gf lf) (mapMLen K ll lf) (mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ)))
      (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeMapM, mapMLen, hlL, hlF]; omega,
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length +
      loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35,
    fun ρ => ?_, ?_⟩
  · have := hbL ρ
    have hlen : ((l.eval ρ).take K).length ≤ K := List.length_take_le K (l.eval ρ)
    have hsum := map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ))
      (B * f.cost) (fun x => by have := hbF (.cons x ρ); dsimp only at this ⊢; omega)
      ((l.eval ρ).take K)
    have hmul : 35 * ((l.eval ρ).take K).length + ((l.eval ρ).take K).length * (B * f.cost) ≤
        K * (B * f.cost + B) := by
      calc 35 * ((l.eval ρ).take K).length + ((l.eval ρ).take K).length * (B * f.cost)
          = ((l.eval ρ).take K).length * (B * f.cost + 35) := by ring
        _ ≤ K * (B * f.cost + 35) := Nat.mul_le_mul_right _ hlen
        _ ≤ K * (B * f.cost + B) := Nat.mul_le_mul_left K (by omega)
    have key : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost + B) + B := by
      simp only [Comp.cost]; ring
    simp only [loopX] at hsum ⊢; omega
  intro p offs dst room o hr hblk
  simp only [mapMReq] at hr
  simp only [codeMapM] at hblk
  have h1 := hblk.left.left.left.left.left.left.left.left
  have h2 := blockAt_cast (o + ll) hblk.left.left.left.left.left.left.left.right (by rw [hlL])
  have h3 := blockAt_cast (o + (ll + 15)) hblk.left.left.left.left.left.left.right
    (by rw [List.length_append, hlL, mapMInitPre_length])
  have h4 := BlockAt.singleton (blockAt_cast (o + (ll + 15) + 8)
    hblk.left.left.left.left.left.right
    (by rw [List.length_append, List.length_append, hlL, mapMInitPre_length,
      mapMPushTail_length]; try omega))
  have h5 := blockAt_cast (o + (ll + 15) + 9) hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL,
      mapMInitPre_length, mapMPushTail_length]; try omega)
  have h6 := blockAt_cast (o + (ll + 15) + 11) hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL,
      mapMInitPre_length, mapMPushTail_length, mapMPre_length]; try omega)
  have h7 := blockAt_cast (o + (ll + 15) + 11 + lf) hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlF,
      mapMInitPre_length, mapMPushTail_length, mapMPre_length]; try omega)
  have h8 := BlockAt.singleton (blockAt_cast (o + (ll + 15) + 9 + (2 + lf + 14)) hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlF,
      mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length]; try omega))
  have h9 := blockAt_cast (o + (ll + 15) + (lf + 26)) hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlF,
      mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length]; try omega)
  exact CompOKGClean_mapM P K l f offs dst room o ll lf tl tf (by omega)
    (okL p offs dst room o (by omega) h1) h2 h3 h4 h5
    (okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + (ll + 15) + 11) (by omega) h6)
    h7 h8 h9

/-- Helper for straight-line safe blocks inside `[lo, hi)` with explicit time tracking. -/
private theorem runInOrHalt_det_sub_clean {lo hi a la tA Tlim pc_end t_end : ℕ}
    {Pre : RAMCfg numRegs → Prop} {Post : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {g : RAMCfg numRegs → RAMCfg numRegs}
    (hsub : lo ≤ a ∧ a + la ≤ hi)
    (hSpec : BlockSpec (spec := wireSpec I) w M p a la Pre Post tA
      (fun c => pure (some (g c))))
    {c : RAMCfg numRegs} (hpc : c.pc = a) (hPre : Pre c) (htA : c.time + tA ≤ Tlim)
    (hNext : (g c).pc = a + la → (g c).time ≤ c.time + tA → Post c (g c) →
      ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Tlim (g c)),
        CleanExit pc_end t_end o_res) :
    ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Tlim c),
      CleanExit pc_end t_end o_res := by
  intro o_res hm
  rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := a) (b := a + la) Tlim hsub c] at hm
  refine cleanExit_obind ((blockExitsClean_of_det (P := P) hSpec fun _ _ h => h) Tlim c hpc hPre htA)
    (fun c₁ hr₁ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
  have hc₁_r := supportWhere_subset_support P _
    ((mem_supportWhere_runInOrHalt_inl_iff P w M p a (a + la) Tlim c c₁).1 hr₁)
  rw [hSpec.run c ⟨hpc, hPre⟩ Tlim htA, support_pure, Set.mem_singleton_iff,
    Option.some.injEq] at hc₁_r
  subst hc₁_r
  dsimp only at hm₂
  have hp := hSpec.post c ⟨hpc, hPre⟩ (g c) (by simp)
  exact hNext hpc₁ htm₁ hp.1.2 o_res₂ hm₂

/-- Clean found-branch helper (`mk` at `o_found` + `foundTail` at `o_found + lm`) for
`consumeFirstM`. -/
private theorem cfmFound_clean {Γ : List (Ty S)} {t : Ty S}
    {mk : Expr O (t :: Γ) t} {tm : Env (t :: Γ) → ℕ}
    {ρ : Env Γ} {offs : Slots} {hb dst room o ll lp lm s tp_y Td T t_rem : ℕ}
    {pref xs : List t.denote} {y : t.denote} {c₀ c₂ : RAMCfg numRegs}
    (hroom : 7 ≤ room)
    (hPre0 : FramePre w enc ρ offs hb dst room Td c₀)
    (hfitL : Fits w (pref ++ (y :: xs)).length)
    (hm₂ : Mid dst room (s + tp_y) c₀ c₂)
    (hry₂ : Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t y
      (c₂.data.mem (c₂.data.regs regFp + (dst + 5))))
    (hvy : ValFitsW w enc t y) (hmk_y : exprFitsW w enc mk (.cons y ρ))
    (hs_m : s + tp_y + tm (.cons y ρ) + 30 + 10 * pref.length ≤ Td)
    (ht_rem : tm (.cons y ρ) + (30 + 10 * pref.length) ≤ t_rem)
    (hT : (goto c₂ (o + ll + 65 + lp)).time + t_rem ≤ T)
    (hs2₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length)
    (hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length)
    (hcL₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: xs))
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))))
    (hcxs₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs
      (c₂.data.mem (c₂.data.regs regFp + (dst + 3))))
    (hM : ExprOK w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm))) :
    ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p
        (o + ll + 23) (o + (ll + lp + lm + 104)) T (goto c₂ (o + ll + 65 + lp))),
      CleanExit (o + (ll + lp + lm + 104)) ((goto c₂ (o + ll + 65 + lp)).time + t_rem) o_res := by
  set o_loop := o + ll + 23
  set o_found := o + ll + 65 + lp
  set o_end := o + (ll + lp + lm + 104)
  set c₃ := goto c₂ o_found
  obtain ⟨gMy, hgMy⟩ := hM (.cons y ρ) hb (spec := wireSpec I)
  have hm₂_c₃ : Mid dst room (s + tp_y) c₀ c₃ := hm₂
  have hPre_m : FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
      (tm (.cons y ρ)) c₃ :=
    child_framePre hroom (by omega) hPre0 hm₂_c₃ hry₂ hvy
  refine runInOrHalt_det_sub_clean P
    (lo := o_loop) (hi := o_end) (a := o_found) (la := lm)
    ⟨by simp only [o_loop, o_found]; omega, by simp only [o_found, o_end]; omega⟩
    hgMy rfl ⟨hPre_m, hmk_y⟩ (by omega) (fun hm_pc hm_tm ⟨_, _, hd_m⟩ => ?_)
  have hm_d := Mid.ofDisc hd_m
  have hm₄ : Mid dst room (s + tp_y + tm (.cons y ρ)) c₀ (gMy c₃) :=
    hm₂_c₃.trans (hm_d.widen (by omega) (by omega))
  obtain ⟨-, -, -, hw₃, hbh₃, -, -⟩ := hPre_m
  have hft_pre : FoundTailPre (w := w) (enc := enc) ρ offs hb dst room
      (s + tp_y + tm (.cons y ρ)) Td pref xs y (mk.eval (.cons y ρ)) c₀ (gMy c₃) :=
    ⟨hPre0, hm₄, by omega, hfitL,
      by rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs2₂,
      by rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs4₂,
      chain_keep w enc (curSlot := dst + 1) (by omega) hw₃ hbh₃ hm_d hcL₂,
      chain_keep w enc (curSlot := dst + 3) (by omega) hw₃ hbh₃ hm_d hcxs₂,
      disc_repr hd_m⟩
  have hFTSpec := foundTail_spec (spec := wireSpec I) (w := w) (M := M) (enc := enc)
    (ρ := ρ) (offs := offs) (hb := hb) (dst := dst) (room := room)
    (s := s + tp_y + tm (.cons y ρ)) (T := Td) (pref := pref) (xs := xs)
    (x := y) (y := mk.eval (.cons y ρ)) (c₀ := c₀) hroom hft
  refine runInOrHalt_det_sub_clean P
    (lo := o_loop) (hi := o_end) (a := o_found + lm) (la := 39)
    ⟨by simp only [o_loop, o_found]; omega, by simp only [o_found, o_end]; omega⟩
    hFTSpec hm_pc hft_pre (by omega) (fun hft_pc hft_tm _ o_res hm => ?_)
  rw [runInOrHalt_out w M p o_loop o_end T _
    (by simp only [InR, o_found, o_end] at hft_pc ⊢; omega),
    supportWhere_pure, Set.mem_singleton_iff] at hm
  subst hm
  exact ⟨by simp only [o_found, o_end] at hft_pc ⊢; omega, by omega⟩

theorem CompOKGClean_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (offs : Slots) (dst room o ll lp lm : ℕ)
    (tL : Env Γ → ℕ) (tp tm : Env (t :: Γ) → ℕ)
    (hroom : 7 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hinit : BlockAt p (o + ll) (listLoopInit K (dst + 1) (dst + 2)))
    (hbr0 : p[o + ll + 15]? = some (.branch (.eq r2 r3) (o + ll + 47 + lp)))
    (hcopy : BlockAt p (o + ll + 16) cfmCopyInit)
    (hsc : BlockAt p (o + ll + 23) (stepCursor (dst + 3) (dst + 5)))
    (hP : CompOKGClean P w M enc A p (o + ll + 34) lp pComp ((dst + 5) :: offs) (dst + 6)
      (room - 6) tp)
    (hite : BlockAt p (o + ll + 34 + lp) (iteHead (dst + 5)))
    (hbrF : p[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) (o + ll + 65 + lp)))
    (hdec : BlockAt p (o + ll + 39 + lp) (cntDec (dst + 4)))
    (hbrB : p[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) (o + ll + 23)))
    (hnf : BlockAt p (o + ll + 47 + lp) (nfCore dst))
    (hjnf : p[o + ll + 64 + lp]? = some (.jump (o + (ll + lp + lm + 104))))
    (hM : ExprOK w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm))) :
    CompOKGClean P w M enc A p o (ll + lp + lm + 104) (Comp.consumeFirstM K l pComp mk) offs dst
      room (fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        ((l.eval ρ).take K)) := by
  refine ⟨fun ρ hb => ?_, fun ρ hb => ?_⟩
  · obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    choose Fp hAGp hAtp using fun u : t.denote => hP.1 (.cons u ρ) hb
    choose gM hgM using fun u : t.denote => hM (.cons u ρ) hb (spec := wireSpec I)
    have hOf := CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm hroom ρ hb
      hgL hinit hbr0 hcopy hsc hAtp hite hbrF hdec hbrB hnf hjnf hgM hft
    refine ⟨consumeFirstMModel K dst o ll lp lm ((l.eval ρ).take K) gL Fp gM
      (fun u => mk.eval (.cons u ρ)), fun c => ?_, hOf.1⟩
    unfold consumeFirstMModel
    rcases (l.eval ρ).take K with _ | ⟨y, xs⟩
    · exact guardRun_pure A _
    · exact guardRun_cfmLoopModel_eq dst _ lp lm Fp gM _ hAGp xs [] y _
  · intro T c₀ hpc₀ ⟨hPre0, hfit0⟩ hT
    dsimp only at hPre0 hT
    set L := (l.eval ρ).take K
    set Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) L
    change c₀.time + Td ≤ T at hT
    change ∀ o_res ∈ _, CleanExit _ (c₀.time + Td) o_res
    set o_loop := o + ll + 23
    set o_found := o + ll + 65 + lp
    set o_end := o + (ll + lp + lm + 104)
    obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
    choose Fp _ hAtp using fun u : t.denote => hP.1 (.cons u ρ) hb
    choose gM hgM using fun u : t.denote => hM (.cons u ρ) hb (spec := wireSpec I)
    have hJp := fun u => (hAtp u).2
    have hCfmOf := CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm hroom
      ρ hb hgL hinit hbr0 hcopy hsc hAtp hite hbrF hdec hbrB hnf hjnf hgM hft
    have ⟨hK_fit, hfl, _⟩ := hfit0
    have hScRaw := straight_det (spec := wireSpec I) (w := w) (M := M)
      (stepCursor (dst + 3) (dst + 5)) hsc
    rw [stepCursor_length] at hScRaw
    have hIteRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (iteHead (dst + 5)) hite
    rw [iteHead_length] at hIteRaw
    have hDecRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (cntDec (dst + 4)) hdec
    rw [cntDec_length] at hDecRaw
    have hNfRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (nfCore dst) hnf
    rw [nfCore_length] at hNfRaw
    have hCfmStep : ∀ (xs pref : List t.denote) (y : t.denote) (s T_rem : ℕ) (c : RAMCfg numRegs),
        c.pc = o_loop →
        CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
          pref y xs c₀ c →
        tm (.cons y ρ) + 30 + 10 * pref.length ≤ T_rem →
        8 ≤ T_rem →
        16 + tp (.cons y ρ) + T_rem ≤
          cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) pref.length y xs →
        c.time + (16 + tp (.cons y ρ) + T_rem) ≤ T →
        (∀ (c_p : RAMCfg numRegs)
            (ho' : some (false, c_p) ∈ support (Fp y (execs (stepCursor (dst + 3) (dst + 5)) c))),
          let c₂ := execs (iteHead (dst + 5)) c_p
          let c₃_pre := goto c₂ (o + ll + 39 + lp)
          let c₃ := execs (cntDec (dst + 4)) c₃_pre
          Mid dst room (s + tp (.cons y ρ)) c₀ c₂ →
          c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length →
          c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length →
          c₃.pc = o + ll + 46 + lp →
          c₃.time ≤ c.time + 11 + tp (.cons y ρ) + 12 →
          ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o_loop o_end T c₃),
            CleanExit o_end (c.time + (16 + tp (.cons y ρ) + T_rem)) o_res) →
        ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o_loop o_end T c),
          CleanExit o_end (c.time + (16 + tp (.cons y ρ) + T_rem)) o_res := by
      intro xs pref y s T_rem c hpc hInv hmx1 hmx8 hTle hTs hFalse
      obtain ⟨_, hm, hs, hfitL, hs2, hs4, hcL, hc_cur, hall⟩ := id hInv
      obtain ⟨hvy, hcp_y, hmk_y⟩ := hall y (List.mem_cons_self ..)
      obtain ⟨_, hPre_p, _⟩ := cfm_stepPre hroom hpc hInv
      obtain ⟨hsafe_sc, hm₁, hry₁, hcxs₁, hfp₁, hhp₁, hag₁, hoth₁⟩ :=
        stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hm hc_cur
      refine runInOrHalt_det_sub_clean P
        (lo := o_loop) (hi := o_end) (a := o_loop) (la := 11)
        ⟨le_rfl, by simp only [o_loop, o_end]; omega⟩
        hScRaw hpc hsafe_sc (by omega) (fun hsc_pc hsc_tm _ o_res hm_sc => ?_)
      set c₁ := execs (stepCursor (dst + 3) (dst + 5)) c
      have hc₁_pc : c₁.pc = o + ll + 34 := by simp only [o_loop] at hsc_pc; omega
      rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := o + ll + 34) (b := o + ll + 34 + lp) T
        ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩ c₁] at hm_sc
      refine cleanExit_obind
        ((hP.2 (.cons y ρ) hb) T c₁ hc₁_pc ⟨hPre_p, hcp_y⟩ (by omega))
        (fun c_p hr_p hp_pc hp_tm o_res₂ hm_p_sup => ?_) (fun _ => rfl) o_res hm_sc
      dsimp only at hm_p_sup
      have hc_p_r := supportWhere_subset_support P _
        ((mem_supportWhere_runInOrHalt_inl_iff P w M p (o + ll + 34) (o + ll + 34 + lp)
          T c₁ c_p).1 hr_p)
      rw [(hJp y).run c₁ hc₁_pc ⟨hPre_p, hcp_y⟩ T (by omega), support_map] at hc_p_r
      obtain ⟨o', ho', he⟩ := hc_p_r
      rcases o' with _ | ⟨b, c_p'⟩
      · cases he
      · have heq : c_p' = c_p := Option.some.inj he; subst c_p'
        obtain ⟨_, -, hd_p, -⟩ := (hJp y).post c₁ hc₁_pc ⟨hPre_p, hcp_y⟩ b c_p ho'
        have hm_p := Mid.ofDisc hd_p
        have hm_cp : Mid dst room (s + tp (.cons y ρ)) c₀ c_p :=
          hm₁.trans (hm_p.widen (by omega) (by omega))
        have hP_cp := pre_of_mid hPre0 hm_cp (by omega) le_rfl le_rfl
        have hpf_cp := pre_fits hP_cp
        have hsafe_ite : SafeAll w (iteHead (dst + 5)) c_p :=
          iteHead_safe (dst + 5) c_p (hpf_cp.1 6 (by omega)).1 (hpf_cp.1 6 (by omega)).2
            (by have := fits_one hP_cp; unfold Fits at this ⊢; omega)
        refine runInOrHalt_det_sub_clean P (Tlim := T)
          (lo := o_loop) (hi := o_end) (a := o + ll + 34 + lp) (la := 4)
          ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
          hIteRaw hp_pc hsafe_ite (by omega)
          (fun hite_pc hite_tm _ o_res₃ hm_ite => ?_) o_res₂ hm_p_sup
        set c₂ := execs (iteHead (dst + 5)) c_p
        obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) c_p
        have hslot6 : c_p.data.mem (c_p.data.regs regFp + ((dst + 5) + 1)) = if b then 1 else 0 := by
          rw [show (dst + 5) + 1 = dst + 6 by omega]; exact disc_repr hd_p
        have hcnd : condHolds c₂ (.lt r3 r2) = b := by
          simp only [c₂, condHolds, ir2, ir3, hslot6]; cases b <;> decide
        have hc₂_pc : c₂.pc = o + ll + 38 + lp := by omega
        have hR2 : InR o_loop o_end c₂.pc := by simp only [InR, o_loop, o_end]; omega
        rw [runInOrHalt_branch w M p hR2 (by omega) (hc₂_pc ▸ hbrF), hcnd] at hm_ite
        have hm₂ : Mid dst room (s + tp (.cons y ρ)) c₀ c₂ :=
          ⟨ifp.trans hm_cp.1, by rw [ihp]; exact hm_cp.2.1, by rw [ihp]; exact hm_cp.2.2.1,
            fun a ha hw => by rw [im]; exact hm_cp.2.2.2 a ha hw⟩
        obtain ⟨-, -, -, hw₁, hbh₁, -, -⟩ := hPre_p
        have hs4₁ : c₁.data.mem (c₁.data.regs regFp + (dst + 4)) = (y :: xs).length := by
          rw [hfp₁, hoth₁ _ (by omega) (by omega), hs4]
        have hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length := by
          rw [im, ifp, hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hs4₁]
        have hs2₁ : c₁.data.mem (c₁.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length := by
          rw [hfp₁, hoth₁ _ (by omega) (by omega), hs2]
        have hs2₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length := by
          rw [im, ifp, hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hs2₁]
        cases b with
        | true =>
          simp only [↓reduceIte] at hm_ite
          have hcL₁ : ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (pref ++ (y :: xs))
              (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) := by
            rw [hfp₁, hhp₁, hoth₁ _ (by omega) (by omega)]; exact ChainAt.stable w enc hag₁ hcL
          have hcL₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: xs))
              (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) := by
            rw [im, ifp, ihp]; exact chain_keep w enc (curSlot := dst + 1) (by omega) hw₁ hbh₁ hm_p hcL₁
          have hcxs₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs
              (c₂.data.mem (c₂.data.regs regFp + (dst + 3))) := by
            rw [im, ifp, ihp]; exact chain_keep w enc (curSlot := dst + 3) (by omega) hw₁ hbh₁ hm_p hcxs₁
          have hry₂ : Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t y
              (c₂.data.mem (c₂.data.regs regFp + (dst + 5))) := by
            rw [im, ifp, ihp]; exact repr_keep (j := dst + 5) (by omega) hw₁ hbh₁ hm_p hry₁
          exact (cfmFound_clean P hroom hPre0 hfitL hm₂ hry₂ hvy hmk_y (by omega)
            (t_rem := tm (.cons y ρ) + (30 + 10 * pref.length)) le_rfl
            (by simp [goto_time]; omega) hs2₂ hs4₂ hcL₂ hcxs₂ hM hft o_res₃ hm_ite).mono_time
            (by simp [goto_time]; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hc₂_pc] at hm_ite
          rw [show o + ll + 38 + lp + 1 = o + ll + 39 + lp by omega] at hm_ite
          set c₃_pre := goto c₂ (o + ll + 39 + lp)
          have hP_c₂ := pre_of_mid hPre0 hm₂ (by omega) le_rfl le_rfl
          have hpf_c₂ := pre_fits hP_c₂
          have hsafe_dec : SafeAll w (cntDec (dst + 4)) c₃_pre :=
            cntDec_safe (dst + 4) c₃_pre (hpf_c₂.1 4 (by omega)).1 (hpf_c₂.1 4 (by omega)).2
              (fits_one hP_c₂)
              (by change Fits w (c₂.data.mem (c₂.data.regs regFp + (dst + 4)))
                  rw [hs4₂]; exact fits_mono hfitL (by simp))
          refine runInOrHalt_det_sub_clean P (Tlim := T)
            (lo := o_loop) (hi := o_end) (a := o + ll + 39 + lp) (la := 7)
            ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
            hDecRaw rfl hsafe_dec (by simp [c₃_pre, goto_time]; omega)
            (fun hdec_pc hdec_tm _ o_res₄ hm_dec =>
              hFalse c_p ho' hm₂ hs2₂ hs4₂ (by dsimp only [c₃_pre, c₂] at hdec_pc; omega)
                (by dsimp only [c₃_pre] at hdec_tm; simp only [goto_time] at hdec_tm
                    dsimp only [c₂] at hite_tm hdec_tm; omega) o_res₄ hm_dec)
            o_res₃ hm_ite
    have hSearchClean : ∀ (xs : List t.denote) (pref : List t.denote) (y : t.denote) (s : ℕ)
        (c : RAMCfg numRegs),
        c.pc = o_loop →
        CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
          pref y xs c₀ c →
        c.time + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
          pref.length y xs ≤ T →
        ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o_loop o_end T c),
          CleanExit o_end (c.time + cfmSearchTime (fun u => tp (.cons u ρ))
            (fun u => tm (.cons u ρ)) pref.length y xs) o_res := by
      intro xs
      induction xs with
      | nil =>
        intro pref y s c hpc hInv hTs
        obtain ⟨_, _, hs, _, _, _, _, _, _⟩ := id hInv
        simp only [cfmSearchTime] at hs hTs ⊢
        refine hCfmStep [] pref y s (max (tm (.cons y ρ) + 30 + 10 * pref.length) 26) c
          hpc hInv (le_max_left _ _) (le_trans (by decide) (le_max_right _ _))
          (by simp only [cfmSearchTime]; omega) (by omega) ?_
        intro c_p _ c₂ c₃_pre c₃ hm₂ _ hs4₂ hc₃_pc hc₃_tm o_res₄ hm_dec
        obtain ⟨dm, dfp, dhp, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
        have hcnd_b : condHolds c₃ (.lt r3 r2) = false := by
          have hsub0 : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = 0 := by
            change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = 0; rw [hs4₂]; rfl
          simp [c₃, condHolds, dr2, dr3, hsub0]
        have hmx2 : 26 ≤ max (tm (.cons y ρ) + 30 + 10 * pref.length) 26 := le_max_right _ _
        have hR3 : InR o_loop o_end c₃.pc := by simp only [InR, o_loop, o_end]; omega
        rw [runInOrHalt_branch w M p hR3 (by omega) (hc₃_pc ▸ hbrB), hcnd_b] at hm_dec
        simp only [Bool.false_eq_true, ↓reduceIte, hc₃_pc] at hm_dec
        rw [show o + ll + 46 + lp + 1 = o + ll + 47 + lp by omega] at hm_dec
        set c₄_pre := goto c₃ (o + ll + 47 + lp)
        have hm₃ : Mid dst room (s + tp (.cons y ρ)) c₀ c₄_pre := by
          refine ⟨by simp only [c₄_pre, c₃, c₃_pre, goto_data] at dfp ⊢; exact dfp.trans hm₂.1,
            by simp only [c₄_pre, c₃, c₃_pre, goto_data] at dhp ⊢; rw [dhp]; exact hm₂.2.1,
            by simp only [c₄_pre, c₃, c₃_pre, goto_data] at dhp ⊢; rw [dhp]; exact hm₂.2.2.1,
            fun a ha hw => ?_⟩
          simp only [c₄_pre, c₃, c₃_pre, goto_data] at dm ⊢
          have hne_a : a ≠ c₂.data.regs regFp + (dst + 4) := by rw [hm₂.1]; omega
          rw [dm, Function.update_of_ne hne_a]; exact hm₂.2.2.2 a ha hw
        have hP_c₄ := pre_of_mid hPre0 hm₃ (by omega) le_rfl le_rfl
        have hpf_c₄ := pre_fits hP_c₄
        have hsafe_nf : SafeAll w (nfCore dst) c₄_pre :=
          nfCore_safe dst c₄_pre (by simpa using (hpf_c₄.1 0 (by omega)).1)
            (hpf_c₄.1 2 (by omega)).2 (hpf_c₄.2.1 4 (by omega))
        refine runInOrHalt_det_sub_clean P (Tlim := T)
          (lo := o_loop) (hi := o_end) (a := o + ll + 47 + lp) (la := 17)
          ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
          hNfRaw rfl hsafe_nf (by simp [c₄_pre, goto_time]; omega)
          (fun hnf_pc hnf_tm _ o_res₅ hm_nf => ?_) o_res₄ hm_dec
        set c₄ := execs (nfCore dst) c₄_pre
        have hc₄_pc : c₄.pc = o + ll + 64 + lp := by omega
        have hR4 : InR o_loop o_end c₄.pc := by simp only [InR, o_loop, o_end]; omega
        rw [runInOrHalt_jump w M p hR4 (by simp [c₄_pre, goto_time] at hnf_tm; omega) (hc₄_pc ▸ hjnf),
          runInOrHalt_out w M p o_loop o_end T _ (by simp only [InR, goto_pc]; omega),
          supportWhere_pure, Set.mem_singleton_iff] at hm_nf
        subst hm_nf
        exact ⟨rfl, by simp [c₄_pre, goto_time] at hnf_tm ⊢; omega⟩
      | cons z zs ih =>
        intro pref y s c hpc hInv hTs
        obtain ⟨_, _, hs, _, _, _, _, _, _⟩ := id hInv
        simp only [cfmSearchTime] at hs hTs ⊢
        let Tr := max (tm (.cons y ρ) + 30 + 10 * pref.length)
          (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) (pref.length + 1) z zs)
        have hmx2 : 8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
            (pref.length + 1) z zs ≤ Tr := le_max_right _ _
        refine hCfmStep (z :: zs) pref y s Tr c hpc hInv (le_max_left _ _) (by omega)
          (by simp only [cfmSearchTime]; omega) (by omega) ?_
        intro c_p ho' c₂ c₃_pre c₃ _ _ hs4₂ hc₃_pc hc₃_tm o_res₄ hm_dec
        obtain ⟨_, _, _, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
        have hcnd_b : condHolds c₃ (.lt r3 r2) = true := by
          have hk_dec : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length := by
            change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length; rw [hs4₂]; simp
          simp [c₃, condHolds, dr2, dr3, hk_dec]
        have hR3 : InR o_loop o_end c₃.pc := by simp only [InR, o_loop, o_end]; omega
        rw [runInOrHalt_branch w M p hR3 (by omega) (hc₃_pc ▸ hbrB), hcnd_b] at hm_dec
        simp only [↓reduceIte] at hm_dec
        have hJp' : ∀ u : t.denote, JSpec (spec := wireSpec I) w M p (o_loop + 11) lp
            (fun c' => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6)
              (room - 6) (tp (.cons u ρ)) c' ∧ compFitsW w enc A pComp (.cons u ρ))
            (fun c' v c'' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6)
              (tp (.cons u ρ)) c' v c'' ∧ v ∈ gsupp I A (wireEval pComp (.cons u ρ)))
            (tp (.cons u ρ)) (Fp u) :=
          fun u => by rw [show o_loop + 11 = o + ll + 34 by simp only [o_loop]]; exact hJp u
        have hNext := cfm_falseNext hroom hJp' hpc hInv ho'
        dsimp only at hNext
        have hj_eq : (pref ++ [y]).length = pref.length + 1 := by simp
        have hSub := ih (pref ++ [y]) z (s + tp (.cons y ρ)) (goto c₃ o_loop) hNext.1 hNext.2
          (by rw [hj_eq]; simp [goto_time]; omega) o_res₄ hm_dec
        rw [hj_eq] at hSub
        exact hSub.mono_time (by simp [goto_time]; omega)
    -- Prefix: `l` + `listLoopInit` + empty/nonempty branch
    have hPl : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
      FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hPre0
        (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
    have hInitRaw := straight_det (spec := wireSpec I) (w := w) (M := M)
      (listLoopInit K (dst + 1) (dst + 2)) hinit
    rw [listLoopInit_length] at hInitRaw
    have hCopyRaw := straight_det (spec := wireSpec I) (w := w) (M := M) cfmCopyInit hcopy
    rw [cfmCopyInit_length] at hCopyRaw
    have hc_list : Td ≥ tL ρ + 34 := by
      rcases L with _ | ⟨y0, xs0⟩
      · simp [Td, cfmListTime]
      · simp only [Td, cfmListTime]
        cases xs0 <;> simp only [cfmSearchTime] <;> omega
    refine runInOrHalt_det_sub_clean P
      (lo := o) (hi := o_end) (a := o) (la := ll)
      ⟨le_rfl, by simp only [o_end]; omega⟩
      hgL hpc₀ ⟨hPl, hfl⟩ (by omega) (fun hl_pc hl_tm ⟨rfl, _, hdL⟩ => ?_)
    have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
    obtain ⟨hsafe_init, hmid_i, hchain_i, hcnt_i, hr2_i, hr3_i, hfp_i, hhp_i, _, _⟩ :=
      listLoopInit_chain (K := K) (curSlot := dst + 1) (cntSlot := dst + 2) hK_fit (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hmL (disc_repr hdL)
    refine runInOrHalt_det_sub_clean P
      (lo := o) (hi := o_end) (a := o + ll) (la := 15)
      ⟨by omega, by simp only [o_end]; omega⟩
      hInitRaw hl_pc hsafe_init (by omega) (fun hi_pc hi_tm _ o_res hm_i => ?_)
    set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀)
    have hci_tm : c_i.time ≤ c₀.time + tL ρ + 15 := by omega
    have hc_i_pc : c_i.pc = o + ll + 15 := by omega
    have hRi : InR o o_end c_i.pc := by simp only [InR, o_end]; omega
    rw [runInOrHalt_branch w M p hRi (by omega) (hc_i_pc ▸ hbr0)] at hm_i
    rcases hLk : L with _ | ⟨y, xs⟩
    · have hTd0 : Td = tL ρ + 34 := by simp [Td, hLk, cfmListTime]
      have hcnd0 : condHolds c_i (.eq r2 r3) = true := by
        have hr2_0 : c_i.data.regs r2 = 0 := by rw [hr2_i]; simp [L, hLk]
        simp [condHolds, hr2_0, hr3_i]
      rw [hcnd0] at hm_i
      simp only [↓reduceIte] at hm_i
      set c_nf0 := goto c_i (o + ll + 47 + lp)
      have hc_nf0_tm : c_nf0.time = c_i.time + 1 := rfl
      have hP_nf := pre_of_mid hPre0 hmid_i (by omega) le_rfl le_rfl
      have hpf_nf := pre_fits hP_nf
      have hsafe_nf0 : SafeAll w (nfCore dst) c_nf0 :=
        nfCore_safe dst c_nf0 (by simpa using (hpf_nf.1 0 (by omega)).1)
          (by simpa [c_nf0, goto_data] using (hpf_nf.1 2 (by omega)).2)
          (by simpa [c_nf0, goto_data] using (hpf_nf.2.1 4 (by omega)))
      refine runInOrHalt_det_sub_clean P (Tlim := T)
        (lo := o) (hi := o_end) (a := o + ll + 47 + lp) (la := 17)
        ⟨by omega, by simp only [o_end]; omega⟩
        hNfRaw rfl hsafe_nf0
        (by omega)
        (fun hnf_pc hnf_tm _ o_res₂ hm_nf => ?_) o_res hm_i
      set c_nf := execs (nfCore dst) c_nf0
      have hc_nf_pc : c_nf.pc = o + ll + 64 + lp := by omega
      have hR_nf : InR o o_end c_nf.pc := by simp only [InR, o_end]; omega
      rw [runInOrHalt_jump w M p hR_nf (by omega)
        (hc_nf_pc ▸ hjnf),
        runInOrHalt_out w M p o o_end T _ (by simp only [InR, goto_pc]; omega),
        supportWhere_pure, Set.mem_singleton_iff] at hm_nf
      subst hm_nf
      exact ⟨rfl, by simp only [goto_time]; omega⟩
    · have hcnd0 : condHolds c_i (.eq r2 r3) = false := by
        have hr2_pos : 0 < c_i.data.regs r2 := by rw [hr2_i]; simp [L, hLk]
        simp [condHolds, hr3_i]; omega
      rw [hcnd0] at hm_i
      simp only [Bool.false_eq_true, ↓reduceIte, hc_i_pc] at hm_i
      rw [show o + ll + 15 + 1 = o + ll + 16 by omega] at hm_i
      set c_cp0 := goto c_i (o + ll + 16)
      have hc_cp0_tm : c_cp0.time = c_i.time + 1 := rfl
      have hP_cp0 := pre_of_mid hPre0 hmid_i (by omega) le_rfl le_rfl
      have hpf_cp0 := pre_fits hP_cp0
      have hr4_i : c_i.data.regs r4 = c_i.data.regs regFp + (dst + 2) :=
        listLoopInit_r4 K (dst + 1) (dst + 2) (gL c₀)
      have hsafe_cp : SafeAll w cfmCopyInit c_cp0 :=
        cfmCopyInit_safe c_cp0 (by simpa [c_cp0, goto_data] using hr4_i) (fits_one hP_cp0)
          (by simpa [c_cp0, goto_data] using (hpf_cp0.1 4 (by omega)).2)
      have hTd_ne : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ))
          (fun u => tm (.cons u ρ)) 0 y xs) := by
        simp [Td, hLk, cfmListTime]
      refine runInOrHalt_det_sub_clean P (Tlim := T)
        (lo := o) (hi := o_end) (a := o + ll + 16) (la := 7)
        ⟨by omega, by simp only [o_end]; omega⟩
        hCopyRaw rfl hsafe_cp
        (by omega)
        (fun hcp_pc hcp_tm _ o_res₂ hm_cp => ?_) o_res hm_i
      obtain ⟨hc_loop_pc, hInv0⟩ := hCfmOf.2 c₀ y xs hpc₀ hPre0 hfit0 hLk
      rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := o_loop) (b := o_end) T
        ⟨by simp only [o_loop]; omega, le_rfl⟩ _] at hm_cp
      refine cleanExit_obind
        (hSearchClean xs [] y (tL ρ) (execs cfmCopyInit c_cp0) hc_loop_pc hInv0
          (by dsimp only [List.length]; omega))
        (fun c_end _ hc_end_pc hc_end_tm o_res₃ hm_end => ?_) (fun _ => rfl) o_res₂ hm_cp
      dsimp only at hm_end
      rw [runInOrHalt_out w M p o o_end T c_end (by simp only [InR, hc_end_pc]; omega),
        supportWhere_pure, Set.mem_singleton_iff] at hm_end
      subst hm_end
      exact ⟨hc_end_pc, by dsimp only [List.length] at hc_end_tm; omega⟩

theorem genCClean_consumeFirstM {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm : Gen} {ll rl lp rp lm rm : ℕ} {Xl : Env Γ → ℕ}
    {Xp Xm : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l)
    (hP : GenOKCClean P w M enc A B gp lp rp Xp p)
    (hM : GenOK w M enc B gm lm rm Xm mk)
    (hB35 : 35 ≤ B) :
    GenOKCClean P w M enc A B (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlP, tp, hbP, okP⟩ := hP
  obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun offs dst o => by simp [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM]; omega,
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      ((l.eval ρ).take K),
    fun ρ => ?_, ?_⟩
  · have h1 := hbL ρ
    have h2 := cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B p.cost mk.cost hB35 (expr_cost_pos mk)
      (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
    have key : B * (Comp.consumeFirstM K l p mk).cost =
        B * l.cost + K * (B * (p.cost + mk.cost + 1)) + B := by simp only [Comp.cost]; ring
    dsimp only [Ty.denote] at h2 ⊢; omega
  intro prog offs dst room o hr hblk
  simp only [consumeFirstMReq] at hr
  simp only [codeConsumeFirstM] at hblk
  have b1  := hblk.left.left.left.left.left.left.left.left.left.left.left.left.left
  have b2  := blockAt_cast (o + ll)
    hblk.left.left.left.left.left.left.left.left.left.left.left.left.right (by rw [hlL])
  have b3  := BlockAt.singleton (blockAt_cast (o + ll + 15)
    hblk.left.left.left.left.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, hlL, listLoopInit_length]; omega))
  have b4  := blockAt_cast (o + ll + 16)
    hblk.left.left.left.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL,
      listLoopInit_length]; omega)
  have b5  := blockAt_cast (o + ll + 23)
    hblk.left.left.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL,
      listLoopInit_length, cfmCopyInit_length]; omega)
  have b6  := blockAt_cast (o + ll + 34)
    hblk.left.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length]; omega)
  have b7  := blockAt_cast (o + ll + 34 + lp)
    hblk.left.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length]; omega)
  have b8  := BlockAt.singleton (blockAt_cast (o + ll + 38 + lp)
    hblk.left.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length]; omega))
  have b9  := blockAt_cast (o + ll + 39 + lp)
    hblk.left.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length]; omega)
  have b10 := BlockAt.singleton (blockAt_cast (o + ll + 46 + lp)
    hblk.left.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length,
      cntDec_length]; omega))
  have b11 := blockAt_cast (o + ll + 47 + lp)
    hblk.left.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length,
      cntDec_length]; omega)
  have b12 := BlockAt.singleton (blockAt_cast (o + ll + 64 + lp)
    hblk.left.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length,
      cntDec_length, nfCore_length]; omega))
  have b13 := blockAt_cast (o + ll + 65 + lp)
    hblk.left.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length,
      cntDec_length, nfCore_length]; omega)
  have b14 := blockAt_cast (o + ll + 65 + lp + lm)
    hblk.right
    (by simp only [List.length_append, List.length_cons, List.length_nil, hlL, hlP, hlM,
      listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length,
      cntDec_length, nfCore_length]; omega)
  simpa only [consumeFirstMLen] using
    CompOKGClean_consumeFirstM P K l p mk offs dst room o ll lp lm tL tp tm (by omega)
      (okL prog offs (dst + 1) (room - 1) o (by omega) b1) b2 b3 b4 b5
      (okP prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by omega) b6)
      b7 b8 b9 b10 b11 b12
      (okM prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 65 + lp) (by omega) b13) b14

/-! ### Top-level `concreteExtCodeC` compiler lifts (`GenOKCClean` & `GenOKCFClean` at `compCostAtL`) -/

theorem concreteCompileComp_cleanOn_on {B w : ℕ} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeCleanOn (O := O) P w M enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenOKCClean P w M enc A B (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm) X cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    Computational.Proofs.WordRAM.Compile.ExprCompileOn.compileExpr_okOn (M := M) (enc := enc)
      E hE (by omega) hw e he
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGClean_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact genCClean_bind P c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genCClean_ite P b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2)
      (by omega)).mono fun ρ => by have := h ρ; dsimp only; omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genCClean_caseOpt P e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
      (by omega)).mono fun ρ => by have := h ρ; dsimp only; omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genCClean_caseSum P e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
      (by omega)).mono fun ρ => by have := h ρ; dsimp only; omega
  | sample s e X h =>
    intro hO _
    exact (genCClean_sample P hsc s e (hExpr e hO)).mono
      fun ρ => by have := h ρ; dsimp only [concreteExtCodeC, asmExtCodeC, mkExtCodeC] at this ⊢; omega
  | query g e X h =>
    intro hO hU
    exact (genCClean_query_on P g e hqc hU (hExpr e hO)).mono
      fun ρ => by have := h ρ; dsimp only [concreteExtCodeC, asmExtCodeC, mkExtCodeC] at this ⊢; omega
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genCClean_iter P n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono
      fun ρ => by have := h ρ; dsimp only; omega
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_findM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono
      fun ρ => by have := h ρ; dsimp only; omega
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_anyM P K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono
      fun ρ => by have := h ρ; dsimp only; omega
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (genCClean_mapM P K l f (hExpr l hO.1) (ihf hO.2 hU) hB).mono
      fun ρ => by have := h ρ; dsimp only; omega
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_consumeFirstM P K l p mk (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2) hB).mono fun ρ => by have := h ρ; dsimp only; omega
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genCClean_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU)
      hY (by omega)).mono fun ρ => by have := h ρ; dsimp only; omega

/-- Branch-dynamic `compCostAtL` companion (`GenOKCFClean` at `fun ρ => B * compCostAtL cm ρ + X ρ`). -/
theorem concreteCompileComp_cleanAtL_on {B w : ℕ} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w M enc B E)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeCleanOn (O := O) P w M enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenOKCFClean P w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okAtL (M := M) (enc := enc) E hE (by omega) hw e he
  have hStatic := fun {Γ' : List (Ty S)} {t' : Ty S} {cm' : Comp O I Γ' t'} {X' : Env Γ' → ℕ}
      (hx : CompXB A E (concreteExtCodeC sc qc) cm' X') (ho : CompOps Uo cm')
      (hu : QueriesIn Uq cm') =>
    concreteCompileComp_cleanOn_on P E sc qc hE hsc hqc hB hw hx ho hu
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKGClean_ret P e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    dsimp only at *
    simp only [compCostAtL, Nat.mul_add, Nat.mul_one]; omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    refine (genCFClean_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | Option.some x => compCostAtL k (.cons x ρ)
        | Option.none => k.cost) + (X ρ - Xc ρ)) (ihc hO.1 hU.1) (ihk hO.2 hU.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; omega
      · have hxx := eq_of_mem_gsupp_of_pureEval? A hp hx
        subst hxx; dsimp only; omega
    · intro ρ
      have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    refine (genCFClean_ite_at P (B := B) b c d (hExpr b hO.1) (ihc hO.2.1 hU.1)
      (ihd hO.2.2 hU.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    refine (genCFClean_caseOpt_at P (B := B) e n s (hExpr e hO.1) (ihn hO.2.1 hU.1)
      (ihs hO.2.2 hU.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    refine (genCFClean_caseSum_at P (B := B) e l r (hExpr e hO.1) (ihl hO.2.1 hU.1)
      (ihr hO.2.2 hU.2) (by omega)).mono fun ρ => ?_
    have h1 := h ρ
    dsimp only [compCostAtL]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h => intro hO hU; exact hStatic (CompXB.sample s e X h) hO hU
  | query g e X h => intro hO hU; exact hStatic (CompXB.query g e X h) hO hU
  | iter n e body Xb Y X hb hY h _ =>
    intro hO hU; exact hStatic (CompXB.iter n e body Xb Y X hb hY h) hO hU
  | findM K l p Xp X hp h _ =>
    intro hO hU; exact hStatic (CompXB.findM K l p Xp X hp h) hO hU
  | anyM K l p Xp X hp h _ =>
    intro hO hU; exact hStatic (CompXB.anyM K l p Xp X hp h) hO hU
  | mapM K l f Xf X hf h _ =>
    intro hO hU; exact hStatic (CompXB.mapM K l f Xf X hf h) hO hU
  | consumeFirstM K l p mk Xp X hp h _ =>
    intro hO hU; exact hStatic (CompXB.consumeFirstM K l p mk Xp X hp h) hO hU
  | foldM K l z f Xf Y X hf hY h _ =>
    intro hO hU; exact hStatic (CompXB.foldM K l z f Xf Y X hf hY h) hO hU

end CleanRules

/-! ### `zeroLenGuardBlk` & `queryPrimOKN_stk_clean` & `compKindQueryCode_cleanOn_wire` -/

section QueryClean

private theorem runInOrHalt_next_step {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)]
    {w lo hi T : ℕ} {M : RAMMacros} {p : RAMProgram numRegs} {c c' : RAMCfg numRegs}
    (hR : InR lo hi c.pc) (hT : c.time < T)
    (hstep : ramStep (spec := spec') w M p c = pure (.next c'))
    (hpre : ∀ instr, p[c.pc]? = some instr → c.time + ramInstrPreCost w M instr c.data.regs ≤ T)
    (ht1 : c'.time ≤ T) (hlt : c.time < c'.time) :
    runInOrHalt (spec := spec') w M p lo hi T c = runInOrHalt w M p lo hi T c' := by
  rw [runInOrHalt_step w M p lo hi T c hR hT]
  unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · rw [ramStep] at hstep; simp [hp] at hstep
  · simp only [ite_eq_left (hpre instr hp), hstep, pure_bind, ite_eq_left ht1,
      runInOrHaltK, ite_eq_left hlt]

private theorem runInOrHalt_halt_zero {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)]
    {w lo hi T : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {c : RAMCfg numRegs}
    {rZ : Fin numRegs} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.halt rZ rZ)) (h0 : c.data.regs rZ = 0) :
    ∃ c_end, runInOrHalt (spec := spec') w M p lo hi T c = pure (some (.inr ([], c_end))) := by
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hpre : c.time + ramInstrPreCost w M (.halt rZ rZ) c.data.regs ≤ T := by
    simp [ramInstrPreCost, h0, hwf0]; omega
  have hfit0 : Fits w (0 + 0) := Nat.two_pow_pos w
  have hunp0 : unpackWords w c.data.mem 0 0 = [] := by simp [unpackWords]
  refine ⟨{ c with time := c.time + 1 + 0, touched := c.touched ∪ Finset.Ico 0 (0 + 0) }, ?_⟩
  rw [runInOrHalt_step w M p lo hi T c hR hT]
  unfold ramStepWithin ramStep
  simp [hp, hpre, h0, hwf0, hfit0, hunp0, show c.time + 1 ≤ T by omega, runInOrHaltK]

/-- Guard block clean contract: on `A g x y` it exits cleanly at `o + lG` within `tG |aEnc|`;
on `¬ A g x y` (with `Fits w |aEnc|`) it halts cleanly with `out = []` within `tG |aEnc|`. -/
@[expose] def AGuardClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w ext : ℕ) (M : RAMMacros) (A : AnsPred I) (g : I.Tag)
    (p : RAMProgram numRegs) (o len : ℕ) (qlen out outLen : Fin numRegs) (tG : ℕ → ℕ) : Prop :=
  AGuardOKAt w M ext A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y →
      BlockExitsClean (spec := wireSpec I) P w M p o len
        (fun c => AnsBits w out outLen c
            (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
              (wireSpec I).Range q)) ∧
          c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
          Fits w (c.data.regs out + c.data.regs qlen + ext))
        (tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
          (wireSpec I).Range q)).length)) ∧
    (¬ A g x y →
      ∀ (T : ℕ) (c : RAMCfg numRegs),
        c.pc = o →
        AnsBits w out outLen c
          (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
            (wireSpec I).Range q)) →
        c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length →
        Fits w (c.data.regs outLen) →
        Fits w (c.data.regs out + c.data.regs qlen + ext) →
        c.time + tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
          (wireSpec I).Range q)).length ≤ T →
        ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) T c),
          CleanExit (o + len) (c.time + tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ :
            Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length) o_res ∧
          ∀ c', o_res ≠ some (.inl c'))

open Classical in
/-- `zeroLenGuardBlk cap` satisfies `AGuardClean P` for **every** `P` (`0 < w`, NO `hPA`!). -/
theorem zeroLenGuardClean_any
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardClean P w ext M A g p o 6 regQ regC regT (fun _ => 5) := by
  have hOK := zeroLenGuardOKAt (w := w) (M := M) g ansLen hA hsplit hext hblk
  refine ⟨hOK, fun x y _ => ⟨fun hAy => ?_, fun hnA T c hpc hAns hq hFitT hFext hT o_res hm => ?_⟩⟩
  · obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    exact blockExitsClean_of_det
      (hGB.congr_f (f' := fun c => pure (some (gG c))) (fun _ _ => by simp [hAy]))
      (fun _ _ hc => hc)
  · dsimp only at hT
    have h0 : p[c.pc]? = some (.bin .sub rD regT regQ) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 0 (by simp [zeroLenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const rX cap) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 1 (by simp [zeroLenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.branch (.lt rX rD) (o + 4)) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 2 (by simp [zeroLenGuardBlk])
    have h4 : p[o + 4]? = some (.const rD 0) := by
      simpa [zeroLenGuardBlk] using hblk 4 (by simp [zeroLenGuardBlk])
    have h5 : p[o + 4 + 1]? = some (.halt rD rD) := by
      simpa [zeroLenGuardBlk] using hblk 5 (by simp [zeroLenGuardBlk])
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by
      have := hsplit x y; rw [hAns.1, hq]; omega
    have hcap : Fits w cap := fits_mono hFext (by omega)
    have hF0 : Fits w 0 := fits_mono hcap (Nat.zero_le cap)
    have hfitSub : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ)) :=
      fits_mono hFitT (by simp [RAMBinOp.eval])
    set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ)))
      c.touched
    set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
    have hlt : cap < ansLen x y := by have := mt (hA x y).2 hnA; omega
    have hcnd : condHolds c₂ (.lt rX rD) = true := by
      simp [c₂, c₁, condHolds, RAMData.set,
        RAMBinOp.eval, hd0, hlt]
    rw [runInOrHalt_next_step (by simp only [InR]; omega) (by omega)
      (ramStep_bin w M p c .sub rD regT regQ h0 hfitSub)
      (fun _ hi => by rw [h0] at hi; cases hi; simp [ramInstrPreCost]; omega)
      (by simp [adv_time]; omega) (by simp [adv_time])] at hm
    rw [runInOrHalt_next_step (by simp only [InR, c₁, adv_pc]; omega)
      (by simp [c₁, adv_time]; omega)
      (ramStep_const w M p c₁ rX cap (by simpa [c₁] using h1) hcap)
      (fun _ hi => by
        have h1' : p[c₁.pc]? = some (.const rX cap) := by simpa [c₁] using h1
        rw [h1'] at hi; cases hi; simp [c₁, adv_time, ramInstrPreCost]; omega)
      (by simp [c₁, adv_time]; omega) (by simp [adv_time])] at hm
    rw [runInOrHalt_branch w M p (by simp only [InR, c₁, adv_pc]; omega)
      (by simp [c₁, adv_time]; omega) (by simpa [c₂, c₁] using h2), hcnd] at hm
    simp only [↓reduceIte] at hm
    set c₃ := goto c₂ (o + 4)
    rw [runInOrHalt_next_step (by simp only [InR, c₃, goto_pc]; omega)
      (by simp [c₃, c₂, c₁, adv_time, goto_time]; omega)
      (ramStep_const w M p c₃ rD 0 (by simpa [c₃] using h4) hF0)
      (fun _ hi => by
        have h4' : p[c₃.pc]? = some (.const rD 0) := by simpa [c₃] using h4
        rw [h4'] at hi; cases hi; simp [c₃, c₂, c₁, adv_time, goto_time, ramInstrPreCost]; omega)
      (by simp [c₃, c₂, c₁, adv_time, goto_time]; omega) (by simp [c₃, adv_time, goto_time])] at hm
    set c₄ := adv c₃ (c₃.data.set rD 0) c₃.touched
    obtain ⟨c_end, hHalt⟩ := runInOrHalt_halt_zero (spec' := wireSpec I) hw
      (lo := o) (hi := o + 6) (T := T) (M := M) (p := p) (c := c₄) (rZ := rD)
      (by simp only [InR, c₄, c₃, adv_pc, goto_pc]; omega)
      (by simp [c₄, c₃, c₂, c₁, adv_time, goto_time]; omega)
      (by simpa [c₄, c₃] using h5) (by simp [c₄, RAMData.set])
    rw [hHalt, supportWhere_pure, Set.mem_singleton_iff] at hm
    subst hm
    exact ⟨rfl, fun _ h => by cases h⟩

open Classical in
/-- **`PrimOKCClean P` upgrade of `queryPrimOKN_stk`** (zero `P → A` required when `guardC`
satisfies `AGuardClean P`!). -/
theorem queryPrimOKN_stk_clean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w stk ext : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardClean P w ext M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hLP : ∀ x y, P ⟨g, x⟩ y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimOKCClean (O := O) P w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only
  let lS := 5 + S0.len + 5
  let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S ι T
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  refine ⟨codeQueryNS_length hlS hlG hlD,
    fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext +
      tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk
  have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
  simp only [codeQueryNS] at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1S stk (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBS : BlockAt p (o + 6) (nwSerCodeS S0 regX (o + 6)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1S, loadSlot])
  have hBQ : BlockAt p (o + (6 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hBG : BlockAt p (o + (6 + lS) + 1) (guardC (o + (6 + lS) + 1)) := blockAt_cast _
    hblk.left.left.left.right (by simp [qSeg1S, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (6 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1S, loadSlot, hlS, hlG]; omega)
  have hBD : BlockAt p (o + (6 + lS) + 1 + (lG + 4)) (desC (o + (6 + lS) + 1 + lG + 4)) :=
    blockAt_cast _ hblk.left.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG]; omega)
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by omega] at hBD
  have hB4 : BlockAt p (o + (6 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1S, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (6 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
    fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hne : ∀ (c : RAMCfg numRegs) (x : (I.dom g).denote) (a : (I.cod g).denote) (i : Fin numRegs),
      i ≠ regT → (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ _ hi => queryCfg_regs_ne hi
  have hBoth : ∀ (ρ : Env (I.dom g :: Δ)) (hb : ℕ),
      (∃ F, (∀ c, guardRun I A (F c) = F c) ∧
        CompOKGAt (O := O) w M enc A p o (lS + lG + lD + 14) (Comp.query g (.var .zero)) offs
          dst room (fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) +
            tD (LAns (envHead ρ)) + 14) ρ hb F) ∧
      BlockExitsClean (spec := wireSpec I) P w M p o (lS + lG + lD + 14)
        (fun c => FramePre w enc ρ offs hb dst room
          (stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) +
            tD (LAns (envHead ρ)) + 14) c ∧
          compFitsW w enc A (Comp.query g (.var .zero) : Comp O I _ _) ρ)
        (stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext + tG (L (envHead ρ)) +
          tD (LAns (envHead ρ)) + 14) := by
    intro ρ hb
    cases ρ with
    | cons x ρ' =>
    dsimp only [CompOKGAt, envHead_cons]
    let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14
    let Y := stk + Y1
    rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by
      dsimp only [Y, Y1]; omega]
    have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
        bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs := fun a =>
      if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
      else ⟨[], fun h => absurd h ha⟩
    choose bsf hbsf using key
    have hH1d : DetB (spec := wireSpec I) w M p o 6
        (FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (execs (qSeg1S stk (offs.headD 0)))
        (fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c) 6 :=
      DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := M) (p := p)
        (qSeg1S stk (offs.headD 0)) o hB1).mono'
        (Pre' := FramePre w enc (Env.cons x ρ') offs hb dst room Y)
        (Q' := fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c)
        (fun c hc => by
          obtain ⟨-, _⟩ := framePre_head hc; obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
          exact qSeg1S_safe stk _ c (fits_mono hfit (by omega))
            (fits_mono hfit (by dsimp only [Y]; omega)))
        (fun _ _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
    obtain ⟨gS, hSd⟩ := det_param (spec := wireSpec I) (w := w) (M := M) (p := p)
      (o := o + 6) (len := lS) (t := tS x)
      (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧
        SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
      (fun d => d.data.regs regHp - stk)
      (fun H0 d => d.data.regs regHp = H0 + stk ∧
        SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
      (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x)
      (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - stk = H0 by omega]; exact h2⟩)
      (fun H0 => by
        obtain ⟨g1, hg1⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 M p (o + 6) hb H0 regX
          (Keep := SerKeepN regQ) (tS := tS) (Out := OutS)
          (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
        exact ⟨g1, (det_of hg1).mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩)
    let PreQ : RAMCfg numRegs → Prop := fun c =>
      (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧
        c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
      c.data.regs regQ = (qEnc I g x).length ∧
      c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
      (qEnc I g x).length ≤ tS x ∧
      (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb + stk ≤ c.data.regs regHp ∧
      c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)
    have hHeadPreQ : ∀ c, FramePre w enc (.cons x ρ') offs hb dst room Y c →
        SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x (execs (qSeg1S stk (offs.headD 0)) c)
          (gS (execs (qSeg1S stk (offs.headD 0)) c)) →
        PreQ (gS (execs (qSeg1S stk (offs.headD 0)) c)) := by
      intro c hFP hd2
      obtain ⟨ws, ⟨hws, hn⟩, hwsl, hW1, _, hcur, hhp, _, hKp⟩ := hd2
      obtain ⟨-, _, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
      have hfp : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKeepFp, hFp1]
      have hhp' : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp + stk := by
        rw [hhp, hHp1]
      have hb_time := S0.bits_le_time x
      rw [hbits x] at hb_time; change (qEnc I g x).length ≤ S0.time x at hb_time
      refine ⟨⟨(gS (execs (qSeg1S stk (offs.headD 0)) c)).data.mem, ws, ⟨hws, hn⟩,
          by rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1⟩,
        by rw [hn, hbits x], by rw [hcur, hC1, hhp', hws, hbits x],
        by dsimp only [tS]; omega, by unfold qEnc; rw [← hbits x, ← hws]; exact hwsl,
        h0, by rw [hhp']; omega, by rw [hfp]; omega,
        by rw [hhp', show c.data.regs regHp + stk + Y1 = c.data.regs regHp + Y by
          dsimp only [Y]; omega]; exact hfit⟩
    have hGuard := hG p (o + (6 + lS) + 1) hBG
    have hDes := hD p (o + (6 + lS) + 1 + (lG + 4)) hb hBD
    refine ⟨?_, ?_⟩
    · have keyK : ∀ a : (I.cod g).denote, ∃ gK : RAMCfg numRegs → RAMCfg numRegs, A g x a →
          BlockSpec (spec := wireSpec I) w M p (o + (6 + lS) + 1) (lG + 4 + lD + 3)
            (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
              Fits w (c.data.regs regC + (qEnc I g x).length + ext))
            (fun c c' => c' = gK c ∧
              TailPost w enc (I.cod g) a (aEncI I g x a) hb dst (tD (bsf a).length) c c')
            (tG (aEncI I g x a).length + 4 + tD (bsf a).length + 3) (fun c => pure (some (gK c))) := by
        intro a
        by_cases ha : A g x a
        · obtain ⟨hIn, _, hsp⟩ := hbsf a ha
          obtain ⟨gK, hgK⟩ := queryTailN_at hw g x a ha hGuard.1 hB3 hKD hDes hB4 _ _ _ hIn rfl rfl hsp
          exact ⟨gK, fun _ => hgK⟩
        · exact ⟨id, fun h => absurd h ha⟩
      choose gK hgK using keyK
      have hHeadB := Computational.Proofs.WordRAM.Compile.MacroExtDet.det_seq hH1d hSd
        (fun c _ hc _ => by
          obtain ⟨hR, _⟩ := framePre_head hc; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
          obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
          exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
            by rw [hC]; exact fits_mono hfit (by dsimp only [Y, Y1]; omega)⟩)
      let gHead : RAMCfg numRegs → RAMCfg numRegs := fun c => gS (execs (qSeg1S stk (offs.headD 0)) c)
      have hHead := JSpec.ofDet x gHead hHeadB
      have hOut : ∀ n ws v, OutS n ws v →
          ws.length = (packBits w (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))).length ∧
          n = (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
          ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
            ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, v⟩, rest) := by
        intro n ws v ⟨hws, hn⟩
        rw [hbits v] at hws hn
        refine ⟨by rw [hws], hn, [], ?_⟩
        rw [hws, hn]
        obtain ⟨_, -, he⟩ := packBits_spec hw (BitCodec.encode (⟨g, v⟩ : Σ g' : I.Tag, (I.dom g').denote))
        rw [he]; simpa using hdec v
      have hfitQ : ∀ c, PreQ c → Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
        intro c ⟨_, hQ, _, _, hle, _, _, _, hF⟩
        rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; omega)
      have hinQ : ∀ c, PreQ c → ∃ rest,
          queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, rest) := by
        intro c ⟨⟨mem0, ws, hO, hm⟩, hQ, _⟩
        obtain ⟨hwsl, _, rest, hdec'⟩ := hOut _ _ _ hO
        have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hwsl]
        exact ⟨rest, by unfold queryIn; rw [hm, unpackWords_writeWords_take _ _ _ hwf]; exact hdec'⟩
      have hLa : ∀ a, A g x a → (aEncI I g x a).length ≤ L x := fun a ha => hL x a ha
      have hokQ : ∀ c a, PreQ c → A g x a → queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
        intro c a ⟨_, _, hC, _, hle, _, _, _, hF⟩ ha
        have h1 : (BitCodec.encode (⟨⟨g, x⟩, a⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
            (wireSpec I).Range q)).length ≤ L x := hLa a ha
        have h2 := wordsFor_le_self hw (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
          Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length
        have h3 := packBits_length_le hw (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
          Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q))
        unfold queryOK
        exact ⟨fits_mono hF (by dsimp only [Y1]; omega),
          fits_mono hF (by rw [hC]; dsimp only [Y1]; omega)⟩
      have hK_js : ∀ a, A g x a → JSpec (spec := wireSpec I) w M p (o + (6 + lS) + 1) (lG + 4 + lD + 3)
          (fun c => TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) c ∧
            Fits w (c.data.regs regC + (qEnc I g x).length + ext))
          (fun qc v c' => v = a ∧ c' = gK a qc ∧
            TailPost w enc (I.cod g) a (aEncI I g x a) hb dst (tD (bsf a).length) qc c')
          (tG (L x) + 4 + tD (LAns x) + 3) (fun c => pure (some (a, gK a c))) := by
        intro a ha
        refine (JSpec.ofDet a (gK a) (hgK a ha)).mono (fun _ h => h) (fun _ _ _ _ h => h) ?_
        have := hmG (hLa a ha); have := hmD (hbsf a ha).2.1; omega
      have hpreK : ∀ c a, c.pc = o + (6 + lS) → PreQ c → A g x a →
          TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length)
            (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) ∧
          Fits w ((queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs regC +
            (qEnc I g x).length + ext) := by
        intro c a _ ⟨_, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ ha
        have h1 := hLa a ha; have h2 := packBits_length_le hw (aEncI I g x a)
        have h3 := hmD (hbsf a ha).2.1
        refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
        · rw [hne c x a regC (by decide)]; exact wordsAt_writeWords _ _ _
        · rw [hne c x a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
        · rw [hne c x a regQ (by decide)]; exact hQ
        · rw [hne c x a regC (by decide), hne c x a regHp (by decide)]; exact hC
        · rw [hne c x a regHp (by decide)]; omega
        · rw [hne c x a regFp (by decide)]; exact hfd
        · rw [hne c x a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
        · rw [hne c x a regC (by decide)]; exact fits_mono hF (by dsimp only [Y1]; omega)
      have hbadK : ∀ c a, c.pc = o + (6 + lS) → PreQ c → ¬ A g x a →
          queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a → ∀ Tm,
          runIn (spec := wireSpec I) w M p (o + (6 + lS) + 1)
            (o + (6 + lS) + 1 + (lG + 4 + lD + 3)) Tm
            (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a) = pure none := by
        intro c a hpc ⟨_, hQ, hC, hqle, hle, _, _, _, hF⟩ ha hok' Tm
        obtain ⟨gG, hGB⟩ := hGuard.1 x a (spec := wireSpec I)
        refine runIn_none_of_block
          (hGB.congr_f (f' := fun _ => pure none) (fun _ _ => by simp [ha]))
          (by omega) _ (by simp [queryCfg, hpc]) ⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_⟩ Tm
        · rw [hne c x a regC (by decide)]; exact wordsAt_writeWords _ _ _
        · rw [hne c x a regC (by decide)]; exact hok'.2
        · rw [hne c x a regQ (by decide)]; exact hQ
        · rw [hne c x a regC (by decide), hne c x a regQ (by decide), hQ]
          exact fits_mono hF (by dsimp only [Y1]; omega)
      have htK : ∀ c a, PreQ c → A g x a → 1 + wordsFor w (c.data.regs regQ) +
          (packBits w (aEncI I g x a)).length + (tG (L x) + 4 + tD (LAns x) + 3) ≤
            1 + tS x + L x + (tG (L x) + 4 + tD (LAns x) + 3) := by
        intro c a ⟨_, hQ, _, _, hle, _⟩ ha
        rw [hQ, ← packBits_length hw]
        have := packBits_length_le hw (aEncI I g x a); have := hLa a ha; omega
      have hQT := Computational.Proofs.WordRAM.Compile.QueryG.JSpec.queryThen
        (spec := wireSpec I) (w := w) (M := M) (p := p)
        (o := o + (6 + lS)) (lK := lG + 4 + lD + 3) (tK := tG (L x) + 4 + tD (LAns x) + 3)
        (t := 1 + tS x + L x + (tG (L x) + 4 + tD (LAns x) + 3))
        (⟨g, x⟩ : (wireSpec I).Domain) regHp regQ regC regT
        hIQ hfitQ hinQ (fun a => A g x a) hokQ hK_js hpreK hbadK
        (fun c ⟨_, hQ, _, _, hle, _⟩ => by rw [hQ, ← packBits_length hw]; omega) htK
      have hFull := JSpec.bind hHead (fun _ => hQT) (fun c _ c₁ _ hFP _ ⟨_, hc₁, _, hd2⟩ => by
        subst c₁; exact hHeadPreQ c hFP hd2)
      let Fmodel : RAMCfg numRegs →
          OracleComp (unifSpec + wireSpec I) (Option ((I.cod g).denote × RAMCfg numRegs)) :=
        fun c => obind (pure (some (x, gHead c))) (fun ac =>
          (query (spec := unifSpec + wireSpec I) (.inr ⟨g, x⟩) :
            OracleComp (unifSpec + wireSpec I) (I.cod g).denote) >>= fun a =>
            if A g x a then pure (some (a, gK a (queryCfg (spec := wireSpec I) w ac.2 regHp regQ
              regC regT ⟨g, x⟩ a)))
            else pure none)
      have hAGF : ∀ c, guardRun I A (Fmodel c) = Fmodel c := fun c =>
        guardRun_obind_eq (guardRun_pure A _) fun _ =>
          guardRun_queryThen_eq g x _ fun _ _ => guardRun_pure A _
      have hEqF : ∀ c, Option.map Prod.fst <$> guardRun I A (Fmodel c) =
          wireEvalA I A (Comp.query g (.var .zero) : Comp O I _ _) (.cons x ρ') := fun c => by
        simp only [Fmodel, obind_pure_some]
        exact guardRun_queryThen A g x (fun a => gK a (queryCfg (spec := wireSpec I) w
          (gHead c) regHp regQ regC regT ⟨g, x⟩ a))
      refine ⟨Fmodel, hAGF, hEqF, ?_⟩
      rw [show lS + lG + lD + 14 = (6 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
      refine hFull.mono (fun _ hc => hc.1) (fun c v c' hc ⟨_, c₁, hmem_h, ⟨_, hc₁, _, hd2⟩, _,
        ⟨a, ha, _, hv_eq, hc'_eq, htp⟩⟩ => ?_) (by dsimp only [Y, Y1]; omega)
      subst c₁ v hc'_eq
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hmem_h
      obtain ⟨_, _⟩ := hmem_h
      obtain ⟨ws, ⟨hws, hn⟩, hwsl, hW1, h1m, hcur, hhp, h1o, hKp⟩ := hd2
      obtain ⟨-, _, h0, hwin, hbhp, hfit, -⟩ := hc.1
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1S_exec stk (offs.headD 0) c
      obtain ⟨hfp_t, hhp_lo_t, hhp_ub_t, hrepr_t, hmem_t⟩ := htp
      have hne' := hne (gHead c) x a
      have hfp_qc : (queryCfg (spec := wireSpec I) w (gHead c) regHp regQ regC regT ⟨g, x⟩ a).data.regs
          regFp = c.data.regs regFp := by
        rw [hne' regFp (by decide)]; dsimp only [gHead]; rw [hKp _ hKeepFp, hFp1]
      have hhp_gH : (gHead c).data.regs regHp = c.data.regs regHp + stk := by
        dsimp only [gHead]; rw [hhp, hHp1]
      have hC_gH : (gHead c).data.regs regC =
          (gHead c).data.regs regHp + (packBits w (qEnc I g x)).length := by
        dsimp only [gHead]; rw [hcur, hC1, hhp_gH, hws, hbits x]
      have h1a := hL x a ha; have h1a' := hLa a ha; have h2a := hmD (hbsf a ha).2.1
      refine ⟨⟨hfp_t.trans hfp_qc, ?_, ?_, ?_, ?_⟩, mem_gsupp_query A g x a ha⟩
      · rw [hne' regHp (by decide), hhp_gH] at hhp_lo_t; omega
      · rw [hne' regC (by decide), hC_gH, hhp_gH] at hhp_ub_t
        have := packBits_length_le hw (qEnc I g x)
        have hb_time := S0.bits_le_time x
        rw [hbits x] at hb_time; change (qEnc I g x).length ≤ S0.time x at hb_time
        dsimp only [Y, Y1, tS] at *; omega
      · rw [hfp_qc] at hrepr_t; exact hrepr_t
      · intro addr haddr houtside
        have hne_dst : addr ≠ c.data.regs regFp + dst := by omega
        rw [hmem_t addr (by rw [hne' regC (by decide), hC_gH, hhp_gH]; omega)
          (by rw [hfp_qc]; exact hne_dst)]
        show writeWords _ _ _ addr = _
        rw [writeWords_below _ _ _ (by rw [hC_gH, hhp_gH]; omega)]
        dsimp only [gHead]
        rw [h1m addr (by rw [hC1]; omega), hM1]
    · -- `BlockExitsClean P` for `codeQueryNS`
      have hHead_spec := det_seq hH1d hSd (fun c _ _ _ hc => by
        obtain ⟨hR, _⟩ := framePre_head hc.2; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc.2
        obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
        exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
          by rw [hC]; exact fits_mono hfit (by dsimp only [Y, Y1]; omega)⟩)
      let oQ := o + (6 + lS)
      let lK := lG + 4 + lD + 3
      let tQ := tS x + L x + ext + tG (L x) + tD (LAns x) + 8
      have hQC : BlockExitsClean (spec := wireSpec I) P w M p oQ (1 + lK) PreQ tQ := by
        intro T c hpc hc hT o_res hm
        obtain ⟨⟨_, ws, ⟨hws, hn⟩, hm_w⟩, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ := hc
        have hR : InR oQ (oQ + (1 + lK)) c.pc := by simp only [InR]; omega
        have hwf : wordsFor w (c.data.regs regQ) = ws.length := by
          rw [hQ, ← packBits_length hw, hws, hbits x]
        have hpreT : c.time + ramInstrPreCost w M (.query regHp regQ regC regT) c.data.regs ≤ T := by
          simp [ramInstrPreCost, hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
        have hfitQ : Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
          rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; omega)
        have hinQ : queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, []) := by
          unfold queryIn
          rw [hm_w, unpackWords_writeWords_take _ _ _ hwf, hws, hn, hbits x]
          obtain ⟨_, -, he⟩ := packBits_spec hw (qEnc I g x)
          rw [he]; simpa using hdec x
        rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) T c hR (by dsimp only [tQ] at hT; omega)] at hm
        unfold ramStepWithin at hm
        rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ] at hm
        dsimp only at hm
        rw [ite_eq_left hpreT, ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ),
          ite_eq_left hfitQ, hinQ] at hm
        simp only [bind_assoc] at hm
        obtain ⟨a, hPa, hk⟩ := (mem_supportWhere_query_inr_bind (⟨g, x⟩ : (wireSpec I).Domain)).1 hm
        have hLaP : (aEncI I g x a).length ≤ L x := hLP x a hPa
        have hPkA : (packBits w (aEncI I g x a)).length ≤ (aEncI I g x a).length :=
          packBits_length_le hw _
        have hLaP' : (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
            Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤ L x := hLaP
        have hPkA' : (packBits w (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
            Σ q : (wireSpec I).Domain, (wireSpec I).Range q))).length ≤
            (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
              Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length := hPkA
        have hWfA' : wordsFor w (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
            Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤
            (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
              Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length := wordsFor_le_self hw _
        have hok' : queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a := by
          unfold queryOK
          exact ⟨fits_mono hF (by dsimp only [Y1]; omega),
            fits_mono hF (by rw [hC]; dsimp only [Y1]; omega)⟩
        set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
        have hqcT : qc.time ≤ T := by
          simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
        have htt : c.time < qc.time := by simp [qc, queryCfg]; omega
        rw [ite_eq_left hok', pure_bind] at hk
        dsimp only at hk
        rw [ite_eq_left hqcT, pure_bind, show runInOrHaltK w M p oQ (oQ + (1 + lK)) T c (.next qc) =
          runInOrHalt w M p oQ (oQ + (1 + lK)) T qc by simp [runInOrHaltK, htt]] at hk
        have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
        have hAns : AnsBits w regC regT qc (aEncI I g x a) :=
          ⟨queryCfg_regs_outLen,
           by rw [hne c x a regC (by decide)]; exact wordsAt_writeWords _ _ _,
           by rw [hne c x a regC (by decide)]; exact hok'.2⟩
        have hql : qc.data.regs regQ = (qEnc I g x).length := by
          rw [hne c x a regQ (by decide)]; exact hQ
        have hFext : Fits w (qc.data.regs regC + qc.data.regs regQ + ext) := by
          rw [hne c x a regC (by decide), hne c x a regQ (by decide), hC, hQ]
          exact fits_mono hF (by dsimp only [Y1, tS] at *; omega)
        by_cases ha : A g x a
        · obtain ⟨hIn, hbsL, hsp⟩ := hbsf a ha
          obtain ⟨gK, hgK⟩ := queryTailN_at hw g x a ha hGuard.1 hB3 hKD hDes hB4 _ _ _
            hIn rfl rfl hsp
          have hPK : TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
              Fits w (qc.data.regs regC + (qEnc I g x).length + ext) := by
            refine ⟨⟨hAns, hql, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
            · rw [hne c x a regC (by decide), hne c x a regHp (by decide)]; exact hC
            · rw [hne c x a regHp (by decide)]; omega
            · rw [hne c x a regFp (by decide)]; exact hfd
            · rw [hne c x a regC (by decide), hC]
              have := hmD hbsL; exact fits_mono hF (by dsimp only [Y1]; omega)
            · rwa [← hql]
          have hmG_le := hmG hLaP
          have hmG_le' : tG (BitCodec.encode (⟨⟨g, x⟩, a⟩ :
              Σ q : (wireSpec I).Domain, (wireSpec I).Range q)).length ≤ tG (L x) := hmG hLaP'
          have hmD_le := hmD hbsL
          have hqc_tail_T : qc.time + (tG (aEncI I g x a).length + 4 + tD (bsf a).length + 3) ≤ T := by
            simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
          rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lK) T
            ⟨by omega, by omega⟩ qc] at hk
          refine cleanExit_obind
            ((blockExitsClean_of_det (P := P) hgK fun _ _ h => h) T qc hpc1 hPK hqc_tail_T)
            (fun c₃ _ hpc₃ htm₃ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hk
          dsimp only at hm₂
          rw [runInOrHalt_out w M p oQ (oQ + (1 + lK)) T c₃ (by simp only [InR]; omega),
            supportWhere_pure, Set.mem_singleton_iff] at hm₂
          subst hm₂
          refine ⟨by omega, ?_⟩
          simp only [qc, queryCfg] at htm₃; rw [hQ, ← packBits_length hw] at htm₃
          dsimp only [tQ]; omega
        · have hmG_le := hmG hLaP
          have hqc_g_T : qc.time + tG (aEncI I g x a).length ≤ T := by
            simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
          have hFitT : Fits w (qc.data.regs regT) := by rw [hAns.1]; exact hok'.1
          rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lG) T
            ⟨by omega, by dsimp only [lK]; omega⟩ qc] at hk
          unfold obind at hk
          obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_bind P).1 hk
          obtain ⟨hCl, hNoInl⟩ :=
            (hGuard.2 x a hPa).2 ha T qc hpc1 hAns hql hFitT hFext hqc_g_T r₁ hr₁
          rcases r₁ with _ | (c₁ | ⟨out, c_end⟩)
          · exact False.elim hCl
          · exact absurd rfl (hNoInl c₁)
          · dsimp only [Option.elimM] at hcont
            rw [supportWhere_pure, Set.mem_singleton_iff] at hcont
            subst hcont; exact hCl
      let PreAll : RAMCfg numRegs → Prop := fun c =>
        FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
          compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
      have hAll := blockExitsClean_seq (PreA := PreAll) hHead_spec
        ((blockExitsClean_of_det (P := P) hHead_spec fun _ _ h => h).mono (fun _ _ hc => hc.1) le_rfl)
        hQC (fun _ _ hc => hc.1)
        (fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨_, e2, _, hd2⟩ => by subst e2; exact hHeadPreQ c hFP hd2)
      rw [show lS + lG + lD + 14 = (6 + lS) + (1 + lK) by dsimp only [lK]; omega]
      exact hAll.mono (fun _ _ h => h) (by dsimp only [Y, Y1, tQ]; omega)
  exact ⟨fun ρ hb => (hBoth ρ hb).1, fun ρ hb => (hBoth ρ hb).2⟩

end QueryClean
end CompilerClean

section CompKindQueryClean

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) :
    m ≤ ndesTD L w m := by
  unfold ndesTD
  have h1 : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) :=
    Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

theorem e2eOp_layEnc_kindWire {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (_root_.Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y =
    kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact sessCodLay_layEnc (.curve .decEncCheck) y
  · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
  · exact sessCodLay_layEnc .ptEnc y
  · exact sessCodLay_layEnc .ptDec y
  · exact sessCodLay_layEnc (.sym os) y
  · exact sessCodLay_layEnc (.spqr osp) y
  · exact pqxdhOp_layEnc ℓ Pt op x y

theorem e2eOpRawExt_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdyn : isDynAnsE2EOp o = true) (n : ℕ) :
    e2eOpRawExt ℓ o n = n + (18 * ℓ + 2 ^ 18) := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpRawExt]; omega)

theorem e2eOpRawExt_stat {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdynF : isDynAnsE2EOp o = false) (n : ℕ) :
    e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases os <;> first | exact Bool.noConfusion hdynF | rfl
  · cases osp <;> rfl
  · cases op <;> rfl

theorem e2eOp_sigma_len_le {S : Setup} {ℓ w capRaw : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (o : (_root_.ReductionDsl.atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (_root_.Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩))).denote)
    (hR : compKindRawShortAns S ℓ Pt MP w hw capRaw (.inl (.inl ⟨o, ho⟩)) x y) :
    (BitCodec.encode (⟨⟨.inl (.inl ⟨o, ho⟩), x⟩, y⟩ :
      Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
    (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      e2eOpRawExt ℓ o (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length := by
  dsimp only [compKindRawShortAns] at hR
  have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hR hnh)
  rw [compKindBij_sigma_split S ℓ Pt MP w hw (.inl (.inl ⟨o, ho⟩)) x y, List.length_append]
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      (kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)
        ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inl ⟨o, ho⟩)) x y)).length ≤ _
  omega

theorem keyInd_sigma_len_le {S : Setup} {ℓ w capRaw : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inr (.inr .keyInd)))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inr (.inr .keyInd)))).denote)
    (hR : compKindRawShortAns S ℓ Pt MP w hw capRaw (.inl (.inr (.inr .keyInd))) x y) :
    (BitCodec.encode (⟨⟨.inl (.inr (.inr .keyInd)), x⟩, y⟩ :
      Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
    (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) x)).length +
      capRaw := by
  dsimp only [compKindRawShortAns] at hR
  have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hR
  rw [compKindBij_sigma_split S ℓ Pt MP w hw (.inl (.inr (.inr .keyInd))) x y, List.length_append]
  change (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) x)).length +
      (kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) x)
        ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inr (.inr .keyInd))) x y)).length ≤ _
  omega

/-- Parametric **`QueryCodeCleanOn` under `compKindWireShortAns`** for any `QueryCode` sharing
`gQ`/`lQ`/`rQ` with `compKindQueryCode ... capGuard` and having `capRaw` raw-answer slack on
`.keyInd`. -/
theorem compKindQueryCode_cleanOn_wire_gen {S : Setup} {ℓ w B capGuard capRaw extraKi : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) (hCapLe : capGuard ≤ capRaw)
    (hPA_raw : ∀ g x y, e2eActiveTag g → compKindWireShortAns S ℓ Pt MP w hw ⟨g, x⟩ y →
      compKindRawShortAns S ℓ Pt MP w hw capRaw g x y)
    (qc : QueryCode (compKindIface S ℓ Pt MP w hw))
    (hgQ : qc.gQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).gQ)
    (hlQ : qc.lQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).lQ)
    (hrQ : qc.rQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).rQ)
    (hXQ_op : ∀ o ho x,
      (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
        qc.XQ (.inl (.inl ⟨o, ho⟩)) x)
    (hXQ_ki : ∀ x,
      (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).XQ (.inl (.inr (.inr .keyInd))) x + extraKi ≤
        qc.XQ (.inl (.inr (.inr .keyInd))) x)
    (hExtraKi : 2 * capRaw ≤ 2 * capGuard + extraKi) :
    QueryCodeCleanOn (O := O) (compKindWireShortAns S ℓ Pt MP w hw) w M (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw capGuard) B e2eActiveTag qc := by
  let P := compKindWireShortAns S ℓ Pt MP w hw
  let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (Σ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote) (instBitCodecCompKindDom S ℓ Pt MP w hw) :=
    lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  intro g hg
  refine PrimOKCClean.mono_time ?_
    (fun _ => Nat.le_add_left _ (B * (compKindIface S ℓ Pt MP w hw).qCost g))
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inl ⟨o, ho⟩)
    let gCap := e2eOpGuardCap ℓ o
    have hbits : ∀ x, S0.2.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote) :=
      e2eOpSer_bits MP _ (Inst1.e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh
    have hlay := e2eOp_layEnc_kindWire MP hw o ho
    have hLP_fn : ∀ x y, compKindRawShortAns S ℓ Pt MP w hw capRaw g0 x y →
        (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote),
          (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
        (BitCodec.encode (Bij.toQ g0 x)).length +
          e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length :=
      e2eOp_sigma_len_le MP hw o ho hnh
    have hA_raw : ∀ x y, compKindAnsPred S ℓ Pt MP w hw capGuard g0 x y →
        compKindRawShortAns S ℓ Pt MP w hw capRaw g0 x y := by
      intro x y hA
      have := compKindRawShortAns_of_ansPred (cap := capGuard) MP hw g0 x y hA
      exact this
    have hG_iff : ∀ x y, compKindAnsPred S ℓ Pt MP w hw capGuard g0 x y ↔
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ gCap := fun x y => by
      dsimp only [compKindAnsPred, g0, gCap]
      rw [shortAnsAt_kindWire_iff]; exact ⟨fun h => h hnh, fun h _ => h⟩
    have hSplit : ∀ x y, (BitCodec.encode (⟨⟨g0, x⟩, y⟩ :
        Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote),
          (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length =
        (BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote)).length +
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length := fun x y => by
      rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append]
    have hCodeEq : qc.gQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).gQ g0 ∧
        qc.lQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).lQ g0 ∧
        qc.rQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).rQ g0 :=
      ⟨congrFun hgQ g0, congrFun hlQ g0, congrFun hrQ g0⟩
    refine PrimOKCClean.mono_time ?_ (hXQ_op o ho)
    rw [hCodeEq.1, hCodeEq.2.1, hCodeEq.2.2]
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [compKindQueryCode, g0, hnh, ↓reduceDIte, hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
      exact queryPrimOKN_stk_clean (O := O) P (ext := 2 ^ 17) (KeepD := (· = regFp)) hw g0 S0.2
        (zeroLenGuardBlk_length (2 ^ 17)) (wordBaseDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 17)
        (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := wordBaseTD w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw g0 _ hG_iff hSplit le_rfl hblk)
        (fun p off hb hblk => wordBase_desFOKN_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
        (fun x y hA => by
          have h := (hG_iff x y).1 hA
          exact ⟨kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y),
            ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), h⟩, h,
            compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => hLP_fn x y (hA_raw x y hA))
        (fun x y hP => hLP_fn x y (hPA_raw g0 x y hg hP))
        (fun _ _ _ => le_rfl) (wordBaseTD_mono w)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      have hExt : ∃ ext0, gCap ≤ ext0 ∧
          ∀ x, e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length + ext0 ≤
            2 * e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := by
        by_cases hdyn : isDynAnsE2EOp o = true
        · refine ⟨18 * ℓ + 2 ^ 18, ?_, fun x => ?_⟩
          · have h0 := e2eOpRawExt_dyn (MP := MP) o hdyn 0
            have := e2eOpGuardCap_le_rawExt ℓ o 0; dsimp only [gCap]; omega
          · have hr := e2eOpRawExt_dyn (MP := MP) o hdyn (BitCodec.encode (Bij.toQ g0 x)).length; omega
        · have hdynF : isDynAnsE2EOp o = false := Bool.eq_false_iff.2 hdyn
          exact ⟨e2eOpRawExt ℓ o 0, e2eOpGuardCap_le_rawExt ℓ o 0, fun x => by
            rw [e2eOpRawExt_stat (MP := MP) o hdynF]; omega⟩
      obtain ⟨ext0, hCapLe, hExtLe⟩ := hExt
      simp only [compKindQueryCode, g0, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
      refine PrimOKCClean.mono_time
        (queryPrimOKN_stk_clean (O := O) P (ext := ext0) (KeepD := (· = regFp)) hw g0 S0.2
          (zeroLenGuardBlk_length gCap) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _)
          (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length +
            e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length)
          (LAns := fun _ => gCap) (tG := fun _ => 5)
          (tD := ndesTD (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) w)
          rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
          (fun p off hblk => zeroLenGuardClean_any P hw g0 _ hG_iff hSplit hCapLe hblk)
          (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
            (sLayK_desFOKN_of_fits hw hPt ((compKindIface S ℓ Pt MP w hw).cod g0)
              (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) M p off hb hblk))
          (fun x y hA => ⟨kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y),
            (hlay x y).symm, (hG_iff x y).1 hA, compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
          (fun x y hA => hLP_fn x y (hA_raw x y hA))
          (fun x y hP => hLP_fn x y (hPA_raw g0 x y hg hP))
          (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
        (fun x => by have := hExtLe x; dsimp only [Bij, g0, gCap, S0] at this ⊢; omega)
  · nomatch s
  · cases gK
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    let g0 : (compKindIface S ℓ Pt MP w hw).Tag := .inl (.inr (.inr .keyInd))
    have hCodeEq : qc.gQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).gQ g0 ∧
        qc.lQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).lQ g0 ∧
        qc.rQ g0 = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).rQ g0 :=
      ⟨congrFun hgQ g0, congrFun hlQ g0, congrFun hrQ g0⟩
    refine PrimOKCClean.mono_time ?_ (hXQ_ki)
    rw [hCodeEq.1, hCodeEq.2.1, hCodeEq.2.2]
    simp only [compKindQueryCode, g0]
    have hbits : ∀ x, S0.bits x =
        BitCodec.encode (⟨g0, x⟩ : Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
          ((compKindIface S ℓ Pt MP w hw).dom g').denote) :=
      fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x
    have hL_fn := keyInd_sigma_len_le (S := S) (capRaw := capRaw) MP hw
    refine PrimOKCClean.mono_time
      (queryPrimOKN_stk_clean (O := O) P (ext := capRaw) (KeepD := (· = regFp)) hw g0 S0
        (zeroLenGuardBlk_length capGuard) (keyIndRespDesCode_length ℓ w Pt hw4)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capRaw)
        (LAns := fun _ => capGuard) (tG := fun _ => 5) (tD := ndesTD (keyIndRespLay ℓ Pt) w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw g0
          (fun x y => (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
          (fun x y => by rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append])
          hCapLe hblk)
        (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
          (keyIndResp_desFOKN hw4 M p off hb hblk))
        (fun x y hA => by
          dsimp only [compKindAnsPred, g0] at hA
          have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
          exact ⟨BitCodec.encode (keyIndRdec y), rfl, h,
            compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => hL_fn x y (by
          dsimp only [compKindAnsPred, compKindRawShortAns, g0] at hA ⊢
          exact shortAnsAt_mono hA hCapLe))
        (fun x y hP => hL_fn x y (hPA_raw g0 x y hg hP))
        (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
      (fun x => by dsimp only [Bij, g0, S0]; omega)
  · exact hg.elim

/-- **`QueryCodeCleanOn` for `compKindQueryCode` under `compKindWireShortAns` (`W_chal` answers)**,
requiring **no** `P → compKindAnsPred` assumption on `MPrimG` ops! -/
theorem compKindQueryCode_cleanOn_wire {S : Setup} {ℓ w B : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) :
    QueryCodeCleanOn (O := O) (compKindWireShortAns S ℓ Pt MP w hw) w M (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw (9 * ℓ + 2 ^ 23)) B e2eActiveTag
      (compKindQueryCode S ℓ Pt MP w hw hw4 (9 * ℓ + 2 ^ 23)) :=
  compKindQueryCode_cleanOn_wire_gen (capGuard := 9 * ℓ + 2 ^ 23) (capRaw := 9 * ℓ + 2 ^ 23)
    (extraKi := 0) hLaw hPt hw4 le_rfl
    (fun g x y _ hP => compKindRawShortAns_of_wireShortAns MP hw g x y hP)
    _ rfl rfl rfl (fun _ _ _ => le_rfl) (fun _ => le_rfl) (by omega)

end CompKindQueryClean

/-! ## §4. Phase-Level `WCost` & `RAMPhaseHaltsAt` (`outBits ≠ [] → ...`) Without `hPA` -/

section PhaseBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Phase `WCost` without `hPA`** from `DesSerOKG` + `GenOKCFClean`:
because `guardRun I Ans (F (gP c0)) = F (gP c0)`, `GuardedQueriesWithin` bounds `WCost P` on
`runIn`, and normal exits run deterministic `pc.suf` + `.halt` (`0` query weight). -/
theorem phase_clean_wCost
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ)
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ} {B : ℕ}
    (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    WCost P (fun q => wt q.1)
      (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
        fuel snap bs) B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hblk : BlockAt Pprog pc.pre.length (g pc.offs pc.dst pc.pre.length) :=
    blockAt_append _ _ _
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, hAG, hEqA, hJ⟩ := hok.1 ρ hb
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
      by omega]
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload
  have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hgP_t : (gP c0).time ≤ tP := by omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre htm
  -- 1. `WCost P` on `F (gP c0)` from `hAG` + `hEqA` + `hGQ`
  have hW_eval : WCost P (fun q => wt q.1) (wireEvalA I Ans cm ρ) B :=
    wireQueriesWithin_imp_wCost P _ B hGQ
  have hW_F : WCost P (fun q => wt q.1) (F (gP c0)) B := by
    rw [← hAG (gP c0), ← wCost_map_iff (Option.map Prod.fst), hEqA (gP c0)]
    exact hW_eval
  -- 2. `WCost P` on `runIn` of body `[lP, lP + lB)` at `fuel`
  have hRunBody : runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel
      (gP c0) = Option.map Prod.snd <$> F (gP c0) :=
    hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ fuel (by omega)
  have hW_body_run : WCost P (fun q => wt q.1)
      (runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel (gP c0)) B := by
    rw [hRunBody, wCost_map_iff]; exact hW_F
  -- 3. Normal body exits `c₂` run deterministic `pc.suf` + `.halt` (`0` query weight)
  have hSufZero : ∀ c₂, some c₂ ∈ supportWhere P
      (runIn (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) fuel (gP c0)) →
      ∀ F', WCost P (fun q => wt q.1) (ramRunWithin (spec := wireSpec I) w M Pprog fuel F' c₂) 0 := by
    intro c₂ hc₂ F'
    have hc₂_raw := supportWhere_subset_support P _ hc₂
    rw [hRunBody, support_map] at hc₂_raw
    obtain ⟨o', ho', he⟩ := hc₂_raw
    rcases o' with _ | ⟨v, c₂'⟩
    · cases he
    · have heq : c₂' = c₂ := Option.some.inj he; subst c₂'
      obtain ⟨hpc₂, htm₂, hd, hv⟩ := hJ.post (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ v c₂ ho'
      obtain ⟨hPreS, hFitH, hWordsH, -⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
      -- Split `ramRunWithin` from `c₂` across `pc.suf` (`[lP + lB, lP + lB + lS)`)
      refine wCost_ramRunWithin_of_runIn P (fun q => wt q.1) w M Pprog
        (pc.pre.length + lB) (pc.pre.length + lB + pc.suf.length) fuel F' c₂ 0
        (by rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega)]; exact wCost_pure _ 0)
        (fun c₃ hc₃ F'' => ?_)
      have hc₃_raw := supportWhere_subset_support P _ hc₃
      rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega), support_pure, Set.mem_singleton_iff,
        Option.some.injEq] at hc₃_raw
      subst hc₃_raw
      have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
      cases F'' with
      | zero => rw [ramRunWithin_zero]; exact wCost_pure none 0
      | succ F''' =>
        rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len
          (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F''']
        exact wCost_pure _ 0
  have hW_from_gP : ∀ F', WCost P (fun q => wt q.1)
      (ramRunWithin (spec := wireSpec I) w M Pprog fuel F' (gP c0)) B :=
    fun F' => wCost_ramRunWithin_of_runIn P (fun q => wt q.1) w M Pprog
      pc.pre.length (pc.pre.length + lB) fuel F' (gP c0) B hW_body_run hSufZero
  -- 4. Prefix `[0, lP)` (`0` query weight) followed by `gP c0` (`B` query weight)
  unfold ramRunPhase
  rw [hload]
  have hP0_run : runIn (spec := wireSpec I) w M Pprog 0 pc.pre.length fuel c0 =
      pure (some (gP c0)) := by
    simpa [Nat.zero_add] using hP.run c0 ⟨hc0_pc, rfl⟩ fuel (by omega)
  have hStep4 := wCost_ramRunWithin_of_runIn_add P (fun q => wt q.1) w M Pprog
    0 pc.pre.length fuel fuel c0 0 B
    (by rw [hP0_run]; exact wCost_pure _ 0)
    (fun c₁ hc₁ F' => by
      have hc₁_raw := supportWhere_subset_support P _ hc₁
      rw [hP0_run, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw
      subst hc₁_raw
      exact hW_from_gP F')
  simpa only [Nat.zero_add] using hStep4

/-- **Core wire-level halting without `hPA`** from `DesSerOKG` + `GenOKCFClean`:
* `none` never occurs under `supportWhere P`,
* every halting outcome has `time ≤ fuel` and `queries ≤ fuel`, and
* whenever `out ≠ []`, the run exited the body normally (`res = .inl c₂`) so `Rel` holds for
  some `v ∈ gsupp I Ans (wireEval cm ρ)`. -/
theorem phase_clean_haltsAt_core
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ) :
    ∀ o ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
          fuel snap bs),
      ∃ out c_end, o = some (out, c_end) ∧
        c_end.time ≤ fuel ∧ c_end.queries ≤ fuel ∧
        (out ≠ [] → ∃ v ∈ gsupp I Ans (wireEval cm ρ),
          Rel (out, ⟨c_end.data, c_end.touched⟩) (m v)) := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hblk : BlockAt Pprog pc.pre.length (g pc.offs pc.dst pc.pre.length) :=
    blockAt_append _ _ _
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, _, _, hJ⟩ := hok.1 ρ hb
  have hhalt : Pprog[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
    simp only [Pprog, phaseProg, List.append_assoc]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.getElem?_append_right (by omega)]
    simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
      by omega]
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload
  have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hgP_t : (gP c0).time ≤ tP := by omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre htm
  let T_body := (gP c0).time + time ρ
  have hCleanBody := (hok.2 ρ hb) T_body (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ le_rfl
  have hnn_body : none ∉ support (simulateQ (implWhere P)
      (runInOrHalt (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB)
        T_body (gP c0))) := by
    rw [← supportWhere_eq_support_simulateQ]
    exact fun hn => hCleanBody none hn
  let tailModel : HaltOrExit numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (List Bool × RAMCfg numRegs)) :=
    fun res => match res with
      | .inl c₂ => pure (some (haltOut w pc.ptr pc.len (gS c₂), haltCfg w pc.ptr pc.len (gS c₂)))
      | .inr oc => pure (some oc)
  have hSufSim : ∀ c₂,
      some (.inl c₂) ∈ support (simulateQ (implWhere P)
        (runInOrHalt (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB)
          T_body (gP c0))) →
      ∀ F₂, tS + 1 ≤ F₂ →
        simulateQ (implWhere P) (id <$> ramRunWithin (spec := wireSpec I) w M Pprog fuel F₂ c₂) =
          simulateQ (implWhere P)
            (pure (some (haltOut w pc.ptr pc.len (gS c₂), haltCfg w pc.ptr pc.len (gS c₂)))) := by
    intro c₂ hc₂ F₂ hF₂
    rw [← supportWhere_eq_support_simulateQ] at hc₂
    have hc₂_in := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M Pprog pc.pre.length (pc.pre.length + lB)
        T_body (gP c0) c₂).1 hc₂)
    rw [hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ T_body le_rfl, support_map] at hc₂_in
    obtain ⟨o', ho', he⟩ := hc₂_in
    rcases o' with _ | ⟨v, c₂'⟩
    · cases he
    · have heq : c₂' = c₂ := Option.some.inj he; subst c₂'
      obtain ⟨hpc₂, htm₂, hd, hv⟩ := hJ.post (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ v c₂ ho'
      obtain ⟨hPreS, hFitH, hWordsH, -⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
      have hbrS := codeSpec_ramRunWithin_eq_sim (implWhere P) hS (c := c₂) ⟨hpc₂, hPreS⟩
        (by simp) id
        (fun c₃ => pure (some (haltOut w pc.ptr pc.len c₃, haltCfg w pc.ptr pc.len c₃)))
        fuel 1 (by omega)
        (fun c₃ hc₃ F₃ hF₃ => by
          have hc₃_raw := support_simulateQ_subset (implWhere P) _ hc₃
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₃_raw
          subst hc₃_raw
          have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
          obtain ⟨F₃', rfl⟩ : ∃ F₃', F₃ = F₃' + 1 := ⟨F₃ - 1, by omega⟩
          rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len
            (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F₃']
          simp [haltOut, haltCfg])
        F₂ (by omega)
      simpa [obind] using hbrS
  have hBodySim : ∀ F₁, time ρ + tS + 1 ≤ F₁ →
      simulateQ (implWhere P)
        (id <$> ramRunWithin (spec := wireSpec I) w M Pprog fuel F₁ (gP c0)) =
      simulateQ (implWhere P)
        (obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0))
          tailModel) :=
    fun F₁ hF₁ => by
      refine (ramRunWithin_runInOrHalt_sim (implWhere P) w M Pprog pc.pre.length
        (pc.pre.length + lB) T_body fuel (tS + 1) (by dsimp only [T_body]; omega) id
        (fun c₂ => pure (some (haltOut w pc.ptr pc.len (gS c₂), haltCfg w pc.ptr pc.len (gS c₂))))
        (gP c0) F₁ (by dsimp only [T_body]; omega) hnn_body hSufSim).trans ?_
      congr 1
      refine obind_congr _ fun res _ => ?_
      cases res <;> rfl
  have hPreSim := codeSpec_ramRunWithin_eq_sim (implWhere P) hP (c := c0) ⟨hc0_pc, rfl⟩
    (by simp) id
    (fun _ => obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0))
      tailModel)
    fuel (time ρ + tS + 1) (by omega)
    (fun c₁ hc₁ F₁ hF₁ => by
      have hc₁_raw := support_simulateQ_subset (implWhere P) _ hc₁
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw
      subst hc₁_raw
      exact hBodySim F₁ hF₁)
    fuel (by omega)
  have hPhaseSim : simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs) =
      simulateQ (implWhere P)
        (obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0))
          tailModel) := by
    have hrun : ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs =
        id <$> ramRunWithin w M Pprog fuel fuel c0 := by
      unfold ramRunPhase; rw [hload]; simp
    rw [hrun, hPreSim]; simp [obind]
  intro o ho
  have ho_raw : o ∈ supportWhere P
      (obind (runInOrHalt (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB)
        T_body (gP c0)) tailModel) := by
    rw [supportWhere_eq_support_simulateQ] at ho ⊢
    rwa [← hPhaseSim]
  unfold obind at ho_raw
  obtain ⟨r₁, hr₁, htail⟩ := (mem_supportWhere_bind P).1 ho_raw
  have hcl := hCleanBody r₁ hr₁
  rcases r₁ with _ | (c₂ | ⟨out_e, c_e⟩)
  · exact False.elim hcl
  · dsimp only [Option.elimM, tailModel] at htail
    rw [supportWhere_pure, Set.mem_singleton_iff] at htail
    subst htail
    have ho_supp := supportWhere_subset_support P _ ho
    obtain ⟨ht_le, hq_le⟩ := ramRunPhase_time_and_queries_le M Pprog fuel snap bs ho_supp
    refine ⟨_, _, rfl, ht_le, hq_le, fun _ => ?_⟩
    have hc₂_in := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M Pprog pc.pre.length (pc.pre.length + lB)
        T_body (gP c0) c₂).1 hr₁)
    rw [hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ T_body le_rfl, support_map] at hc₂_in
    obtain ⟨o', ho', he⟩ := hc₂_in
    rcases o' with _ | ⟨v, c₂'⟩
    · cases he
    · have heq : c₂' = c₂ := Option.some.inj he; subst c₂'
      obtain ⟨hpc₂, -, hd, hv⟩ := hJ.post (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ v c₂ ho'
      obtain ⟨-, -, -, hRel⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
      exact ⟨v, hv, hRel⟩
  · dsimp only [Option.elimM, tailModel] at htail
    rw [supportWhere_pure, Set.mem_singleton_iff] at htail
    subst htail
    have ho_supp := supportWhere_subset_support P _ ho
    obtain ⟨ht_le, hq_le⟩ := ramRunPhase_time_and_queries_le M Pprog fuel snap bs ho_supp
    have hout0 : out_e = [] := hcl
    exact ⟨out_e, c_e, rfl, ht_le, hq_le, fun hne => absurd hout0 hne⟩

/-- **`WireIso` transport of `phase_clean_haltsAt_core` into `RAMPhaseHaltsAt` on `W`**. -/
theorem ramPhaseHaltsAt_of_clean_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hP : ∀ q a, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) q a → P q a)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel S_R : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB)
    (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ)
    (hTchW : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
        (ramRunPhase (spec := W) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < S_R)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      post out snap') :
    RAMPhaseHaltsAt W w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      fuel fuel S_R ansW (fun out snap' => out ≠ [] → post out snap') snap bs := by
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  intro o ho
  rw [supportAnsAt_eq_supportWhere] at ho
  have ho_wire : o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs) := by
    have ho_tr := ho
    rw [ramRunPhase_transport e] at ho_tr
    have ho_sh := supportWhere_wireIso_subset e
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
      (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).mp ha) _ ho_tr
    exact supportWhere_mono hP _ ho_sh
  obtain ⟨out, c_end, rfl, ht_le, hq_le, hrel_imp⟩ :=
    phase_clean_haltsAt_core P hg pc hreq fuel snap bs ρ htB hfuel hds hfits o ho_wire
  exact ⟨out, c_end, rfl, ht_le, hq_le, touched_card_le_of_lt (hTchW ho),
    fun hne => let ⟨v, hv, hRel⟩ := hrel_imp hne; hPost out ⟨c_end.data, c_end.touched⟩ v hv hRel⟩

end PhaseBridge

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
