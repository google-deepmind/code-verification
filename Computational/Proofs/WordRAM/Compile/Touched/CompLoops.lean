/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import

/-!
# Touched-address sidecar: computation combinators and monadic loops (`CompLoops`)

Untrusted, strictly additive sidecar (`Compile/Touched/CompLoops.lean`).

Proves halt-aware answer-restricted touched-address contracts (`CompHaltTouchedWhere P`,
`CompOKGHT P`, `GenOKCFHT P`, `GenOKCHT P`) for the `Comp` constructors and loop generators:
`bind`, `ite`, `caseOpt`, `caseSum`, `prim`/`sample`/`query`, `iter`, `foldM`, `mapM`,
`consumeFirstM`, and `CompMapCfmOKHT` / `asmExtOKCHaltOn_of_findAny`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Touched.CompLoops

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface iterM foldML mapML consumeFirstML)
open Computational.Proofs.WordRAM.RamLib.Run (obind runIn InR)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt BlockAt.left BlockAt.right
  BlockAt.singleton)
open Computational.Proofs.WordRAM.RamLib.Instr (goto goto_pc goto_time goto_data condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots Repr
  FrameDiscipline exprFitsW ValFitsW EnvFitsW wireSpec wireEval AnsPred gsupp cellPtr)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre ExprOK compFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll constR loadSlot storeSlot
  loadOff loadSlot_regs loadOff_regs AgreeOn)
open Computational.Proofs.WordRAM.Compile.Compose (Mid FramePre.mono_head pre_of_mid disc_repr
  repr_keep straight_det seq_det)
open Computational.Proofs.WordRAM.Compile.SpecG (JSpec CompOKG CompOKGAt)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (r2 r3 r4 r5 pre_fits fits_one
  constFin constFin_length copyFin copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead iteHead_length iteHead_safe
  iteHead_facts sumHead sumHead_length sumHead_safe sumHead_facts payloadCopy payloadCopy_length
  payloadCopy_spec caseOptArm caseSumArm repr_opt_some repr_sum_inl repr_sum_inr
  framePre_congr mid_congr)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (fits_bind bind_keyK CompOKG_bind
  CompOKG_ite CompOKG_caseOpt CompOKG_caseSum JSpec_pre)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode loopCode_length loopFn)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (r6 r7 r8 r9 r10 r11 r12 r13 r14
  r15 appBody)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode codeLet codeIte codeCaseOpt
  codeCaseSum loopX blockAt_cast)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit loopT)
open Computational.Proofs.WordRAM.Compile.CompIter (iterInit iterInit_length iterDec iterDec_length
  IterInv IterInv.data iter_init iter_exit iterInv_k0 iterRound iterRound_JSpec JSpec_loopN
  loopT_const CompOKG_iter_of CompOKG_iter codeIter mid_upd mul_sub_succ mul_sub_le)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt drop_sub_succ roundTime loopT_loopX
  listLoopInit listLoopInit_length listLoopInit_chain stepCursor stepCursor_length stepCursor_chain
  cntDec cntDec_length cntDec_facts cntDec_safe chain_keep valFitsW_of_mem_take)
open Computational.Proofs.WordRAM.Compile.CompFoldM (fits_foldM FoldInv FoldInv.data fold_pre_z
  fold_init fold_exit foldInv_k0 fold_bodyFits foldStep foldRound_JSpec CompOKG_foldM_of
  CompOKG_foldM codeFoldM foldMLen foldMReq)
open Computational.Proofs.WordRAM.Compile.CompMapM (RawChain ReprWords mapMInitPre
  mapMInitPre_length mapMPushTail mapMPushTail_length mapMPre mapMPre_length mapMPostA
  mapMPostA_length mapMExitLoad mapMExitLoad_facts mapMRevBody mapMRevBody_facts mapMHdrFin
  mapMHdrFin_facts mapMExitCode iterDw revItems revTrace_revItems execExit RevTrace RevInv
  revBody_step MapPreJ MapPreJ.data MapInv MapInv.data mapM_init mapM_push mapM_bodyPre
  mapM_exit_spec mapStep JSpec_midLoopN mapMRound_JSpec CompOKG_mapM_of CompOKG_mapM codeMapM
  mapMLen mapMReq)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (cfmSearchTime cfmListTime
  cfmListTime_le expr_cost_pos listLoopInit_r4 cfmCopyInit cfmCopyInit_length cfmCopyInit_facts
  cfmCopyInit_safe nfCore nfCore_length nfCore_post foundSetup foundSetup_length foundSetup_exec
  foundFin foundFin_length foundFin_exec foundTail foundTailG FoundTailPre foundTail_spec
  CfmCopyInv cfmCopy_step CfmSearchInv child_framePre cfm_stepPre cfm_falseNext
  CompOKG_consumeFirstM_of CompOKG_consumeFirstM codeConsumeFirstM consumeFirstMLen
  consumeFirstMReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCode QueryCode CompMapCfmCode
  CompMapCfmOK concreteCompMapCfmCode concreteCompMapCfmCode_ok asmExtCodeC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere supportWhere_subset_support)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (TouchedBelow isSimple isSimpleAll
  InstrTouchedBelow InstrsTouchedBelow execs_touchedBelow constR_instrsTouchedBelow
  loadSlot_instrsTouchedBelow storeSlot_instrsTouchedBelow loadOff_instrsTouchedBelow
  framePre_win_lt_hp BlockTouched blockTouched_of_det ExprOKT GenOKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit outCfg runInOrHalt
  runInOrHalt_out runInOrHalt_deadline runInOrHalt_jump runInOrHalt_branch runInOrHalt_sub
  mem_supportWhere_obind mem_supportWhere_runInOrHalt_inl_iff BlockExitsHaltTouchedWhere
  BlockHaltTouchedWhere blockExitsHaltTouchedWhere_of_det simple_blockExitsHaltTouchedWhere
  simple_blockHaltTouchedWhere blockExitsHaltTouchedWhere_seq blockHaltTouchedWhere_seq
  blockExitsHaltTouchedWhere_ite blockExitsHaltTouchedWhere_loop
  blockExitsHaltTouchedWhere_midLoop CompHaltTouchedWhere CompOKGHT CompOKGHT_ret GenOKCFHT
  GenOKCHT PrimOKCHT QueryCodeOKOnHT ExtOKCHaltOn ExtOKCHT ExtOKCAtHT)

local syntax "tch_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| tch_simp [$ls,*]) =>
    `(tactic| simp [InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set, Function.update,
      RAMBinOp.eval, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, regFp, regHp,
      $ls,*])

local syntax "blen" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
local macro_rules
  | `(tactic| blen [$ls,*]) =>
    `(tactic| (simp [List.length_append, List.length_cons, List.length_nil, $ls,*]; try omega))

/-! ## 1. Straight-line helper blocks (`isSimpleAll` & `InstrsTouchedBelow`) -/

section StraightHelpers

@[simp] theorem constFin_isSimpleAll (k dst : Nat) : isSimpleAll (constFin k dst) = true := rfl
@[simp] theorem copyFin_isSimpleAll (k dst : Nat) : isSimpleAll (copyFin k dst) = true := rfl
@[simp] theorem iteHead_isSimpleAll (dst : Nat) : isSimpleAll (iteHead dst) = true := rfl
@[simp] theorem sumHead_isSimpleAll (dst : Nat) : isSimpleAll (sumHead dst) = true := rfl
@[simp] theorem payloadCopy_isSimpleAll (dst i k : Nat) : isSimpleAll (payloadCopy dst i k) = true := rfl
@[simp] theorem iterInit_isSimpleAll (n dst : Nat) : isSimpleAll (iterInit n dst) = true := rfl
@[simp] theorem iterDec_isSimpleAll (dst : Nat) : isSimpleAll (iterDec dst) = true := rfl
@[simp] theorem listLoopInit_isSimpleAll (K curSlot cntSlot : Nat) : isSimpleAll (listLoopInit K curSlot cntSlot) = true := rfl
@[simp] theorem stepCursor_isSimpleAll (curSlot elemSlot : Nat) : isSimpleAll (stepCursor curSlot elemSlot) = true := rfl
@[simp] theorem cntDec_isSimpleAll (cntSlot : Nat) : isSimpleAll (cntDec cntSlot) = true := rfl
@[simp] theorem mapMInitPre_isSimpleAll (K dst : Nat) : isSimpleAll (mapMInitPre K dst) = true := rfl
@[simp] theorem mapMPushTail_isSimpleAll : isSimpleAll mapMPushTail = true := rfl
@[simp] theorem mapMPre_isSimpleAll : isSimpleAll mapMPre = true := rfl
@[simp] theorem mapMPostA_isSimpleAll (dst : Nat) : isSimpleAll (mapMPostA dst) = true := rfl
@[simp] theorem cfmCopyInit_isSimpleAll : isSimpleAll cfmCopyInit = true := rfl
@[simp] theorem nfCore_isSimpleAll (dst : Nat) : isSimpleAll (nfCore dst) = true := rfl

theorem constFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + dst < B) : InstrsTouchedBelow B (constFin k dst) c := by
  simp only [constFin, Basic.instrsTouchedBelow_append]
  exact ⟨constR_instrsTouchedBelow B r2 k c,
    storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by simpa [constR, exec, RAMData.set, regFp, r2] using hd)⟩

theorem copyFin_instrsTouchedBelow {B : Nat} (k dst : Nat) {c : RAMCfg numRegs}
    (hk : c.data.regs regFp + k < B) (hd : c.data.regs regFp + dst < B) :
    InstrsTouchedBelow B (copyFin k dst) c := by
  simp only [copyFin, Basic.instrsTouchedBelow_append]
  exact ⟨loadSlot_instrsTouchedBelow r2 r4 k (by decide) hk,
    storeSlot_instrsTouchedBelow r2 r4 dst (by decide) (by rw [loadSlot_regs (c := c) r2 r4 k (by decide)]; simpa [r2, r4, regFp] using hd)⟩

theorem iteHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + (dst + 1) < B) : InstrsTouchedBelow B (iteHead dst) c := by
  simp only [iteHead, Basic.instrsTouchedBelow_append]
  exact ⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd, constR_instrsTouchedBelow B r3 0 _⟩

theorem sumHead_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + (dst + 1) < B) (hx : c.data.mem (c.data.regs regFp + (dst + 1)) < B) :
    InstrsTouchedBelow B (sumHead dst) c := by
  simp only [sumHead, Basic.instrsTouchedBelow_append]
  exact ⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) (by decide) hd,
    loadOff_instrsTouchedBelow r2 r2 r4 0 (by decide) (by rw [loadSlot_regs (c := c) r2 r4 (dst + 1) (by decide)]; simpa [r2, r4, regFp] using hx)⟩,
    constR_instrsTouchedBelow B r3 0 _⟩

theorem payloadCopy_instrsTouchedBelow {B : Nat} (dst i k : Nat) {c : RAMCfg numRegs}
    (hd1 : c.data.regs regFp + (dst + 1) < B) (hxi : c.data.mem (c.data.regs regFp + (dst + 1)) + i < B)
    (hdk : c.data.regs regFp + (dst + k) < B) : InstrsTouchedBelow B (payloadCopy dst i k) c := by
  have h4 : r4 ≠ regFp := by decide
  have h42 : r4 ≠ r2 := by decide
  simp only [payloadCopy, Basic.instrsTouchedBelow_append]
  refine ⟨⟨loadSlot_instrsTouchedBelow r2 r4 (dst + 1) h4 hd1,
    loadOff_instrsTouchedBelow r2 r2 r4 i h42 (by rw [loadSlot_regs (c := c) r2 r4 (dst + 1) h4]; simpa [r2, r4, regFp] using hxi)⟩,
    storeSlot_instrsTouchedBelow r2 r4 (dst + k) h4
      (by rw [Prims.execs_append, loadOff_regs _ r2 r2 r4 i h42, loadSlot_regs (c := c) r2 r4 (dst + 1) h4]; simpa [r2, r4, regFp] using hdk)⟩

theorem iterInit_instrsTouchedBelow {B : Nat} (n dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + (dst + 2) < B) : InstrsTouchedBelow B (iterInit n dst) c := by
  simp only [iterInit, Basic.instrsTouchedBelow_append]
  exact ⟨constFin_instrsTouchedBelow n (dst + 2) hd, constR_instrsTouchedBelow B r3 0 _⟩

theorem iterDec_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + (dst + 2) < B) : InstrsTouchedBelow B (iterDec dst) c := by
  simp only [regFp] at hd; tch_simp [iterDec, loadSlot, storeSlot, constR, hd]

theorem listLoopInit_instrsTouchedBelow {B : Nat} (K curSlot cntSlot : Nat) {c : RAMCfg numRegs}
    (hcur : c.data.regs regFp + curSlot < B) (hcnt : c.data.regs regFp + cntSlot < B)
    (hxl : c.data.mem (c.data.regs regFp + curSlot) + 1 < B) :
    InstrsTouchedBelow B (listLoopInit K curSlot cntSlot) c := by
  have hxl0 : c.data.mem (c.data.regs regFp + curSlot) < B := by omega
  simp only [regFp] at hcur hcnt hxl hxl0; tch_simp [listLoopInit, hcur, hcnt, hxl, hxl0]

theorem stepCursor_instrsTouchedBelow {B : Nat} (curSlot elemSlot : Nat) {c : RAMCfg numRegs}
    (hcur : c.data.regs regFp + curSlot < B) (helem : c.data.regs regFp + elemSlot < B)
    (hq : c.data.mem (c.data.regs regFp + curSlot) + 1 < B) :
    InstrsTouchedBelow B (stepCursor curSlot elemSlot) c := by
  have hq0 : c.data.mem (c.data.regs regFp + curSlot) < B := by omega
  simp only [regFp] at hcur helem hq hq0; tch_simp [stepCursor, hcur, helem, hq, hq0]

theorem cntDec_instrsTouchedBelow {B : Nat} (cntSlot : Nat) {c : RAMCfg numRegs}
    (hcnt : c.data.regs regFp + cntSlot < B) : InstrsTouchedBelow B (cntDec cntSlot) c := by
  simp only [regFp] at hcnt; tch_simp [cntDec, hcnt]

theorem mapMInitPre_instrsTouchedBelow {B : Nat} (K dst : Nat) {c : RAMCfg numRegs}
    (hd : c.data.regs regFp + dst < B) (hxl : c.data.mem (c.data.regs regFp + dst) + 1 < B) :
    InstrsTouchedBelow B (mapMInitPre K dst) c := by
  have hxl0 : c.data.mem (c.data.regs regFp + dst) < B := by omega
  simp only [regFp] at hd hxl hxl0; tch_simp [mapMInitPre, hd, hxl, hxl0]

theorem mapMPushTail_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1) (h11 : c.data.regs r11 < B) (h12 : c.data.regs r12 < B)
    (h13 : c.data.regs r13 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B mapMPushTail c := by
  have hhp0 : c.data.regs regHp < B := by omega
  simp only [r6, r11, r12, r13, regHp] at h6 h11 h12 h13 hhp hhp0
  tch_simp [mapMPushTail, h6, h11, h12, h13, hhp, hhp0]

theorem mapMPre_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h7 : c.data.regs r7 < B) (h4 : c.data.regs r4 < B) : InstrsTouchedBelow B mapMPre c := by
  simp only [r7, r4] at h7 h4; tch_simp [mapMPre, h7, h4]

theorem mapMPostA_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd4 : c.data.regs regFp + (dst + 4) < B) (hq1 : c.data.mem (c.data.regs regFp + dst) + 1 < B) :
    InstrsTouchedBelow B (mapMPostA dst) c := by
  have hd0 : c.data.regs regFp + dst < B := by omega
  have hd1 : c.data.regs regFp + dst + 1 < B := by omega
  have hd2 : c.data.regs regFp + dst + 1 + 1 < B := by omega
  have hd4' : c.data.regs regFp + dst + 1 + 1 + 1 + 1 < B := by omega
  simp only [regFp] at hd4 hq1 hd0 hd1 hd2 hd4'; tch_simp [mapMPostA, hq1, hd0, hd1, hd2, hd4']

theorem mapMExitLoad_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h12 : c.data.regs r12 < B) : InstrsTouchedBelow B mapMExitLoad c := by
  simp only [r12] at h12; tch_simp [mapMExitLoad, h12]

theorem mapMRevBody_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1) (h10 : c.data.regs r10 + 1 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B mapMRevBody c := by
  have h10_0 : c.data.regs r10 < B := by omega
  have hhp0 : c.data.regs regHp < B := by omega
  simp only [r6, r10, regHp] at h6 h10 h10_0 hhp hhp0
  tch_simp [mapMRevBody, h6, h10, h10_0, hhp, hhp0]

theorem mapMHdrFin_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h11 : c.data.regs r11 < B) : InstrsTouchedBelow B mapMHdrFin c := by
  simp only [r11] at h11; tch_simp [mapMHdrFin, h11]

theorem cfmCopyInit_instrsTouchedBelow {B dst : Nat} {c : RAMCfg numRegs}
    (hr4 : c.data.regs r4 = c.data.regs regFp + (dst + 2))
    (hd4 : c.data.regs regFp + (dst + 4) < B) : InstrsTouchedBelow B cfmCopyInit c := by
  have hsub : (c.data.regs regFp + (dst + 2)) - 1 = c.data.regs regFp + (dst + 1) := by omega
  have hd1 : c.data.regs regFp + (dst + 1) < B := by omega
  have hd3 : (c.data.regs regFp + (dst + 2)) + 1 < B := by omega
  have hd4' : (c.data.regs regFp + (dst + 2)) + 1 + 1 < B := by omega
  simp only [r4, regFp] at hr4 hsub hd1 hd3 hd4'; tch_simp [cfmCopyInit, hr4, hsub, hd1, hd3, hd4']

theorem nfCore_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd2 : c.data.regs regFp + (dst + 2) < B) (hhp : c.data.regs regHp + 3 < B) :
    InstrsTouchedBelow B (nfCore dst) c := by
  have hd0 : c.data.regs regFp + dst < B := by omega
  have hd1 : c.data.regs regFp + dst + 1 < B := by omega
  have hd2' : c.data.regs regFp + dst + 1 + 1 < B := by omega
  have hp0 : c.data.regs regHp < B := by omega
  have hp1 : c.data.regs regHp + 1 < B := by omega
  have hp2 : c.data.regs regHp + 1 + 1 < B := by omega
  have hp3 : c.data.regs regHp + 1 + 1 + 1 < B := by omega
  simp only [regFp, regHp] at hd0 hd1 hd2' hp0 hp1 hp2 hp3
  tch_simp [nfCore, hd0, hd1, hd2', hp0, hp1, hp2, hp3]

theorem foundSetup_instrsTouchedBelow {B : Nat} (dst : Nat) {c : RAMCfg numRegs}
    (hd6 : c.data.regs regFp + (dst + 6) < B) (hhp : c.data.regs regHp + 2 < B) :
    InstrsTouchedBelow B (foundSetup dst) c := by
  have hd0 : c.data.regs regFp + dst < B := by omega
  have hd1 : c.data.regs regFp + dst + 1 < B := by omega
  have hd2 : c.data.regs regFp + dst + 1 + 1 < B := by omega
  have hd3 : c.data.regs regFp + dst + 1 + 1 + 1 < B := by omega
  have hd4 : c.data.regs regFp + dst + 1 + 1 + 1 + 1 < B := by omega
  have hd6' : c.data.regs regFp + dst + 1 + 1 + 1 + 1 + 2 < B := by omega
  have hp0 : c.data.regs regHp < B := by omega
  have hp1 : c.data.regs regHp + 1 < B := by omega
  simp only [regFp, regHp] at hd0 hd1 hd2 hd3 hd4 hd6' hp0 hp1 hhp
  tch_simp [foundSetup, hd0, hd1, hd2, hd3, hd4, hd6', hp0, hp1, hhp]

theorem appBody_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1) (h15 : c.data.regs r15 + 1 < B)
    (h14 : c.data.regs r14 < B) (hhp : c.data.regs regHp < B) :
    InstrsTouchedBelow B appBody c := by
  have h15_0 : c.data.regs r15 < B := by omega
  simp only [r6, r15, r14, regHp] at h6 h15 h15_0 h14 hhp
  tch_simp [appBody, h6, h15, h15_0, h14, hhp]

theorem foundFin_instrsTouchedBelow {B : Nat} {c : RAMCfg numRegs}
    (h6 : c.data.regs r6 = 1) (h14 : c.data.regs r14 < B) (hhp : c.data.regs regHp + 1 < B) :
    InstrsTouchedBelow B foundFin c := by
  have hhp0 : c.data.regs regHp < B := by omega
  simp only [r6, r14, regHp] at h6 h14 hhp hhp0
  tch_simp [foundFin, h6, h14, hhp, hhp0]

end StraightHelpers

/-! ## 2. Shared touched-block micro-combinators -/

section MicroCombinators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

private theorem copyFin_ex {o k dst : Nat} {Pre : RAMCfg numRegs → Prop} {B : RAMCfg numRegs → Nat}
    (hblk : BlockAt p o (copyFin k dst))
    (hB : ∀ c, Pre c → c.data.regs regFp + k < B c ∧ c.data.regs regFp + dst < B c) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o 6 Pre B := by
  simpa [copyFin_length] using simple_blockExitsHaltTouchedWhere (P := P) (copyFin k dst) hblk
    (copyFin_isSimpleAll _ _) (fun c _ h => copyFin_instrsTouchedBelow k dst (hB c h).1 (hB c h).2)

private theorem comp_copyFin_ex {Γ : List (Ty S)} {u : Ty S} {k : Comp O I Γ u}
    {offs : Slots} {dst src room o lk T_k : Nat} {tk : Env Γ → Nat} {ρ : Env Γ} {hb : Nat}
    (htk : tk ρ ≤ T_k) (hdst : dst ≤ src)
    (hk : CompOKGHT P w M enc A p o lk k offs src room tk)
    (hfin : BlockAt p (o + lk) (copyFin src dst)) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o (lk + 6)
      (fun c => FramePre w enc ρ offs hb src room (tk ρ) c ∧ compFitsW w enc A k ρ)
      (fun c => c.data.regs regHp + (T_k + 6)) := by
  obtain ⟨_, -, hJk⟩ := hk.1 ρ hb
  exact blockExitsHaltTouchedWhere_seq hJk.toBlockSpec (hk.2 ρ hb)
    (copyFin_ex P hfin (B := fun c₂ => c₂.data.regs regHp + 6)
      (Pre := fun c₂ => c₂.data.regs regFp + src < c₂.data.regs regHp + 6)
      fun _ h => ⟨h, by omega⟩)
    (fun _ _ h => h) (fun _ _ _ => by omega)
    (fun c₁ c₂ _ ⟨hP, _⟩ _ _ ⟨_, _, hd, _⟩ => by
      have := hd.1; have := hd.2.1; have := hd.2.2.1; have := hP.2.2.2.1; have := hP.2.2.2.2.1
      exact ⟨by omega, by omega⟩)

private theorem det_pt_one {o le t B0 : Nat} {Pre : RAMCfg numRegs → Prop}
    {Q : RAMCfg numRegs → RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {c₀ : RAMCfg numRegs}
    (hg : BlockSpec (spec := wireSpec I) w M p o le Pre Q t (fun c => pure (some (g c))))
    (hT : BlockTouched (spec := wireSpec I) w M p o le Pre (fun c => c.data.regs regHp + t))
    (hP : Pre c₀) (hB : c₀.data.regs regHp + t ≤ B0) :
    BlockSpec (spec := wireSpec I) w M p o le (fun c => c = c₀) Q t (fun c => pure (some (g c))) ∧
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o le (fun c => c = c₀) (fun _ => B0) :=
  ⟨hg.mono (fun c ⟨hpc, hc⟩ => by subst hc; exact ⟨hpc, hP⟩) (fun _ _ _ h => h) le_rfl,
   ((blockExitsHaltTouchedWhere_of_det (P := P) hg hT (fun _ _ h => h)).toBlockHaltTouchedWhere).mono
     (fun c _ hc => by subst hc; exact hP) (fun c _ hc => by subst hc; exact hB)⟩

private theorem runInOrHalt_straight_step {lo hi a Td : Nat} (is : List (RAMInstr numRegs))
    (hblk : BlockAt p a is) (hsimp : isSimpleAll is = true) (hsub : lo ≤ a ∧ a + is.length ≤ hi)
    {c : RAMCfg numRegs} {res : HaltOrExit numRegs} (hpc : c.pc = a)
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td c)) :
    some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td (execs is c)) ∧
      (execs is c).pc = a + is.length := by
  rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := a) (b := a + is.length) Td hsub c] at hres
  obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_obind P).1 hres
  obtain ⟨-, rfl⟩ := RunOrHalt.runInOrHalt_simple_tail w M p a Td is a c r₁ le_rfl hpc hblk hsimp
    (supportWhere_subset_support P _ hr₁)
  exact ⟨hcont, by simp [hpc]⟩

private theorem runInOrHalt_det_step {lo hi a len t Td_run B0 : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {B_blk : RAMCfg numRegs → Nat} {g : RAMCfg numRegs → RAMCfg numRegs}
    {c : RAMCfg numRegs} {res : HaltOrExit numRegs}
    (hg : BlockSpec (spec := wireSpec I) w M p a len Pre Q t (fun c => pure (some (g c))))
    (hT : BlockTouched (spec := wireSpec I) w M p a len Pre B_blk)
    (hsub : lo ≤ a ∧ a + len ≤ hi) (hpc : c.pc = a) (hP : Pre c) (hB : B_blk c ≤ B0)
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run c)) :
    ((∀ c', res ≠ .inl c') ∧ TouchedBelow B0 c (outCfg res)) ∨
    ((g c).pc = a + len ∧ Q c (g c) ∧ TouchedBelow B0 c (g c) ∧
      some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run (g c))) := by
  have hEx := blockExitsHaltTouchedWhere_of_det (P := P) hg hT (fun _ _ h => h)
  rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := a) (b := a + len) Td_run hsub c] at hres
  obtain ⟨r, hr, hcont⟩ := (mem_supportWhere_obind P).1 hres
  obtain ⟨_, ht0⟩ := hEx Td_run c r hpc hP hr
  have ht := ht0.mono hB
  cases r with
  | inr oc =>
    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
    cases hcont; exact Or.inl ⟨fun _ h => (by cases h), ht⟩
  | inl c' =>
    dsimp only at hcont ht
    have hr' := Basic.runIn_some_mono_T w M p a (a + len) (le_max_left Td_run (c.time + t)) c c'
      (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p a (a + len) Td_run c c').1 hr))
    rw [hg.run c ⟨hpc, hP⟩ _ (le_max_right _ _)] at hr'
    obtain ⟨⟨hpc', hq⟩, -⟩ := hg.post c ⟨hpc, hP⟩ c' hr'
    have hce : c' = g c := by simp at hr'; exact hr'
    subst hce; exact Or.inr ⟨hpc', hq, ht, hcont⟩

private theorem runInOrHalt_jspec_step {α : Type} {lo hi a len t Td_run B0 : Nat}
    {Pre : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → α → RAMCfg numRegs → Prop}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (α × RAMCfg numRegs))}
    {c : RAMCfg numRegs} {res : HaltOrExit numRegs}
    (hJ : JSpec (spec := wireSpec I) w M p a len Pre Q t F)
    (hT : BlockHaltTouchedWhere (spec := wireSpec I) P w M p a len Pre (fun c => c.data.regs regHp + t))
    (hsub : lo ≤ a ∧ a + len ≤ hi) (hpc : c.pc = a) (hP : Pre c) (hB : c.data.regs regHp + t ≤ B0)
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run c)) :
    ((∀ c', res ≠ .inl c') ∧ TouchedBelow B0 c (outCfg res)) ∨
    (∃ b c', some (b, c') ∈ support (F c) ∧ c'.pc = a + len ∧ Q c b c' ∧ TouchedBelow B0 c c' ∧
      some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run c')) := by
  rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := a) (b := a + len) Td_run hsub c] at hres
  obtain ⟨r, hr, hcont⟩ := (mem_supportWhere_obind P).1 hres
  have ht := (hT Td_run c r ⟨hpc, hP⟩ hr).mono hB
  cases r with
  | inr oc =>
    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont
    cases hcont; exact Or.inl ⟨fun _ h => (by cases h), ht⟩
  | inl c' =>
    dsimp only at hcont ht
    have hr' := Basic.runIn_some_mono_T w M p a (a + len) (le_max_left Td_run (c.time + t)) c c'
      (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p a (a + len) Td_run c c').1 hr))
    rw [hJ.run c hpc hP _ (le_max_right _ _), support_map] at hr'
    obtain ⟨o', ho', he⟩ := hr'
    rcases o' with _ | ⟨b, c''⟩
    · cases he
    · obtain rfl := Option.some.inj he
      obtain ⟨hpc', -, hq⟩ := hJ.post c hpc hP b c'' ho'
      exact Or.inr ⟨b, c'', ho', hpc', hq, ht, hcont⟩

private theorem runInOrHalt_branch_step {lo hi Td_run : Nat} {c : RAMCfg numRegs}
    {res : HaltOrExit numRegs} {cnd : RAMCond numRegs} {tgt : Nat}
    (hR : InR lo hi c.pc) (hbr : p[c.pc]? = some (.branch cnd tgt))
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run c)) :
    some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run
      (goto c (if condHolds c cnd then tgt else c.pc + 1))) := by
  by_cases hTd : c.time < Td_run
  · rwa [runInOrHalt_branch w M p hR hTd hbr] at hres
  · rw [runInOrHalt_deadline w M p lo hi Td_run c hR hTd] at hres; simp at hres

private theorem runInOrHalt_jump_out {lo hi Td_run : Nat} {c : RAMCfg numRegs}
    {res : HaltOrExit numRegs} {tgt : Nat}
    (hR : InR lo hi c.pc) (hj : p[c.pc]? = some (.jump tgt)) (hout : ¬ InR lo hi tgt)
    (hres : some res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p lo hi Td_run c)) :
    res = .inl (goto c tgt) := by
  by_cases hTd : c.time < Td_run
  · rw [runInOrHalt_jump w M p hR hTd hj,
      runInOrHalt_out w M p lo hi Td_run _ (by simpa [goto_pc] using hout)] at hres
    simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hres
    exact hres
  · rw [runInOrHalt_deadline w M p lo hi Td_run c hR hTd] at hres; simp at hres

end MicroCombinators

/-! ## 3. `bind`, `ite`, `caseOpt`, `caseSum`, `sample`, and `query` -/

section CoreCombinators

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

/-- **`bind c k` template (`CompOKGHT P`).** -/
theorem CompOKGHT_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) (offs : Slots) (dst room o lc lk : Nat)
    (tc : Env Γ → Nat) (tk : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ tK ρ)
    (hc : CompOKGHT P w M enc A p o lc c offs (dst + 1) (room - 1) tc)
    (hk : CompOKGHT P w M enc A p (o + lc) lk k ((dst + 1) :: offs) (dst + 2) (room - 2) tk)
    (hfin : BlockAt p (o + lc + lk) (copyFin (dst + 2) dst)) :
    CompOKGHT P w M enc A p o (lc + lk + 6) (Comp.bind c k) offs dst room
      (fun ρ => tc ρ + tK ρ + 6) := by
  refine ⟨CompOKG_bind c k offs dst room o lc lk tc tk tK hroom htk hc.1 hk.1 hfin, fun ρ hb => ?_⟩
  obtain ⟨_, -, hJc⟩ := hc.1 ρ hb
  have hKF : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + lc) (lk + 6)
      (fun c₁ => ∃ x ∈ gsupp I A (wireEval c ρ),
        FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2) (tk (.cons x ρ)) c₁ ∧
        compFitsW w enc A k (.cons x ρ))
      (fun c₁ => c₁.data.regs regHp + (tK ρ + 6)) := fun Td c₁ res hpc₁ ⟨x, hx, hP₁, hfit₁⟩ hres =>
    comp_copyFin_ex P (dst := dst) (src := dst + 2) (htk ρ x hx) (by omega) hk (by simpa [Nat.add_assoc] using hfin) Td c₁ res hpc₁ ⟨hP₁, hfit₁⟩ hres
  have hPreC : ∀ c₀, FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧ compFitsW w enc A (Comp.bind c k) ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tc ρ) c₀ ∧ compFitsW w enc A c ρ := fun c₀ h =>
    ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega), (fits_bind.1 h.2).1⟩
  simpa [Nat.add_assoc] using blockHaltTouchedWhere_seq
    (PreA := fun c₀ => FramePre w enc ρ offs hb dst room (tc ρ + tK ρ + 6) c₀ ∧ compFitsW w enc A (Comp.bind c k) ρ)
    (B := fun c₀ => c₀.data.regs regHp + (tc ρ + tK ρ + 6))
    hJc.toBlockSpec ((hc.2 ρ hb).mono (fun c₀ _ h => hPreC c₀ h) (fun _ _ _ => le_rfl))
    hKF (fun c₀ _ h => hPreC c₀ h) (fun _ _ _ => by omega)
    (fun c₀ c₁ _ ⟨hP₀, hfit₀⟩ _ _ ⟨a, _, hdc, hga⟩ => by
      have hv := (fits_bind.1 hfit₀).2 a hga; have htka := htk ρ a hga
      exact ⟨⟨a, hga, bind_keyK (tB := tk (.cons a ρ)) hroom (by omega) hP₀ hdc hv.1, hv.2⟩,
        by have := hdc.2.2.1; omega⟩)

/-- `bind` generator in `GenOKCFHT P` form (`Form1.GenOKCAt.genCF_bind` + touched). -/
theorem genCFHT_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) {gc gk : Gen} {lc lk rc rk : Nat}
    {Fc : Env Γ → Nat} {Fk : Env (t :: Γ) → Nat} (Y : Env Γ → Nat)
    (hC : GenOKCFHT P w M enc A gc lc rc Fc c)
    (hK : GenOKCFHT P w M enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenOKCFHT P w M enc A (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC; obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; try omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, fun p offs dst room o hr hblk => ?_⟩
  simp only [codeLet] at hblk
  exact CompOKGHT_bind P c k offs dst room o lc lk tc tk Y (by omega)
    (fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx))
    (okC p offs (dst + 1) (room - 1) o (by omega) hblk.left.left)
    (okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega)
      (blockAt_cast (o + lc) hblk.left.right (by rw [hlC])))
    (blockAt_cast (o + lc + lk) hblk.right (by blen [hlC, hlK]))

/-- `bind` generator in `GenOKCHT P` form (`CompCompile.genC_bind` + touched). -/
theorem genCHT_bind {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) {gc gk : Gen} {lc lk rc rk : Nat}
    {Xc : Env Γ → Nat} {Xk : Env (t :: Γ) → Nat} {X : Env Γ → Nat}
    (hC : GenOKCHT P w M enc A B gc lc rc Xc c)
    (hK : GenOKCHT P w M enc A B gk lk rk Xk k)
    (hX : ∀ ρ, Xc ρ ≤ X ρ ∧ ∀ x ∈ gsupp I A (wireEval c ρ), Xc ρ + Xk (.cons x ρ) ≤ X ρ)
    (hB6 : 6 ≤ B) :
    GenOKCHT P w M enc A B (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) X (Comp.bind c k) :=
  (genCFHT_bind P c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) hC hK
    (fun ρ x hx => by have := (hX ρ).2 x hx; omega)).mono fun ρ => by
    have := (hX ρ).1; simp only [Comp.cost, Nat.mul_add, Nat.mul_one]; omega

/-- Generic binder arm (`payloadCopy dst i 2` + `s` + `copyFin (dst + 3) dst`) for `caseOpt` / `caseSum`. -/
theorem armBindC_exitsHT {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (hb : Nat) (v : t.denote)
    (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o i ls T : Nat)
    (tS : Env (t :: Γ) → Nat) (Q : RAMCfg numRegs → Prop) (hroom : 4 ≤ room) (hi : i ≤ 1)
    (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hQ : ∀ c, Q c → c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem t v
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hs : ∀ c, Q c → compFitsW w enc A cm ρ → compFitsW w enc A s (.cons v ρ))
    (hpc : BlockAt p o (payloadCopy dst i 2))
    (hS : CompOKGHT P w M enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst)) :
    BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p o (9 + ls + 6)
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (fun c => c.data.regs regHp + T) := by
  have keyPC : ∀ c, FramePre w enc ρ offs hb dst room T c → Q c →
      SafeAll w (payloadCopy dst i 2) c ∧ Mid dst room 0 c (execs (payloadCopy dst i 2) c) ∧
      Repr w enc hb ((execs (payloadCopy dst i 2) c).data.regs regHp)
        (execs (payloadCopy dst i 2) c).data.mem t v
        ((execs (payloadCopy dst i 2) c).data.mem ((execs (payloadCopy dst i 2) c).data.regs regFp + (dst + 2))) := by
    intro c hF hq; have hpf := pre_fits hF; obtain ⟨hxh, hrx⟩ := hQ c hq
    exact payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1 hpf.2.2.2.1 hpf.2.2.2.2
      (by have := fits_one hF; unfold Fits at this ⊢; omega)
      (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
  have hP0 := straight_det (spec := wireSpec I) (w := w) (M := M) (payloadCopy dst i 2) hpc
  rw [payloadCopy_length] at hP0
  have hPSpec : BlockSpec (spec := wireSpec I) w M p o 9
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (fun c c' => c' = execs (payloadCopy dst i 2) c ∧ Mid dst room 0 c c' ∧
        Repr w enc hb (c'.data.regs regHp) c'.data.mem t v (c'.data.mem (c'.data.regs regFp + (dst + 2))))
      9 (fun c => pure (some (execs (payloadCopy dst i 2) c))) :=
    hP0.mono (fun c h => ⟨h.1, (keyPC c h.2.1 h.2.2.2).1⟩)
      (fun c _ h ⟨hpc', hc', _⟩ => by subst hc'; exact ⟨hpc', rfl, (keyPC c h.2.1 h.2.2.2).2⟩) le_rfl
  have hPTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o 9
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c)
      (fun c => c.data.regs regHp + 9) := by
    simpa [payloadCopy_length] using simple_blockHaltTouchedWhere (P := P) (payloadCopy dst i 2) hpc
      (payloadCopy_isSimpleAll _ _ _) (fun c _ ⟨hF, _, hq⟩ => by
        have := framePre_win_lt_hp hF (j := 1) (by omega); have := framePre_win_lt_hp hF (j := 2) (by omega)
        have := (hQ c hq).1; exact payloadCopy_instrsTouchedBelow dst i 2 (by omega) (by omega) (by omega))
  have hSF := comp_copyFin_ex P (ρ := .cons v ρ) (hb := hb) (dst := dst) (src := dst + 3) le_rfl (by omega) hS (by simpa [Nat.add_assoc] using hfin)
  simpa [Nat.add_assoc] using blockExitsHaltTouchedWhere_seq (B := fun c => c.data.regs regHp + T)
    hPSpec hPTch hSF
    (fun _ _ h => h) (fun _ _ _ => by omega) (by
      intro c c₁ _ ⟨hF, hfit, hq⟩ _ _ ⟨hc₁, hm, hr⟩; subst hc₁
      obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := pre_of_mid (dst' := dst + 3) (room' := room - 3) hF hm (by omega) (by omega) (by omega)
      refine ⟨⟨⟨⟨hr, hF1⟩, fun o' ho' => ?_, hb1, hw1, hbh1, Nat.lt_of_le_of_lt (by omega) hfit1, ⟨hv c hq hfit hF.2.2.2.2.2.2, henv1⟩⟩, hs c hq hfit⟩,
        by have := hm.2.2.1; omega⟩
      rcases List.mem_cons.mp ho' with rfl | ho'
      · omega
      · have := hF.2.1 o' ho'; omega)

/-- Generic two-way case (`e` + `head` + `branch (.lt r3 r2)` + else/then arms) for `CompHaltTouchedWhere P`. -/
theorem caseGenC_HT {Γ : List (Ty S)} {ts t : Ty S} (cm : Comp O I Γ t) (e : Expr O Γ ts)
    (bsel : Env Γ → Bool) (head : List (RAMInstr numRegs)) (dec : (Nat → Nat) → Nat → Nat)
    (offs : Slots) (dst room o ls hl le lt : Nat) (tS tArm : Env Γ → Nat) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, compFitsW w enc A cm ρ → exprFitsW w enc e ρ)
    (hS : ExprOKT w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl) (hsimp : isSimpleAll head = true)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hdec : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))) →
      (0 < dec c.data.mem (c.data.regs regFp) ↔ bsel ρ = true))
    (hsafe : ∀ (ρ : Env Γ) (hb : Nat) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w head c ∧ InstrsTouchedBelow (c.data.regs regHp + hl) head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : Nat), bsel ρ = false →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c => c.data.regs regHp + tArm ρ))
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : Nat), bsel ρ = true →
      BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c => c.data.regs regHp + tArm ρ)) :
    CompHaltTouchedWhere P w M enc A p o (ls + hl + (le + 2 + lt)) cm offs dst room
      (fun ρ => tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb
  obtain ⟨gS, hSSpec⟩ := hS.1 ρ hb (spec := wireSpec I)
  have hPreS : ∀ c, FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ compFitsW w enc A cm ρ →
      FramePre w enc ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ := fun c h =>
    ⟨FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) h.1
      (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfits ρ h.2⟩
  have hSSpec' := hSSpec.mono (Pre' := fun c => c.pc = o ∧
      (FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧ compFitsW w enc A cm ρ))
    (fun c h => ⟨h.1, hPreS c h.2⟩) (fun _ _ _ h => h) le_rfl
  have hSTch := ((blockExitsHaltTouchedWhere_of_det (P := P) hSSpec (hS.2 ρ hb (spec := wireSpec I))
    (fun _ _ h => h)).toBlockHaltTouchedWhere).mono (fun c _ h => hPreS c h) (fun _ _ _ => le_rfl)
  have hHSpec := straight_det (spec := wireSpec I) (w := w) (M := M) head hhead; rw [hhl] at hHSpec
  let PreH := fun c₁ : RAMCfg numRegs =>
    FramePre w enc ρ offs hb dst room (hl + (tArm ρ + 2)) c₁ ∧ compFitsW w enc A cm ρ ∧
    Repr w enc hb (c₁.data.regs regHp) c₁.data.mem ts (e.eval ρ) (c₁.data.mem (c₁.data.regs regFp + (dst + 1)))
  have hHSpec' : BlockSpec (spec := wireSpec I) w M p (o + ls) hl PreH
      (fun c₁ c₂ => c₂ = execs head c₁ ∧ PreH c₁) hl (fun c₁ => pure (some (execs head c₁))) :=
    hHSpec.mono (fun c₁ ⟨hpc₁, hc₁⟩ => ⟨hpc₁, (hsafe ρ hb c₁ (FramePre.mono_head hc₁.1 (by omega)) hc₁.2.2).1⟩)
      (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2⟩) le_rfl
  have hHTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + ls) hl PreH (fun c₁ => c₁.data.regs regHp + hl) := by
    simpa only [hhl] using simple_blockHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
      (Pre := PreH) head hhead hsimp (fun c₁ _ hc₁ => (hsafe ρ hb c₁ (FramePre.mono_head hc₁.1 (by omega)) hc₁.2.2).2)
  let PreArm (want : Bool) := fun c : RAMCfg numRegs =>
    bsel ρ = want ∧ FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
    Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ) (c.data.mem (c.data.regs regFp + (dst + 1)))
  have hTE : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ls + hl) + 1) le
      (PreArm false) (fun c => c.data.regs regHp + tArm ρ) := fun Td c res hpc hc hres => (hE ρ hb hc.1) Td c res hpc hc.2 hres
  have hTT : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ls + hl) + le + 2) lt
      (PreArm true) (fun c => c.data.regs regHp + tArm ρ) := fun Td c res hpc hc hres => (hT ρ hb hc.1) Td c res hpc hc.2 hres
  have hBrEx := blockExitsHaltTouchedWhere_ite (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (o := o + (ls + hl)) (le := le) (lt := lt) (.lt r3 r2)
    (Pre := fun c₂ => FramePre w enc ρ offs hb dst room (tArm ρ + 2) c₂ ∧ compFitsW w enc A cm ρ ∧
      Repr w enc hb (c₂.data.regs regHp) c₂.data.mem ts (e.eval ρ) (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) ∧
      c₂.data.regs r3 = 0 ∧ c₂.data.regs r2 = dec c₂.data.mem (c₂.data.regs regFp))
    (B := fun c₂ => c₂.data.regs regHp + (tArm ρ + 2)) hbr hj hTT hTE
    (fun c₂ _ ⟨hF, hfit, hr, h3c, h2c⟩ hcnd => by
      simp only [condHolds, h3c, h2c, decide_eq_true_eq] at hcnd
      exact ⟨⟨(hdec ρ hb c₂ hr).1 hcnd, FramePre.mono_head hF (by omega), hfit, hr⟩, by simp only [goto_data]; omega⟩)
    (fun c₂ _ ⟨hF, hfit, hr, h3c, h2c⟩ hcnd => by
      simp only [condHolds, h3c, h2c, decide_eq_false_iff_not] at hcnd
      have hbs : bsel ρ = false := by
        cases h : bsel ρ
        · rfl
        · exact absurd ((hdec ρ hb c₂ hr).2 h) hcnd
      exact ⟨⟨hbs, FramePre.mono_head hF (by omega), hfit, hr⟩, by simp only [goto_data]; omega⟩)
  have hHB := blockExitsHaltTouchedWhere_seq (B := fun c₁ => c₁.data.regs regHp + (hl + (tArm ρ + 2)))
    hHSpec' hHTch (by simpa [Nat.add_assoc] using hBrEx)
    (fun _ _ h => h) (fun _ _ _ => by omega)
    (fun c₁ c₂ _ ⟨hF₁, hfit₁, hr₁⟩ _ _ ⟨hc₂, _⟩ => by
      subst hc₂
      exact ⟨⟨FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) hF₁) (by omega), hfit₁,
        by rw [hhp, hmem, hfp]; exact hr₁, h3 _, by rw [h2, hmem, hfp]⟩, by rw [hhp]; omega⟩)
  simpa [Nat.add_assoc] using blockHaltTouchedWhere_seq
    (B := fun c => c.data.regs regHp + (tS ρ + (hl + (tArm ρ + 2)))) hSSpec' hSTch hHB
    (fun _ _ h => h) (fun _ _ _ => by omega)
    (fun c c₁ _ ⟨hP, hfit⟩ _ _ ⟨hc₁, _, hdS⟩ => by
      subst hc₁
      have hm := (Mid.ofDisc hdS).widen (dst := dst) (room := room) (by omega) (by omega)
      exact ⟨⟨FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega), hfit, disc_repr hdS⟩,
        by have := hdS.2.2.1; omega⟩)

/-- **`ite` template (`CompOKGHT P`).** -/
theorem CompOKGHT_ite {Γ : List (Ty S)} {t : Ty S} (x : Expr O Γ .bool) (a b : Comp O I Γ t)
    (offs : Slots) (dst room o lc la lb : Nat) (tC tA tB : Env Γ → Nat) (hroom : 2 ≤ room)
    (hC : ExprOKT w M enc p o lc x offs (dst + 1) (room - 1) tC)
    (hhead : BlockAt p (o + lc) (iteHead dst))
    (hbr : p[o + (lc + 4)]? = some (.branch (.lt r3 r2) (o + (lc + 4) + lb + 2)))
    (hB : CompOKGHT P w M enc A p (o + (lc + 4) + 1) lb b offs dst room tB)
    (hj : p[o + (lc + 4) + 1 + lb]? = some (.jump (o + (lc + 4) + (lb + 2 + la))))
    (hA : CompOKGHT P w M enc A p (o + (lc + 4) + lb + 2) la a offs dst room tA) :
    CompOKGHT P w M enc A p o (lc + 4 + (lb + 2 + la)) (Comp.ite x a b) offs dst room
      (fun ρ => tC ρ + (if x.eval ρ then tA ρ else tB ρ) + 6) :=
  ⟨CompOKG_ite x a b offs dst room o lc la lb tC tA tB hroom hC.1 hhead hbr hB.1 hj hA.1,
   CompHaltTouchedWhere.mono_time (caseGenC_HT P (A := A) (Comp.ite x a b) x (fun ρ => x.eval ρ)
     (iteHead dst) (fun mem fp => mem (fp + (dst + 1))) offs dst room o lc 4 lb la tC
     (fun ρ => if x.eval ρ then tA ρ else tB ρ) hroom (fun _ h => h.1) hC hhead (iteHead_length dst)
     (iteHead_isSimpleAll dst) (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
     (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
     (fun c => (iteHead_facts dst c).2.2.2.1)
     (fun ρ _ c hr => by cases hx : x.eval ρ <;> rw [hx] at hr <;> simp [Interface.Repr] at hr <;> simp [hr])
     (fun _ _ c hF _ => by
       have hpf := pre_fits hF; have := framePre_win_lt_hp hF (j := 1) (by omega)
       exact ⟨iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
         (by have := fits_one hF; unfold Fits at this ⊢; omega), iteHead_instrsTouchedBelow dst (by omega)⟩)
     hbr
     (fun ρ hb hx => (hB.blockExits ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by have := hfit.2; simpa [hx] using this⟩) (fun _ _ _ => by simp [hx]))
     hj
     (fun ρ hb hx => (hA.blockExits ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by have := hfit.2; simpa [hx] using this⟩) (fun _ _ _ => by simp [hx])))
     (fun _ => by omega)⟩

/-- **`caseOpt` template (`CompOKGHT P`).** -/
theorem CompOKGHT_caseOpt {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ls ln lsb : Nat)
    (tE tN : Env Γ → Nat) (tSo : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOKT w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (iteHead dst))
    (hbr : p[o + (ls + 4)]? = some (.branch (.lt r3 r2) (o + (ls + 4) + ln + 2)))
    (hN : CompOKGHT P w M enc A p (o + (ls + 4) + 1) ln n offs dst room tN)
    (hj : p[o + (ls + 4) + 1 + ln]? = some (.jump (o + (ls + 4) + (ln + 2 + (9 + lsb + 6)))))
    (hpc : BlockAt p (o + (ls + 4) + ln + 2) (payloadCopy dst 0 2))
    (hB : CompOKGHT P w M enc A p (o + (ls + 4) + ln + 2 + 9) lsb s ((dst + 2) :: offs)
      (dst + 3) (room - 3) tSo)
    (hfin : BlockAt p (o + (ls + 4) + ln + 2 + 9 + lsb) (copyFin (dst + 3) dst)) :
    CompOKGHT P w M enc A p o (ls + 4 + (ln + 2 + (9 + lsb + 6))) (Comp.caseOpt e n s) offs
      dst room (fun ρ => tE ρ + (4 + (caseOptArm e tN tSo ρ + 2))) :=
  ⟨CompOKG_caseOpt e n s offs dst room o ls ln lsb tE tN tSo hroom hS.1 hhead hbr hN.1 hj hpc hB.1 hfin,
   caseGenC_HT P (Comp.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst)
     (fun mem fp => mem (fp + (dst + 1))) offs dst room o ls 4 ln (9 + lsb + 6) tE
     (caseOptArm e tN tSo) (by omega) (fun _ h => h.1) hS hhead (iteHead_length dst)
     (iteHead_isSimpleAll dst) (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
     (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2)
     (fun c => (iteHead_facts dst c).2.2.2.1)
     (fun ρ _ c hr => by
       rcases hev : e.eval ρ with _ | v <;> rw [hev] at hr
       · have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr; simp [this]
       · have := (repr_opt_some hr).1; simp [this])
     (fun _ _ c hF _ => by
       have hpf := pre_fits hF; have := framePre_win_lt_hp hF (j := 1) (by omega)
       exact ⟨iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
         (by have := fits_one hF; unfold Fits at this ⊢; omega), iteHead_instrsTouchedBelow dst (by omega)⟩)
     hbr
     (fun ρ hb hx => by
       rcases hev : e.eval ρ with _ | v
       · exact (hN.blockExits ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [caseOptArm, hev] using hF, by simp only [compFitsW, hev] at hfit; exact hfit.2⟩) (fun _ _ _ => by simp [caseOptArm, hev])
       · simp [hev] at hx)
     hj
     (fun ρ hb hx => by
       rcases hev : e.eval ρ with _ | v
       · simp [hev] at hx
       · exact (armBindC_exitsHT P ρ hb v (Comp.caseOpt e n s) s offs dst room
           (o + (ls + 4) + ln + 2) 0 lsb (caseOptArm e tN tSo ρ) tSo
           (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v) (c.data.mem (c.data.regs regFp + (dst + 1))))
           hroom (Nat.zero_le _) (by simp [caseOptArm, hev]; omega)
           (fun c hq => by obtain ⟨-, -, hxh, hrx⟩ := repr_opt_some hq; exact ⟨by omega, by simpa using hrx⟩)
           (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
           (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) hpc hB hfin).mono
           (fun _ _ h => h) (fun _ _ _ => le_rfl))⟩

/-- **`caseSum` template (`CompOKGHT P`).** -/
theorem CompOKGHT_caseSum {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) (offs : Slots)
    (dst room o ls ll lr : Nat) (tE : Env Γ → Nat) (tL : Env (t :: Γ) → Nat)
    (tR : Env (u :: Γ) → Nat) (hroom : 4 ≤ room)
    (hS : ExprOKT w M enc p o ls e offs (dst + 1) (room - 1) tE)
    (hhead : BlockAt p (o + ls) (sumHead dst))
    (hbr : p[o + (ls + 7)]? = some (.branch (.lt r3 r2) (o + (ls + 7) + (9 + ll + 6) + 2)))
    (hpcL : BlockAt p (o + (ls + 7) + 1) (payloadCopy dst 1 2))
    (hL : CompOKGHT P w M enc A p (o + (ls + 7) + 1 + 9) ll l ((dst + 2) :: offs) (dst + 3)
      (room - 3) tL)
    (hfinL : BlockAt p (o + (ls + 7) + 1 + 9 + ll) (copyFin (dst + 3) dst))
    (hj : p[o + (ls + 7) + 1 + (9 + ll + 6)]? =
      some (.jump (o + (ls + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6)))))
    (hpcR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2) (payloadCopy dst 1 2))
    (hR : CompOKGHT P w M enc A p (o + (ls + 7) + (9 + ll + 6) + 2 + 9) lr r ((dst + 2) :: offs)
      (dst + 3) (room - 3) tR)
    (hfinR : BlockAt p (o + (ls + 7) + (9 + ll + 6) + 2 + 9 + lr) (copyFin (dst + 3) dst)) :
    CompOKGHT P w M enc A p o (ls + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6))) (Comp.caseSum e l r)
      offs dst room (fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2))) :=
  ⟨CompOKG_caseSum e l r offs dst room o ls ll lr tE tL tR hroom hS.1 hhead hbr hpcL hL.1 hfinL hj hpcR hR.1 hfinR,
   caseGenC_HT P (Comp.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst)
     (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst room o ls 7 (9 + ll + 6) (9 + lr + 6) tE
     (caseSumArm e tL tR) (by omega) (fun _ h => h.1) hS hhead (sumHead_length dst)
     (sumHead_isSimpleAll dst) (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
     (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
     (fun c => (sumHead_facts dst c).2.2.2.1)
     (fun ρ _ c hr => by
       rcases hev : e.eval ρ with a | b <;> rw [hev] at hr
       · have := (repr_sum_inl hr).2.2.2.1; simp [this]
       · have := (repr_sum_inr hr).2.2.2.1; simp [this])
     (fun ρ _ c hF hr => by
       have hpf := pre_fits hF; have := framePre_win_lt_hp hF (j := 1) (by omega)
       have hxb : c.data.mem (c.data.regs regFp + (dst + 1)) + 2 ≤ c.data.regs regHp := by
         rcases hev : e.eval ρ with a | b <;> rw [hev] at hr
         · exact (repr_sum_inl hr).2.2.1
         · exact (repr_sum_inr hr).2.2.1
       exact ⟨sumHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
         (by have := fits_one hF; unfold Fits at this ⊢; omega)
         (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega),
         sumHead_instrsTouchedBelow dst (by omega) (by omega)⟩)
     hbr
     (fun ρ hb hx => by
       rcases hev : e.eval ρ with a | b
       · exact (armBindC_exitsHT P ρ hb a (Comp.caseSum e l r) l offs dst room
           (o + (ls + 7) + 1) 1 ll (caseSumArm e tL tR ρ) tL
           (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl a) (c.data.mem (c.data.regs regFp + (dst + 1))))
           hroom le_rfl (by simp only [caseSumArm, hev]; omega)
           (fun c hq => by obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inl hq; exact ⟨by omega, hrx⟩)
           (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
           (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) hpcL hL hfinL).mono
           (fun _ _ h => h) (fun _ _ _ => le_rfl)
       · simp [hev] at hx)
     hj
     (fun ρ hb hx => by
       rcases hev : e.eval ρ with a | b
       · simp [hev] at hx
       · exact (armBindC_exitsHT P ρ hb b (Comp.caseSum e l r) r offs dst room
           (o + (ls + 7) + (9 + ll + 6) + 2) 1 lr (caseSumArm e tL tR ρ) tR
           (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr b) (c.data.mem (c.data.regs regFp + (dst + 1))))
           hroom le_rfl (by simp only [caseSumArm, hev]; omega)
           (fun c hq => by obtain ⟨-, -, hxh, -, hrx⟩ := repr_sum_inr hq; exact ⟨by omega, hrx⟩)
           (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rw [hev] at h1; exact h1)
           (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) hpcR hR hfinR).mono
           (fun _ _ h => h) (fun _ _ _ => le_rfl))⟩

/-- `ite` generator in `GenOKCFHT P` form (`Form1.GenOKCAt.genCF_ite` + touched). -/
theorem genCFHT_ite {B : Nat} {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) {gb gc gd : Gen} {lb rb lc rc ld rd : Nat}
    {Xb : Env Γ → Nat} {Fc Fd : Env Γ → Nat}
    (hBc : GenOKT w M enc B gb lb rb Xb b)
    (hC : GenOKCFHT P w M enc A gc lc rc Fc c)
    (hD : GenOKCFHT P w M enc A gd ld rd Fd d) (hB6 : 6 ≤ B) :
    GenOKCFHT P w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => B * b.cost + Xb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B)
      (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hBc; obtain ⟨hlC, tC, hbC, okC⟩ := hC; obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; try omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIte] at hblk
  exact CompOKGHT_ite P b c d offs dst room o lb lc ld tB tC tD (by omega)
    (okB p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left)
    (blockAt_cast (o + lb) hblk.left.left.left.left.right (by rw [hlB]))
    (BlockAt.singleton (blockAt_cast (o + (lb + 4)) hblk.left.left.left.right (by blen [hlB, iteHead_length])))
    (okD p offs dst room _ (by omega) (blockAt_cast (o + (lb + 4) + 1) hblk.left.left.right (by blen [hlB, iteHead_length])))
    (BlockAt.singleton (blockAt_cast (o + (lb + 4) + 1 + ld) hblk.left.right (by blen [hlB, hlD, iteHead_length])))
    (okC p offs dst room _ (by omega) (blockAt_cast (o + (lb + 4) + ld + 2) hblk.right (by blen [hlB, hlD, iteHead_length])))

/-- `ite` generator in `GenOKCHT P` form (`CompGen.genC_ite` + touched). -/
theorem genCHT_ite {B : Nat} {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) {gb gc gd : Gen} {lb rb lc rc ld rd : Nat}
    {Xb Xc Xd : Env Γ → Nat}
    (hBc : GenOKT w M enc B gb lb rb Xb b)
    (hC : GenOKCHT P w M enc A B gc lc rc Xc c)
    (hD : GenOKCHT P w M enc A B gd ld rd Xd d) (hB6 : 6 ≤ B) :
    GenOKCHT P w M enc A B (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Xb ρ + if b.eval ρ then Xc ρ else Xd ρ) (Comp.ite b c d) :=
  (genCFHT_ite P b c d hBc hC hD hB6).mono fun ρ => by
    have := Nat.mul_le_mul_left B (le_max_left c.cost d.cost)
    have := Nat.mul_le_mul_left B (le_max_right c.cost d.cost)
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases b.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- `caseOpt` generator in `GenOKCFHT P` form (`Form1.GenOKCAt.genCF_caseOpt` + touched). -/
theorem genCFHT_caseOpt {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {ge gn gs : Gen}
    {le ln ls re rn rs : Nat} {Xe Fn : Env Γ → Nat} {Fs : Env (t :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e)
    (hN : GenOKCFHT P w M enc A gn ln rn Fn n)
    (hS : GenOKCFHT P w M enc A gs ls rs Fs s) (hB21 : 21 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => B * e.cost + Xe ρ + Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlN, tN, hbN, okN⟩ := hN; obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
    fun ρ => by
      have harm : caseOptArm e tN tS ρ ≤ Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + 15 := by
        unfold caseOptArm; cases e.eval ρ with
        | none => have := hbN ρ; simp only [Option.elim]; omega
        | some v => have := hbS (.cons v ρ); simp only [Option.elim]; omega
      have := hbE ρ; dsimp only; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseOpt] at hblk
  exact CompOKGHT_caseOpt P e n s offs dst room o le ln ls tE tN tS (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left)
    (blockAt_cast (o + le) hblk.left.left.left.left.left.left.right (by rw [hlE]))
    (BlockAt.singleton (blockAt_cast (o + (le + 4)) hblk.left.left.left.left.left.right (by blen [hlE, iteHead_length])))
    (okN p offs dst room _ (by omega) (blockAt_cast (o + (le + 4) + 1) hblk.left.left.left.left.right (by blen [hlE, iteHead_length])))
    (BlockAt.singleton (blockAt_cast (o + (le + 4) + 1 + ln) hblk.left.left.left.right (by blen [hlE, hlN, iteHead_length])))
    (blockAt_cast (o + (le + 4) + ln + 2) hblk.left.left.right (by blen [hlE, hlN, iteHead_length]))
    (okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega)
      (blockAt_cast (o + (le + 4) + ln + 2 + 9) hblk.left.right (by blen [hlE, hlN, iteHead_length, payloadCopy_length])))
    (blockAt_cast (o + (le + 4) + ln + 2 + 9 + ls) hblk.right (by blen [hlE, hlN, hlS, iteHead_length, payloadCopy_length]))

/-- `caseOpt` generator in `GenOKCHT P` form (`CompGen.genC_caseOpt` + touched). -/
theorem genCHT_caseOpt {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {ge gn gs : Gen}
    {le ln ls re rn rs : Nat} {Xe Xn : Env Γ → Nat} {Xs : Env (t :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e)
    (hN : GenOKCHT P w M enc A B gn ln rn Xn n)
    (hS : GenOKCHT P w M enc A B gs ls rs Xs s) (hB21 : 21 ≤ B) :
    GenOKCHT P w M enc A B (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Xe ρ + Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ)))
      (Comp.caseOpt e n s) :=
  (genCFHT_caseOpt P e n s hE hN hS hB21).mono fun ρ => by
    have := Nat.mul_le_mul_left B (le_max_left n.cost s.cost)
    have := Nat.mul_le_mul_left B (le_max_right n.cost s.cost)
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases e.eval ρ <;> simp only [Option.elim] <;> omega

/-- `caseSum` generator in `GenOKCFHT P` form (`Form1.GenOKCAt.genCF_caseSum` + touched). -/
theorem genCFHT_caseSum {B : Nat} {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Fl : Env (t :: Γ) → Nat} {Fr : Env (u :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e)
    (hL : GenOKCFHT P w M enc A gl ll rl Fl l)
    (hR : GenOKCFHT P w M enc A gr lr rr Fr r) (hB24 : 24 ≤ B) :
    GenOKCFHT P w M enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => B * e.cost + Xe ρ +
        Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; try omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
    fun ρ => by
      have harm : caseSumArm e tL tR ρ ≤ Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + 15 := by
        unfold caseSumArm; cases e.eval ρ with
        | inl a => have := hbL (.cons a ρ); simp only [Sum.elim_inl]; omega
        | inr b => have := hbR (.cons b ρ); simp only [Sum.elim_inr]; omega
      have := hbE ρ; dsimp only; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeCaseSum] at hblk
  exact CompOKGHT_caseSum P e l r offs dst room o le ll lr tE tL tR (by omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left.left.left)
    (blockAt_cast (o + le) hblk.left.left.left.left.left.left.left.left.right (by rw [hlE]))
    (BlockAt.singleton (blockAt_cast (o + (le + 7)) hblk.left.left.left.left.left.left.left.right (by blen [hlE, sumHead_length])))
    (blockAt_cast (o + (le + 7) + 1) hblk.left.left.left.left.left.left.right (by blen [hlE, sumHead_length]))
    (okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega)
      (blockAt_cast (o + (le + 7) + 1 + 9) hblk.left.left.left.left.left.right (by blen [hlE, sumHead_length, payloadCopy_length])))
    (blockAt_cast (o + (le + 7) + 1 + 9 + ll) hblk.left.left.left.left.right (by blen [hlE, hlL, sumHead_length, payloadCopy_length]))
    (BlockAt.singleton (blockAt_cast (o + (le + 7) + 1 + (9 + ll + 6)) hblk.left.left.left.right (by blen [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length])))
    (blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2) hblk.left.left.right (by blen [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length]))
    (okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega)
      (blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9) hblk.left.right (by blen [hlE, hlL, sumHead_length, payloadCopy_length, copyFin_length])))
    (blockAt_cast (o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr) hblk.right (by blen [hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]))

/-- `caseSum` generator in `GenOKCHT P` form (`CompGen.genC_caseSum` + touched). -/
theorem genCHT_caseSum {B : Nat} {Γ : List (Ty S)} {t u v : Ty S} (e : Expr O Γ (.sum t u))
    (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v) {ge gl gr : Gen}
    {le ll lr re rl rr : Nat} {Xe : Env Γ → Nat}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat}
    (hE : GenOKT w M enc B ge le re Xe e)
    (hL : GenOKCHT P w M enc A B gl ll rl Xl l)
    (hR : GenOKCHT P w M enc A B gr lr rr Xr r) (hB24 : 24 ≤ B) :
    GenOKCHT P w M enc A B (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Xe ρ + Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ))
      (Comp.caseSum e l r) :=
  (genCFHT_caseSum P e l r hE hL hR hB24).mono fun ρ => by
    have := Nat.mul_le_mul_left B (le_max_left l.cost r.cost)
    have := Nat.mul_le_mul_left B (le_max_right l.cost r.cost)
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega

/-- **`ExtOKCAtHT P` for any `asmExtCodeC sc qc mc` at `24 ≤ B`.** -/
theorem asmExtOKCAtHT {B : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hB : 24 ≤ B) : ExtOKCAtHT (O := O) P w M enc A B (asmExtCodeC sc qc mc) where
  ite_okF b c d _ _ _ _ _ _ _ _ _ _ _ _ hb hc hd := genCFHT_ite P b c d hb hc hd (by omega)
  caseOpt_okF e n s _ _ _ _ _ _ _ _ _ _ _ _ he hn hs := genCFHT_caseOpt P e n s he hn hs (by omega)
  caseSum_okF e l r _ _ _ _ _ _ _ _ _ _ _ _ he hl hr := genCFHT_caseSum P e l r he hl hr hB

/-- **Generic primitive generator (`GenOKCHT P`)**, mirroring `CompGen.genC_prim`. -/
theorem genCHT_prim {B : Nat} {Γ : List (Ty S)} {d u : Ty S} (e : Expr O Γ d)
    (cmP : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (cm : Comp O I Γ u) {gE gP : Gen}
    {lE rE lP rP : Nat} {XE X : Env Γ → Nat} {Y : d.denote → Nat}
    (hE : GenOKT w M enc B gE lE rE XE e)
    (hP : PrimOKCHT P w M enc A gP lP rP cmP Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (cmP Γ)) ρ = wireEval cm ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm ρ → compFitsW w enc A (Comp.bind (Comp.ret e) (cmP Γ)) ρ)
    (hX : ∀ ρ, B * e.cost + XE ρ + Y (e.eval ρ) + 6 ≤ B * cm.cost + X ρ) :
    GenOKCHT P w M enc A B (codePrim gE lE gP) (lE + lP + 6)
      (max 3 (max (rE + 1) (rP + 2))) X cm := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlP, hPΓ⟩ := hP; obtain ⟨tP, hbP, okP⟩ := hPΓ Γ
  refine ⟨fun offs dst o => by simp [codePrim, hlE, hlP, copyFin_length]; omega,
    fun ρ => tE ρ + tP (.cons (e.eval ρ) ρ) + 6,
    fun ρ => by have := hbE ρ; have := hbP (e.eval ρ) ρ; have := hX ρ; show tE ρ + tP (.cons (e.eval ρ) ρ) + 6 ≤ B * cm.cost + X ρ; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codePrim] at hblk
  exact CompOKGHT.congr (CompOKGHT_bind P (Comp.ret e) (cmP Γ) offs dst room o lE lP tE tP
    (fun ρ => tP (.cons (e.eval ρ) ρ)) (by omega) (fun ρ x hx => by rw [eq_of_mem_gsupp_ret hx])
    (CompOKGHT_ret P e (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left))
    (okP p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lE) (by omega) (blockAt_cast (o + lE) hblk.left.right (by rw [hlE])))
    (blockAt_cast (o + lE + lP) hblk.right (by blen [hlE, hlP]))) hW hfit

/-- Halt-aware sampler hypothesis (`CompGen.SampOK` + `CompHaltTouchedWhere P`). -/
@[expose] def SampOKHT (B : Nat) (gS : I.smp.Samp → Gen) (lS rS : I.smp.Samp → Nat)
    (XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat) : Prop :=
  ∀ s, PrimOKCHT (O := O) P w M enc A (gS s) (lS s) (rS s)
    (fun _ => Comp.sample s (.var .zero)) (fun x => B * I.smp.sCost s + XS s x)

/-- Halt-aware `SampCodeOK` (`ExtAssembleC.SampCodeOK` + `CompHaltTouchedWhere P`). -/
@[expose] def SampCodeOKHT (B : Nat) (sc : SampCode I) : Prop :=
  SampOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc.gS sc.lS sc.rS sc.XS

theorem sampOKHT_ofEmpty [IsEmpty I.smp.Samp] {B : Nat} :
    SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B (SampCode.ofEmpty I) :=
  fun s => isEmptyElim s

theorem SampCodeOKHT.mono_P {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hPP : ∀ q a, P' q a → P q a) {B : Nat} {sc : SampCode I}
    (h : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc) :
    SampCodeOKHT (O := O) P' (w := w) (M := M) (enc := enc) (A := A) B sc :=
  fun s => (h s).mono_P hPP

/-- **`sample` generator (`GenOKCHT P`)**, mirroring `CompGen.genC_sample`. -/
theorem genCHT_sample {B : Nat} {Γ : List (Ty S)} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {ge : Gen} {le re : Nat} {Xe : Env Γ → Nat}
    {gS : I.smp.Samp → Gen} {lS rS : I.smp.Samp → Nat}
    {XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat}
    (hS : SampOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B gS lS rS XS)
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le (gS s)) (le + lS s + 6)
      (max 3 (max (re + 1) (rS s + 2)))
      (fun ρ => Xe ρ + (XS s (e.eval ρ) + 6)) (Comp.sample s e) :=
  genCHT_prim P e (fun _ => Comp.sample s (.var .zero)) _ hE (hS s)
    (fun ρ => by simp [wireEval, Expr.eval, Env.get])
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)

/-- Halt-aware global query hypothesis (`CompGen.QueryOK` + `CompHaltTouchedWhere P`). -/
@[expose] def QueryOKHT (B : Nat) (gQ : I.Tag → Gen) (lQ rQ : I.Tag → Nat)
    (XQ : (g : I.Tag) → (I.dom g).denote → Nat) : Prop :=
  ∀ g, PrimOKCHT (O := O) P w M enc A (gQ g) (lQ g) (rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + XQ g x)

/-- Halt-aware `QueryCodeOK` (`ExtAssembleC.QueryCodeOK` + `CompHaltTouchedWhere P`). -/
@[expose] def QueryCodeOKHT (B : Nat) (qc : QueryCode I) : Prop :=
  QueryOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B qc.gQ qc.lQ qc.rQ qc.XQ

theorem QueryCodeOKHT.toOn {B : Nat} {qc : QueryCode I} (U : I.Tag → Prop)
    (h : QueryCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B qc) :
    QueryCodeOKOnHT (O := O) P w M enc A B U qc := fun g _ => h g

/-- **Tag-relativized `query` generator (`GenOKCHT P`)** from `QueryCodeOKOnHT P ... U qc` and `hg : U g`. -/
theorem genCHT_query_on {B : Nat} {U : I.Tag → Prop} {qc : QueryCode I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) {ge : Gen}
    {le re : Nat} {Xe : Env Γ → Nat}
    (hQ : QueryCodeOKOnHT (O := O) P w M enc A B U qc) (hg : U g)
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le (qc.gQ g)) (le + qc.lQ g + 6)
      (max 3 (max (re + 1) (qc.rQ g + 2)))
      (fun ρ => Xe ρ + (qc.XQ g (e.eval ρ) + 6)) (Comp.query g e) :=
  genCHT_prim P e (fun _ => Comp.query g (.var .zero)) _ hE (hQ g hg)
    (fun ρ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)

/-- **`query` generator (`GenOKCHT P`)**, mirroring `CompGen.genC_query`. -/
theorem genCHT_query {B : Nat} {Γ : List (Ty S)} (g : I.Tag)
    (e : Expr O Γ (I.dom g)) {ge : Gen} {le re : Nat} {Xe : Env Γ → Nat}
    {gQ : I.Tag → Gen} {lQ rQ : I.Tag → Nat}
    {XQ : (g : I.Tag) → (I.dom g).denote → Nat}
    (hQ : QueryOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B gQ lQ rQ XQ)
    (hE : GenOKT w M enc B ge le re Xe e) :
    GenOKCHT P w M enc A B (codePrim ge le (gQ g)) (le + lQ g + 6)
      (max 3 (max (re + 1) (rQ g + 2)))
      (fun ρ => Xe ρ + (XQ g (e.eval ρ) + 6)) (Comp.query g e) :=
  genCHT_query_on P (U := fun _ => True) (qc := ⟨gQ, lQ, rQ, XQ⟩) g e (fun g' _ => hQ g') trivial hE

end CoreCombinators

/-! ## 4. Counted iteration (`Comp.iter`) -/

section Iter

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

/-- **`iter n e body` template (`CompOKGHT P`).** -/
theorem CompOKGHT_iter {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) (offs : Slots) (dst room o le lb : Nat)
    (tE : Env Γ → Nat) (tb : Env (t :: Γ) → Nat) (tK : Env Γ → Nat) (hroom : 3 ≤ room)
    (htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ)
    (hE : ExprOKT w M enc p o le e offs (dst + 1) (room - 1) tE)
    (hinit : BlockAt p (o + le) (iterInit n dst))
    (hbr : p[o + (le + 5)]? = some (.branch (.eq r2 r3) (o + (le + 5) + (lb + 15) + 2)))
    (hB : CompOKGHT P w M enc A p (o + (le + 5) + 1) lb body ((dst + 1) :: offs) (dst + 3)
      (room - 3) tb)
    (hstp : BlockAt p (o + (le + 5) + 1 + lb) (copyFin (dst + 3) (dst + 1) ++ iterDec dst))
    (hjmp : p[o + (le + 5) + (lb + 15) + 1]? = some (.jump (o + (le + 5))))
    (hfin : BlockAt p (o + (le + 5) + (lb + 15 + 2)) (copyFin (dst + 1) dst)) :
    CompOKGHT P w M enc A p o (le + lb + 28) (Comp.iter n e body) offs dst room
      (fun ρ => tE ρ + n * (tK ρ + 17) + 12) := by
  refine ⟨CompOKG_iter n e body offs dst room o le lb tE tb tK hroom htk hE.1 hinit hbr hB.1 hstp hjmp hfin, ?_⟩
  intro ρ hb Td c₀ res ⟨hpc₀, hP₀, hfit₀⟩ hres; dsimp only at hP₀
  set Ttot := tE ρ + n * (tK ρ + 17) + 12; set B0 := c₀.data.regs regHp + Ttot
  obtain ⟨gE, hgE⟩ := hE.1 ρ hb (spec := wireSpec I)
  choose Fb hB' using fun s : t.denote => hB.1 (.cons s ρ) hb
  have hIterOf := CompOKG_iter_of n e body offs dst room o le lb tE tb tK hroom htk ρ hb hgE hinit hbr hB' hstp hjmp hfin
  obtain ⟨hn, hfe, hfb⟩ := CompIter.fits_iter.1 hfit₀
  let fsem := fun a : t.denote => wireEval body (.cons a ρ)
  have hPe : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tE ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀ (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  obtain ⟨hESpec, hETch⟩ := det_pt_one P (B0 := B0) hgE (hE.2 ρ hb (spec := wireSpec I)) ⟨hPe, hfe⟩ (by simp only [B0, Ttot]; omega)
  obtain ⟨⟨-, -, -, hdE⟩, -⟩ := hgE.post c₀ ⟨hpc₀, hPe, hfe⟩ (gE c₀) (by simp)
  have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (iterInit n dst) hinit; rw [iterInit_length] at hInSpec
  have hPreSpec := seq_det hESpec (hInSpec.mono (Pre' := fun c₁ => c₁.pc = o + le ∧ c₁ = gE c₀)
    (fun c₁ ⟨hpc₁, hc₁⟩ => by subst hc₁; exact ⟨hpc₁, (iter_init (A := A) fsem (X := tK ρ + 17) hroom (by simp only [Ttot]; omega) hn hP₀ hdE).1⟩)
    (fun _ _ _ h => h) le_rfl) (fun _ _ hc _ => by subst hc; rfl)
  have hInEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + le) 5 (fun c₁ => c₁ = gE c₀) (fun _ => B0) := by
    simpa [iterInit_length] using simple_blockExitsHaltTouchedWhere (P := P) (iterInit n dst) hinit (iterInit_isSimpleAll n dst)
      (fun c₁ _ hc₁ => by subst hc₁; have := hdE.1; have := framePre_win_lt_hp hP₀ (j := 2) (by omega); exact iterInit_instrsTouchedBelow n dst (by simp only [B0, Ttot]; omega))
  have hPreTch := blockHaltTouchedWhere_seq hESpec hETch hInEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ hc _ _ ⟨hc₁, _⟩ => by subst hc hc₁; exact ⟨rfl, le_rfl⟩)
  have hRoundSpec := iterRound_JSpec n e body offs dst room o le lb tE tb tK hroom htk hstp ρ hb c₀ hP₀ hfit₀ hB'
  have hRoundTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + (le + 5) + 1) (lb + 15)
      (fun c => IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ => B0) := fun k s => by
    obtain ⟨_, -, hJb_s⟩ := hB.1 (.cons s ρ) hb
    let stp := copyFin (dst + 3) (dst + 1) ++ iterDec dst
    have hStpEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + (le + 5) + 1) + lb) 15
        (fun c₂ => c₂.data.regs regFp = c₀.data.regs regFp) (fun _ => B0) := by
      have hlen_stp : stp.length = 15 := by simp [stp]
      simpa [hlen_stp] using simple_blockExitsHaltTouchedWhere (P := P) stp (by simpa [stp, Nat.add_assoc] using hstp) (by simp [stp])
        (fun c₂ _ hfp₂ => by
          have := framePre_win_lt_hp hP₀ (j := 1) (by omega); have := framePre_win_lt_hp hP₀ (j := 2) (by omega)
          have := hP₀.2.2.2.1; have := hP₀.2.2.2.2.1
          simp only [stp, Basic.instrsTouchedBelow_append]
          refine ⟨copyFin_instrsTouchedBelow (dst + 3) (dst + 1) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega), ?_⟩
          have hfp_c : (execs (copyFin (dst + 3) (dst + 1)) c₂).data.regs regFp = c₂.data.regs regFp := by simp [copyFin, loadSlot, storeSlot, exec, RAMData.set, r2, r4, regFp]
          exact iterDec_instrsTouchedBelow dst (by simp only [B0, Ttot]; omega))
    have hPreB : ∀ c, IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false →
        FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3) (tb (.cons s ρ)) c ∧
        compFitsW w enc A body (.cons s ρ) ∧ c.data.regs regHp + tb (.cons s ρ) ≤ B0 := fun c ⟨hI, _⟩ => by
      obtain ⟨hk, hs, -, -, -, -, hm⟩ := id hI; obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by omega) s hs
      have := htk ρ _ (by omega) s hs; have := mul_sub_succ n k (tK ρ + 17) hk; have := mul_sub_le n k (tK ρ + 17); have := hm.2.2.1
      exact ⟨CompIter.iter_bodyPre (X := tK ρ + 17) hroom (by simp only [Ttot]; omega) (by omega) hP₀ hI hvs, hcs, by simp only [B0, Ttot]; omega⟩
    exact blockHaltTouchedWhere_seq hJb_s.toBlockSpec
      ((hB.2 (.cons s ρ) hb).mono (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩) (fun c _ h => (hPreB c h).2.2))
      hStpEx (fun c _ h => ⟨(hPreB c h).1, (hPreB c h).2.1⟩) (fun _ _ _ => le_rfl)
      (fun _ _ _ ⟨hI, _⟩ _ _ ⟨_, _, hd, _⟩ => ⟨hd.1.trans hI.2.2.2.2.2.2.1, le_rfl⟩)
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (le + 5)) (lb := lb + 15) (K := n) (cnd := .eq r2 r3)
    (Inv := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀) (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb)
    hbr hjmp (fun _ _ _ _ hc h => IterInv.data hc h) (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    (fun _ _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec
  have hLoopEx := blockExitsHaltTouchedWhere_loop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p) (o := o + (le + 5)) (lb := lb + 15) (K := n) (.eq r2 r3)
    (Inv := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀) (s0 := fun _ => e.eval ρ) (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb) (B := B0)
    hbr hjmp (fun _ _ _ _ hc h => IterInv.data hc h) (fun _ c h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec hRoundTch
  have hFinEx := copyFin_ex P (w := w) (M := M) hfin (Pre := fun c_ex => c_ex.data.regs regFp = c₀.data.regs regFp) (B := fun _ => B0)
    fun _ hfp_ex => by have := framePre_win_lt_hp hP₀ (j := 0) (by omega); have := framePre_win_lt_hp hP₀ (j := 1) (by omega); simp only [B0, Ttot]; omega
  have hLoopFinEx := blockExitsHaltTouchedWhere_seq hLoopSpec.toBlockSpec hLoopEx.toBlockHaltTouchedWhere hFinEx
    (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ ⟨_, _, _, _, hI_l, _, hc_ex⟩ => by subst hc_ex; exact ⟨by simp only [goto_data]; exact hI_l.2.2.2.2.2.2.1, le_rfl⟩)
  have hAll := blockHaltTouchedWhere_seq hPreSpec hPreTch hLoopFinEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by subst c hc₁; exact ⟨hIterOf.2 c₀ hpc₀ hP₀ hfit₀, le_rfl⟩)
  rw [show (le + 5) + ((lb + 15 + 2) + 6) = le + lb + 28 by omega] at hAll
  exact hAll Td c₀ res ⟨hpc₀, rfl⟩ hres

/-- **`iter` generator (`GenOKCHT P`)**, mirroring `CompIter.genC_iter`. -/
theorem genCHT_iter {B : Nat} {Γ : List (Ty S)} {t : Ty S} (n : Nat) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : Nat} {Xe : Env Γ → Nat}
    {Xb : Env (t :: Γ) → Nat} (Y : Env Γ → Nat)
    (hE : GenOKT w M enc B ge le re Xe e)
    (hB : GenOKCHT P w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenOKCHT P w M enc A B (codeIter n ge le gb lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE; obtain ⟨hlB, tb, hbB, okB⟩ := hB
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; try omega,
    fun ρ => tE ρ + n * ((B * body.cost + Y ρ) + 17) + 12,
    fun ρ => by
      have := hbE ρ
      have hn : n * ((B * body.cost + Y ρ) + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by omega)
      have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by simp only [Comp.cost]; ring
      beta_reduce; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeIter] at hblk; have hlI := iterInit_length n dst
  exact CompOKGHT_iter P n e body offs dst room o le lb tE tb (fun ρ => B * body.cost + Y ρ) (by omega)
    (fun ρ j hj' a ha => by have := hbB (.cons a ρ); dsimp only at this ⊢; have := hY ρ j hj' a ha; omega)
    (okE p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left)
    (blockAt_cast (o + le) hblk.left.left.left.left.left.right (by rw [hlE]))
    (BlockAt.singleton (blockAt_cast (o + (le + 5)) hblk.left.left.left.left.right (by blen [hlE, hlI])))
    (okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega)
      (blockAt_cast (o + (le + 5) + 1) hblk.left.left.left.right (by blen [hlE, hlI])))
    (blockAt_cast (o + (le + 5) + 1 + lb) hblk.left.left.right (by blen [hlE, hlI, hlB]))
    (BlockAt.singleton (blockAt_cast (o + (le + 5) + (lb + 15) + 1) hblk.left.right (by blen [hlE, hlI, hlB, copyFin_length, iterDec_length])))
    (blockAt_cast (o + (le + 5) + (lb + 15 + 2)) hblk.right (by blen [hlE, hlI, hlB, copyFin_length, iterDec_length]))

end Iter

/-! ## 5. Monadic fold (`Comp.foldM`) -/

section FoldM

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

/-- **`foldM K l z f` template (`CompOKGHT P`).** -/
theorem CompOKGHT_foldM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) (offs : Slots)
    (dst room o ll lz lf : Nat) (tL tZ : Env Γ → Nat) (tf : Env (t :: u :: Γ) → Nat)
    (tK : Env Γ → Nat) (hroom : 6 ≤ room)
    (htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ)
    (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hZ : ExprOKT w M enc p (o + ll) lz z offs (dst + 2) (room - 2) tZ)
    (hinit : BlockAt p (o + (ll + lz)) (listLoopInit K (dst + 1) (dst + 3)))
    (hbr : p[o + (ll + lz + 15)]? = some (.branch (.eq r2 r3) (o + (ll + lz + 15) + (11 + lf + 13) + 2)))
    (hpre : BlockAt p (o + (ll + lz + 15) + 1) (stepCursor (dst + 1) (dst + 4)))
    (hF : CompOKGHT P w M enc A p (o + (ll + lz + 15) + 12) lf f ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) tf)
    (hstp : BlockAt p (o + (ll + lz + 15) + 12 + lf) (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
    (hjmp : p[o + (ll + lz + 15) + (11 + lf + 13) + 1]? = some (.jump (o + (ll + lz + 15))))
    (hfin : BlockAt p (o + (ll + lz + 15) + (11 + lf + 13 + 2)) (copyFin (dst + 2) dst)) :
    CompOKGHT P w M enc A p o (ll + lz + lf + 47) (Comp.foldM K l z f) offs dst room
      (fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22) := by
  refine ⟨CompOKG_foldM K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk hL.1 hZ.1 hinit hbr hpre hF.1 hstp hjmp hfin, ?_⟩
  intro ρ hb Td c₀ res ⟨hpc₀, hP₀, hfit₀⟩ hres; dsimp only at hP₀
  set L := (l.eval ρ).take K; set Ttot := tL ρ + tZ ρ + L.length * (tK ρ + 26) + 22; set B0 := c₀.data.regs regHp + Ttot
  obtain ⟨gL, hgL⟩ := hL.1 ρ hb (spec := wireSpec I); obtain ⟨gZ, hgZ⟩ := hZ.1 ρ hb (spec := wireSpec I)
  choose Fb hF' using fun (x : t.denote) (acc : u.denote) => hF.1 (.cons x (.cons acc ρ)) hb
  have hFoldOf := CompOKG_foldM_of K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk ρ hb hgL hgZ hinit hbr hpre hF' hstp hjmp hfin
  obtain ⟨hK_fit, hfl, hfz, -⟩ := fits_foldM.1 hfit₀
  let fsem := fun (x : t.denote) (acc : u.denote) => wireEval f (.cons x (.cons acc ρ))
  have hPl : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP₀ (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  obtain ⟨⟨hpc1, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc₀, hPl, hfl⟩ (gL c₀) (by simp)
  have hPz := fold_pre_z (tZ := tZ ρ) hroom (by simp only [Ttot]; omega) hP₀ hdL
  obtain ⟨⟨-, -, -, hdZ⟩, -⟩ := hgZ.post (gL c₀) ⟨hpc1, hPz, hfz⟩ (gZ (gL c₀)) (by simp)
  obtain ⟨hLSpec, hLTch⟩ := det_pt_one P (B0 := B0) hgL (hL.2 ρ hb (spec := wireSpec I)) ⟨hPl, hfl⟩ (by simp only [B0, Ttot]; omega)
  obtain ⟨hZSpec, hZTch⟩ := det_pt_one P (B0 := B0) hgZ (hZ.2 ρ hb (spec := wireSpec I)) ⟨hPz, hfz⟩ (by have := hdL.2.2.1; simp only [B0, Ttot]; omega)
  have hInitEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + ll) + lz) 15 (fun c₂ => c₂ = gZ (gL c₀)) (fun _ => B0) := by
    simpa [listLoopInit_length] using simple_blockExitsHaltTouchedWhere (P := P) (listLoopInit K (dst + 1) (dst + 3))
      (by simpa [Nat.add_assoc] using hinit) (listLoopInit_isSimpleAll _ _ _) (fun c₂ _ hc₂ => by
        subst hc₂
        have hxl2 : (gZ (gL c₀)).data.mem ((gZ (gL c₀)).data.regs regFp + (dst + 1)) + 2 ≤ (gZ (gL c₀)).data.regs regHp :=
          (repr_keep (j := dst + 1) (by omega) hPz.2.2.2.1 hPz.2.2.2.2.1 (Mid.ofDisc hdZ) (disc_repr hdL)).2.2.1
        have := hdZ.1.trans hdL.1; have := hdL.2.2.1; have := hdZ.2.2.1
        have := framePre_win_lt_hp hP₀ (j := 1) (by omega); have := framePre_win_lt_hp hP₀ (j := 3) (by omega)
        exact listLoopInit_instrsTouchedBelow K (dst + 1) (dst + 3) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega))
  have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (listLoopInit K (dst + 1) (dst + 3)) hinit; rw [listLoopInit_length] at hInSpec
  have hPreSpec := seq_det (seq_det hLSpec hZSpec (fun _ _ hc _ => by subst hc; rfl))
    (hInSpec.mono (Pre' := fun c₂ => c₂.pc = o + (ll + lz) ∧ c₂ = gZ (gL c₀))
      (fun c₂ ⟨hpc₂, hc₂⟩ => by subst hc₂; exact ⟨hpc₂, (fold_init (A := A) fsem (X := tK ρ + 26) hroom hK_fit (by simp only [Ttot, L]; omega) hP₀ hdL hdZ).1⟩)
      (fun _ _ _ h => h) le_rfl) (fun _ _ hc _ => by subst hc; rfl)
  have hPreTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p o ((ll + lz) + 15) (fun c => c = c₀) (fun _ => B0) := by
    simpa [Nat.add_assoc] using blockHaltTouchedWhere_seq hLSpec hLTch
      (blockExitsHaltTouchedWhere_seq hZSpec hZTch hInitEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun _ _ _ hc _ _ ⟨hc₂, _⟩ => by subst hc hc₂; exact ⟨rfl, le_rfl⟩))
      (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ hc _ _ ⟨hc₁, _⟩ => by subst hc hc₁; exact ⟨rfl, le_rfl⟩)
  have hRoundSpec := foldRound_JSpec K l z f offs dst room o ll lz lf tL tZ tf tK hroom htk hpre hstp ρ hb c₀ hP₀ hfit₀ hF'
  have hRoundTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ll + lz + 15) + 1) (11 + lf + 13)
      (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false)
      (fun _ => B0) := fun k s => by
    rcases s with ⟨acc, _ | ⟨x, xs'⟩⟩
    · intro _ _ _ ⟨_, hI, _⟩ _; exfalso; obtain ⟨hk, hxs, -⟩ := hI; have hd_eq := drop_sub_succ L hk; rw [← hxs] at hd_eq; simp at hd_eq
    · obtain ⟨_, -, hJb_xa⟩ := hF.1 (.cons x (.cons acc ρ)) hb
      let pre := stepCursor (dst + 1) (dst + 4); let post := copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)
      have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) pre hpre; rw [stepCursor_length] at hPreRaw
      have hPreRSpec : BlockSpec (spec := wireSpec I) w M p (o + (ll + lz + 15) + 1) 11
          (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k + 1) (acc, x :: xs') c ∧ condHolds c (.eq r2 r3) = false)
          (fun c c₁ => c₁ = execs pre c ∧ FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k + 1) (acc, x :: xs') c)
          11 (fun c => pure (some (execs pre c))) :=
        hPreRaw.mono (fun c h => by
          obtain ⟨hvx, hvacc, -, htf⟩ := fold_bodyFits htk hP₀ hfit₀ h.2.1
          exact ⟨h.1, (CompFoldM.fold_pre_body hroom (by simp only [Ttot, L]; omega) (by omega) hP₀ h.2.1 hvx hvacc (tf_val := tf (.cons x (.cons acc ρ)))).1⟩)
          (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2.1⟩) le_rfl
      have hPreRTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p (o + (ll + lz + 15) + 1) 11
          (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ (k + 1) (acc, x :: xs') c ∧ condHolds c (.eq r2 r3) = false)
          (fun _ => B0) := by
        simpa [pre, stepCursor_length] using simple_blockHaltTouchedWhere (P := P) pre hpre (stepCursor_isSimpleAll _ _)
          (fun c _ ⟨hI, _⟩ => by
            obtain ⟨hk, -, -, -, -, -, hchain, -, hm⟩ := hI
            have := mul_sub_succ L.length k (tK ρ + 26) hk; have := mul_sub_le L.length k (tK ρ + 26)
            obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hchain
            have := framePre_win_lt_hp hP₀ (j := 1) (by omega); have := framePre_win_lt_hp hP₀ (j := 4) (by omega)
            have := hm.1; have := hm.2.2.1
            exact stepCursor_instrsTouchedBelow (dst + 1) (dst + 4) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega))
      have hPostEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + (ll + lz + 15) + 12) + lf) 13
          (fun c₂ => c₂.data.regs regFp = c₀.data.regs regFp) (fun _ => B0) := by
        have hlen_post : post.length = 13 := by simp [post]
        simpa [hlen_post] using simple_blockExitsHaltTouchedWhere (P := P) post (by simpa [post, Nat.add_assoc] using hstp) (by simp [post])
          (fun c₂ _ hfp₂ => by
            have := framePre_win_lt_hp hP₀ (j := 2) (by omega); have := framePre_win_lt_hp hP₀ (j := 3) (by omega); have := framePre_win_lt_hp hP₀ (j := 5) (by omega)
            simp only [post, Basic.instrsTouchedBelow_append]
            refine ⟨copyFin_instrsTouchedBelow (dst + 5) (dst + 2) (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega), ?_⟩
            have hfp_c : (execs (copyFin (dst + 5) (dst + 2)) c₂).data.regs regFp = c₂.data.regs regFp := by simp [copyFin, loadSlot, storeSlot, exec, RAMData.set, r2, r4, regFp]
            exact cntDec_instrsTouchedBelow (dst + 3) (by simp only [B0, Ttot]; omega))
      have hFPEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + (ll + lz + 15) + 1) + 11) (lf + 13)
          (fun c₁ => FramePre w enc (.cons x (.cons acc ρ)) ((dst + 4) :: (dst + 2) :: offs) hb (dst + 5) (room - 5) (tf (.cons x (.cons acc ρ))) c₁ ∧
            compFitsW w enc A f (.cons x (.cons acc ρ)) ∧ c₁.data.regs regFp = c₀.data.regs regFp ∧ c₁.data.regs regHp + tf (.cons x (.cons acc ρ)) ≤ B0)
          (fun _ => B0) := by
        rw [show (o + (ll + lz + 15) + 1) + 11 = o + (ll + lz + 15) + 12 by omega]
        exact blockExitsHaltTouchedWhere_seq hJb_xa.toBlockSpec
          ((hF.2 (.cons x (.cons acc ρ)) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h.2.2.2)) hPostEx
          (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ => le_rfl) (fun _ _ _ ⟨_, _, hfp₁, _⟩ _ _ ⟨_, _, hdf, _⟩ => ⟨hdf.1.trans hfp₁, le_rfl⟩)
      simpa [Nat.add_assoc] using blockHaltTouchedWhere_seq hPreRSpec hPreRTch hFPEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ _ ⟨hc₁, hI⟩ => by
          subst hc₁; obtain ⟨hvx, hvacc, hcf, htf⟩ := fold_bodyFits htk hP₀ hfit₀ hI
          obtain ⟨-, hPb, hm1, -, -⟩ := CompFoldM.fold_pre_body hroom (by simp only [Ttot, L]; omega) (by omega) hP₀ hI hvx hvacc (tf_val := tf (.cons x (.cons acc ρ)))
          have := mul_sub_succ L.length k (tK ρ + 26) hI.1; have := mul_sub_le L.length k (tK ρ + 26); have hhp1 := hm1.2.2.1
          exact ⟨⟨hPb, hcf, hm1.1, by simp only [pre, B0, Ttot] at hhp1 ⊢; omega⟩, le_rfl⟩)
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (cnd := .eq r2 r3)
    (Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀) (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + (tK ρ + 13))
    (FB := foldStep Fb (execs (stepCursor (dst + 1) (dst + 4))) (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3))))
    hbr hjmp (fun _ _ _ _ hc h => FoldInv.data hc h) (fun _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    (fun _ _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec
  have hLoopEx := blockExitsHaltTouchedWhere_loop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p) (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (.eq r2 r3)
    (Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀) (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + (tK ρ + 13))
    (FB := foldStep Fb (execs (stepCursor (dst + 1) (dst + 4))) (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))) (B := B0)
    hbr hjmp (fun _ _ _ _ hc h => FoldInv.data hc h) (fun _ c h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec hRoundTch
  have hFinEx := copyFin_ex P (w := w) (M := M) hfin (Pre := fun c_ex => c_ex.data.regs regFp = c₀.data.regs regFp) (B := fun _ => B0)
    fun _ hfp_ex => by have := framePre_win_lt_hp hP₀ (j := 0) (by omega); have := framePre_win_lt_hp hP₀ (j := 2) (by omega); simp only [B0, Ttot]; omega
  have hLoopFinEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + ((ll + lz) + 15)) (((11 + lf + 13) + 2) + 6)
      (fun c => FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀ L.length (z.eval ρ, L) c) (fun _ => B0) := by
    simpa [Nat.add_assoc] using blockExitsHaltTouchedWhere_seq hLoopSpec.toBlockSpec hLoopEx.toBlockHaltTouchedWhere hFinEx
      (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ ⟨_, _, _, _, hI_l, _, hc_ex⟩ => by subst hc_ex; exact ⟨by simp only [goto_data]; exact hI_l.2.2.2.2.2.2.2.2.1, le_rfl⟩)
  have hAll := blockHaltTouchedWhere_seq hPreSpec hPreTch hLoopFinEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨hc₂, _⟩ => by subst c hc₂; exact ⟨hFoldOf.2 c₀ hpc₀ hP₀ hfit₀, le_rfl⟩)
  rw [show ((ll + lz) + 15) + (((11 + lf + 13) + 2) + 6) = ll + lz + lf + 47 by omega] at hAll
  exact hAll Td c₀ res ⟨hpc₀, rfl⟩ hres

/-- **`foldM` generator (`GenOKCHT P`)**, mirroring `CompFoldM.genC_foldM`. -/
theorem genCHT_foldM {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {gl gz gf : Gen}
    {ll rl lz rz lf rf : Nat} {Xl Xz : Env Γ → Nat} {Xf : Env (t :: u :: Γ) → Nat}
    (Y : Env Γ → Nat)
    (hL : GenOKT w M enc B gl ll rl Xl l)
    (hZ : GenOKT w M enc B gz lz rz Xz z)
    (hF : GenOKCHT P w M enc A B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
    (hB26 : 26 ≤ B) :
    GenOKCHT P w M enc A B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf)
      (foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeFoldM, foldMLen, hlL, hlZ, hlF, copyFin_length]; omega,
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * ((B * f.cost + Y ρ) + 26) + 22,
    fun ρ => by
      have := hbL ρ; have := hbZ ρ
      have hKL : ((l.eval ρ).take K).length ≤ K := by rw [List.length_take]; omega
      have h1 := Nat.mul_le_mul_right ((B * f.cost + Y ρ) + 26) hKL
      have h2 : K * ((B * f.cost + Y ρ) + 26) ≤ K * (B * f.cost + B) + K * Y ρ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K (by omega)
      have key : B * (Comp.foldM K l z f).cost = B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
      beta_reduce; omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [codeFoldM, foldMReq] at hr hblk
  simpa only [foldMLen] using CompOKGHT_foldM P K l z f offs dst room o ll lz lf tL tZ tf (fun ρ => B * f.cost + Y ρ) (by omega)
    (fun ρ j hj x hx acc hacc => by have := hbF (.cons x (.cons acc ρ)); dsimp only at this ⊢; have := hY ρ j hj x hx acc hacc; omega)
    (okL p offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left.left)
    (okZ p offs (dst + 2) (room - 2) (o + ll) (by omega) (blockAt_cast (o + ll) hblk.left.left.left.left.left.left.left.right (by rw [hlL])))
    (blockAt_cast (o + (ll + lz)) hblk.left.left.left.left.left.left.right (by blen [hlL, hlZ]))
    (BlockAt.singleton (blockAt_cast (o + (ll + lz + 15)) hblk.left.left.left.left.left.right (by blen [hlL, hlZ, listLoopInit_length])))
    (blockAt_cast (o + (ll + lz + 15) + 1) hblk.left.left.left.left.right (by blen [hlL, hlZ, listLoopInit_length]))
    (okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) (o + (ll + lz + 15) + 12) (by omega)
      (blockAt_cast (o + (ll + lz + 15) + 12) hblk.left.left.left.right (by blen [hlL, hlZ, listLoopInit_length, stepCursor_length])))
    (blockAt_cast (o + (ll + lz + 15) + 12 + lf) hblk.left.left.right (by blen [hlL, hlZ, hlF, listLoopInit_length, stepCursor_length]))
    (BlockAt.singleton (blockAt_cast (o + (ll + lz + 15) + (11 + lf + 13) + 1) hblk.left.right (by blen [hlL, hlZ, hlF, listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length])))
    (blockAt_cast (o + (ll + lz + 15) + (11 + lf + 13 + 2)) hblk.right (by blen [hlL, hlZ, hlF, listLoopInit_length, stepCursor_length, copyFin_length, cntDec_length]))

end FoldM

/-! ## 6. Monadic map (`Comp.mapM`) -/

section MapM

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

private theorem iterDw_mapMRevBody_touched {Γ : List (Ty S)} {u : Ty S}
    {ρ : Env Γ} {offs : Slots} {acc : List u.denote} {ws : List Nat}
    {n hb dst room s₀ T o e B0 : Nat} {c₀ : RAMCfg numRegs}
    (hT : s₀ + 2 * (n + 1) ≤ T) (hB0 : c₀.data.regs regHp + T ≤ B0)
    (hP : FramePre w enc ρ offs hb dst room T c₀) :
    ∀ (items : List (Nat × List Nat)) (y : Nat × List Nat) (c : RAMCfg numRegs),
      RevInv w enc acc ws n hb dst room s₀ c₀ y items c →
      TouchedBelow B0 c (iterDw o e (execs mapMRevBody) items.length c) ∧
      (iterDw o e (execs mapMRevBody) items.length c).data.regs r11 = c₀.data.regs regFp + dst
  | [], y, c, hI => by
    obtain ⟨hlen, -, -, h6, h11, hrc_in, -, -, hm⟩ := hI; simp only [List.length_nil] at hlen ⊢
    cases hrc_in with
    | cons _ hr10hp _ _ =>
      have := hm.2.2.1; obtain ⟨-, rb_fp, -, -, -, -, -, rb_11⟩ := mapMRevBody_facts c h6
      exact ⟨Basic.TouchedBelow.goto_right.2 (execs_touchedBelow (mapMRevBody_instrsTouchedBelow h6 (by omega) (by omega))),
        by simp only [iterDw, goto_data]; rw [rb_11, h11, hm.1]⟩
  | z :: zs, y, c, hI => by
    have hpost := (revBody_step hT hP hI).2; obtain ⟨hlen, -, -, h6, -, hrc_in, -, -, hm⟩ := hI
    cases hrc_in with
    | cons _ hr10hp _ _ =>
      have := hm.2.2.1
      have ht1 : TouchedBelow B0 c (execs mapMRevBody c) :=
        execs_touchedBelow (mapMRevBody_instrsTouchedBelow h6 (by omega) (by omega))
      obtain ⟨-, ⟨hout_eq, htr_z⟩, h3', h6', h11', hrc_in', hrc_out', hrw', hm'⟩ := hpost
      simp only [List.map_cons] at hrc_in'
      cases hrc_in' with
      | cons hbr10' hr10hp' hr10v' hrc_tl' =>
        have hI_next : RevInv w enc acc ws n hb dst room s₀ c₀ z zs (goto (execs mapMRevBody c) o) := by
          unfold RevInv Mid; simp only [goto_data]
          exact ⟨by rw [hout_eq, List.length_cons]; simp only [List.length_cons] at hlen; omega,
            htr_z, h3', h6', h11', .cons hbr10' hr10hp' hr10v' hrc_tl', hout_eq ▸ hrc_out', hrw',
            (by rw [hout_eq, List.length_cons] : s₀ + 2 * (y.2.length + 1) = s₀ + 2 * z.2.length) ▸ hm'⟩
        obtain ⟨ht2, hr11_end⟩ := iterDw_mapMRevBody_touched hT hB0 hP zs z (goto (execs mapMRevBody c) o) hI_next
        rw [Basic.TouchedBelow.goto_left] at ht2; exact ⟨ht1.trans ht2, hr11_end⟩

omit [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] in
private theorem execExit_touchedBelow {Γ : List (Ty S)} {t u : Ty S}
    {fM : t.denote → OracleComp (unifSpec + wireSpec I) u.denote}
    {L : List t.denote} {tfM : t.denote → Nat} {ρ : Env Γ} {offs : Slots}
    {hb dst room tL T oE B0 : Nat} {acc : List u.denote} {xs : List t.denote} {c₀ c_e : RAMCfg numRegs}
    (hroom : 4 ≤ room) (hT : tL + (L.map tfM).sum + L.length * 4 + 4 ≤ T)
    (hB0 : c₀.data.regs regHp + T ≤ B0) (hP : FramePre w enc ρ offs hb dst room T c₀)
    (hI0 : MapInv w enc A fM L tfM hb dst room tL c₀ 0 (acc, xs) c_e) :
    TouchedBelow B0 c_e (execExit oE L.length c_e) := by
  set n := L.length; set s₀ := CompMapM.mapAlloc L tfM tL 0 + 2
  have hs₀ : s₀ = tL + (L.map tfM).sum + n * 2 + 2 := by simp only [s₀, n]; rw [CompMapM.mapAlloc_zero]
  obtain ⟨-, hacc_len, -, -, -, h2_0, h3_0, h6_0, h11_0, h12_0, -, -, -, -, ⟨ws, hrw0, hrc0⟩, hm0⟩ := hI0
  simp only [Nat.sub_zero] at hacc_len
  have hws_len : ws.length = n := hrw0.length_eq.symm.trans hacc_len
  rcases hfull : ws ++ [n] with _ | ⟨v₀, vs₀⟩
  · exact absurd hfull (by simp)
  have hvs₀_len : vs₀.length = n := by have := congrArg List.length hfull; simp [hws_len] at this; exact this.symm
  set y₀ : Nat × List Nat := (v₀, []); set ys₀ := revItems [] v₀ vs₀
  have hys₀_len : ys₀.length = n := by simp [ys₀, hvs₀_len]
  have htr₀ : RevTrace (n :: ws.reverse) y₀ ys₀ := by
    have hrev : (ws ++ [n]).reverse = n :: ws.reverse := by simp
    rw [hfull, List.reverse_cons] at hrev; simpa [y₀, ys₀, hrev] using revTrace_revItems vs₀ v₀ []
  have := framePre_win_lt_hp hP (j := 1) (by omega); have := framePre_win_lt_hp hP (j := 0) (by omega)
  have ht_load := execs_touchedBelow (mapMExitLoad_instrsTouchedBelow (B := B0) (c := c_e) (by rw [h12_0, hm0.1]; omega))
  obtain ⟨el_mem, el_fp, el_hp, el_2, el_3, el_6, el_10, el_11⟩ := mapMExitLoad_facts c_e
  have hRev0 : RevInv w enc acc ws n hb dst room s₀ c₀ y₀ ys₀ (execs mapMExitLoad c_e) :=
    ⟨by simp [y₀, hys₀_len]; omega, htr₀, el_3.trans h3_0, el_6.trans h6_0, by rw [el_11, el_fp, h11_0],
     by simp only [y₀, ys₀, CompMapM.revItems_map_fst]; rw [el_hp, el_mem, el_10, h12_0, ← hfull]; exact hrc0,
     by simp only [y₀]; rw [el_2, h2_0]; exact .nil, by rw [el_hp, el_mem]; exact hrw0,
     by simp only [y₀, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact ⟨el_fp.trans hm0.1, by rw [el_hp]; exact hm0.2.1,
       by rw [el_hp]; exact hm0.2.2.1, fun a ha hwin => by rw [el_mem]; exact hm0.2.2.2 a ha hwin⟩⟩
  obtain ⟨ht_dw, hr11_dw⟩ := iterDw_mapMRevBody_touched (o := oE + 1) (e := (oE + 1) + 9) (by omega) hB0 hP ys₀ y₀ (execs mapMExitLoad c_e) hRev0
  rw [hys₀_len] at ht_dw hr11_dw
  exact (ht_load.trans ht_dw).trans (execs_touchedBelow (mapMHdrFin_instrsTouchedBelow (by rw [hr11_dw]; omega)))

/-- **`mapM K l f` template (`CompOKGHT P`).** -/
theorem CompOKGHT_mapM {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (offs : Slots) (dst room o ll lf : Nat) (tl : Env Γ → Nat)
    (tf : Env (t :: Γ) → Nat) (hroom : 4 ≤ room)
    (hL : ExprOKT w M enc p o ll l offs dst room tl)
    (hinit : BlockAt p (o + ll) (mapMInitPre K dst))
    (hpush : BlockAt p (o + (ll + 15)) mapMPushTail)
    (hbr : p[o + (ll + 15) + 8]? = some (.branch (.eq r2 r3) (o + (ll + 15) + (lf + 26))))
    (hpre : BlockAt p (o + (ll + 15) + 9) mapMPre)
    (hF : CompOKGHT P w M enc A p (o + (ll + 15) + 11) lf f ((dst + 3) :: offs) (dst + 4)
      (room - 4) tf)
    (hpost : BlockAt p (o + (ll + 15) + 11 + lf) (mapMPostA dst))
    (hjmp : p[o + (ll + 15) + 9 + (2 + lf + 14)]? = some (.jump (o + (ll + 15))))
    (hexit : BlockAt p (o + (ll + 15) + (lf + 26)) (mapMExitCode (o + (ll + 15) + (lf + 26)))) :
    CompOKGHT P w M enc A p o (ll + lf + 52) (Comp.mapM K l f) offs dst room
      (fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length +
        loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35) := by
  refine ⟨CompOKG_mapM K l f offs dst room o ll lf tl tf hroom hL.1 hinit hpush hbr hpre hF.1 hpost hjmp hexit, ?_⟩
  intro ρ hb Td c₀ res ⟨hpc₀, hP₀, hfit₀⟩ hres; dsimp only at hP₀
  set L := (l.eval ρ).take K; set n := L.length
  set fM := fun x : t.denote => wireEval f (.cons x ρ); set tfM := fun x : t.denote => tf (.cons x ρ)
  set Ttot := tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35; set B0 := c₀.data.regs regHp + Ttot
  have hT_bound : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤ Ttot := by simp only [Ttot, n, L, loopX]; omega
  set oJ := o + (ll + 15); set lb := (2 + lf) + 14; set oE := oJ + (8 + lb + 2)
  have hoE_eq : o + (ll + 15) + (lf + 26) = oE := by simp only [oE, oJ, lb]; omega
  obtain ⟨gL, hgL⟩ := hL.1 ρ hb (spec := wireSpec I)
  choose Fb hF' using fun x : t.denote => hF.1 (.cons x ρ) hb
  have hMapOf := CompOKG_mapM_of K l f offs dst room o ll lf tl tf hroom ρ hb hgL hinit hpush hbr hpre hF' hpost hjmp hexit
  obtain ⟨hK_fit, hfl, _⟩ := CompMapM.fits_mapM.1 hfit₀
  have hPl : FramePre w enc ρ offs hb dst room (tl ρ) c₀ := FramePre.mono_head hP₀ (by omega)
  obtain ⟨⟨-, -, -, hdL⟩, -⟩ := hgL.post c₀ ⟨hpc₀, hPl, hfl⟩ (gL c₀) (by simp)
  obtain ⟨hLSpec, hLTch⟩ := det_pt_one P (B0 := B0) hgL (hL.2 ρ hb (spec := wireSpec I)) ⟨hPl, hfl⟩ (by simp only [B0, Ttot]; omega)
  have hInSpec := straight_det (spec := wireSpec I) (w := w) (M := M) (mapMInitPre K dst) hinit; rw [mapMInitPre_length] at hInSpec
  have hPreSpec := seq_det hLSpec (hInSpec.mono (Pre' := fun c₁ => c₁.pc = o + ll ∧ c₁ = gL c₀)
    (fun c₁ ⟨hpc₁, hc₁⟩ => by subst hc₁; exact ⟨hpc₁, (mapM_init (A := A) (u := u) fM tfM hroom (by omega) hK_fit hP₀ hdL).1⟩)
    (fun _ _ _ h => h) le_rfl) (fun _ _ hc _ => by subst hc; rfl)
  have hInEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p (o + ll) 15 (fun c₁ => c₁ = gL c₀) (fun _ => B0) := by
    simpa [mapMInitPre_length] using simple_blockExitsHaltTouchedWhere (P := P) (mapMInitPre K dst) hinit (mapMInitPre_isSimpleAll _ _)
      (fun c₁ _ hc₁ => by
        subst hc₁; have := (disc_repr hdL).2.2.1; have := hdL.1; have := hdL.2.2.1; have := framePre_win_lt_hp hP₀ (j := 0) (by omega)
        exact mapMInitPre_instrsTouchedBelow K dst (by simp only [B0, Ttot]; omega) (by simp only [B0, Ttot]; omega))
  have hPreTch := blockHaltTouchedWhere_seq hLSpec hLTch hInEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun _ _ _ hc _ _ ⟨hc₁, _⟩ => by subst hc hc₁; exact ⟨rfl, le_rfl⟩)
  have hPushRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPushTail hpush; rw [mapMPushTail_length] at hPushRaw
  have hPushB : ∀ k s, BlockSpec (spec := wireSpec I) w M p oJ 8 (MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s)
      (fun c c' => c' = execs mapMPushTail c ∧ MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ k s c') 8
      (fun c => pure (some (execs mapMPushTail c))) := fun k s =>
    hPushRaw.mono (fun c h => ⟨h.1, (mapM_push hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ h.2).1⟩)
      (fun c _ h hq => ⟨hq.1, hq.2.1, hq.2.1 ▸ (mapM_push hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ h.2).2⟩) le_rfl
  have hPushTch : ∀ k s, BlockTouched (spec := wireSpec I) w M p oJ 8 (MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s) (fun _ => B0) := fun k s => by
    simpa [mapMPushTail_length] using Basic.simple_blockTouched mapMPushTail hpush mapMPushTail_isSimpleAll (fun c _ hPre => by
      obtain ⟨-, -, -, -, -, h11, h12, h13, -, h6, -, -, -, hm⟩ := hPre
      have := CompMapM.mapAlloc_le L tfM (tl ρ) k; have := framePre_win_lt_hp hP₀ (j := 0) (by omega)
      have := framePre_win_lt_hp hP₀ (j := 1) (by omega); have := framePre_win_lt_hp hP₀ (j := 2) (by omega); have := hm.1; have := hm.2.2.1
      exact mapMPushTail_instrsTouchedBelow h6 (by rw [h11]; simp only [B0]; omega) (by rw [h12]; simp only [B0]; omega)
        (by rw [h13]; simp only [B0]; omega) (by simp only [B0]; omega))
  have hBodySpec := mapMRound_JSpec K l f offs dst room o ll lf tl tf hroom hpre hpost ρ hb c₀ hP₀ hfit₀ hF'
  have hBodyTch : ∀ k s, BlockHaltTouchedWhere (spec := wireSpec I) P w M p (oJ + 8 + 1) lb
      (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (fun _ => B0) := fun k s => by
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · intro _ _ _ ⟨_, hI, _⟩ _; exfalso; obtain ⟨hk, -, hxs_nil, -⟩ := hI; have := drop_sub_succ L hk; rw [this] at hxs_nil; simp at hxs_nil
    · obtain ⟨_, -, hJb_x⟩ := hF.1 (.cons x ρ) hb
      have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) mapMPre (blockAt_cast (oJ + 8 + 1) hpre (by simp only [oJ]))
      rw [mapMPre_length] at hPreRaw
      have hPreRSpec : BlockSpec (spec := wireSpec I) w M p (oJ + 8 + 1) 2
          (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c ∧ condHolds c (.eq r2 r3) = false)
          (fun c c₁ => c₁ = execs mapMPre c ∧ MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c) 2
          (fun c => pure (some (execs mapMPre c))) :=
        hPreRaw.mono (fun c h => ⟨h.1, CompMapM.mapMPre_safe c⟩) (fun _ _ h hq => ⟨hq.1, hq.2.1, h.2.1⟩) le_rfl
      have hPreRTch : BlockHaltTouchedWhere (spec := wireSpec I) P w M p (oJ + 8 + 1) 2
          (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) (acc, x :: xs) c ∧ condHolds c (.eq r2 r3) = false) (fun _ => B0) := by
        simpa [mapMPre_length] using simple_blockHaltTouchedWhere (P := P) mapMPre
          (blockAt_cast (oJ + 8 + 1) hpre (by simp only [oJ])) mapMPre_isSimpleAll (fun c _ ⟨hI, _⟩ => by
            obtain ⟨hk, -, -, -, -, -, -, -, -, -, h4, h7, -, hch, -, hm⟩ := hI
            have hma := CompMapM.mapAlloc_le L tfM (tl ρ) (k + 1); obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hch
            have := framePre_win_lt_hp hP₀ (j := 3) (by omega); have := hm.1; have hhp_c := hm.2.2.1
            exact mapMPre_instrsTouchedBelow (by rw [h7]; simp only [B0, Ttot, L, tfM, loopX] at hT_bound hma hhp_c ⊢; omega) (by rw [h4]; simp only [B0]; omega))
      have hPostEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((o + (ll + 15) + 11) + lf) 14
          (fun c₂ => c₂.data.regs regFp = c₀.data.regs regFp ∧ c₂.data.mem (c₂.data.regs regFp + dst) + 1 < B0) (fun _ => B0) := by
        simpa [mapMPostA_length] using simple_blockExitsHaltTouchedWhere (P := P) (mapMPostA dst) (blockAt_cast _ hpost (by omega))
          (mapMPostA_isSimpleAll dst) (fun c₂ _ ⟨hfp₂, hq1⟩ => by
            have := hP₀.2.2.2.1; have := hP₀.2.2.2.2.1; exact mapMPostA_instrsTouchedBelow dst (by rw [hfp₂]; simp only [B0, Ttot]; omega) hq1)
      have hFPEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p ((oJ + 8 + 1) + 2) (lf + 14)
          (fun c₁ => FramePre w enc (.cons x ρ) ((dst + 3) :: offs) hb (dst + 4) (room - 4) (tfM x) c₁ ∧
            compFitsW w enc A f (.cons x ρ) ∧ c₁.data.regs regFp = c₀.data.regs regFp ∧
            ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (x :: xs) (c₁.data.mem (c₁.data.regs regFp + dst)) ∧
            c₁.data.regs regHp + tfM x ≤ B0) (fun _ => B0) := by
        rw [show (oJ + 8 + 1) + 2 = o + (ll + 15) + 11 by simp only [oJ]]
        exact blockExitsHaltTouchedWhere_seq hJb_x.toBlockSpec
          ((hF.2 (.cons x ρ) hb).mono (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ h => h.2.2.2.2)) hPostEx
          (fun _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ => le_rfl)
          (fun c₁ c₂ _ ⟨hP₁, _, hfp₁, hch₁, hhp_b⟩ _ _ ⟨_, _, hdf, _⟩ => by
            obtain ⟨_, hq2_hp, _, _⟩ := ChainAt.uncons w enc (chain_keep w enc (by omega) hP₁.2.2.2.1 hP₁.2.2.2.2.1 (Mid.ofDisc hdf) hch₁)
            have := hdf.2.2.1; dsimp only [tfM] at hhp_b; exact ⟨⟨hdf.1.trans hfp₁, by omega⟩, le_rfl⟩)
      simpa [lb, Nat.add_assoc] using blockHaltTouchedWhere_seq hPreRSpec hPreRTch hFPEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ _ ⟨hc₁, hI⟩ => by
          subst hc₁; obtain ⟨hx_eq, _, hFP_b, hcf_b, hm1, _, _, hch1, _⟩ := mapM_bodyPre hroom (by simp only [L, tfM] at hT_bound ⊢; omega) hP₀ hfit₀ hI
          have hstep_alloc := CompMapM.mapAlloc_step L tfM (tl ρ) k hI.1; rw [← hx_eq] at hstep_alloc
          have hk_alloc := CompMapM.mapAlloc_le L tfM (tl ρ) k; have hhp1 := hm1.2.2.1
          exact ⟨⟨hFP_b, hcf_b, hm1.1, hch1, by simp only [B0, Ttot, L, tfM, loopX] at hhp1 hstep_alloc hk_alloc hT_bound ⊢; omega⟩, le_rfl⟩)
  have hbr' : p[oJ + 8]? = some (.branch (.eq r2 r3) (oJ + (8 + lb + 2))) := by simpa only [oJ, oE, hoE_eq] using hbr
  have hjmp' : p[oJ + 8 + 1 + lb]? = some (.jump oJ) := (show o + (ll + 15) + 9 + (2 + lf + 14) = oJ + 8 + 1 + lb by simp only [oJ, lb]) ▸ hjmp
  have hLoopSpec := JSpec_midLoopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := oJ) (lP := 8) (lb := lb) (K := n) (cnd := .eq r2 r3)
    (PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀) (Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀)
    (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16) (FB := CompMapM.mapRound dst Fb)
    hPushB hbr' hjmp' (fun _ _ _ _ hc h => MapPreJ.data hc h) (fun _ _ _ _ hc h => MapInv.data hc h)
    (fun _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    (fun _ _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hBodySpec
  have hLoopEx := blockExitsHaltTouchedWhere_midLoop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p) (o := oJ) (lP := 8) (lb := lb) (K := n) (.eq r2 r3)
    (PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀) (Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀)
    (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16) (FB := CompMapM.mapRound dst Fb) (B := B0)
    hPushB hPushTch hbr' hjmp' (fun _ _ _ _ hc h => MapPreJ.data hc h) (fun _ _ _ _ hc h => MapInv.data hc h)
    (fun _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3])
    (fun _ _ c h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hBodySpec hBodyTch
  have hExitEx : BlockExitsHaltTouchedWhere (spec := wireSpec I) P w M p oE 11
      (fun c_e => ∃ s, MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ 0 s c_e) (fun _ => B0) := fun Td' c_e res' hpc_e ⟨s_e, hI0⟩ hres' =>
    have hExS := mapM_exit_spec (I := I) (M := M) (A := A) (fM := fM) (p := p) (oE := oE) (acc := s_e.1) (xs := s_e.2) hroom hT_bound hP₀ (hoE_eq ▸ hexit)
    (blockExitsHaltTouchedWhere_of_det (P := P) hExS (blockTouched_of_det hExS fun _ _ hI' => execExit_touchedBelow hroom hT_bound (le_refl B0) hP₀ hI')
      (fun _ _ h => h)) Td' c_e res' hpc_e hI0 hres'
  have hLoopExitEx := blockExitsHaltTouchedWhere_seq hLoopSpec.toBlockSpec hLoopEx.toBlockHaltTouchedWhere hExitEx
    (fun _ _ h => h) (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ ⟨s_e, _, c₁, hI0, hc_ex⟩ => by subst hc_ex; exact ⟨⟨s_e, MapInv.data (goto_data c₁ oE).symm hI0⟩, le_rfl⟩)
  have hAll := blockHaltTouchedWhere_seq hPreSpec hPreTch hLoopExitEx (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨hc₁, _⟩ => by subst c hc₁; exact ⟨hMapOf.2 c₀ hpc₀ hP₀ hfit₀, le_rfl⟩)
  rw [show (ll + 15) + ((8 + lb + 2) + 11) = ll + lf + 52 by simp only [lb]; omega] at hAll
  exact hAll Td c₀ res ⟨hpc₀, rfl⟩ hres

/-- **`mapM` generator (`GenOKCHT P`)**, mirroring `CompMapM.genC_mapM`. -/
theorem genCHT_mapM {B : Nat} {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : Nat} {Xl : Env Γ → Nat}
    {Xf : Env (t :: Γ) → Nat}
    (hL : GenOKT w M enc B gl ll rl Xl l)
    (hF : GenOKCHT P w M enc A B gf lf rf Xf f)
    (hB35 : 35 ≤ B) :
    GenOKCHT P w M enc A B (codeMapM K gl ll gf lf) (mapMLen K ll lf) (mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL; obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeMapM, mapMLen, hlL, hlF]; omega,
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length + loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35,
    fun ρ => by
      have := hbL ρ
      have := CompMapM.map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ)) (B * f.cost) (fun x => hbF (.cons x ρ)) ((l.eval ρ).take K)
      have hlen_le : ((l.eval ρ).take K).length ≤ K := by rw [List.length_take]; omega
      have := Nat.mul_le_mul hlen_le (by omega : B * f.cost + 35 ≤ B * f.cost + B)
      have : ((l.eval ρ).take K).length * (B * f.cost + 35) = ((l.eval ρ).take K).length * (B * f.cost) + 35 * ((l.eval ρ).take K).length := by ring
      have : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
      change tl ρ + 35 * ((l.eval ρ).take K).length + (((l.eval ρ).take K).map (fun x => tf (.cons x ρ))).sum + 35 ≤
        B * (Comp.mapM K l f).cost + (Xl ρ + (((l.eval ρ).take K).map (fun x => Xf (.cons x ρ))).sum); omega,
    fun p offs dst room o hr hblk => ?_⟩
  simp only [mapMReq] at hr; simp only [codeMapM] at hblk
  exact CompOKGHT_mapM P K l f offs dst room o ll lf tl tf (by omega)
    (okL p offs dst room o (by omega) hblk.left.left.left.left.left.left.left.left)
    (blockAt_cast (o + ll) hblk.left.left.left.left.left.left.left.right (by rw [hlL]))
    (blockAt_cast (o + (ll + 15)) hblk.left.left.left.left.left.left.right (by blen [hlL, mapMInitPre_length]))
    (BlockAt.singleton (blockAt_cast (o + (ll + 15) + 8) hblk.left.left.left.left.left.right (by blen [hlL, mapMInitPre_length, mapMPushTail_length])))
    (blockAt_cast (o + (ll + 15) + 9) hblk.left.left.left.left.right (by blen [hlL, mapMInitPre_length, mapMPushTail_length]))
    (okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + (ll + 15) + 11) (by omega)
      (blockAt_cast (o + (ll + 15) + 11) hblk.left.left.left.right (by blen [hlL, mapMInitPre_length, mapMPushTail_length, mapMPre_length])))
    (blockAt_cast (o + (ll + 15) + 11 + lf) hblk.left.left.right (by blen [hlL, hlF, mapMInitPre_length, mapMPushTail_length, mapMPre_length]))
    (BlockAt.singleton (blockAt_cast (o + (ll + 15) + 9 + (2 + lf + 14)) hblk.left.right (by blen [hlL, hlF, mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length])))
    (blockAt_cast (o + (ll + 15) + (lf + 26)) hblk.right (by blen [hlL, hlF, mapMInitPre_length, mapMPushTail_length, mapMPre_length, mapMPostA_length]))

end MapM

/-! ## 7. Monadic search & replace (`Comp.consumeFirstM`) -/

section ConsumeFirstM

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

private theorem loopFn_appBody_touched {fp P0 q₀ q' yw j o e B0 : Nat} {m0 : Nat → Nat}
    (hB0 : P0 + 6 + 2 * j ≤ B0) :
    ∀ (k : Nat) (c : RAMCfg numRegs),
      CfmCopyInv w fp P0 q₀ q' yw j m0 k c.data →
      TouchedBelow B0 c (loopFn o e appBody k c) ∧ CfmCopyInv w fp P0 q₀ q' yw j m0 0 (loopFn o e appBody k c).data
  | 0, c, hI => ⟨Basic.TouchedBelow.goto_self B0 c e, hI⟩
  | k + 1, c, hI => by
    obtain ⟨-, -, h6, -, -, -, -, hk, -, hcb, hhp, h14, h15, -, -⟩ := id hI
    have := hcb (j - (k + 1)) (by omega); have hstep := (cfmCopy_step (goto c (o + 1)) hI).2
    have ht1 : TouchedBelow B0 c (execs appBody (goto c (o + 1))) := Basic.TouchedBelow.goto_left.1
      (execs_touchedBelow (appBody_instrsTouchedBelow h6 (by simp only [goto_data]; rw [h15]; omega)
        (by simp only [goto_data]; rw [h14]; omega) (by simp only [goto_data]; rw [hhp]; omega)))
    obtain ⟨ht2, hI0⟩ := loopFn_appBody_touched hB0 k (goto (execs appBody (goto c (o + 1))) o) hstep
    rw [Basic.TouchedBelow.goto_left] at ht2; exact ⟨ht1.trans ht2, hI0⟩

private theorem foundTailG_touchedBelow {Γ : List (Ty S)} {t : Ty S}
    {ρ : Env Γ} {offs : Slots} {hb dst room s Td o_ft B0 : Nat}
    {pref xs : List t.denote} {x y : t.denote} {c₀ c : RAMCfg numRegs}
    (hroom : 7 ≤ room) (hB0 : c₀.data.regs regHp + Td ≤ B0)
    (hft : FoundTailPre (w := w) (enc := enc) ρ offs hb dst room s Td pref xs x y c₀ c) :
    TouchedBelow B0 c (foundTailG dst o_ft c) := by
  set j := pref.length; obtain ⟨hP, hm, hs, -, hs2, hs4, hcL, -, -⟩ := hft
  have := hm.2.2.1; have := hm.1; have := framePre_win_lt_hp hP (j := 6) (by omega)
  have ht_setup := execs_touchedBelow (foundSetup_instrsTouchedBelow dst (B := B0) (c := c) (by omega) (by omega))
  set sc := execs (foundSetup dst) c; obtain ⟨e1, _, e3, _, e5, e6, e7, e8, _, e10, e11⟩ := foundSetup_exec dst c
  have hj_eq : sc.data.regs r9 = j := by rw [e6, hs2, hs4]; simp; rfl
  have hh_all := (pre_fits (pre_of_mid hP hm (by omega) le_rfl le_rfl)).2.1 (6 + 2 * j) (by omega); simp only [Fits] at hh_all
  have hInv_sc : CfmCopyInv w (sc.data.regs regFp) (c.data.regs regHp) (sc.data.regs r15)
      (sc.data.regs r12) (sc.data.regs r5) j sc.data.mem j sc.data := by
    have := hP.2.2.2.1; have := hP.2.2.2.2.1; have := hm.2.1
    refine ⟨rfl, rfl, e5, e7, e8, rfl, hj_eq, le_rfl, (by omega), fun i hi => ?_,
      by rw [show sc = execs (foundSetup dst) c from rfl, e3]; omega,
      by rw [show sc = execs (foundSetup dst) c from rfl, e10]; omega, by simp [cellPtr], fun _ _ => rfl, fun _ _ => by omega⟩
    have hiL : i < (pref ++ (x :: xs)).length := by simp at hi ⊢; omega
    have hag0 : AgreeOn hb (c.data.regs regHp) c.data.mem sc.data.mem := fun a ha1 ha2 => by
      rw [show sc = execs (foundSetup dst) c from rfl, e1, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    rw [show sc = execs (foundSetup dst) c from rfl, e11,
      Prims.cellPtr_congr hag0 _ i fun u hu => ⟨(hcL u (by omega)).1, (hcL u (by omega)).2.1⟩]
    exact (hcL i hiL).2.1
  obtain ⟨ht_loop, hInv_end⟩ := loopFn_appBody_touched (o := o_ft + 24) (e := o_ft + 34) (B0 := B0) (by omega) j sc hInv_sc
  rw [← hj_eq] at ht_loop hInv_end
  obtain ⟨-, -, g6, -, -, -, -, -, -, -, ghp, g14, -, -, -⟩ := hInv_end
  exact (ht_setup.trans ht_loop).trans (execs_touchedBelow (foundFin_instrsTouchedBelow g6 (by omega) (by omega)))

private theorem cfmFound_touched {Γ : List (Ty S)} {t : Ty S}
    {mk : Expr O (t :: Γ) t} {tm : Env (t :: Γ) → Nat}
    {ρ : Env Γ} {offs : Slots} {hb dst room o ll lp lm s tp_y Td Td_run B0 : Nat}
    {pref xs : List t.denote} {y : t.denote} {c₀ c₂ : RAMCfg numRegs} {res_s : HaltOrExit numRegs}
    (hroom : 7 ≤ room) (hB0 : c₀.data.regs regHp + Td ≤ B0) (hPre0 : FramePre w enc ρ offs hb dst room Td c₀)
    (hfitL : Fits w (pref ++ (y :: xs)).length) (hm₂ : Mid dst room (s + tp_y) c₀ c₂)
    (hry₂ : Repr w enc hb (c₂.data.regs regHp) c₂.data.mem t y (c₂.data.mem (c₂.data.regs regFp + (dst + 5))))
    (hvy : ValFitsW w enc t y) (hmk_y : exprFitsW w enc mk (.cons y ρ))
    (hs_m : s + tp_y + tm (.cons y ρ) + 30 + 10 * pref.length ≤ Td)
    (hs2₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 2)) = (pref ++ (y :: xs)).length)
    (hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length)
    (hcL₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t (pref ++ (y :: xs)) (c₂.data.mem (c₂.data.regs regFp + (dst + 1))))
    (hcxs₂ : ChainAt w enc hb (c₂.data.regs regHp) c₂.data.mem t xs (c₂.data.mem (c₂.data.regs regFp + (dst + 3))))
    (hM : ExprOKT w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm)))
    (hres : some res_s ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p (o + ll + 23) (o + (ll + lp + lm + 104)) Td_run (goto c₂ (o + ll + 65 + lp)))) :
    (∀ c', res_s = .inl c' → c'.pc = o + (ll + lp + lm + 104)) ∧ TouchedBelow B0 c₂ (outCfg res_s) := by
  set o_loop := o + ll + 23; set o_found := o + ll + 65 + lp; set o_end := o + (ll + lp + lm + 104); set c₃ := goto c₂ o_found
  obtain ⟨gMy, hgMy⟩ := hM.1 (.cons y ρ) hb (spec := wireSpec I)
  have hPre_m : FramePre w enc (.cons y ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) (tm (.cons y ρ)) c₃ :=
    child_framePre hroom (by omega) hPre0 hm₂ hry₂ hvy
  rcases runInOrHalt_det_step P (B0 := B0) hgMy (hM.2 (.cons y ρ) hb (spec := wireSpec I))
    ⟨by simp only [o_loop, o_found]; omega, by simp only [o_found, o_end]; omega⟩ rfl ⟨hPre_m, hmk_y⟩
    (by simp only [c₃, goto_data]; have := hm₂.2.2.1; omega) hres with ⟨hnh, ht⟩ | ⟨hm_pc, ⟨_, _, hd_m⟩, ht_m0, hcont_m⟩
  · exact ⟨fun c' h => (hnh c' h).elim, Basic.TouchedBelow.goto_left.1 ht⟩
  · have ht_m := Basic.TouchedBelow.goto_left.1 ht_m0
    have hm_d := Mid.ofDisc hd_m; have hm₄ := hm₂.trans (hm_d.widen (by omega) (by omega))
    have := framePre_win_lt_hp hPre0 (j := 2) (by omega); have := framePre_win_lt_hp hPre0 (j := 4) (by omega)
    have hc₃_fp : c₃.data.regs regFp = c₀.data.regs regFp := hm₂.1
    have hc₃_hp : c₀.data.regs regHp ≤ c₃.data.regs regHp := hm₂.2.1
    have hft_pre : FoundTailPre (w := w) (enc := enc) ρ offs hb dst room (s + tp_y + tm (.cons y ρ)) Td pref xs y (mk.eval (.cons y ρ)) c₀ (gMy c₃) :=
      ⟨hPre0, hm₄, by omega, hfitL,
       by rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs2₂,
       by rw [hm_d.1, hm_d.2.2.2 _ (by omega) (Or.inl (by omega))]; exact hs4₂,
       chain_keep w enc (curSlot := dst + 1) (by omega) hPre_m.2.2.2.1 hPre_m.2.2.2.2.1 hm_d hcL₂,
       chain_keep w enc (curSlot := dst + 3) (by omega) hPre_m.2.2.2.1 hPre_m.2.2.2.2.1 hm_d hcxs₂, disc_repr hd_m⟩
    have hFTSpec := foundTail_spec (spec := wireSpec I) (w := w) (M := M) (enc := enc) (ρ := ρ) (offs := offs) (hb := hb)
      (dst := dst) (room := room) (s := s + tp_y + tm (.cons y ρ)) (T := Td) (pref := pref) (xs := xs) (x := y) (y := mk.eval (.cons y ρ)) (c₀ := c₀) hroom hft
    rcases runInOrHalt_det_step P (B0 := B0) hFTSpec (blockTouched_of_det hFTSpec fun _ _ h => foundTailG_touchedBelow hroom hB0 h)
      ⟨by simp only [o_loop, o_found]; omega, by simp only [o_found, o_end]; omega⟩ hm_pc hft_pre le_rfl hcont_m
      with ⟨hnh, ht_ft⟩ | ⟨hft_pc, _, ht_ft, hcont_ft⟩
    · exact ⟨fun c' h => (hnh c' h).elim, ht_m.trans ht_ft⟩
    · rw [runInOrHalt_out w M p o_loop o_end Td_run _ (by simp only [InR, o_found, o_end] at hft_pc ⊢; omega)] at hcont_ft
      simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont_ft
      cases hcont_ft; exact ⟨fun _ h => by cases h; simp only [o_found, o_end] at hft_pc ⊢; omega, ht_m.trans ht_ft⟩

private theorem cfmSearch_all {Γ : List (Ty S)} {t : Ty S}
    {pComp : Comp O I (t :: Γ) .bool} {mk : Expr O (t :: Γ) t} {tp tm : Env (t :: Γ) → Nat}
    {Fp : t.denote → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs))}
    {ρ : Env Γ} {offs : Slots} {hb dst room o ll lp lm Td Td_run B0 : Nat} {c₀ : RAMCfg numRegs}
    (hroom : 7 ≤ room) (hB0 : c₀.data.regs regHp + Td ≤ B0) (hPre0 : FramePre w enc ρ offs hb dst room Td c₀)
    (hsc : BlockAt p (o + ll + 23) (stepCursor (dst + 3) (dst + 5)))
    (hP : CompOKGHT P w M enc A p (o + ll + 34) lp pComp ((dst + 5) :: offs) (dst + 6) (room - 6) tp)
    (hJp : ∀ u : t.denote, JSpec (spec := wireSpec I) w M p (o + ll + 34) lp
      (fun c => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6) (tp (.cons u ρ)) c ∧ compFitsW w enc A pComp (.cons u ρ))
      (fun c v c' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6) (tp (.cons u ρ)) c v c' ∧ v ∈ gsupp I A (wireEval pComp (.cons u ρ)))
      (tp (.cons u ρ)) (Fp u))
    (hite : BlockAt p (o + ll + 34 + lp) (iteHead (dst + 5)))
    (hbrF : p[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) (o + ll + 65 + lp)))
    (hdec : BlockAt p (o + ll + 39 + lp) (cntDec (dst + 4)))
    (hbrB : p[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) (o + ll + 23)))
    (hnf : BlockAt p (o + ll + 47 + lp) (nfCore dst))
    (hjnf : p[o + ll + 64 + lp]? = some (.jump (o + (ll + lp + lm + 104))))
    (hM : ExprOKT w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm)))
    (xs pref : List t.denote) (y : t.denote) (s : Nat) (c : RAMCfg numRegs) (res_s : HaltOrExit numRegs)
    (hpc : c.pc = o + ll + 23)
    (hInv : CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td pref y xs c₀ c)
    (hres_s : some res_s ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p (o + ll + 23) (o + (ll + lp + lm + 104)) Td_run c)) :
    (∀ c', res_s = .inl c' → c'.pc = o + (ll + lp + lm + 104)) ∧ TouchedBelow B0 c (outCfg res_s) := by
  set o_loop := o + ll + 23; set o_found := o + ll + 65 + lp; set o_end := o + (ll + lp + lm + 104)
  obtain ⟨_, hm, hs, hfitL, hs2, hs4, hcL, hc_cur, hall⟩ := id hInv
  have hmx1 : tp (.cons y ρ) + 16 + (tm (.cons y ρ) + 30 + 10 * pref.length) ≤
      cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) pref.length y xs := by cases xs <;> simp only [cfmSearchTime] <;> omega
  obtain ⟨hvy, hcp_y, hmk_y⟩ := hall y (List.mem_cons_self ..); obtain ⟨_, hqhp, _, _⟩ := ChainAt.uncons w enc hc_cur
  have := framePre_win_lt_hp hPre0 (j := 2) (by omega); have := framePre_win_lt_hp hPre0 (j := 3) (by omega)
  have := framePre_win_lt_hp hPre0 (j := 4) (by omega); have := framePre_win_lt_hp hPre0 (j := 5) (by omega); have := framePre_win_lt_hp hPre0 (j := 6) (by omega)
  have ht_sc := execs_touchedBelow (stepCursor_instrsTouchedBelow (dst + 3) (dst + 5) (B := B0) (c := c)
    (by rw [hm.1]; omega) (by rw [hm.1]; omega) (by have := hm.2.2.1; omega))
  obtain ⟨hres1, hpc1⟩ := runInOrHalt_straight_step P (stepCursor (dst + 3) (dst + 5)) hsc (stepCursor_isSimpleAll _ _)
    ⟨le_rfl, by simp only [o_loop, o_end, stepCursor_length]; omega⟩ hpc hres_s
  set c₁ := execs (stepCursor (dst + 3) (dst + 5)) c; obtain ⟨_, hPre_p, _⟩ := cfm_stepPre hroom hpc hInv
  obtain ⟨_, hm₁, hry₁, hcxs₁, hfp₁, hhp₁, hag₁, hoth₁⟩ :=
    stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hm hc_cur
  have hc₁_fp : c₁.data.regs regFp = c₀.data.regs regFp := hfp₁.trans hm.1
  have hc₁_hp : c₀.data.regs regHp ≤ c₁.data.regs regHp := by dsimp only [c₁]; rw [hhp₁]; exact hm.2.1
  have hc₁_hp_ub : c₁.data.regs regHp ≤ c₀.data.regs regHp + s := by dsimp only [c₁]; rw [hhp₁]; exact hm.2.2.1
  rcases runInOrHalt_jspec_step P (B0 := B0) (c := c₁) (hJp y) (hP.2 (.cons y ρ) hb)
    ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
    (by simp only [stepCursor_length, o_loop] at hpc1; omega) ⟨hPre_p, hcp_y⟩ (by omega) hres1
    with ⟨hnh, ht_p⟩ | ⟨b, c_p, ho', hp_pc, ⟨hd_p, _⟩, ht_p, hcont_p⟩
  · exact ⟨fun c' h => (hnh c' h).elim, ht_sc.trans ht_p⟩
  · have hm_p := Mid.ofDisc hd_p; have hm_cp : Mid dst room (s + tp (.cons y ρ)) c₀ c_p := hm₁.trans (hm_p.widen (by omega) (by omega))
    have ht_ite := execs_touchedBelow (iteHead_instrsTouchedBelow (dst + 5) (B := B0) (c := c_p)
      (by rw [hm_cp.1, show (dst + 5) + 1 = dst + 6 by omega]; omega))
    obtain ⟨hres2, hpc2⟩ := runInOrHalt_straight_step P (iteHead (dst + 5)) hite (iteHead_isSimpleAll _)
      ⟨by simp only [o_loop]; omega, by simp only [o_end, iteHead_length]; omega⟩ hp_pc hcont_p
    set c₂ := execs (iteHead (dst + 5)) c_p; obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) c_p
    have hslot6 : c_p.data.mem (c_p.data.regs regFp + ((dst + 5) + 1)) = if b then 1 else 0 := by rw [show (dst + 5) + 1 = dst + 6 by omega]; exact disc_repr hd_p
    have hcnd : condHolds c₂ (.lt r3 r2) = b := by simp only [c₂, condHolds, ir2, ir3, hslot6]; cases b <;> decide
    have hc₂_pc : c₂.pc = o + ll + 38 + lp := by simp only [iteHead_length] at hpc2; omega
    have hres2' := runInOrHalt_branch_step P (by simp only [InR, o_loop, o_end]; omega) (by rw [hc₂_pc]; exact hbrF) hres2
    rw [hcnd] at hres2'
    have hm₂ : Mid dst room (s + tp (.cons y ρ)) c₀ c₂ :=
      ⟨ifp.trans hm_cp.1, by rw [ihp]; exact hm_cp.2.1, by rw [ihp]; exact hm_cp.2.2.1, fun a ha hw => by rw [im]; exact hm_cp.2.2.2 a ha hw⟩
    have hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: xs).length := by
      rw [im, ifp, hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hfp₁, hoth₁ _ (by omega) (by omega), hs4]
    cases b with
    | true =>
      simp only [↓reduceIte] at hres2'
      obtain ⟨-, -, -, hw₁, hbh₁, -, -⟩ := hPre_p
      have hcL₁ : ChainAt w enc hb (c₁.data.regs regHp) c₁.data.mem t (pref ++ (y :: xs)) (c₁.data.mem (c₁.data.regs regFp + (dst + 1))) := by
        rw [hfp₁, hhp₁, hoth₁ _ (by omega) (by omega)]; exact ChainAt.stable w enc hag₁ hcL
      obtain ⟨hex_f, ht_f⟩ := cfmFound_touched P hroom hB0 hPre0 hfitL hm₂
        (by rw [im, ifp, ihp]; exact repr_keep (j := dst + 5) (by omega) hw₁ hbh₁ hm_p hry₁) hvy hmk_y (by omega)
        (by rw [im, ifp, hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hfp₁, hoth₁ _ (by omega) (by omega), hs2]) hs4₂
        (by rw [im, ifp, ihp]; exact chain_keep w enc (curSlot := dst + 1) (by omega) hw₁ hbh₁ hm_p hcL₁)
        (by rw [im, ifp, ihp]; exact chain_keep w enc (curSlot := dst + 3) (by omega) hw₁ hbh₁ hm_p hcxs₁) hM hft hres2'
      exact ⟨hex_f, ((ht_sc.trans ht_p).trans ht_ite).trans ht_f⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hc₂_pc] at hres2'
      rw [show o + ll + 38 + lp + 1 = o + ll + 39 + lp by omega] at hres2'
      set c₃_pre := goto c₂ (o + ll + 39 + lp)
      have ht_dec := Basic.TouchedBelow.goto_left.1 (execs_touchedBelow (cntDec_instrsTouchedBelow (dst + 4) (B := B0) (c := c₃_pre)
        (by change c₂.data.regs regFp + (dst + 4) < B0; rw [hm₂.1]; omega)))
      obtain ⟨hres3, hpc3⟩ := runInOrHalt_straight_step P (cntDec (dst + 4)) hdec (cntDec_isSimpleAll _)
        ⟨by simp only [o_loop]; omega, by simp only [o_end, cntDec_length]; omega⟩ rfl hres2'
      set c₃ := execs (cntDec (dst + 4)) c₃_pre; obtain ⟨_, dfp, dhp, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
      have hc₃_pc : c₃.pc = o + ll + 46 + lp := by simp only [cntDec_length] at hpc3; omega
      have hres3' := runInOrHalt_branch_step P (by simp only [InR, o_loop, o_end]; omega) (by rw [hc₃_pc]; exact hbrB) hres3
      cases xs with
      | nil =>
        have : 26 ≤ max (tm (.cons y ρ) + 30 + 10 * pref.length) 26 := le_max_right _ _
        simp only [cfmSearchTime] at hs
        have hcnd_b : condHolds c₃ (.lt r3 r2) = false := by
          have : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = 0 := by change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = 0; rw [hs4₂]; rfl
          simp [c₃, condHolds, dr2, dr3, this]
        simp only [hcnd_b, Bool.false_eq_true, ↓reduceIte, hc₃_pc] at hres3'
        rw [show o + ll + 46 + lp + 1 = o + ll + 47 + lp by omega] at hres3'
        set c₄_pre := goto c₃ (o + ll + 47 + lp)
        have ht_nf := Basic.TouchedBelow.goto_left.1 (execs_touchedBelow (nfCore_instrsTouchedBelow dst (B := B0) (c := c₄_pre)
          (by change c₃.data.regs regFp + (dst + 2) < B0; rw [dfp]; change c₂.data.regs regFp + (dst + 2) < B0; rw [hm₂.1]; omega)
          (by change c₃.data.regs regHp + 3 < B0; rw [dhp]; change c₂.data.regs regHp + 3 < B0; have := hm₂.2.2.1; omega)))
        obtain ⟨hres4, hpc4⟩ := runInOrHalt_straight_step P (nfCore dst) hnf (nfCore_isSimpleAll _)
          ⟨by simp only [o_loop]; omega, by simp only [o_end, nfCore_length]; omega⟩ rfl hres3'
        have hres_eq := runInOrHalt_jump_out P (by simp only [InR, o_loop, o_end, nfCore_length] at hpc4 ⊢; omega)
          (by rw [show (execs (nfCore dst) c₄_pre).pc = o + ll + 64 + lp by simp only [nfCore_length] at hpc4; omega]; exact hjnf)
          (by simp only [InR, o_end]; omega) hres4
        subst hres_eq
        exact ⟨fun _ h => by cases h; rfl, Basic.TouchedBelow.goto_right.2 ((((ht_sc.trans ht_p).trans ht_ite).trans ht_dec).trans ht_nf)⟩
      | cons z zs =>
        have hcnd_b : condHolds c₃ (.lt r3 r2) = true := by
          have : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length := by change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length; rw [hs4₂]; simp
          simp [c₃, condHolds, dr2, dr3, this]
        simp only [hcnd_b, ↓reduceIte] at hres3'
        have hNext := cfm_falseNext hroom (fun u => by rw [show o_loop + 11 = o + ll + 34 by simp only [o_loop]]; exact hJp u) hpc hInv ho'
        obtain ⟨hex_ih, ht_ih⟩ := cfmSearch_all hroom hB0 hPre0 hsc hP hJp hite hbrF hdec hbrB hnf hjnf hM hft
          zs (pref ++ [y]) z (s + tp (.cons y ρ)) (goto c₃ o_loop) res_s hNext.1 hNext.2 hres3'
        rw [Basic.TouchedBelow.goto_left] at ht_ih
        exact ⟨hex_ih, (((ht_sc.trans ht_p).trans ht_ite).trans ht_dec).trans ht_ih⟩
termination_by xs.length

/-- **`consumeFirstM K l pComp mk` template (`CompOKGHT P`).** -/
theorem CompOKGHT_consumeFirstM {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    (offs : Slots) (dst room o ll lp lm : Nat) (tL : Env Γ → Nat) (tp tm : Env (t :: Γ) → Nat)
    (hroom : 7 ≤ room)
    (hL : ExprOKT w M enc p o ll l offs (dst + 1) (room - 1) tL)
    (hinit : BlockAt p (o + ll) (listLoopInit K (dst + 1) (dst + 2)))
    (hbr0 : p[o + ll + 15]? = some (.branch (.eq r2 r3) (o + ll + 47 + lp)))
    (hcopy : BlockAt p (o + ll + 16) cfmCopyInit)
    (hsc : BlockAt p (o + ll + 23) (stepCursor (dst + 3) (dst + 5)))
    (hP : CompOKGHT P w M enc A p (o + ll + 34) lp pComp ((dst + 5) :: offs) (dst + 6) (room - 6) tp)
    (hite : BlockAt p (o + ll + 34 + lp) (iteHead (dst + 5)))
    (hbrF : p[o + ll + 38 + lp]? = some (.branch (.lt r3 r2) (o + ll + 65 + lp)))
    (hdec : BlockAt p (o + ll + 39 + lp) (cntDec (dst + 4)))
    (hbrB : p[o + ll + 46 + lp]? = some (.branch (.lt r3 r2) (o + ll + 23)))
    (hnf : BlockAt p (o + ll + 47 + lp) (nfCore dst))
    (hjnf : p[o + ll + 64 + lp]? = some (.jump (o + (ll + lp + lm + 104))))
    (hM : ExprOKT w M enc p (o + ll + 65 + lp) lm mk ((dst + 5) :: offs) (dst + 6) (room - 6) tm)
    (hft : BlockAt p (o + ll + 65 + lp + lm) (foundTail dst (o + ll + 65 + lp + lm))) :
    CompOKGHT P w M enc A p o (ll + lp + lm + 104) (Comp.consumeFirstM K l pComp mk) offs dst room
      (fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K)) := by
  refine ⟨CompOKG_consumeFirstM K l pComp mk offs dst room o ll lp lm tL tp tm hroom hL.1 hinit hbr0 hcopy hsc hP.1 hite hbrF hdec hbrB hnf hjnf hM.1 hft, ?_⟩
  intro ρ hb Td_run c₀ res ⟨hpc₀, hPre0, hfit0⟩ hres; dsimp only at hPre0
  set o_loop := o + ll + 23; set o_nf := o + ll + 47 + lp; set o_end := o + (ll + lp + lm + 104)
  set Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K); set B0 := c₀.data.regs regHp + Td
  obtain ⟨gL, hgL⟩ := hL.1 ρ hb (spec := wireSpec I)
  choose Fp hP' using fun u : t.denote => hP.1 (.cons u ρ) hb
  choose gM hgM using fun u : t.denote => hM.1 (.cons u ρ) hb (spec := wireSpec I)
  have hCfmOf := CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm hroom ρ hb hgL hinit hbr0 hcopy hsc hP' hite hbrF hdec hbrB hnf hjnf hgM hft
  obtain ⟨hK_fit, hfl, _⟩ := id hfit0
  have hL_pos : 34 ≤ cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K) := by
    cases (l.eval ρ).take K with
    | nil => simp [cfmListTime]
    | cons y xs =>
      cases xs with
      | nil => have := le_max_right (tm (.cons y ρ) + 30 + 10 * 0) 26; simp only [cfmListTime, cfmSearchTime]; omega
      | cons z zs =>
        have : 16 ≤ cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) 1 z zs := by cases zs <;> simp only [cfmSearchTime] <;> omega
        have := le_max_right (tm (.cons y ρ) + 30 + 10 * 0) (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) 1 z zs)
        simp only [cfmListTime, cfmSearchTime]; omega
  have hPre_l : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tL ρ) c₀ :=
    FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hPre0 (Mid.refl dst room c₀) (Nat.zero_le _) (by omega) (by omega)) (by omega)
  rcases runInOrHalt_det_step P (B0 := B0) hgL (hL.2 ρ hb (spec := wireSpec I)) ⟨le_rfl, by simp only [o_end]; omega⟩
    hpc₀ ⟨hPre_l, hfl⟩ (by simp only [B0, Td]; omega) hres with ⟨_, ht_l⟩ | ⟨hl_pc, ⟨_, _, hd_l⟩, ht_l, hcont_l⟩
  · exact ht_l
  · have hm_l : Mid dst room (tL ρ) c₀ (gL c₀) := (Mid.ofDisc hd_l).widen (by omega) (by omega)
    have hr_l_repr := disc_repr hd_l
    obtain ⟨_, hm_i, _, _, hr2_i, hr3_i, hfp_i, _, _, _⟩ :=
      listLoopInit_chain (curSlot := dst + 1) (cntSlot := dst + 2) (T := Td) hK_fit (by omega : tL ρ ≤ Td)
        (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hm_l hr_l_repr
    have := framePre_win_lt_hp hPre0 (j := 1) (by omega); have := framePre_win_lt_hp hPre0 (j := 2) (by omega)
    have ht_init := execs_touchedBelow (listLoopInit_instrsTouchedBelow K (dst + 1) (dst + 2) (B := B0) (c := gL c₀)
      (by rw [hm_l.1]; simp only [B0]; omega) (by rw [hm_l.1]; simp only [B0]; omega)
      (by have := hr_l_repr.2.2.1; have := hm_l.2.2.1; simp only [B0, Td]; omega))
    obtain ⟨hres_i, hpc_i⟩ := runInOrHalt_straight_step P (listLoopInit K (dst + 1) (dst + 2)) hinit (listLoopInit_isSimpleAll _ _ _)
      ⟨by omega, by simp only [o_end, listLoopInit_length]; omega⟩ hl_pc hcont_l
    set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀)
    have hc_i_pc : c_i.pc = o + ll + 15 := by simp only [listLoopInit_length] at hpc_i; omega
    have hres_i' := runInOrHalt_branch_step P (by simp only [InR, o_end]; omega) (by rw [hc_i_pc]; exact hbr0) hres_i
    cases hLk : (l.eval ρ).take K with
    | nil =>
      have hcnd0 : condHolds c_i (.eq r2 r3) = true := by simp [c_i, condHolds, hr2_i, hr3_i, hLk]
      simp only [hcnd0, ↓reduceIte] at hres_i'
      set c_nf0 := goto c_i o_nf
      have ht_nf := Basic.TouchedBelow.goto_left.1 (execs_touchedBelow (nfCore_instrsTouchedBelow dst (B := B0) (c := c_nf0)
        (by change c_i.data.regs regFp + (dst + 2) < B0; rw [hm_i.1]; simp only [B0]; omega)
        (by change c_i.data.regs regHp + 3 < B0; have := hm_i.2.2.1; simp only [B0, Td]; omega)))
      obtain ⟨hres_nf, hpc_nf⟩ := runInOrHalt_straight_step P (nfCore dst) hnf (nfCore_isSimpleAll _)
        ⟨by simp only [o_nf]; omega, by simp only [o_nf, o_end, nfCore_length]; omega⟩ rfl hres_i'
      have hres_eq := runInOrHalt_jump_out P (by simp only [InR, o_nf, o_end, nfCore_length] at hpc_nf ⊢; omega)
        (by rw [show (execs (nfCore dst) c_nf0).pc = o + ll + 64 + lp by simp only [o_nf, nfCore_length] at hpc_nf; omega]; exact hjnf)
        (by simp only [InR, o_end]; omega) hres_nf
      subst hres_eq; exact Basic.TouchedBelow.goto_right.2 ((ht_l.trans ht_init).trans ht_nf)
    | cons y xs =>
      have hcnd0 : condHolds c_i (.eq r2 r3) = false := by simp [c_i, condHolds, hr2_i, hr3_i, hLk]
      simp only [hcnd0, Bool.false_eq_true, ↓reduceIte, hc_i_pc] at hres_i'
      rw [show o + ll + 15 + 1 = o + ll + 16 by omega] at hres_i'
      set c_cp0 := goto c_i (o + ll + 16)
      have hr4_i : c_i.data.regs r4 = c_i.data.regs regFp + (dst + 2) := by
        rw [show c_i = execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀) from rfl, hfp_i]; exact listLoopInit_r4 K (dst + 1) (dst + 2) (gL c₀)
      have := framePre_win_lt_hp hPre0 (j := 4) (by omega)
      have ht_cp := Basic.TouchedBelow.goto_left.1 (execs_touchedBelow (cfmCopyInit_instrsTouchedBelow (dst := dst) (B := B0) (c := c_cp0)
        hr4_i (by change c_i.data.regs regFp + (dst + 4) < B0; rw [hm_i.1]; simp only [B0]; omega)))
      obtain ⟨hres_cp, _⟩ := runInOrHalt_straight_step P cfmCopyInit hcopy cfmCopyInit_isSimpleAll
        ⟨by omega, by simp only [o_end, cfmCopyInit_length]; omega⟩ rfl hres_i'
      obtain ⟨hc_loop_pc, hInv0⟩ := hCfmOf.2 c₀ y xs hpc₀ hPre0 hfit0 hLk
      rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := o_loop) (b := o_end) Td_run ⟨by simp only [o_loop]; omega, le_rfl⟩ _] at hres_cp
      obtain ⟨r_s, hr_s, hcont_s⟩ := (mem_supportWhere_obind P).1 hres_cp
      obtain ⟨hex_s, ht_s⟩ := cfmSearch_all P hroom (le_refl B0) hPre0 hsc hP (fun u => (hP' u).2) hite hbrF hdec
        hbrB hnf hjnf hM hft xs [] y (tL ρ) (execs cfmCopyInit c_cp0) r_s hc_loop_pc hInv0 hr_s
      cases r_s with
      | inr oc =>
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont_s
        cases hcont_s; exact ((ht_l.trans ht_init).trans ht_cp).trans ht_s
      | inl c_end =>
        dsimp only at hcont_s ht_s
        rw [runInOrHalt_out w M p o o_end Td_run c_end (by simp only [InR, hex_s c_end rfl]; omega)] at hcont_s
        simp only [Form1.RestrictSupport.supportWhere_pure, Set.mem_singleton_iff, Option.some.injEq] at hcont_s
        cases hcont_s; exact ((ht_l.trans ht_init).trans ht_cp).trans ht_s

/-- **`consumeFirstM` generator (`GenOKCHT P`)**, mirroring `CompConsumeFirst.genC_consumeFirstM`. -/
theorem genCHT_consumeFirstM {B : Nat} {Γ : List (Ty S)} {t : Ty S} (K : Nat)
    (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm : Gen} {ll rl lp rp lm rm : Nat} {Xl : Env Γ → Nat}
    {Xp Xm : Env (t :: Γ) → Nat}
    (hL : GenOKT w M enc B gl ll rl Xl l)
    (hP : GenOKCHT P w M enc A B gp lp rp Xp p)
    (hM : GenOKT w M enc B gm lm rm Xm mk)
    (hB35 : 35 ≤ B) :
    GenOKCHT P w M enc A B (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL; obtain ⟨hlP, tp, hbP, okP⟩ := hP; obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun offs dst o => by simp [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM]; omega,
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) ((l.eval ρ).take K),
    fun ρ => by
      have := hbL ρ
      have h2 := cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B p.cost mk.cost hB35 (expr_cost_pos mk)
        (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
      have : B * (Comp.consumeFirstM K l p mk).cost = B * l.cost + K * (B * (p.cost + mk.cost + 1)) + B := by simp only [Comp.cost]; ring
      dsimp only [Ty.denote] at h2 ⊢; omega,
    fun prog offs dst room o hr hblk => ?_⟩
  simp only [consumeFirstMReq] at hr; simp only [codeConsumeFirstM] at hblk
  simpa only [consumeFirstMLen] using CompOKGHT_consumeFirstM P K l p mk offs dst room o ll lp lm tL tp tm (by omega)
    (okL prog offs (dst + 1) (room - 1) o (by omega) hblk.left.left.left.left.left.left.left.left.left.left.left.left.left)
    (blockAt_cast (o + ll) hblk.left.left.left.left.left.left.left.left.left.left.left.left.right (by rw [hlL]))
    (BlockAt.singleton (blockAt_cast (o + ll + 15) hblk.left.left.left.left.left.left.left.left.left.left.left.right (by blen [hlL, listLoopInit_length])))
    (blockAt_cast (o + ll + 16) hblk.left.left.left.left.left.left.left.left.left.left.right (by blen [hlL, listLoopInit_length]))
    (blockAt_cast (o + ll + 23) hblk.left.left.left.left.left.left.left.left.left.right (by blen [hlL, listLoopInit_length, cfmCopyInit_length]))
    (okP prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by omega)
      (blockAt_cast (o + ll + 34) hblk.left.left.left.left.left.left.left.left.right (by blen [hlL, listLoopInit_length, cfmCopyInit_length, stepCursor_length])))
    (blockAt_cast (o + ll + 34 + lp) hblk.left.left.left.left.left.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length]))
    (BlockAt.singleton (blockAt_cast (o + ll + 38 + lp) hblk.left.left.left.left.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length])))
    (blockAt_cast (o + ll + 39 + lp) hblk.left.left.left.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length]))
    (BlockAt.singleton (blockAt_cast (o + ll + 46 + lp) hblk.left.left.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length])))
    (blockAt_cast (o + ll + 47 + lp) hblk.left.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length]))
    (BlockAt.singleton (blockAt_cast (o + ll + 64 + lp) hblk.left.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length])))
    (okM prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 65 + lp) (by omega)
      (blockAt_cast (o + ll + 65 + lp) hblk.left.right (by blen [hlL, hlP, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length])))
    (blockAt_cast (o + ll + 65 + lp + lm) hblk.right (by blen [hlL, hlP, hlM, listLoopInit_length, cfmCopyInit_length, stepCursor_length, iteHead_length, cntDec_length, nfCore_length]))

end ConsumeFirstM

/-! ## 8. Halt-aware `CompMapCfmOKHT` and parameterized `ExtOKCHaltOn` assembly -/

section Assemble

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Halt-aware `CompMapCfmOK` (`ExtAssembleC.CompMapCfmOK` + `CompHaltTouchedWhere P`). -/
structure CompMapCfmOKHT (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (mc : CompMapCfmCode) : Prop where
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gf lf rf Xf f →
    GenOKCHT P w M enc A B (mc.mapM K gl ll gf lf) (mc.mapMLen K ll lf) (mc.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
    GenOKT w M enc B gm lm rm Xm mk →
    GenOKCHT P w M enc A B (mc.consumeFirstM K gl ll gp lp gm lm) (mc.consumeFirstMLen K ll lp lm)
      (mc.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)

/-- Concrete `CompMapCfmOKHT P` for `ExtAssembleC.concreteCompMapCfmCode` at `35 ≤ B`. -/
theorem concreteCompMapCfmCode_okHT (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hB35 : 35 ≤ B) :
    CompMapCfmOKHT (O := O) P w M enc A B concreteCompMapCfmCode where
  mapM_ok K l f _ _ _ _ _ _ _ _ hL hF := genCHT_mapM P K l f hL hF hB35
  consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ hL hP hM := genCHT_consumeFirstM P K l p mk hL hP hM hB35

/-- Assemble `ExtOKCHaltOn P U` for `asmExtCodeC sc qc mc` at `26 ≤ B`. -/
theorem asmExtOKCHaltOn_of_findAny
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (U : I.Tag → Prop)
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hB : 26 ≤ B)
    (hsc : SampCodeOKHT (O := O) P (w := w) (M := M) (enc := enc) (A := A) B sc)
    (hqc : QueryCodeOKOnHT (O := O) P w M enc A B U qc)
    (hmc : CompMapCfmOKHT (O := O) P w M enc A B mc)
    (hfind : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
      (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
      GenOKCHT P w M enc A B ((asmExtCodeC (O := O) sc qc mc).findM K gl ll gp lp)
        ((asmExtCodeC (O := O) sc qc mc).findMLen K ll lp)
        ((asmExtCodeC (O := O) sc qc mc).findMReq K rl rp)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.findM K l p))
    (hany : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
      (p : Comp O I (t :: Γ) .bool) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gp : Gen)
      (lp rp : Nat) (Xp : Env (t :: Γ) → Nat),
      GenOKT w M enc B gl ll rl Xl l → GenOKCHT P w M enc A B gp lp rp Xp p →
      GenOKCHT P w M enc A B ((asmExtCodeC (O := O) sc qc mc).anyM K gl ll gp lp)
        ((asmExtCodeC (O := O) sc qc mc).anyMLen K ll lp)
        ((asmExtCodeC (O := O) sc qc mc).anyMReq K rl rp)
        (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ))) (Comp.anyM K l p)) :
    ExtOKCHaltOn P U w M enc A B E (asmExtCodeC sc qc mc) where
  ite_ok b c d _ _ _ _ _ _ _ _ _ _ _ _ hb ihc ihd := genCHT_ite P b c d hb ihc ihd (by omega)
  caseOpt_ok e n s _ _ _ _ _ _ _ _ _ _ _ _ he ihn ihs := genCHT_caseOpt P e n s he ihn ihs (by omega)
  caseSum_ok e l r _ _ _ _ _ _ _ _ _ _ _ _ he ihl ihr := genCHT_caseSum P e l r he ihl ihr (by omega)
  sample_ok s e _ _ _ _ he := genCHT_sample P s e hsc he
  query_ok g e _ _ _ _ hg he := genCHT_query_on P g e hqc hg he
  iter_ok n e body _ _ _ _ _ _ _ _ Y he ihb hY := genCHT_iter P n e body Y he ihb hY (by omega)
  findM_ok := hfind
  anyM_ok := hany
  mapM_ok := hmc.mapM_ok
  consumeFirstM_ok := hmc.consumeFirstM_ok
  foldM_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ Y hl hz ihf hY := genCHT_foldM P K l z f Y hl hz ihf hY hB

end Assemble

end Computational.Proofs.WordRAM.Compile.Touched.CompLoops
