/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.CasTreiberStackAtoms
import CaseStudies.MiniThreadRT.Generated.CasTreiberStackPlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackGhost
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackOps
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackWorkers
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMainLoops
import CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStackMain
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Core.Process.FastElfCore
import Iris.BI.DerivedLaws
import Iris.BI.Instances

/-!
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `cas_treiber_stack`

Closes `CaseStudies.MiniThreadRT.CasTreiberStackPanicFreeStmt` for the compiled static AArch64
`ET_EXEC` binary `cas_treiber_stack_c.elf` under unmodified `Program.pureMem` (`MtStep` +
`Syscall.standard`, zero external hooks) with `oom := fun _ _ => False`.

All program-level proofs (`treiber_push_spec`, `treiber_pop_spec`, `push_worker_spec`,
`pop_worker_spec`, `c_main_spec`) are proved parametrically over an abstract
`rt : MiniThreadRTIface Extra casTreiberAddrs`. This top-level linking module instantiates
`CasTreiberExtra` over `MtStdExtra`, sets `rt := miniThreadRTImpl casTreiberAddrs`, discharges
`rt.RuntimeCode` via `runtimeCode_of_atoms` + `mtRuntimeCodeFromAtoms_eq`, carves the 10 runtime
code atoms + 5 program code atoms + 11 `.bss` atoms + 96B main stack, and applies
`mt_elf_partial_adequacy_loadState`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack

open Arm64 Arm64.Process
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr
  fragSigAltStack fragSigMask fragFsEntries)
open AtomSep.ObjLink
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.CasTreiberStack
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Ghost Camera Extension, ELF Header, Sorted Slices, & Carve Intervals -/

private abbrev CasTreiberExtra : Nat → Iris.GFunctor :=
  consExtra (OneShotUR (List (BitVec 32))) (consExtra (OneShotUR Unit) MtStdExtra)

private abbrev pl : LinkPlacement := casTreiberStackPl

private def casTreiberStackFastDesc : FastElfCore.FastElfDesc :=
  { entry     := 0x1010218#64
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 4096
          padLen     := 0
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 4096
          padLen     := 0
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x41000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x41000
          nonAnonLen := 0 } ]
    brkStart  := 0x1061000#64 }

private theorem casTreiberStack_parse_ok :
    ∃ img, ElfImage.parse casTreiberStackBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := casTreiberStackBytes) (desc := casTreiberStackFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable def casTreiberStackAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0,     casTreiberStackHdrBytes)
  , (0x1dc, casTreiberStackMtReadStdinLimitSlice)
  , (0x218, casTreiberStackStartSlice)
  , (0x228, casTreiberStackMtAtomicU64InitSlice)
  , (0x230, casTreiberStackMtAtomicU64LoadSlice)
  , (0x238, casTreiberStackMtAtomicU64CasSlice)
  , (0x24c, casTreiberStackMtWgInitSlice)
  , (0x254, casTreiberStackMtWgAddSlice)
  , (0x25c, casTreiberStackMtWgDoneSlice)
  , (0x280, casTreiberStackMtWgWaitSlice)
  , (0x2ac, casTreiberStackMtSpawnSlice)
  , (0x2f4, casTreiberStackTreiberPushSlice)
  , (0x348, casTreiberStackTreiberPopSlice)
  , (0x3b4, casTreiberStackPushWorkerSlice)
  , (0x3f8, casTreiberStackPopWorkerSlice)
  , (0x494, casTreiberStackCMainSlice) ]

private theorem casTreiberStack_allSlices_ok :
    FastElfCore.checkSortedSubslices casTreiberStackBytes casTreiberStackAllSlices = true := by
  exact_refl_true

private theorem casTreiberStack_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ casTreiberStackAllSlices) (hlen : sl.length = len) :
    sl = (casTreiberStackBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound casTreiberStack_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem hdr_eq : casTreiberStackHdrBytes = casTreiberStackBytes.take (64 + 56 * 5) := by
  simpa using casTreiberStack_slice_eq (off := 0) (sl := casTreiberStackHdrBytes) (len := 344)
    (by simp [casTreiberStackAllSlices]) (by decide)

private theorem real_of_check {atom : CodeAtom} {fileOff : Nat} {sl : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom casTreiberStackHdrBytes fileOff atom pl sl = true) :
    codeAtomRealizesSlice atom pl sl = true := by
  unfold checkPhdrSliceCodeAtom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem treiberPush_words_eq :
    bytesToWords32 casTreiberStackTreiberPushSlice = treiberPushWords := by
  have h : (bytesToWords32 casTreiberStackTreiberPushSlice == treiberPushWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem treiberPop_words_eq :
    bytesToWords32 casTreiberStackTreiberPopSlice = treiberPopWords := by
  have h : (bytesToWords32 casTreiberStackTreiberPopSlice == treiberPopWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem pushWorker_words_eq :
    bytesToWords32 casTreiberStackPushWorkerSlice = pushWorkerWords := by
  have h : (bytesToWords32 casTreiberStackPushWorkerSlice == pushWorkerWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem popWorker_words_eq :
    bytesToWords32 casTreiberStackPopWorkerSlice = popWorkerWords := by
  have h : (bytesToWords32 casTreiberStackPopWorkerSlice == popWorkerWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem cMain_words_eq :
    bytesToWords32 casTreiberStackCMainSlice = cMainWords := by
  have h : (bytesToWords32 casTreiberStackCMainSlice == cMainWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private def casTreiberStackCarveIntervals : List (BitVec 64 × Nat) :=
  [ (0x10101dc#64, mt_read_stdin_limitAtom.bytes.length)
  , (0x1010218#64, startAtom.bytes.length)
  , (0x1010228#64, mt_atomic_u64_initAtom.bytes.length)
  , (0x1010230#64, mt_atomic_u64_loadAtom.bytes.length)
  , (0x1010238#64, mt_atomic_u64_casAtom.bytes.length)
  , (0x101024c#64, mt_wg_initAtom.bytes.length)
  , (0x1010254#64, mt_wg_addAtom.bytes.length)
  , (0x101025c#64, mt_wg_doneAtom.bytes.length)
  , (0x1010280#64, mt_wg_waitAtom.bytes.length)
  , (0x10102ac#64, mt_spawnAtom.bytes.length)
  , (0x10102f4#64, treiber_pushAtom.bytes.length)
  , (0x1010348#64, treiber_popAtom.bytes.length)
  , (0x10103b4#64, push_workerAtom.bytes.length)
  , (0x10103f8#64, pop_workerAtom.bytes.length)
  , (0x1010494#64, c_mainAtom.bytes.length)
  , (0x10206b0#64, g_headAtom.size)
  , (0x10206b8#64, g_nodesAtom.size)
  , (0x10406b8#64, g_wg_pushAtom.size)
  , (0x10406c0#64, g_pop_cntAtom.size)
  , (0x10406e0#64, g_pop_sumAtom.size)
  , (0x1040700#64, g_pop_xorAtom.size)
  , (0x1040720#64, g_wg_popAtom.size)
  , (0x1040724#64, g_dataAtom.size)
  , (0x1050728#64, g_argsAtom.size)
  , (0x1050790#64, g_push_stacksAtom.size)
  , (0x1058790#64, g_pop_stacksAtom.size) ]

private theorem casTreiberStackCarveIntervals_disj :
    AtomSep.ObjLink.rangesDisjointIn casTreiberStackCarveIntervals STACK_BASE_MIN = true := by
  decide

/-! ## 2. Sealed Runtime Code Provisioning (`miniThreadRTImpl casTreiberAddrs`) -/

private theorem casTreiberStack_runtimeCode_of_slots :
    iprop(mtCpuLse (Extra := CasTreiberExtra) ∗
          mtStartSlot (Extra := CasTreiberExtra) 0x1010218#64 0x1010494#64 ∗
          mtOptCode (some 0x10101dc#64) MtImplWords.readStdinLimit ∗
          mtOptCode (some 0x10102ac#64) MtImplWords.spawn ∗
          mtOptCode (some 0x1010228#64) MtImplWords.atomicU64Init ∗
          mtOptCode (some 0x1010230#64) MtImplWords.atomicU64Load ∗
          mtOptCode (some 0x1010238#64) MtImplWords.atomicU64Cas ∗
          mtOptCode (some 0x101024c#64) MtImplWords.wgInit ∗
          mtOptCode (some 0x1010254#64) MtImplWords.wgAdd ∗
          mtOptCode (some 0x101025c#64) MtImplWords.wgDone ∗
          mtOptCode (some 0x1010280#64) MtImplWords.wgWait) ⊢
      (miniThreadRTImpl (Extra := CasTreiberExtra) casTreiberAddrs).RuntimeCode := by
  refine Entails.trans ?_ (runtimeCode_of_atoms (Extra := CasTreiberExtra) casTreiberAddrs)
  rw [mtRuntimeCodeFromAtoms_eq]
  simp only [startPc, cMainPc, mtReadStdinPc, mtSpawnPc,
    mtAtomicU64InitPc, mtAtomicU64LoadPc, mtAtomicU64CasPc,
    mtWgInitPc, mtWgAddPc, mtWgDonePc, mtWgWaitPc,
    mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
    mtOptChanSendSlot_none, mtOptChanRecvSlot_none, mtOptChanCloseSlot_none,
    mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none]
  mt_start as ⟨#hLse, ⟨#hStart, ⟨#hStdin, ⟨#hSpw, ⟨#hAi, ⟨#hAl, ⟨#hAc, ⟨#hWi, ⟨#hWa, ⟨#hWd, #hWw⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_splitl []; · mt_exact hLse
  mt_frame
  repeat (first | mt_splitl [] | mt_frame)

/-! ## 3. Top-Level Whole-Binary Multi-Threaded Panic-Freedom Theorem -/

/-- Whole-binary multi-threaded panic-freedom for `cas_treiber_stack_c.elf`. -/
public theorem casTreiberStack_panicFree : CaseStudies.MiniThreadRT.CasTreiberStackPanicFreeStmt := by
  unfold CaseStudies.MiniThreadRT.CasTreiberStackPanicFreeStmt CaseStudies.MiniThreadRT.MtPanicFreeStmt
  obtain ⟨img, hparse, hentry, hbrk⟩ := casTreiberStack_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := CasTreiberExtra) MtCpuPre .gib64 hparse hbrk ?_
  intro cpu inputs s0 hcpu hvalid _hauxv hload
  have hstop_eq : ∀ (P : MtState → TermOutcome → List Arm64.Effect → Prop),
      (∀ ms term tr, P ms term tr = MtPanicFreeExitPhi ms term tr) →
      termStop P = termStop MtPanicFreeExitPhi := fun P h => by
    apply congrArg termStop; funext ms term tr; exact h ms term tr
  rw [hentry, hstop_eq _ (fun _ term _ => by
    cases term with
    | exited out => unfold MtPanicFreePost MtPanicFreeExitPhi; exact _root_.and_true _
    | oom _ => rfl)]
  obtain ⟨_, _, _, hsp_al, hsp_room, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  have hsp16 : s0.sp.toNat % 16 = 0 := hsp_al
  have hroom96 : 96 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    omega
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_modintro
  -- Unpack initial machine state (retaining stdin)
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := CasTreiberExtra)
    .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split memory pool at STACK_BASE_MIN
  mt_apply (entails_cut
    (A := ownMtFrag (Extra := CasTreiberExtra) (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true))))
    (B := iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))) ∗
                ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))))))
    (by rw [mtMemPool_split_at_bound]))
  mt_splitl [hPool]; · mt_exact hPool
  mt_intro ⟨hLoPool, hHiPool⟩
  -- Carve 96B main stack from upper pool
  mt_apply (entails_cut (loadState_mainStack_ptsToBytes (Extra := CasTreiberExtra) hvalid hbrk hload 96 hroom96))
  mt_splitl [hHiPool]; · mt_exact hHiPool
  mt_intro hMainStk
  -- Carve all 26 code & `.bss` slices from lower pool in one shot
  mt_apply (entails_cut (mtMemPool_carve_below (Extra := CasTreiberExtra) (m := s0.mem)
    (ivs := casTreiberStackCarveIntervals) (bound := STACK_BASE_MIN)
    (by decide) casTreiberStackCarveIntervals_disj))
  mt_splitl [hLoPool]; · mt_exact hLoPool
  dsimp only [casTreiberStackCarveIntervals, sepBigMt, List.map]
  mt_intro ⟨hP_stdin, ⟨hP_start, ⟨hP_ai, ⟨hP_al, ⟨hP_ac, ⟨hP_wi, ⟨hP_wa, ⟨hP_wd, ⟨hP_ww, ⟨hP_spw,
    ⟨hP_push, ⟨hP_pop, ⟨hP_pw, ⟨hP_qw, ⟨hP_cm,
    ⟨hP_head, ⟨hP_nodes, ⟨hP_wgPush, ⟨hP_popCnt, ⟨hP_popSum, ⟨hP_popXor, ⟨hP_wgPop,
      ⟨hP_data, ⟨hP_args, ⟨hP_pushStks, ⟨hP_popStks, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Slice equalities from single-pass `checkSortedSubslices`
  have hs_stdin : casTreiberStackMtReadStdinLimitSlice =
      (casTreiberStackBytes.drop 0x1dc).take mt_read_stdin_limitAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_start : casTreiberStackStartSlice =
      (casTreiberStackBytes.drop 0x218).take startAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_ai : casTreiberStackMtAtomicU64InitSlice =
      (casTreiberStackBytes.drop 0x228).take mt_atomic_u64_initAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_al : casTreiberStackMtAtomicU64LoadSlice =
      (casTreiberStackBytes.drop 0x230).take mt_atomic_u64_loadAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_ac : casTreiberStackMtAtomicU64CasSlice =
      (casTreiberStackBytes.drop 0x238).take mt_atomic_u64_casAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_wi : casTreiberStackMtWgInitSlice =
      (casTreiberStackBytes.drop 0x24c).take mt_wg_initAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_wa : casTreiberStackMtWgAddSlice =
      (casTreiberStackBytes.drop 0x254).take mt_wg_addAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_wd : casTreiberStackMtWgDoneSlice =
      (casTreiberStackBytes.drop 0x25c).take mt_wg_doneAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_ww : casTreiberStackMtWgWaitSlice =
      (casTreiberStackBytes.drop 0x280).take mt_wg_waitAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_spw : casTreiberStackMtSpawnSlice =
      (casTreiberStackBytes.drop 0x2ac).take mt_spawnAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_push : casTreiberStackTreiberPushSlice =
      (casTreiberStackBytes.drop 0x2f4).take treiber_pushAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_pop : casTreiberStackTreiberPopSlice =
      (casTreiberStackBytes.drop 0x348).take treiber_popAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_pw : casTreiberStackPushWorkerSlice =
      (casTreiberStackBytes.drop 0x3b4).take push_workerAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_qw : casTreiberStackPopWorkerSlice =
      (casTreiberStackBytes.drop 0x3f8).take pop_workerAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have hs_cm : casTreiberStackCMainSlice =
      (casTreiberStackBytes.drop 0x494).take c_mainAtom.bytes.length :=
    casTreiberStack_slice_eq (by simp [casTreiberStackAllSlices]) (by decide)
  have ofEq : ∀ {A B : MtIPropFor CasTreiberExtra}, A = B → (A ⊢ B) := fun h => h ▸ .rfl
  -- Convert runtime code pool slices into `Impl.lean` slots
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_stdin casTreiberStack_mt_read_stdin_limit_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.readStdinLimit)
      (real_of_check casTreiberStack_mt_read_stdin_limit_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_stdin]; · mt_exact hP_stdin
  mt_intro #hS_stdin
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_start casTreiberStack_start_slice_ok)).trans
    (sep_elim_left.trans (mtStartSlot_of_codeAtom (sym := "c_main")
      (real_of_check casTreiberStack_start_slice_ok) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl))))
  mt_splitl [hP_start]; · mt_exact hP_start
  mt_intro #hS_start
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ai casTreiberStack_mt_atomic_u64_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.atomicU64Init)
      (real_of_check casTreiberStack_mt_atomic_u64_init_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ai]; · mt_exact hP_ai
  mt_intro #hS_ai
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_al casTreiberStack_mt_atomic_u64_load_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.atomicU64Load)
      (real_of_check casTreiberStack_mt_atomic_u64_load_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_al]; · mt_exact hP_al
  mt_intro #hS_al
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ac casTreiberStack_mt_atomic_u64_cas_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.atomicU64Cas)
      (real_of_check casTreiberStack_mt_atomic_u64_cas_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ac]; · mt_exact hP_ac
  mt_intro #hS_ac
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wi casTreiberStack_mt_wg_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgInit)
      (real_of_check casTreiberStack_mt_wg_init_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wi]; · mt_exact hP_wi
  mt_intro #hS_wi
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wa casTreiberStack_mt_wg_add_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgAdd)
      (real_of_check casTreiberStack_mt_wg_add_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wa]; · mt_exact hP_wa
  mt_intro #hS_wa
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wd casTreiberStack_mt_wg_done_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgDone)
      (real_of_check casTreiberStack_mt_wg_done_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wd]; · mt_exact hP_wd
  mt_intro #hS_wd
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ww casTreiberStack_mt_wg_wait_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgWait)
      (real_of_check casTreiberStack_mt_wg_wait_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ww]; · mt_exact hP_ww
  mt_intro #hS_ww
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_spw casTreiberStack_mt_spawn_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.spawn)
      (real_of_check casTreiberStack_mt_spawn_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_spw]; · mt_exact hP_spw
  mt_intro #hS_spw
  -- Assemble sealed `(miniThreadRTImpl casTreiberAddrs).RuntimeCode`
  mt_apply (entails_cut casTreiberStack_runtimeCode_of_slots)
  mt_splitl []
  · mt_splitl []
    · mt_apply (mtCpuLse_of_profile (Extra := CasTreiberExtra) hcpu.2); mt_exact hCpu
    mt_frame
  mt_intro #hRT
  -- Convert program-local code slices to `codeWords`
  have hPushToWords : ownMtFrag (Extra := CasTreiberExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x10102f4#64 treiber_pushAtom.bytes.length))) ⊢
      codeWords treiberPushPc treiberPushWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := CasTreiberExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_push casTreiberStack_treiber_push_slice_ok
    have ha : pl.atomAddr treiber_pushAtom.id = treiberPushPc := by decide
    rw [ha, treiberPush_words_eq] at h; exact h
  mt_apply (entails_cut hPushToWords); mt_splitl [hP_push]; · mt_exact hP_push
  mt_intro #hPushC
  have hPopToWords : ownMtFrag (Extra := CasTreiberExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x1010348#64 treiber_popAtom.bytes.length))) ⊢
      codeWords treiberPopPc treiberPopWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := CasTreiberExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_pop casTreiberStack_treiber_pop_slice_ok
    have ha : pl.atomAddr treiber_popAtom.id = treiberPopPc := by decide
    rw [ha, treiberPop_words_eq] at h; exact h
  mt_apply (entails_cut hPopToWords); mt_splitl [hP_pop]; · mt_exact hP_pop
  mt_intro #hPopC
  have hPushWToWords : ownMtFrag (Extra := CasTreiberExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x10103b4#64 push_workerAtom.bytes.length))) ⊢
      codeWords pushWorkerPc pushWorkerWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := CasTreiberExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_pw casTreiberStack_push_worker_slice_ok
    have ha : pl.atomAddr push_workerAtom.id = pushWorkerPc := by decide
    rw [ha, pushWorker_words_eq] at h; exact h
  mt_apply (entails_cut hPushWToWords); mt_splitl [hP_pw]; · mt_exact hP_pw
  mt_intro #hPushW
  have hPopWToWords : ownMtFrag (Extra := CasTreiberExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x10103f8#64 pop_workerAtom.bytes.length))) ⊢
      codeWords popWorkerPc popWorkerWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := CasTreiberExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_qw casTreiberStack_pop_worker_slice_ok
    have ha : pl.atomAddr pop_workerAtom.id = popWorkerPc := by decide
    rw [ha, popWorker_words_eq] at h; exact h
  mt_apply (entails_cut hPopWToWords); mt_splitl [hP_qw]; · mt_exact hP_qw
  mt_intro #hPopW
  have hCmToWords : ownMtFrag (Extra := CasTreiberExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x1010494#64 c_mainAtom.bytes.length))) ⊢
      codeWords cMainPc cMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := CasTreiberExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_cm casTreiberStack_c_main_slice_ok
    have ha : pl.atomAddr c_mainAtom.id = cMainPc := by decide
    rw [ha, cMain_words_eq] at h; exact h
  mt_apply (entails_cut hCmToWords); mt_splitl [hP_cm]; · mt_exact hP_cm
  mt_intro #hMC
  -- Convert all 11 `.bss` slices to zero-initialized `ptsToBytes`
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_head_bss_ok)))
  mt_splitl [hP_head]; · mt_exact hP_head
  mt_intro hGHead
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_nodes_bss_ok)))
  mt_splitl [hP_nodes]; · mt_exact hP_nodes
  mt_intro hGNodes
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_wg_push_bss_ok)))
  mt_splitl [hP_wgPush]; · mt_exact hP_wgPush
  mt_intro hGWgPush
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_pop_cnt_bss_ok)))
  mt_splitl [hP_popCnt]; · mt_exact hP_popCnt
  mt_intro hGPopCnt
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_pop_sum_bss_ok)))
  mt_splitl [hP_popSum]; · mt_exact hP_popSum
  mt_intro hGPopSum
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_pop_xor_bss_ok)))
  mt_splitl [hP_popXor]; · mt_exact hP_popXor
  mt_intro hGPopXor
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_wg_pop_bss_ok)))
  mt_splitl [hP_wgPop]; · mt_exact hP_wgPop
  mt_intro hGWgPop
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_data_bss_ok)))
  mt_splitl [hP_data]; · mt_exact hP_data
  mt_intro hGData
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_args_bss_ok)))
  mt_splitl [hP_args]; · mt_exact hP_args
  mt_intro hGArgs
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_push_stacks_bss_ok)))
  mt_splitl [hP_pushStks]; · mt_exact hP_pushStks
  mt_intro hGPushStks
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq casTreiberStack_g_pop_stacks_bss_ok)))
  mt_splitl [hP_popStks]; · mt_exact hP_popStks
  mt_intro hGPopStks
  -- Run `_start` -> `c_main` -> `SYS_exit_group(0)` using sealed `rt := miniThreadRTImpl casTreiberAddrs`
  let rt := miniThreadRTImpl (Extra := CasTreiberExtra) casTreiberAddrs
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_frame
  mt_intro hRegs hExitTail
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi) (stdinBs := inputs.stdin)
    (stkBs := List.replicate 96 0#8)
    (bsHead := List.replicate g_headAtom.size 0#8)
    (bsNodes := List.replicate g_nodesAtom.size 0#8)
    (bsWgPush := List.replicate g_wg_pushAtom.size 0#8)
    (bsPopCnt := List.replicate g_pop_cntAtom.size 0#8)
    (bsPopSum := List.replicate g_pop_sumAtom.size 0#8)
    (bsPopXor := List.replicate g_pop_xorAtom.size 0#8)
    (bsWgPop := List.replicate g_wg_popAtom.size 0#8)
    (bsData := List.replicate g_dataAtom.size 0#8)
    (bsArgs := List.replicate g_argsAtom.size 0#8)
    (bsPushStks := List.replicate g_push_stacksAtom.size 0#8)
    (bsPopStks := List.replicate g_pop_stacksAtom.size 0#8)
    (sp0 := s0.sp) (retPc := startPc + 4#64)
    (dqTp := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (rb := { elfInitMachineRegs s0.sp with x30 := startPc + 4#64 }) (r := none)
    hsp16 List.length_replicate rfl rfl
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate
    List.length_replicate List.length_replicate List.length_replicate)
  mt_frame
  mt_intro %rbEnd hREnd
  mt_specialize hExitTail with %rbEnd %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hREnd hOut hErr hFs
  mt_exact hExitTail

end CaseStudies.MiniThreadRT.Proofs.Programs.CasTreiberStack
