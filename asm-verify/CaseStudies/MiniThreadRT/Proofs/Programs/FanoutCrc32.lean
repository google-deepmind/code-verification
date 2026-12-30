/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.FanoutCrc32Atoms
import CaseStudies.MiniThreadRT.Generated.FanoutCrc32Placement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Worker
import CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32Main
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Core.Process.FastElfCore
import Iris.BI.DerivedLaws
import Iris.BI.Instances

/-!
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `fanout_crc32`

Closes `CaseStudies.MiniThreadRT.FanoutCrc32PanicFreeStmt` for the compiled static AArch64
`ET_EXEC` binary `fanout_crc32_c.elf` under unmodified `Program.pureMem` (`MtStep` +
`Syscall.standard`, zero external hooks) with `oom := fun _ _ => False`.

All program-level proofs (`worker_fn_spec` in `FanoutCrc32Worker.lean`, `c_main_spec` in
`FanoutCrc32Main.lean`) are proved parametrically over an abstract
`rt : MiniThreadRTIface FanoutExtra fanoutAddrs`. This top-level linking module instantiates
`rt := miniThreadRTImpl fanoutAddrs`, discharges `rt.RuntimeCode` via `runtimeCode_of_atoms` +
`mtRuntimeCodeFromAtoms_eq` + the `mt*Slot_of_codeAtom` bridges from `Proofs.Runtime.Impl`, and
applies `mt_elf_partial_adequacy_loadState`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32

open Arm64 Arm64.Process
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr
  fragSigAltStack fragSigMask fragFsEntries)
open AtomSep.ObjLink
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.FanoutCrc32
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. ELF Header, Sorted Slices, & Static Carve Intervals -/

private abbrev pl : LinkPlacement := fanoutCrc32Pl

private def fanoutCrc32FastDesc : FastElfCore.FastElfDesc :=
  { entry     := 0x1010258#64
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
          regionSize := 0x1a000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x1a000
          nonAnonLen := 0 } ]
    brkStart  := 0x103a000#64 }

private theorem fanoutCrc32_parse_ok :
    ∃ img, ElfImage.parse fanoutCrc32Bytes = .ok img ∧
      img.entry = 0x1010258#64 ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := fanoutCrc32Bytes) (desc := fanoutCrc32FastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable def fanoutCrc32AllSlices : List (Nat × List (BitVec 8)) :=
  [ (0,     fanoutCrc32HdrBytes)
  , (0x21c, fanoutCrc32MtReadStdinLimitSlice)
  , (0x258, fanoutCrc32StartSlice)
  , (0x268, fanoutCrc32MtCrc32UpdateSlice)
  , (0x2b0, fanoutCrc32MtMutexLockSlice)
  , (0x2c0, fanoutCrc32MtMutexUnlockSlice)
  , (0x2c8, fanoutCrc32MtWgInitSlice)
  , (0x2d0, fanoutCrc32MtWgAddSlice)
  , (0x2d8, fanoutCrc32MtWgDoneSlice)
  , (0x2fc, fanoutCrc32MtWgWaitSlice)
  , (0x328, fanoutCrc32MtChanInitSlice)
  , (0x33c, fanoutCrc32MtChanSendSlice)
  , (0x410, fanoutCrc32MtChanRecvSlice)
  , (0x4e8, fanoutCrc32MtChanCloseSlice)
  , (0x530, fanoutCrc32MtSpawnSlice)
  , (0x578, fanoutCrc32WorkerFnSlice)
  , (0x5f4, fanoutCrc32CMainSlice) ]

private theorem fanoutCrc32_allSlices_ok :
    FastElfCore.checkSortedSubslices fanoutCrc32Bytes fanoutCrc32AllSlices = true := by
  exact_refl_true

private theorem fanoutCrc32_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ fanoutCrc32AllSlices) (hlen : sl.length = len) :
    sl = (fanoutCrc32Bytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound fanoutCrc32_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem hdr_eq : fanoutCrc32HdrBytes = fanoutCrc32Bytes.take (64 + 56 * 5) := by
  simpa using fanoutCrc32_slice_eq (off := 0) (sl := fanoutCrc32HdrBytes) (len := 344)
    (by simp [fanoutCrc32AllSlices]) (by decide)

private theorem real_of_check {atom : CodeAtom} {fileOff : Nat} {sl : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom fanoutCrc32HdrBytes fileOff atom pl sl = true) :
    codeAtomRealizesSlice atom pl sl = true := by
  unfold checkPhdrSliceCodeAtom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

private def fanoutCrc32CarveIntervals : List (BitVec 64 × Nat) :=
  [ (0x101021c#64, mt_read_stdin_limitAtom.bytes.length)
  , (0x1010258#64, startAtom.bytes.length)
  , (0x1010268#64, mt_crc32_updateAtom.bytes.length)
  , (0x10102b0#64, mt_mutex_lockAtom.bytes.length)
  , (0x10102c0#64, mt_mutex_unlockAtom.bytes.length)
  , (0x10102c8#64, mt_wg_initAtom.bytes.length)
  , (0x10102d0#64, mt_wg_addAtom.bytes.length)
  , (0x10102d8#64, mt_wg_doneAtom.bytes.length)
  , (0x10102fc#64, mt_wg_waitAtom.bytes.length)
  , (0x1010328#64, mt_chan_initAtom.bytes.length)
  , (0x101033c#64, mt_chan_sendAtom.bytes.length)
  , (0x1010410#64, mt_chan_recvAtom.bytes.length)
  , (0x10104e8#64, mt_chan_closeAtom.bytes.length)
  , (0x1010530#64, mt_spawnAtom.bytes.length)
  , (0x1010578#64, worker_fnAtom.bytes.length)
  , (0x10105f4#64, c_mainAtom.bytes.length)
  , (0x1020820#64, g_jobsAtom.size)
  , (0x1020848#64, g_resultsAtom.size)
  , (0x1020870#64, g_wgAtom.size)
  , (0x1020874#64, g_dataAtom.size)
  , (0x1030878#64, g_jobs_bufAtom.size)
  , (0x1030e78#64, g_res_bufAtom.size)
  , (0x1031480#64, g_stacksAtom.size)
  , (0x1039480#64, g_seenAtom.size)
  , (0x10394c0#64, g_gotAtom.size) ]

private theorem fanoutCrc32CarveIntervals_disj :
    AtomSep.ObjLink.rangesDisjointIn fanoutCrc32CarveIntervals STACK_BASE_MIN = true := by
  decide

/-! ## 2. Sealed Runtime Code Provisioning (`miniThreadRTImpl fanoutAddrs`) -/

private theorem fanout_runtimeCode_of_slots :
    iprop(mtCpuLse (Extra := FanoutExtra) ∗
          mtStartSlot (Extra := FanoutExtra) 0x1010258#64 0x10105f4#64 ∗
          mtOptCode (some 0x101021c#64) MtImplWords.readStdinLimit ∗
          mtOptCode (some 0x1010530#64) MtImplWords.spawn ∗
          mtOptCode (some 0x1010268#64) MtImplWords.crc32Update ∗
          mtOptCode (some 0x10102c8#64) MtImplWords.wgInit ∗
          mtOptCode (some 0x10102d0#64) MtImplWords.wgAdd ∗
          mtOptCode (some 0x10102d8#64) MtImplWords.wgDone ∗
          mtOptCode (some 0x10102fc#64) MtImplWords.wgWait ∗
          mtOptCodeBound (some 0x1010328#64) 20 MtImplWords.chanInit ∗
          mtOptChanSendSlot (some 0x101033c#64) ∗
          mtOptChanRecvSlot (some 0x1010410#64) ∗
          mtOptChanCloseSlot (some 0x10104e8#64)) ⊢
      (miniThreadRTImpl (Extra := FanoutExtra) fanoutAddrs).RuntimeCode := by
  refine Entails.trans ?_ (runtimeCode_of_atoms (Extra := FanoutExtra) fanoutAddrs)
  rw [mtRuntimeCodeFromAtoms_eq]
  simp only [fanoutAddrs, mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
    mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none]
  mt_start as ⟨#hLse, ⟨#hStart, ⟨#hStdin, ⟨#hSpw, ⟨#hCrc, ⟨#hWi, ⟨#hWa, ⟨#hWd, ⟨#hWw, ⟨#hCi, ⟨#hCs, ⟨#hCr, #hCc⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hEmp : ∀ {P : MtIPropFor FanoutExtra}, (iprop(emp) ⊢ P) → iprop(emp) ⊢ iprop(emp ∗ P) :=
    fun h => BI.emp_sep.mpr.trans (BI.sep_mono .rfl h)
  mt_splitl []; · mt_exact hLse
  mt_splitl []
  · mt_splitl []; · mt_exact hStart
    mt_splitl []; · mt_exact hStdin
    mt_splitl []; · mt_exact hSpw
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_exact hCrc
    mt_splitl []; · mt_frame
    mt_frame
  mt_splitl []
  · mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_exact hWi
    mt_splitl []; · mt_exact hWa
    mt_splitl []; · mt_exact hWd
    mt_exact hWw
  mt_splitl []; · mt_exact hCi
  mt_splitl []; · mt_exact hCs
  mt_splitl []; · mt_exact hCr
  mt_splitl []; · mt_exact hCc
  mt_apply (hEmp (hEmp (hEmp (hEmp (hEmp (hEmp (hEmp .rfl)))))))
  mt_frame

/-! ## 3. Top-Level Whole-Binary Multi-Threaded Panic-Freedom Theorem -/

/-- Whole-binary multi-threaded panic-freedom for `fanout_crc32_c.elf`. -/
public theorem fanoutCrc32_panicFree : CaseStudies.MiniThreadRT.FanoutCrc32PanicFreeStmt := by
  unfold CaseStudies.MiniThreadRT.FanoutCrc32PanicFreeStmt CaseStudies.MiniThreadRT.MtPanicFreeStmt
  obtain ⟨img, hparse, hentry, hbrk⟩ := fanoutCrc32_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := FanoutExtra) MtCpuPre .gib64 hparse hbrk ?_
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
  have hroom160 : 160 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    omega
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_modintro
  -- Unpack initial machine state (retaining stdin)
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := FanoutExtra)
    .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split memory pool at STACK_BASE_MIN
  mt_apply (entails_cut
    (A := ownMtFrag (Extra := FanoutExtra) (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true))))
    (B := iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))) ∗
                ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))))))
    (by rw [mtMemPool_split_at_bound]))
  mt_splitl [hPool]; · mt_exact hPool
  mt_intro ⟨hLoPool, hHiPool⟩
  -- Carve 160B main stack from upper pool
  mt_apply (entails_cut (loadState_mainStack_ptsToBytes (Extra := FanoutExtra) hvalid hbrk hload 160 hroom160))
  mt_splitl [hHiPool]; · mt_exact hHiPool
  mt_intro hMainStk
  -- Carve all 25 code & `.bss` slices from lower pool in one shot
  mt_apply (entails_cut (mtMemPool_carve_below (Extra := FanoutExtra) (m := s0.mem)
    (ivs := fanoutCrc32CarveIntervals) (bound := STACK_BASE_MIN)
    (by decide) fanoutCrc32CarveIntervals_disj))
  mt_splitl [hLoPool]; · mt_exact hLoPool
  dsimp only [fanoutCrc32CarveIntervals, sepBigMt, List.map]
  mt_intro ⟨hP_stdin, ⟨hP_start, ⟨hP_crc, ⟨hP_ml, ⟨hP_mu, ⟨hP_wi, ⟨hP_wa, ⟨hP_wd, ⟨hP_ww, ⟨hP_ci, ⟨hP_cs, ⟨hP_cr, ⟨hP_cc, ⟨hP_spw, ⟨hP_wfn, ⟨hP_cm, ⟨hP_gj, ⟨hP_gr, ⟨hP_gwg, ⟨hP_gd, ⟨hP_gjb, ⟨hP_grb, ⟨hP_gstk, ⟨hP_gseen, ⟨hP_ggot, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Slice equalities from single-pass `checkSortedSubslices`
  have hs_stdin : fanoutCrc32MtReadStdinLimitSlice =
      (fanoutCrc32Bytes.drop 0x21c).take mt_read_stdin_limitAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_start : fanoutCrc32StartSlice =
      (fanoutCrc32Bytes.drop 0x258).take startAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_crc : fanoutCrc32MtCrc32UpdateSlice =
      (fanoutCrc32Bytes.drop 0x268).take mt_crc32_updateAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_ml : fanoutCrc32MtMutexLockSlice =
      (fanoutCrc32Bytes.drop 0x2b0).take mt_mutex_lockAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_mu : fanoutCrc32MtMutexUnlockSlice =
      (fanoutCrc32Bytes.drop 0x2c0).take mt_mutex_unlockAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_wi : fanoutCrc32MtWgInitSlice =
      (fanoutCrc32Bytes.drop 0x2c8).take mt_wg_initAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_wa : fanoutCrc32MtWgAddSlice =
      (fanoutCrc32Bytes.drop 0x2d0).take mt_wg_addAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_wd : fanoutCrc32MtWgDoneSlice =
      (fanoutCrc32Bytes.drop 0x2d8).take mt_wg_doneAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_ww : fanoutCrc32MtWgWaitSlice =
      (fanoutCrc32Bytes.drop 0x2fc).take mt_wg_waitAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_ci : fanoutCrc32MtChanInitSlice =
      (fanoutCrc32Bytes.drop 0x328).take mt_chan_initAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_cs : fanoutCrc32MtChanSendSlice =
      (fanoutCrc32Bytes.drop 0x33c).take mt_chan_sendAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_cr : fanoutCrc32MtChanRecvSlice =
      (fanoutCrc32Bytes.drop 0x410).take mt_chan_recvAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_cc : fanoutCrc32MtChanCloseSlice =
      (fanoutCrc32Bytes.drop 0x4e8).take mt_chan_closeAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_spw : fanoutCrc32MtSpawnSlice =
      (fanoutCrc32Bytes.drop 0x530).take mt_spawnAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_wfn : fanoutCrc32WorkerFnSlice =
      (fanoutCrc32Bytes.drop 0x578).take worker_fnAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have hs_cm : fanoutCrc32CMainSlice =
      (fanoutCrc32Bytes.drop 0x5f4).take c_mainAtom.bytes.length :=
    fanoutCrc32_slice_eq (by simp [fanoutCrc32AllSlices]) (by decide)
  have ofEq : ∀ {A B : MtIPropFor FanoutExtra}, A = B → (A ⊢ B) := fun h => h ▸ .rfl
  -- Convert runtime code pool slices into `Impl.lean` slots
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_stdin fanoutCrc32_mt_read_stdin_limit_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.readStdinLimit)
      (real_of_check fanoutCrc32_mt_read_stdin_limit_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_stdin]; · mt_exact hP_stdin
  mt_intro #hS_stdin
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_start fanoutCrc32_start_slice_ok)).trans
    (sep_elim_left.trans (mtStartSlot_of_codeAtom (sym := "c_main")
      (real_of_check fanoutCrc32_start_slice_ok) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl))))
  mt_splitl [hP_start]; · mt_exact hP_start
  mt_intro #hS_start
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_crc fanoutCrc32_mt_crc32_update_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.crc32Update)
      (real_of_check fanoutCrc32_mt_crc32_update_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_crc]; · mt_exact hP_crc
  mt_intro #hS_crc
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ml fanoutCrc32_mt_mutex_lock_slice_ok)).trans sep_elim_left))
  mt_splitl [hP_ml]; · mt_exact hP_ml
  mt_intro #hF_ml
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_mu fanoutCrc32_mt_mutex_unlock_slice_ok)).trans sep_elim_left))
  mt_splitl [hP_mu]; · mt_exact hP_mu
  mt_intro #hF_mu
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wi fanoutCrc32_mt_wg_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgInit)
      (real_of_check fanoutCrc32_mt_wg_init_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wi]; · mt_exact hP_wi
  mt_intro #hS_wi
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wa fanoutCrc32_mt_wg_add_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgAdd)
      (real_of_check fanoutCrc32_mt_wg_add_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wa]; · mt_exact hP_wa
  mt_intro #hS_wa
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wd fanoutCrc32_mt_wg_done_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgDone)
      (real_of_check fanoutCrc32_mt_wg_done_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wd]; · mt_exact hP_wd
  mt_intro #hS_wd
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ww fanoutCrc32_mt_wg_wait_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgWait)
      (real_of_check fanoutCrc32_mt_wg_wait_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ww]; · mt_exact hP_ww
  mt_intro #hS_ww
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ci fanoutCrc32_mt_chan_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlotBound_of_noReloc_codeAtom (ws := MtImplWords.chanInit) (n := 20)
      (real_of_check fanoutCrc32_mt_chan_init_slice_ok) (by decide) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ci]; · mt_exact hP_ci
  mt_intro #hS_ci
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_cs fanoutCrc32_mt_chan_send_slice_ok)).trans sep_elim_left))
  mt_splitl [hP_cs]; · mt_exact hP_cs
  mt_intro #hF_cs
  mt_apply (entails_cut (mtChanSendSlot_of_codeAtom (Extra := FanoutExtra)
    (real_of_check fanoutCrc32_mt_chan_send_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_lock_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_unlock_slice_ok)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl))
  mt_splitl []
  · mt_splitl []; · mt_exact hF_cs
    mt_splitl []; · mt_exact hF_ml
    mt_exact hF_mu
  mt_intro #hS_cs
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_cr fanoutCrc32_mt_chan_recv_slice_ok)).trans sep_elim_left))
  mt_splitl [hP_cr]; · mt_exact hP_cr
  mt_intro #hF_cr
  mt_apply (entails_cut (mtChanRecvSlot_of_codeAtom (Extra := FanoutExtra)
    (real_of_check fanoutCrc32_mt_chan_recv_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_lock_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_unlock_slice_ok)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl rfl rfl))
  mt_splitl []
  · mt_splitl []; · mt_exact hF_cr
    mt_splitl []; · mt_exact hF_ml
    mt_exact hF_mu
  mt_intro #hS_cr
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_cc fanoutCrc32_mt_chan_close_slice_ok)).trans sep_elim_left))
  mt_splitl [hP_cc]; · mt_exact hP_cc
  mt_intro #hF_cc
  mt_apply (entails_cut (mtChanCloseSlot_of_codeAtom (Extra := FanoutExtra)
    (real_of_check fanoutCrc32_mt_chan_close_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_lock_slice_ok)
    (real_of_check fanoutCrc32_mt_mutex_unlock_slice_ok)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl))
  mt_splitl []
  · mt_splitl []; · mt_exact hF_cc
    mt_splitl []; · mt_exact hF_ml
    mt_exact hF_mu
  mt_intro #hS_cc
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_spw fanoutCrc32_mt_spawn_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.spawn)
      (real_of_check fanoutCrc32_mt_spawn_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_spw]; · mt_exact hP_spw
  mt_intro #hS_spw
  -- Assemble sealed `(miniThreadRTImpl fanoutAddrs).RuntimeCode`
  mt_apply (entails_cut fanout_runtimeCode_of_slots)
  mt_splitl []
  · mt_splitl []; · mt_apply (mtCpuLse_of_profile (Extra := FanoutExtra) hcpu.2); mt_exact hCpu
    mt_splitl []; · mt_exact hS_start
    mt_splitl []; · mt_exact hS_stdin
    mt_splitl []; · mt_exact hS_spw
    mt_splitl []; · mt_exact hS_crc
    mt_splitl []; · mt_exact hS_wi
    mt_splitl []; · mt_exact hS_wa
    mt_splitl []; · mt_exact hS_wd
    mt_splitl []; · mt_exact hS_ww
    mt_splitl []; · mt_exact hS_ci
    mt_splitl []; · mt_exact hS_cs
    mt_splitl []; · mt_exact hS_cr
    mt_exact hS_cc
  mt_intro #hRT
  -- Convert `worker_fn` and `c_main` slices to sealed `workerCode` and `mainCode`
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wfn fanoutCrc32_worker_fn_slice_ok)).trans
    (sep_elim_left.trans (workerCode_of_slice hs_wfn))))
  mt_splitl [hP_wfn]; · mt_exact hP_wfn
  mt_intro #hWCode
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_cm fanoutCrc32_c_main_slice_ok)).trans
    (sep_elim_left.trans (mainCode_of_slice hs_cm))))
  mt_splitl [hP_cm]; · mt_exact hP_cm
  mt_intro #hMCode
  -- Convert all 9 `.bss` slices to zero-initialized `ptsToBytes`
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_jobs_bss_ok)))
  mt_splitl [hP_gj]; · mt_exact hP_gj
  mt_intro hGJobs
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_results_bss_ok)))
  mt_splitl [hP_gr]; · mt_exact hP_gr
  mt_intro hGRes
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_wg_bss_ok)))
  mt_splitl [hP_gwg]; · mt_exact hP_gwg
  mt_intro hGWg
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_data_bss_ok)))
  mt_splitl [hP_gd]; · mt_exact hP_gd
  mt_intro hGData
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_jobs_buf_bss_ok)))
  mt_splitl [hP_gjb]; · mt_exact hP_gjb
  mt_intro hGJBuf
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_res_buf_bss_ok)))
  mt_splitl [hP_grb]; · mt_exact hP_grb
  mt_intro hGRBuf
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_stacks_bss_ok)))
  mt_splitl [hP_gstk]; · mt_exact hP_gstk
  mt_intro hGStacks
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_seen_bss_ok)))
  mt_splitl [hP_gseen]; · mt_exact hP_gseen
  mt_intro hGSeen
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq fanoutCrc32_g_got_bss_ok)))
  mt_splitl [hP_ggot]; · mt_exact hP_ggot
  mt_intro hGGot
  -- Run `_start` -> `c_main` -> `SYS_exit_group(0)` using sealed `rt := miniThreadRTImpl fanoutAddrs`
  let rt := miniThreadRTImpl (Extra := FanoutExtra) fanoutAddrs
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs hExitTail
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi) (stdinBs := inputs.stdin)
    (sp0 := s0.sp) (retPc := 0x1010258#64 + 4#64)
    (rb := { elfInitMachineRegs s0.sp with x30 := 0x1010258#64 + 4#64 })
    hsp16 rfl rfl)
  mt_splitl []; · mt_exact hWCode
  mt_splitl []; · mt_exact hMCode
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hMainStk]; · mt_exact hMainStk
  mt_splitl [hGJobs]; · mt_exact hGJobs
  mt_splitl [hGRes]; · mt_exact hGRes
  mt_splitl [hGWg]; · mt_exact hGWg
  mt_splitl [hGData]; · mt_exact hGData
  mt_splitl [hGJBuf]; · mt_exact hGJBuf
  mt_splitl [hGRBuf]; · mt_exact hGRBuf
  mt_splitl [hGStacks]; · mt_exact hGStacks
  mt_splitl [hGSeen]; · mt_exact hGSeen
  mt_splitl [hGGot]; · mt_exact hGGot
  mt_intro %rbEnd hREnd
  mt_specialize hExitTail with %rbEnd %([]) %(.own 1) %(initFsState inputs).entries hREnd hOut hErr hFs
  mt_exact hExitTail

end CaseStudies.MiniThreadRT.Proofs.Programs.FanoutCrc32
