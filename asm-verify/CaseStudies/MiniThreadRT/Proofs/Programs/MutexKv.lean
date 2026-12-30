/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.MutexKvAtoms
import CaseStudies.MiniThreadRT.Generated.MutexKvPlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvGhost
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvTable
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvWorker
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvMainLoops
import CaseStudies.MiniThreadRT.Proofs.Programs.MutexKvMain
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
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `mutex_kv`

Closes `CaseStudies.MiniThreadRT.MutexKvPanicFreeStmt` for the compiled static AArch64
`ET_EXEC` binary `mutex_kv_c.elf` under unmodified `Program.pureMem` (`MtStep` +
`Syscall.standard`, zero external hooks) with `oom := fun _ _ => False`.

All program-level proofs (`kv_inc_locked_spec`, `kv_get_locked_spec`, `kv_worker_spec`,
`c_main_spec`) are proved parametrically over an abstract
`rt : MiniThreadRTIface MutexKvExtra mutexKvAddrs`. This top-level linking module instantiates
`rt := miniThreadRTImpl mutexKvAddrs`, discharges `rt.RuntimeCode` via `runtimeCode_of_atoms` +
`mtRuntimeCodeFromAtoms_eq` + the `mt*Slot_of_codeAtom` bridges from `Proofs.Runtime.Impl`, and
applies `mt_elf_partial_adequacy_loadState`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv

open Arm64 Arm64.Process
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr
  fragSigAltStack fragSigMask fragFsEntries)
open AtomSep.ObjLink
open AtomSep.MtIris
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.MutexKv
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. ELF Header, Sorted Slices, & Static Carve Intervals -/

private abbrev pl : LinkPlacement := mutexKvPl

private def mutexKvFastDesc : FastElfCore.FastElfDesc :=
  { entry     := 0x1010274#64
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3720
          padLen     := 376
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3720
          padLen     := 376
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0xf9000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0xf9000
          nonAnonLen := 0 } ]
    brkStart  := 0x1119000#64 }

private theorem mutexKv_parse_ok :
    ∃ img, ElfImage.parse mutexKvBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := mutexKvBytes) (desc := mutexKvFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable def mutexKvAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0,     mutexKvHdrBytes)
  , (0x238, mutexKvMtReadStdinLimitSlice)
  , (0x274, mutexKvStartSlice)
  , (0x284, mutexKvMtMutexInitSlice)
  , (0x28c, mutexKvMtMutexLockSlice)
  , (0x29c, mutexKvMtMutexUnlockSlice)
  , (0x2a4, mutexKvMtWgInitSlice)
  , (0x2ac, mutexKvMtWgAddSlice)
  , (0x2b4, mutexKvMtWgDoneSlice)
  , (0x2d8, mutexKvMtWgWaitSlice)
  , (0x304, mutexKvMtSpawnSlice)
  , (0x34c, mutexKvKvIncLockedSlice)
  , (0x3bc, mutexKvKvGetLockedSlice)
  , (0x40c, mutexKvKvWorkerSlice)
  , (0x498, mutexKvCMainSlice) ]

private theorem mutexKv_allSlices_ok :
    FastElfCore.checkSortedSubslices mutexKvBytes mutexKvAllSlices = true := by
  exact_refl_true

private theorem mutexKv_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ mutexKvAllSlices) (hlen : sl.length = len) :
    sl = (mutexKvBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound mutexKv_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem hdr_eq : mutexKvHdrBytes = mutexKvBytes.take (64 + 56 * 5) := by
  simpa using mutexKv_slice_eq (off := 0) (sl := mutexKvHdrBytes) (len := 344)
    (by simp [mutexKvAllSlices]) (by decide)

private theorem real_of_check {atom : CodeAtom} {fileOff : Nat} {sl : List (BitVec 8)}
    (h : checkPhdrSliceCodeAtom mutexKvHdrBytes fileOff atom pl sl = true) :
    codeAtomRealizesSlice atom pl sl = true := by
  unfold checkPhdrSliceCodeAtom at h
  simp only [Bool.and_eq_true] at h
  exact h.2

private theorem kvIncLocked_words_eq :
    bytesToWords32 mutexKvKvIncLockedSlice = kvIncLockedWords := by
  have h : (bytesToWords32 mutexKvKvIncLockedSlice == kvIncLockedWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem kvGetLocked_words_eq :
    bytesToWords32 mutexKvKvGetLockedSlice = kvGetLockedWords := by
  have h : (bytesToWords32 mutexKvKvGetLockedSlice == kvGetLockedWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem kvWorker_words_eq :
    bytesToWords32 mutexKvKvWorkerSlice = kvWorkerWords := by
  have h : (bytesToWords32 mutexKvKvWorkerSlice == kvWorkerWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private theorem cMain_words_eq :
    bytesToWords32 mutexKvCMainSlice = cMainWords := by
  have h : (bytesToWords32 mutexKvCMainSlice == cMainWords) = true := by exact_refl_true
  exact beq_iff_eq.mp h

private def mutexKvCarveIntervals : List (BitVec 64 × Nat) :=
  [ (0x1010238#64, mt_read_stdin_limitAtom.bytes.length)
  , (0x1010274#64, startAtom.bytes.length)
  , (0x1010284#64, mt_mutex_initAtom.bytes.length)
  , (0x101028c#64, mt_mutex_lockAtom.bytes.length)
  , (0x101029c#64, mt_mutex_unlockAtom.bytes.length)
  , (0x10102a4#64, mt_wg_initAtom.bytes.length)
  , (0x10102ac#64, mt_wg_addAtom.bytes.length)
  , (0x10102b4#64, mt_wg_doneAtom.bytes.length)
  , (0x10102d8#64, mt_wg_waitAtom.bytes.length)
  , (0x1010304#64, mt_spawnAtom.bytes.length)
  , (0x101034c#64, kv_inc_lockedAtom.bytes.length)
  , (0x10103bc#64, kv_get_lockedAtom.bytes.length)
  , (0x101040c#64, kv_workerAtom.bytes.length)
  , (0x1010498#64, c_mainAtom.bytes.length)
  , (0x1020640#64, g_kvAtom.size)
  , (0x10e0640#64, g_keysAtom.size)
  , (0x1100640#64, g_kv_muAtom.size)
  , (0x1100644#64, g_wgAtom.size)
  , (0x1100648#64, g_dataAtom.size)
  , (0x1110648#64, g_argsAtom.size)
  , (0x1110690#64, g_stacksAtom.size) ]

private theorem mutexKvCarveIntervals_disj :
    AtomSep.ObjLink.rangesDisjointIn mutexKvCarveIntervals STACK_BASE_MIN = true := by
  decide

/-! ## 2. Sealed Runtime Code Provisioning (`miniThreadRTImpl mutexKvAddrs`) -/

private theorem mutexKv_runtimeCode_of_slots :
    iprop(mtCpuLse (Extra := MutexKvExtra) ∗
          mtStartSlot (Extra := MutexKvExtra) 0x1010274#64 0x1010498#64 ∗
          mtOptCode (some 0x1010238#64) MtImplWords.readStdinLimit ∗
          mtOptCode (some 0x1010304#64) MtImplWords.spawn ∗
          mtOptCode (some 0x1010284#64) MtImplWords.mutexInit ∗
          mtOptCode (some 0x101028c#64) MtImplWords.mutexLock ∗
          mtOptCode (some 0x101029c#64) MtImplWords.mutexUnlock ∗
          mtOptCode (some 0x10102a4#64) MtImplWords.wgInit ∗
          mtOptCode (some 0x10102ac#64) MtImplWords.wgAdd ∗
          mtOptCode (some 0x10102b4#64) MtImplWords.wgDone ∗
          mtOptCode (some 0x10102d8#64) MtImplWords.wgWait) ⊢
      (miniThreadRTImpl (Extra := MutexKvExtra) mutexKvAddrs).RuntimeCode := by
  refine Entails.trans ?_ (runtimeCode_of_atoms (Extra := MutexKvExtra) mutexKvAddrs)
  rw [mtRuntimeCodeFromAtoms_eq]
  simp only [mutexKvAddrs, startPc, cMainPc, readStdinPc, mtSpawnPc,
    mtMutexInitPc, mtMutexLockPc, mtMutexUnlPc, mtWgInitPc, mtWgAddPc, mtWgDonePc, mtWgWaitPc,
    mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
    mtOptChanSendSlot_none, mtOptChanRecvSlot_none, mtOptChanCloseSlot_none,
    mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none]
  mt_start as ⟨#hLse, ⟨#hStart, ⟨#hStdin, ⟨#hSpw, ⟨#hMi, ⟨#hMl, ⟨#hMu, ⟨#hWi, ⟨#hWa, ⟨#hWd, #hWw⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_splitl []; · mt_exact hLse
  mt_frame
  repeat (first | mt_splitl [] | mt_frame)

/-! ## 3. Top-Level Whole-Binary Multi-Threaded Panic-Freedom Theorem -/

/-- Whole-binary multi-threaded panic-freedom for `mutex_kv_c.elf`. -/
public theorem mutexKv_panicFree : CaseStudies.MiniThreadRT.MutexKvPanicFreeStmt := by
  unfold CaseStudies.MiniThreadRT.MutexKvPanicFreeStmt CaseStudies.MiniThreadRT.MtPanicFreeStmt
  obtain ⟨img, hparse, hentry, hbrk⟩ := mutexKv_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MutexKvExtra) MtCpuPre .gib64 hparse hbrk ?_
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
  have hroom80 : 80 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    omega
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_modintro
  -- Unpack initial machine state (retaining stdin)
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := MutexKvExtra)
    .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hRegs, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOut, ⟨hErr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Split memory pool at STACK_BASE_MIN
  mt_apply (entails_cut
    (A := ownMtFrag (Extra := MutexKvExtra) (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true))))
    (B := iprop(ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))) ∗
                ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))))))
    (by rw [mtMemPool_split_at_bound]))
  mt_splitl [hPool]; · mt_exact hPool
  mt_intro ⟨hLoPool, hHiPool⟩
  -- Carve 80B main stack from upper pool
  mt_apply (entails_cut (loadState_mainStack_ptsToBytes (Extra := MutexKvExtra) hvalid hbrk hload 80 hroom80))
  mt_splitl [hHiPool]; · mt_exact hHiPool
  mt_intro hMainStk
  -- Carve all 21 code & `.bss` slices from lower pool in one shot
  mt_apply (entails_cut (mtMemPool_carve_below (Extra := MutexKvExtra) (m := s0.mem)
    (ivs := mutexKvCarveIntervals) (bound := STACK_BASE_MIN)
    (by decide) mutexKvCarveIntervals_disj))
  mt_splitl [hLoPool]; · mt_exact hLoPool
  dsimp only [mutexKvCarveIntervals, sepBigMt, List.map]
  mt_intro ⟨hP_stdin, ⟨hP_start, ⟨hP_mi, ⟨hP_ml, ⟨hP_mu, ⟨hP_wi, ⟨hP_wa, ⟨hP_wd, ⟨hP_ww, ⟨hP_spw,
    ⟨hP_inc, ⟨hP_get, ⟨hP_wrk, ⟨hP_cm,
    ⟨hP_gkv, ⟨hP_gkeys, ⟨hP_gmu, ⟨hP_gwg, ⟨hP_gdata, ⟨hP_gargs, ⟨hP_gstks, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Slice equalities from single-pass `checkSortedSubslices`
  have hs_stdin : mutexKvMtReadStdinLimitSlice =
      (mutexKvBytes.drop 0x238).take mt_read_stdin_limitAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_start : mutexKvStartSlice =
      (mutexKvBytes.drop 0x274).take startAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_mi : mutexKvMtMutexInitSlice =
      (mutexKvBytes.drop 0x284).take mt_mutex_initAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_ml : mutexKvMtMutexLockSlice =
      (mutexKvBytes.drop 0x28c).take mt_mutex_lockAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_mu : mutexKvMtMutexUnlockSlice =
      (mutexKvBytes.drop 0x29c).take mt_mutex_unlockAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_wi : mutexKvMtWgInitSlice =
      (mutexKvBytes.drop 0x2a4).take mt_wg_initAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_wa : mutexKvMtWgAddSlice =
      (mutexKvBytes.drop 0x2ac).take mt_wg_addAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_wd : mutexKvMtWgDoneSlice =
      (mutexKvBytes.drop 0x2b4).take mt_wg_doneAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_ww : mutexKvMtWgWaitSlice =
      (mutexKvBytes.drop 0x2d8).take mt_wg_waitAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_spw : mutexKvMtSpawnSlice =
      (mutexKvBytes.drop 0x304).take mt_spawnAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_inc : mutexKvKvIncLockedSlice =
      (mutexKvBytes.drop 0x34c).take kv_inc_lockedAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_get : mutexKvKvGetLockedSlice =
      (mutexKvBytes.drop 0x3bc).take kv_get_lockedAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_wrk : mutexKvKvWorkerSlice =
      (mutexKvBytes.drop 0x40c).take kv_workerAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have hs_cm : mutexKvCMainSlice =
      (mutexKvBytes.drop 0x498).take c_mainAtom.bytes.length :=
    mutexKv_slice_eq (by simp [mutexKvAllSlices]) (by decide)
  have ofEq : ∀ {A B : MtIPropFor MutexKvExtra}, A = B → (A ⊢ B) := fun h => h ▸ .rfl
  -- Convert runtime code pool slices into `Impl.lean` slots
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_stdin mutexKv_mt_read_stdin_limit_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.readStdinLimit)
      (real_of_check mutexKv_mt_read_stdin_limit_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_stdin]; · mt_exact hP_stdin
  mt_intro #hS_stdin
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_start mutexKv_start_slice_ok)).trans
    (sep_elim_left.trans (mtStartSlot_of_codeAtom (sym := "c_main")
      (real_of_check mutexKv_start_slice_ok) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl))))
  mt_splitl [hP_start]; · mt_exact hP_start
  mt_intro #hS_start
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_mi mutexKv_mt_mutex_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.mutexInit)
      (real_of_check mutexKv_mt_mutex_init_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_mi]; · mt_exact hP_mi
  mt_intro #hS_mi
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ml mutexKv_mt_mutex_lock_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.mutexLock)
      (real_of_check mutexKv_mt_mutex_lock_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ml]; · mt_exact hP_ml
  mt_intro #hS_ml
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_mu mutexKv_mt_mutex_unlock_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.mutexUnlock)
      (real_of_check mutexKv_mt_mutex_unlock_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_mu]; · mt_exact hP_mu
  mt_intro #hS_mu
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wi mutexKv_mt_wg_init_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgInit)
      (real_of_check mutexKv_mt_wg_init_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wi]; · mt_exact hP_wi
  mt_intro #hS_wi
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wa mutexKv_mt_wg_add_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgAdd)
      (real_of_check mutexKv_mt_wg_add_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wa]; · mt_exact hP_wa
  mt_intro #hS_wa
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_wd mutexKv_mt_wg_done_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgDone)
      (real_of_check mutexKv_mt_wg_done_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_wd]; · mt_exact hP_wd
  mt_intro #hS_wd
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_ww mutexKv_mt_wg_wait_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.wgWait)
      (real_of_check mutexKv_mt_wg_wait_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_ww]; · mt_exact hP_ww
  mt_intro #hS_ww
  mt_apply (entails_cut ((ofEq (mtMemPool_of_checkPhdrSliceCodeAtom hparse hload hdr_eq hs_spw mutexKv_mt_spawn_slice_ok)).trans
    (sep_elim_left.trans (mtCodeSlot_of_noReloc_codeAtom (ws := MtImplWords.spawn)
      (real_of_check mutexKv_mt_spawn_slice_ok) (by decide) (by decide) (by decide)))))
  mt_splitl [hP_spw]; · mt_exact hP_spw
  mt_intro #hS_spw
  -- Assemble sealed `(miniThreadRTImpl mutexKvAddrs).RuntimeCode`
  mt_apply (entails_cut mutexKv_runtimeCode_of_slots)
  mt_splitl []
  · mt_splitl []; · mt_apply (mtCpuLse_of_profile (Extra := MutexKvExtra) hcpu.2); mt_exact hCpu
    mt_splitl []; · mt_exact hS_start
    mt_splitl []; · mt_exact hS_stdin
    mt_splitl []; · mt_exact hS_spw
    mt_splitl []; · mt_exact hS_mi
    mt_splitl []; · mt_exact hS_ml
    mt_splitl []; · mt_exact hS_mu
    mt_splitl []; · mt_exact hS_wi
    mt_splitl []; · mt_exact hS_wa
    mt_splitl []; · mt_exact hS_wd
    mt_exact hS_ww
  mt_intro #hRT
  -- Convert program-local code slices to `codeWords`
  have hIncToWords : ownMtFrag (Extra := MutexKvExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x101034c#64 kv_inc_lockedAtom.bytes.length))) ⊢
      codeWords kvIncLockedPc kvIncLockedWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MutexKvExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_inc mutexKv_kv_inc_locked_slice_ok
    have ha : pl.atomAddr kv_inc_lockedAtom.id = kvIncLockedPc := by decide
    rw [ha, kvIncLocked_words_eq] at h; exact h
  mt_apply (entails_cut hIncToWords); mt_splitl [hP_inc]; · mt_exact hP_inc
  mt_intro #hIncC
  have hGetToWords : ownMtFrag (Extra := MutexKvExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x10103bc#64 kv_get_lockedAtom.bytes.length))) ⊢
      codeWords kvGetLockedPc kvGetLockedWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MutexKvExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_get mutexKv_kv_get_locked_slice_ok
    have ha : pl.atomAddr kv_get_lockedAtom.id = kvGetLockedPc := by decide
    rw [ha, kvGetLocked_words_eq] at h; exact h
  mt_apply (entails_cut hGetToWords); mt_splitl [hP_get]; · mt_exact hP_get
  mt_intro #hGetC
  have hWrkToWords : ownMtFrag (Extra := MutexKvExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x101040c#64 kv_workerAtom.bytes.length))) ⊢
      codeWords kvWorkerPc kvWorkerWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MutexKvExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_wrk mutexKv_kv_worker_slice_ok
    have ha : pl.atomAddr kv_workerAtom.id = kvWorkerPc := by decide
    rw [ha, kvWorker_words_eq] at h; exact h
  mt_apply (entails_cut hWrkToWords); mt_splitl [hP_wrk]; · mt_exact hP_wrk
  mt_intro #hWC
  have hCmToWords : ownMtFrag (Extra := MutexKvExtra)
      (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom 0x1010498#64 c_mainAtom.bytes.length))) ⊢
      codeWords cMainPc cMainWords := by
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MutexKvExtra) (ePhnum := 5)
      hparse hload hdr_eq hs_cm mutexKv_c_main_slice_ok
    have ha : pl.atomAddr c_mainAtom.id = cMainPc := by decide
    rw [ha, cMain_words_eq] at h; exact h
  mt_apply (entails_cut hCmToWords); mt_splitl [hP_cm]; · mt_exact hP_cm
  mt_intro #hMC
  -- Convert all 7 `.bss` slices to zero-initialized `ptsToBytes`
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_kv_bss_ok)))
  mt_splitl [hP_gkv]; · mt_exact hP_gkv
  mt_intro hGKv
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_keys_bss_ok)))
  mt_splitl [hP_gkeys]; · mt_exact hP_gkeys
  mt_intro hGKeys
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_kv_mu_bss_ok)))
  mt_splitl [hP_gmu]; · mt_exact hP_gmu
  mt_intro hGMu
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_wg_bss_ok)))
  mt_splitl [hP_gwg]; · mt_exact hP_gwg
  mt_intro hGWg
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_data_bss_ok)))
  mt_splitl [hP_gdata]; · mt_exact hP_gdata
  mt_intro hGData
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_args_bss_ok)))
  mt_splitl [hP_gargs]; · mt_exact hP_gargs
  mt_intro hGArgs
  mt_apply (entails_cut (ofEq (mtMemPool_of_checkPhdrBssDataAtom hparse hload hdr_eq mutexKv_g_stacks_bss_ok)))
  mt_splitl [hP_gstks]; · mt_exact hP_gstks
  mt_intro hGStks
  -- Run `_start` -> `c_main` -> `SYS_exit_group(0)` using sealed `rt := miniThreadRTImpl mutexKvAddrs`
  let rt := miniThreadRTImpl (Extra := MutexKvExtra) mutexKvAddrs
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hEr
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_intro hRegs hExitTail
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi) (stdinBs := inputs.stdin)
    (stkBs := List.replicate 80 0#8) (sp0 := s0.sp) (retPc := startPc + 4#64)
    (dqTp := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (rb := { elfInitMachineRegs s0.sp with x30 := startPc + 4#64 })
    hsp16 List.length_replicate rfl rfl)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hIncC
  mt_splitl []; · mt_exact hGetC
  mt_splitl []; · mt_exact hWC
  mt_splitl []; · mt_exact hMC
  mt_splitl []; · mt_exact hEr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hRegs]; · mt_exact hRegs
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hMainStk]; · mt_exact hMainStk
  mt_splitl [hGKv]; · mt_exact hGKv
  mt_splitl [hGKeys]; · mt_exact hGKeys
  mt_splitl [hGMu]; · mt_exact hGMu
  mt_splitl [hGWg]; · mt_exact hGWg
  mt_splitl [hGData]; · mt_exact hGData
  mt_splitl [hGArgs]; · mt_exact hGArgs
  mt_splitl [hGStks]; · mt_exact hGStks
  mt_intro %rbEnd hREnd
  mt_specialize hExitTail with %rbEnd %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hREnd hOut hErr hFs
  mt_exact hExitTail

end CaseStudies.MiniThreadRT.Proofs.Programs.MutexKv
