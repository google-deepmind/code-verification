/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.ProdconsQueueAtoms
import CaseStudies.MiniThreadRT.Generated.ProdconsQueuePlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueDefs
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueGhost
import CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueueMain
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Core.Process.FastElfCore
import ProofLib.Core.Process.ElfInitCore
import Iris.BI.DerivedLaws

/-!
# Whole-Binary Panic-Freedom of `prodcons_queue_c.elf`

Instantiates the parametric `c_main_spec` (proved over an abstract `MiniThreadRTIface`) with
`rt := miniThreadRTImpl prodconsQueueAddrs`, discharges `rt.RuntimeCode` and the 4 program
functions + 17 `.bss` globals from the compiled ELF via `ElfBridge` and `ProdconsQueuePlacement`,
and concludes `prodconsQueue_panicFree : CaseStudies.MiniThreadRT.ProdconsQueuePanicFreeStmt`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue

open AsmCore AsmCore.Process Arm64 Arm64.Process
open AtomSep.MtIris
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib
open ProofLib.Arm64.Concurrent.Lib.Ipm
open Iris Iris.BI
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.ProdconsQueue
open CaseStudies.MiniThreadRT.Proofs.Runtime

local infixr:65 " ∗ᵢ " => Iris.BI.BIBase.sep

private local instance instCoreIdAtTidFragCodeAt (tid : Tid) (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId (atTid tid (AtomSep.fragCodeAt addr bs)) := by
  refine ⟨congrArg some (MtMachineFrag.ext ?_ ?_ rfl rfl rfl rfl)⟩
  · funext t
    change Iris.ORA.core (if t == tid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}) =
      if t == tid then toThreadCpu (AtomSep.fragCodeAt addr bs) else {}
    split <;> exact ThreadCpuFrag.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine AtomSep.LinuxMemFrag.ext rfl (funext fun a => ?_) rfl
    change Iris.ORA.core ((AtomSep.fragCodeAtCore (Regs := AtomSep.MachineRegs) addr bs).codeMem a) =
      (AtomSep.fragCodeAtCore (Regs := AtomSep.MachineRegs) addr bs).codeMem a
    cases (AtomSep.fragCodeAtCore (Regs := AtomSep.MachineRegs) addr bs).codeMem a <;> rfl

/-! ## 1. ELF Parse, Header, Slice, and Placement Checks -/

private def prodconsQueueFastDesc : FastElfCore.FastElfDesc :=
  { entry     := startPc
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
          regionSize := 0x19000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x19000
          nonAnonLen := 0 } ]
    brkStart  := 0x1039000#64 }

private theorem prodconsQueue_parse_ok :
    ∃ img, ElfImage.parse prodconsQueueBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := prodconsQueueBytes) (desc := prodconsQueueFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private theorem prodconsQueue_hdr_eq :
    prodconsQueueHdrBytes = prodconsQueueBytes.take (64 + 56 * 5) := by
  decide +kernel

private theorem prodconsQueue_summarizeBytes_words_eq :
    bytesToWords32 prodconsQueueSummarizeBytesSlice = summarizeBytesWords := by
  decide +kernel

private theorem prodconsQueue_producerWorker_words_eq :
    bytesToWords32 prodconsQueueProducerWorkerSlice = producerWorkerWords := by
  decide +kernel

private theorem prodconsQueue_consumerWorker_words_eq :
    bytesToWords32 prodconsQueueConsumerWorkerSlice = consumerWorkerWords := by
  decide +kernel

private theorem prodconsQueue_cMain_words_eq :
    bytesToWords32 prodconsQueueCMainSlice = cMainWords := by
  decide +kernel

/-! ## 2. Disjoint Interval Table for All Carved Code & `.bss` Atoms -/

private def carvedIntervals : List (BitVec 64 × Nat) :=
  [ -- 14 runtime code atoms
    (prodconsQueuePl.atomAddr mt_read_stdin_limitAtom.id, mt_read_stdin_limitAtom.bytes.length),
    (prodconsQueuePl.atomAddr startAtom.id,               startAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_mutex_initAtom.id,       mt_mutex_initAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_mutex_lockAtom.id,       mt_mutex_lockAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_mutex_unlockAtom.id,     mt_mutex_unlockAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_wg_initAtom.id,          mt_wg_initAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_wg_addAtom.id,           mt_wg_addAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_wg_doneAtom.id,          mt_wg_doneAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_wg_waitAtom.id,          mt_wg_waitAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_cond_initAtom.id,        mt_cond_initAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_cond_waitAtom.id,        mt_cond_waitAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_cond_signalAtom.id,      mt_cond_signalAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_cond_broadcastAtom.id,   mt_cond_broadcastAtom.bytes.length),
    (prodconsQueuePl.atomAddr mt_spawnAtom.id,            mt_spawnAtom.bytes.length),
    -- 4 program code atoms
    (prodconsQueuePl.atomAddr summarize_bytesAtom.id,     summarize_bytesAtom.bytes.length),
    (prodconsQueuePl.atomAddr producer_workerAtom.id,     producer_workerAtom.bytes.length),
    (prodconsQueuePl.atomAddr consumer_workerAtom.id,     consumer_workerAtom.bytes.length),
    (prodconsQueuePl.atomAddr c_mainAtom.id,              c_mainAtom.bytes.length),
    -- 17 `.bss` data atoms
    (prodconsQueuePl.atomAddr g_q_muAtom.id,              g_q_muAtom.size),
    (prodconsQueuePl.atomAddr g_q_countAtom.id,           g_q_countAtom.size),
    (prodconsQueuePl.atomAddr g_not_fullAtom.id,          g_not_fullAtom.size),
    (prodconsQueuePl.atomAddr g_q_tailAtom.id,            g_q_tailAtom.size),
    (prodconsQueuePl.atomAddr g_dataAtom.id,              g_dataAtom.size),
    (prodconsQueuePl.atomAddr g_qAtom.id,                 g_qAtom.size),
    (prodconsQueuePl.atomAddr g_not_emptyAtom.id,         g_not_emptyAtom.size),
    (prodconsQueuePl.atomAddr g_prod_doneAtom.id,         g_prod_doneAtom.size),
    (prodconsQueuePl.atomAddr g_wgAtom.id,                g_wgAtom.size),
    (prodconsQueuePl.atomAddr g_q_headAtom.id,            g_q_headAtom.size),
    (prodconsQueuePl.atomAddr g_res_muAtom.id,            g_res_muAtom.size),
    (prodconsQueuePl.atomAddr g_tot_chunksAtom.id,        g_tot_chunksAtom.size),
    (prodconsQueuePl.atomAddr g_tot_bytesAtom.id,         g_tot_bytesAtom.size),
    (prodconsQueuePl.atomAddr g_tot_sumAtom.id,           g_tot_sumAtom.size),
    (prodconsQueuePl.atomAddr g_tot_xorAtom.id,           g_tot_xorAtom.size),
    (prodconsQueuePl.atomAddr g_argsAtom.id,              g_argsAtom.size),
    (prodconsQueuePl.atomAddr g_stacksAtom.id,            g_stacksAtom.size) ]

private theorem carvedIntervals_disjoint :
    AtomSep.ObjLink.rangesDisjointIn carvedIntervals STACK_BASE_MIN = true := by
  decide +kernel

/-! ## 3. Runtime Code Assembly from Realized `CodeAtom`s -/

private theorem runtimeCode_from_carved
    {img : ElfImage} {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : Arm64.State}
    (hparse : ElfImage.parse prodconsQueueBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0) :
    (mtCpuLse (Extra := MtStdExtra) ∗ᵢ
     ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_read_stdin_limitAtom.id) mt_read_stdin_limitAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr startAtom.id) startAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_mutex_initAtom.id) mt_mutex_initAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_mutex_lockAtom.id) mt_mutex_lockAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_mutex_unlockAtom.id) mt_mutex_unlockAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_wg_initAtom.id) mt_wg_initAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_wg_addAtom.id) mt_wg_addAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_wg_doneAtom.id) mt_wg_doneAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_wg_waitAtom.id) mt_wg_waitAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_cond_initAtom.id) mt_cond_initAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_cond_waitAtom.id) mt_cond_waitAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_cond_signalAtom.id) mt_cond_signalAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_cond_broadcastAtom.id) mt_cond_broadcastAtom.bytes.length))) ∗ᵢ
     ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr mt_spawnAtom.id) mt_spawnAtom.bytes.length)))) ⊢
      (miniThreadRTImpl (Extra := MtStdExtra) prodconsQueueAddrs).RuntimeCode := by
  have hSlRead   : prodconsQueueMtReadStdinLimitSlice = (prodconsQueueBytes.drop 0x1d8).take mt_read_stdin_limitAtom.bytes.length := by decide +kernel
  have hSlStart  : prodconsQueueStartSlice            = (prodconsQueueBytes.drop 0x214).take startAtom.bytes.length               := by decide +kernel
  have hSlMuInit : prodconsQueueMtMutexInitSlice      = (prodconsQueueBytes.drop 0x224).take mt_mutex_initAtom.bytes.length       := by decide +kernel
  have hSlMuLock : prodconsQueueMtMutexLockSlice      = (prodconsQueueBytes.drop 0x22c).take mt_mutex_lockAtom.bytes.length       := by decide +kernel
  have hSlMuUnl  : prodconsQueueMtMutexUnlockSlice    = (prodconsQueueBytes.drop 0x23c).take mt_mutex_unlockAtom.bytes.length     := by decide +kernel
  have hSlWgInit : prodconsQueueMtWgInitSlice         = (prodconsQueueBytes.drop 0x244).take mt_wg_initAtom.bytes.length          := by decide +kernel
  have hSlWgAdd  : prodconsQueueMtWgAddSlice          = (prodconsQueueBytes.drop 0x24c).take mt_wg_addAtom.bytes.length           := by decide +kernel
  have hSlWgDone : prodconsQueueMtWgDoneSlice         = (prodconsQueueBytes.drop 0x254).take mt_wg_doneAtom.bytes.length          := by decide +kernel
  have hSlWgWait : prodconsQueueMtWgWaitSlice         = (prodconsQueueBytes.drop 0x278).take mt_wg_waitAtom.bytes.length          := by decide +kernel
  have hSlCInit  : prodconsQueueMtCondInitSlice       = (prodconsQueueBytes.drop 0x2a4).take mt_cond_initAtom.bytes.length        := by decide +kernel
  have hSlCWait  : prodconsQueueMtCondWaitSlice       = (prodconsQueueBytes.drop 0x2ac).take mt_cond_waitAtom.bytes.length        := by decide +kernel
  have hSlCSig   : prodconsQueueMtCondSignalSlice     = (prodconsQueueBytes.drop 0x2f0).take mt_cond_signalAtom.bytes.length      := by decide +kernel
  have hSlCBcast : prodconsQueueMtCondBroadcastSlice  = (prodconsQueueBytes.drop 0x30c).take mt_cond_broadcastAtom.bytes.length   := by decide +kernel
  have hSlSpawn  : prodconsQueueMtSpawnSlice          = (prodconsQueueBytes.drop 0x328).take mt_spawnAtom.bytes.length            := by decide +kernel
  have realOf : ∀ {off : Nat} {a : AtomSep.ObjLink.CodeAtom} {sl : List (BitVec 8)},
      AtomSep.ObjLink.checkPhdrSliceCodeAtom prodconsQueueHdrBytes off a prodconsQueuePl sl = true →
      AtomSep.ObjLink.codeAtomRealizesSlice a prodconsQueuePl sl = true := fun h => by
    unfold AtomSep.ObjLink.checkPhdrSliceCodeAtom at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hrealRead := realOf prodconsQueue_mt_read_stdin_limit_slice_ok
  have hrealStart := realOf prodconsQueue_start_slice_ok
  have hrealMuInit := realOf prodconsQueue_mt_mutex_init_slice_ok
  have hrealMuLock := realOf prodconsQueue_mt_mutex_lock_slice_ok
  have hrealMuUnl := realOf prodconsQueue_mt_mutex_unlock_slice_ok
  have hrealWgInit := realOf prodconsQueue_mt_wg_init_slice_ok
  have hrealWgAdd := realOf prodconsQueue_mt_wg_add_slice_ok
  have hrealWgDone := realOf prodconsQueue_mt_wg_done_slice_ok
  have hrealWgWait := realOf prodconsQueue_mt_wg_wait_slice_ok
  have hrealCInit := realOf prodconsQueue_mt_cond_init_slice_ok
  have hrealCWait := realOf prodconsQueue_mt_cond_wait_slice_ok
  have hrealCSig := realOf prodconsQueue_mt_cond_signal_slice_ok
  have hrealCBcast := realOf prodconsQueue_mt_cond_broadcast_slice_ok
  have hrealSpawn := realOf prodconsQueue_mt_spawn_slice_ok
  rw [mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlRead prodconsQueue_mt_read_stdin_limit_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlStart prodconsQueue_start_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlMuInit prodconsQueue_mt_mutex_init_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlMuLock prodconsQueue_mt_mutex_lock_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlMuUnl prodconsQueue_mt_mutex_unlock_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlWgInit prodconsQueue_mt_wg_init_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlWgAdd prodconsQueue_mt_wg_add_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlWgDone prodconsQueue_mt_wg_done_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlWgWait prodconsQueue_mt_wg_wait_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlCInit prodconsQueue_mt_cond_init_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlCWait prodconsQueue_mt_cond_wait_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlCSig prodconsQueue_mt_cond_signal_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlCBcast prodconsQueue_mt_cond_broadcast_slice_ok,
      mtMemPool_of_checkPhdrSliceCodeAtom hparse hload prodconsQueue_hdr_eq hSlSpawn prodconsQueue_mt_spawn_slice_ok]
  refine Entails.trans ?_ (runtimeCode_of_atoms (Extra := MtStdExtra) prodconsQueueAddrs)
  rw [mtRuntimeCodeFromAtoms_eq]
  simp only [prodconsQueueAddrs, mtOptCode_none, mtOptCodeBound_none,
    mtOptSortU64Slot_none, mtOptChanSendSlot_none, mtOptChanRecvSlot_none,
    mtOptChanCloseSlot_none, mtOptBarrierWaitSlot_none]
  mt_start as ⟨#hLse, ⟨⟨hRead, _⟩, ⟨⟨hStart, _⟩, ⟨⟨hMuInit, _⟩, ⟨⟨#hMuLock, _⟩, ⟨⟨#hMuUnl, _⟩,
    ⟨⟨hWgInit, _⟩, ⟨⟨hWgAdd, _⟩, ⟨⟨hWgDone, _⟩, ⟨⟨hWgWait, _⟩,
    ⟨⟨hCInit, _⟩, ⟨⟨hCWait, _⟩, ⟨⟨hCSig, _⟩, ⟨⟨hCBcast, _⟩, ⟨hSpawn, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  mt_splitl []; · mt_exact hLse
  have hSlotStart : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr startAtom.id) prodconsQueueStartSlice)) ⊢
      mtStartSlot startPc cMainPc := by
    have h := mtStartSlot_of_codeAtom (Extra := MtStdExtra) (sym := "c_main") hrealStart
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr startAtom.id = startPc by decide,
                show prodconsQueuePl.symAddr "c_main" = cMainPc by decide] using h
  have hSlotRead : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_read_stdin_limitAtom.id) prodconsQueueMtReadStdinLimitSlice)) ⊢
      mtOptCode (some readStdinPc) MtImplWords.readStdinLimit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.readStdinLimit)
      hrealRead (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_read_stdin_limitAtom.id = readStdinPc by decide] using h
  have hSlotSpawn : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_spawnAtom.id) prodconsQueueMtSpawnSlice)) ⊢
      mtOptCode (some spawnPc) MtImplWords.spawn := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.spawn)
      hrealSpawn (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_spawnAtom.id = spawnPc by decide] using h
  have hSlotMuInit : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_mutex_initAtom.id) prodconsQueueMtMutexInitSlice)) ⊢
      mtOptCode (some mutexInitPc) MtImplWords.mutexInit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.mutexInit)
      hrealMuInit (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_mutex_initAtom.id = mutexInitPc by decide] using h
  have hSlotMuLock : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_mutex_lockAtom.id) prodconsQueueMtMutexLockSlice)) ⊢
      mtOptCode (some mutexLockPc) MtImplWords.mutexLock := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.mutexLock)
      hrealMuLock (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_mutex_lockAtom.id = mutexLockPc by decide] using h
  have hSlotMuUnl : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_mutex_unlockAtom.id) prodconsQueueMtMutexUnlockSlice)) ⊢
      mtOptCode (some mutexUnlockPc) MtImplWords.mutexUnlock := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.mutexUnlock)
      hrealMuUnl (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_mutex_unlockAtom.id = mutexUnlockPc by decide] using h
  have hSlotWgInit : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_wg_initAtom.id) prodconsQueueMtWgInitSlice)) ⊢
      mtOptCode (some wgInitPc) MtImplWords.wgInit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.wgInit)
      hrealWgInit (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_wg_initAtom.id = wgInitPc by decide] using h
  have hSlotWgAdd : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_wg_addAtom.id) prodconsQueueMtWgAddSlice)) ⊢
      mtOptCode (some wgAddPc) MtImplWords.wgAdd := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.wgAdd)
      hrealWgAdd (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_wg_addAtom.id = wgAddPc by decide] using h
  have hSlotWgDone : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_wg_doneAtom.id) prodconsQueueMtWgDoneSlice)) ⊢
      mtOptCode (some wgDonePc) MtImplWords.wgDone := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.wgDone)
      hrealWgDone (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_wg_doneAtom.id = wgDonePc by decide] using h
  have hSlotWgWait : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_wg_waitAtom.id) prodconsQueueMtWgWaitSlice)) ⊢
      mtOptCode (some wgWaitPc) MtImplWords.wgWait := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.wgWait)
      hrealWgWait (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_wg_waitAtom.id = wgWaitPc by decide] using h
  have hSlotCInit : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_cond_initAtom.id) prodconsQueueMtCondInitSlice)) ⊢
      mtOptCode (some condInitPc) MtImplWords.condInit := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.condInit)
      hrealCInit (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_cond_initAtom.id = condInitPc by decide] using h
  have hSlotCWait :
      (ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_cond_waitAtom.id) prodconsQueueMtCondWaitSlice)) ∗ᵢ
       ownMtFrag (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_mutex_unlockAtom.id) prodconsQueueMtMutexUnlockSlice)) ∗ᵢ
       ownMtFrag (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_mutex_lockAtom.id) prodconsQueueMtMutexLockSlice))) ⊢
      mtOptCondWaitSlot (some condWaitPc) := by
    have h := mtCondWaitSlot_of_codeAtom (Extra := MtStdExtra) hrealCWait hrealMuUnl hrealMuLock
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_cond_waitAtom.id = condWaitPc by decide] using h
  have hSlotCSig : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_cond_signalAtom.id) prodconsQueueMtCondSignalSlice)) ⊢
      mtOptCode (some condSignalPc) MtImplWords.condSignal := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.condSignal)
      hrealCSig (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_cond_signalAtom.id = condSignalPc by decide] using h
  have hSlotCBcast : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fragCodeAt (prodconsQueuePl.atomAddr mt_cond_broadcastAtom.id) prodconsQueueMtCondBroadcastSlice)) ⊢
      mtOptCode (some condBroadcastPc) MtImplWords.condBroadcast := by
    have h := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.condBroadcast)
      hrealCBcast (by decide) (by decide) (by decide)
    simpa only [show prodconsQueuePl.atomAddr mt_cond_broadcastAtom.id = condBroadcastPc by decide] using h
  -- Split into the 3 groups of mtRuntimeCodeFromAtoms_eq
  mt_splitl [hStart, hRead, hSpawn]
  · mt_splitl [hStart]; · mt_apply hSlotStart; mt_exact hStart
    mt_splitl [hRead]; · mt_apply hSlotRead; mt_exact hRead
    mt_splitl [hSpawn]; · mt_apply hSlotSpawn; mt_exact hSpawn
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_frame
  mt_splitl [hMuInit, hWgInit, hWgAdd, hWgDone, hWgWait]
  · mt_splitl [hMuInit]; · mt_apply hSlotMuInit; mt_exact hMuInit
    mt_splitl []; · mt_apply hSlotMuLock; mt_exact hMuLock
    mt_splitl []; · mt_apply hSlotMuUnl; mt_exact hMuUnl
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl []; · mt_frame
    mt_splitl [hWgInit]; · mt_apply hSlotWgInit; mt_exact hWgInit
    mt_splitl [hWgAdd]; · mt_apply hSlotWgAdd; mt_exact hWgAdd
    mt_splitl [hWgDone]; · mt_apply hSlotWgDone; mt_exact hWgDone
    mt_apply hSlotWgWait; mt_exact hWgWait
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_splitl [hCInit]; · mt_apply hSlotCInit; mt_exact hCInit
  mt_splitl [hCWait]
  · mt_apply hSlotCWait
    mt_splitl [hCWait]; · mt_exact hCWait
    mt_splitl []; · mt_exact hMuUnl
    mt_exact hMuLock
  mt_splitl [hCSig]; · mt_apply hSlotCSig; mt_exact hCSig
  mt_splitl [hCBcast]; · mt_apply hSlotCBcast; mt_exact hCBcast
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_splitl []; · mt_frame
  mt_frame

/-! ## 4. Main Closed Whole-Binary Theorem -/

/-- Closed whole-binary multi-threaded panic-freedom theorem for `prodcons_queue_c.elf`. -/
public theorem prodconsQueue_panicFree : CaseStudies.MiniThreadRT.ProdconsQueuePanicFreeStmt := by
  unfold ProdconsQueuePanicFreeStmt MtPanicFreeStmt MtPre
  obtain ⟨img, hparse, hentry, hbrk⟩ := prodconsQueue_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MtStdExtra) (img := img)
    (post := MtPanicFreePost) MtCpuPre .gib64 hparse hbrk fun cpu inputs s0 hcpu hvalid _hauxv hload => ?_
  suffices hGoal :
      (ownMtFrag (Extra := MtStdExtra) (atTid mainTid (fullStateFragAtConc .gib64 s0)) ∗ᵢ
       mtCpuProfileOwn cpu ∗ᵢ
       singleThread (.own 1) ∗ᵢ erasedTrace ∗ᵢ exclMonAt mainTid none) ⊢
        Iris.FUpd.fupd ⊤ ⊤ (wpStop Program.pureMem (termStop MtPanicFreeExitPhi) mainTid ⊤ startPc) by
    rw [hentry]
    refine hGoal.trans (Iris.fupd_mono (wpStop_mono ?_ mainTid ⊤ startPc))
    intro ms tr hstop
    rcases hstop with ⟨term, ht, hphi⟩
    refine ⟨term, ht, ?_⟩
    cases term with
    | exited out => exact ⟨hphi, trivial⟩
    | oom _ => exact hphi
  let rt : MiniThreadRTIface MtStdExtra prodconsQueueAddrs :=
    miniThreadRTImpl (Extra := MtStdExtra) prodconsQueueAddrs
  obtain ⟨_, _, _, hsp16, hstkAvail, _, _, _, _, _, _, _⟩ :=
    elfLoadState_state_props hvalid hbrk hload
  -- Carve all 35 intervals out of the lower pool + 112B main stack out of the upper pool
  have hExtract := loadState_fullStateFragAtConc_extract_with_stdin (Extra := MtStdExtra) .gib64 hvalid hbrk hload
  have hMainStk := loadState_mainStack_ptsToBytes (Extra := MtStdExtra) hvalid hbrk hload 112 (by omega)
  have hCarve := mtMemPool_carve_below (Extra := MtStdExtra) (m := s0.mem) (ivs := carvedIntervals)
    (bound := STACK_BASE_MIN) (by decide) carvedIntervals_disjoint
  -- Program code conversions
  have hSumC : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr summarize_bytesAtom.id) summarize_bytesAtom.bytes.length))) ⊢
      codeWords summarizeBytesPc summarizeBytesWords := by
    have hSl : prodconsQueueSummarizeBytesSlice = (prodconsQueueBytes.drop 0x370).take summarize_bytesAtom.bytes.length := by decide +kernel
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload prodconsQueue_hdr_eq hSl prodconsQueue_summarize_bytes_slice_ok
    simpa only [show prodconsQueuePl.atomAddr summarize_bytesAtom.id = summarizeBytesPc by decide,
                prodconsQueue_summarizeBytes_words_eq] using h
  have hProdC : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr producer_workerAtom.id) producer_workerAtom.bytes.length))) ⊢
      codeWords producerWorkerPc producerWorkerWords := by
    have hSl : prodconsQueueProducerWorkerSlice = (prodconsQueueBytes.drop 0x3a8).take producer_workerAtom.bytes.length := by decide +kernel
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload prodconsQueue_hdr_eq hSl prodconsQueue_producer_worker_slice_ok
    simpa only [show prodconsQueuePl.atomAddr producer_workerAtom.id = producerWorkerPc by decide,
                prodconsQueue_producerWorker_words_eq] using h
  have hConsC : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr consumer_workerAtom.id) consumer_workerAtom.bytes.length))) ⊢
      codeWords consumerWorkerPc consumerWorkerWords := by
    have hSl : prodconsQueueConsumerWorkerSlice = (prodconsQueueBytes.drop 0x4d8).take consumer_workerAtom.bytes.length := by decide +kernel
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload prodconsQueue_hdr_eq hSl prodconsQueue_consumer_worker_slice_ok
    simpa only [show prodconsQueuePl.atomAddr consumer_workerAtom.id = consumerWorkerPc by decide,
                prodconsQueue_consumerWorker_words_eq] using h
  have hMainC : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr c_mainAtom.id) c_mainAtom.bytes.length))) ⊢
      codeWords cMainPc cMainWords := by
    have hSl : prodconsQueueCMainSlice = (prodconsQueueBytes.drop 0x64c).take c_mainAtom.bytes.length := by decide +kernel
    have h := mtOwnCodeWords_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) hparse hload prodconsQueue_hdr_eq hSl prodconsQueue_c_main_slice_ok
    simpa only [show prodconsQueuePl.atomAddr c_mainAtom.id = cMainPc by decide,
                prodconsQueue_cMain_words_eq] using h
  -- `.bss` data conversions
  have hBss32 : ∀ (atom : AtomSep.ObjLink.ObjDataAtom) (addr : BitVec 64),
      AtomSep.ObjLink.checkPhdrBssDataAtom prodconsQueueHdrBytes atom prodconsQueuePl = true →
      prodconsQueuePl.atomAddr atom.id = addr → atom.size = 4 →
      ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr atom.id) atom.size))) ⊢
        ptsTo32 addr (.own 1) 0#32 := by
    intro atom addr hchk haddr hsz
    rw [mtMemPool_of_checkPhdrBssDataAtom hparse hload prodconsQueue_hdr_eq hchk, haddr, hsz]
    rw [ptsTo32_zero_of_ptsToBytes_replicate4]
  have hBss64 : ∀ (atom : AtomSep.ObjLink.ObjDataAtom) (addr : BitVec 64),
      AtomSep.ObjLink.checkPhdrBssDataAtom prodconsQueueHdrBytes atom prodconsQueuePl = true →
      prodconsQueuePl.atomAddr atom.id = addr → atom.size = 8 →
      ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr atom.id) atom.size))) ⊢
        ptsTo64 addr (.own 1) 0#64 := by
    intro atom addr hchk haddr hsz
    rw [mtMemPool_of_checkPhdrBssDataAtom hparse hload prodconsQueue_hdr_eq hchk, haddr, hsz]
    rw [ptsTo64_zero_of_ptsToBytes_replicate8]
  have hBssBytes : ∀ (atom : AtomSep.ObjLink.ObjDataAtom) (addr : BitVec 64) (n : Nat),
      AtomSep.ObjLink.checkPhdrBssDataAtom prodconsQueueHdrBytes atom prodconsQueuePl = true →
      prodconsQueuePl.atomAddr atom.id = addr → atom.size = n →
      ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (mtRangeDom (prodconsQueuePl.atomAddr atom.id) atom.size))) ⊢
        ptsToBytes addr (.own 1) (List.replicate n 0#8) := by
    intro atom addr n hchk haddr hsz
    rw [mtMemPool_of_checkPhdrBssDataAtom hparse hload prodconsQueue_hdr_eq hchk, haddr, hsz]
  -- Start IPM proof!
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hTr, hM⟩⟩⟩⟩
  mt_modintro
  mt_apply (entails_cut hExtract); mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hStdin, ⟨hStdout, ⟨hStderr, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hPoolSplit : ownMtFrag (Extra := MtStdExtra) (atTid mainTid (mtMemPoolFrag s0.mem (fun _ => true))) ⊢
      (ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)))) ∗ᵢ
       ownMtFrag (atTid mainTid (mtMemPoolFrag s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))))) := by
    rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN]
  mt_apply (entails_cut hPoolSplit); mt_splitl [hPool]; · mt_exact hPool
  mt_intro ⟨hLow, hHigh⟩
  mt_apply (entails_cut hMainStk); mt_splitl [hHigh]; · mt_exact hHigh
  mt_intro hStk112
  dsimp only [carvedIntervals, List.map, sepBigMt] at hCarve
  mt_apply (entails_cut hCarve); mt_splitl [hLow]; · mt_exact hLow
  mt_intro ⟨pRead, ⟨pStart, ⟨pMuInit, ⟨pMuLock, ⟨pMuUnl, ⟨pWgInit, ⟨pWgAdd, ⟨pWgDone, ⟨pWgWait,
    ⟨pCInit, ⟨pCWait, ⟨pCSig, ⟨pCBcast, ⟨pSpawn,
    ⟨pSum, ⟨pProd, ⟨pCons, ⟨pMain,
    ⟨bQMu, ⟨bQCount, ⟨bNF, ⟨bQTail, ⟨bData, ⟨bQ, ⟨bNE, ⟨bPD, ⟨bWg, ⟨bQHead, ⟨bResMu,
    ⟨bTC, ⟨bTB, ⟨bTS, ⟨bTX, ⟨bArgs, ⟨bStacks, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Build rt.RuntimeCode
  mt_apply (entails_cut (runtimeCode_from_carved hparse hload))
  mt_splitl [pRead, pStart, pMuInit, pMuLock, pMuUnl, pWgInit, pWgAdd, pWgDone, pWgWait,
    pCInit, pCWait, pCSig, pCBcast, pSpawn]
  · mt_splitl []; · mt_apply (mtCpuLse_of_profile (Extra := MtStdExtra) hcpu.2); mt_exact hCpu
    mt_splitl [pRead]; · mt_exact pRead
    mt_splitl [pStart]; · mt_exact pStart
    mt_splitl [pMuInit]; · mt_exact pMuInit
    mt_splitl [pMuLock]; · mt_exact pMuLock
    mt_splitl [pMuUnl]; · mt_exact pMuUnl
    mt_splitl [pWgInit]; · mt_exact pWgInit
    mt_splitl [pWgAdd]; · mt_exact pWgAdd
    mt_splitl [pWgDone]; · mt_exact pWgDone
    mt_splitl [pWgWait]; · mt_exact pWgWait
    mt_splitl [pCInit]; · mt_exact pCInit
    mt_splitl [pCWait]; · mt_exact pCWait
    mt_splitl [pCSig]; · mt_exact pCSig
    mt_splitl [pCBcast]; · mt_exact pCBcast
    mt_exact pSpawn
  mt_intro #hRT
  -- Build 4 program codeWords
  mt_apply (entails_cut hSumC); mt_splitl [pSum]; · mt_exact pSum
  mt_intro #hSumCode
  mt_apply (entails_cut hProdC); mt_splitl [pProd]; · mt_exact pProd
  mt_intro #hProdCode
  mt_apply (entails_cut hConsC); mt_splitl [pCons]; · mt_exact pCons
  mt_intro #hConsCode
  mt_apply (entails_cut hMainC); mt_splitl [pMain]; · mt_exact pMain
  mt_intro #hMainCode
  -- Convert 17 `.bss` globals
  mt_apply (entails_cut (hBss32 g_q_muAtom gQMuAddr prodconsQueue_g_q_mu_bss_ok (by decide) (by decide))); mt_splitl [bQMu]; · mt_exact bQMu
  mt_intro hQMu
  mt_apply (entails_cut (hBss32 g_q_countAtom gQCountAddr prodconsQueue_g_q_count_bss_ok (by decide) (by decide))); mt_splitl [bQCount]; · mt_exact bQCount
  mt_intro hQCount
  mt_apply (entails_cut (hBss32 g_not_fullAtom gNotFullAddr prodconsQueue_g_not_full_bss_ok (by decide) (by decide))); mt_splitl [bNF]; · mt_exact bNF
  mt_intro hNF
  mt_apply (entails_cut (hBss32 g_q_tailAtom gQTailAddr prodconsQueue_g_q_tail_bss_ok (by decide) (by decide))); mt_splitl [bQTail]; · mt_exact bQTail
  mt_intro hQTail
  mt_apply (entails_cut (hBssBytes g_dataAtom gDataAddr 65536 prodconsQueue_g_data_bss_ok (by decide) (by decide))); mt_splitl [bData]; · mt_exact bData
  mt_intro hData
  mt_apply (entails_cut (hBssBytes g_qAtom gQAddr 128 prodconsQueue_g_q_bss_ok (by decide) (by decide))); mt_splitl [bQ]; · mt_exact bQ
  mt_intro hQ
  mt_apply (entails_cut (hBss32 g_not_emptyAtom gNotEmptyAddr prodconsQueue_g_not_empty_bss_ok (by decide) (by decide))); mt_splitl [bNE]; · mt_exact bNE
  mt_intro hNE
  mt_apply (entails_cut (hBss32 g_prod_doneAtom gProdDoneAddr prodconsQueue_g_prod_done_bss_ok (by decide) (by decide))); mt_splitl [bPD]; · mt_exact bPD
  mt_intro hPD
  mt_apply (entails_cut (hBss32 g_wgAtom gWgAddr prodconsQueue_g_wg_bss_ok (by decide) (by decide))); mt_splitl [bWg]; · mt_exact bWg
  mt_intro hWg
  mt_apply (entails_cut (hBss32 g_q_headAtom gQHeadAddr prodconsQueue_g_q_head_bss_ok (by decide) (by decide))); mt_splitl [bQHead]; · mt_exact bQHead
  mt_intro hQHead
  mt_apply (entails_cut (hBss32 g_res_muAtom gResMuAddr prodconsQueue_g_res_mu_bss_ok (by decide) (by decide))); mt_splitl [bResMu]; · mt_exact bResMu
  mt_intro hResMu
  mt_apply (entails_cut (hBss64 g_tot_chunksAtom gTotChunksAddr prodconsQueue_g_tot_chunks_bss_ok (by decide) (by decide))); mt_splitl [bTC]; · mt_exact bTC
  mt_intro hTC
  mt_apply (entails_cut (hBss64 g_tot_bytesAtom gTotBytesAddr prodconsQueue_g_tot_bytes_bss_ok (by decide) (by decide))); mt_splitl [bTB]; · mt_exact bTB
  mt_intro hTB
  mt_apply (entails_cut (hBss64 g_tot_sumAtom gTotSumAddr prodconsQueue_g_tot_sum_bss_ok (by decide) (by decide))); mt_splitl [bTS]; · mt_exact bTS
  mt_intro hTS
  mt_apply (entails_cut (hBss64 g_tot_xorAtom gTotXorAddr prodconsQueue_g_tot_xor_bss_ok (by decide) (by decide))); mt_splitl [bTX]; · mt_exact bTX
  mt_intro hTX
  mt_apply (entails_cut (hBssBytes g_argsAtom gArgsAddr 96 prodconsQueue_g_args_bss_ok (by decide) (by decide))); mt_splitl [bArgs]; · mt_exact bArgs
  mt_intro hArgs
  mt_apply (entails_cut (hBssBytes g_stacksAtom gStacksAddr 32768 prodconsQueue_g_stacks_bss_ok (by decide) (by decide))); mt_splitl [bStacks]; · mt_exact bStacks
  mt_intro hStacks
  -- Enter `_start` via `rt.start_spec_panicFree` -> `c_main_spec`!
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hTr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR hExitStart
  mt_apply (c_main_spec rt (stop := termStop MtPanicFreeExitPhi)
    (rb := { elfInitMachineRegs s0.sp with x30 := startPc + 4#64 })
    (stdinBs := inputs.stdin) (dqTp := .discard) (tp := 0#64) (sas := {}) (sm := 0#64)
    (mainStkBs := List.replicate 112 0#8) (dataInitBs := List.replicate 65536 0#8)
    (qInitBs := List.replicate 128 0#8) (argsInitBs := List.replicate 96 0#8)
    (stacksInitBs := List.replicate 32768 0#8)
    (oldQMu := 0#32) (oldQCount := 0#32) (oldNF := 0#32) (oldQTail := 0#32)
    (oldNE := 0#32) (oldPD := 0#32) (oldWg := 0#32) (oldQHead := 0#32) (oldResMu := 0#32)
    (oldTC := 0#64) (oldTB := 0#64) (oldTS := 0#64) (oldTX := 0#64)
    hsp16 List.length_replicate List.length_replicate List.length_replicate
    List.length_replicate List.length_replicate)
  mt_splitl []; · mt_exact hRT
  mt_splitl []; · mt_exact hSumCode
  mt_splitl []; · mt_exact hProdCode
  mt_splitl []; · mt_exact hConsCode
  mt_splitl []; · mt_exact hMainCode
  mt_splitl []; · mt_exact hTr
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hM]; · mt_exact hM
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hStdin]; · mt_exact hStdin
  mt_splitl [hStk112]; · mt_exact hStk112
  mt_splitl [hQMu]; · mt_exact hQMu
  mt_splitl [hQCount]; · mt_exact hQCount
  mt_splitl [hNF]; · mt_exact hNF
  mt_splitl [hQTail]; · mt_exact hQTail
  mt_splitl [hData]; · mt_exact hData
  mt_splitl [hQ]; · mt_exact hQ
  mt_splitl [hNE]; · mt_exact hNE
  mt_splitl [hPD]; · mt_exact hPD
  mt_splitl [hWg]; · mt_exact hWg
  mt_splitl [hQHead]; · mt_exact hQHead
  mt_splitl [hResMu]; · mt_exact hResMu
  mt_splitl [hTC]; · mt_exact hTC
  mt_splitl [hTB]; · mt_exact hTB
  mt_splitl [hTS]; · mt_exact hTS
  mt_splitl [hTX]; · mt_exact hTX
  mt_splitl [hArgs]; · mt_exact hArgs
  mt_splitl [hStacks]; · mt_exact hStacks
  mt_intro %rbEnd hRend
  mt_specialize hExitStart with %rbEnd %([]) %(.own 1) %(initFsState inputs).entries
    hRend hStdout hStderr hFs
  mt_exact hExitStart

end CaseStudies.MiniThreadRT.Proofs.Programs.ProdconsQueue
