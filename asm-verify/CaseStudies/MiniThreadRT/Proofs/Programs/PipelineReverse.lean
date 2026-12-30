/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top

import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.PipelineReverseAtoms
import CaseStudies.MiniThreadRT.Generated.PipelineReversePlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Interface
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseMemSteps
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseHelpers
import CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverseMain
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.Steps
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Concurrent.Lib.SeqLift
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Arm64.Process.FastElf

/-!
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `pipeline_reverse`

Links the parametric program proof (`c_main_spec` in `PipelineReverseMain`, proved over an
abstract `rt : MiniThreadRTIface Extra pipeAddrs`) with the sealed concrete runtime instantiation
`miniThreadRTImpl (Extra := MtStdExtra) pipeAddrs` via `ElfBridge` to prove
`CaseStudies.MiniThreadRT.PipelineReversePanicFreeStmt` for `pipeline_reverse_c.elf`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse

open Arm64 Arm64.Process
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open AtomSep.MtIris AtomSep.ObjLink
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.PipelineReverse
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. ELF Parse, File Slices, & Disjoint Carve Ranges -/

private abbrev pl : LinkPlacement := pipelineReversePl

private def pipelineReverseFastDesc : FastElfCore.FastElfDesc :=
  { entry     := addrStart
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
          regionSize := 0x35000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x35000
          nonAnonLen := 0 } ]
    brkStart  := 0x1055000#64 }

private theorem pipelineReverse_parse_ok :
    ∃ img, ElfImage.parse pipelineReverseBytes = .ok img ∧
      img.entry = addrStart ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := pipelineReverseBytes) (desc := pipelineReverseFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev pipelineReverseAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, pipelineReverseHdrBytes)
  , (0x1f4, pipelineReverseMtReadStdinLimitSlice)
  , (0x230, pipelineReverseStartSlice)
  , (0x240, pipelineReverseMtMemeqSlice)
  , (0x26c, pipelineReverseMtMutexLockSlice)
  , (0x27c, pipelineReverseMtMutexUnlockSlice)
  , (0x284, pipelineReverseMtChanInitSlice)
  , (0x298, pipelineReverseMtChanSendSlice)
  , (0x36c, pipelineReverseMtChanRecvSlice)
  , (0x444, pipelineReverseMtChanCloseSlice)
  , (0x48c, pipelineReverseMtSpawnSlice)
  , (0x4d4, pipelineReverseReverseBytesSlice)
  , (0x50c, pipelineReverseStage1FnSlice)
  , (0x5e8, pipelineReverseStage2FnSlice)
  , (0x670, pipelineReverseCMainSlice) ]

private theorem pipelineReverse_allSlices_ok :
    FastElfCore.checkSortedSubslices pipelineReverseBytes pipelineReverseAllSlices = true := by
  exact_refl_true

private theorem pipelineReverse_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ pipelineReverseAllSlices) (hlen : sl.length = len) :
    sl = (pipelineReverseBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound pipelineReverse_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem pipelineReverse_hdr_eq :
    pipelineReverseHdrBytes = pipelineReverseBytes.take (64 + 56 * 5) := by
  simpa using pipelineReverse_slice_eq (off := 0) (sl := pipelineReverseHdrBytes) (len := 344)
    (by simp) (by decide +kernel)

private abbrev pipelineReverseCarveRanges : List (BitVec 64 × Nat) :=
  [ (addrReadStdin, mt_read_stdin_limitAtom.bytes.length)
  , (addrStart,     startAtom.bytes.length)
  , (addrMemeq,     mt_memeqAtom.bytes.length)
  , (addrLock,      mt_mutex_lockAtom.bytes.length)
  , (addrUnlock,    mt_mutex_unlockAtom.bytes.length)
  , (addrChanInit,  mt_chan_initAtom.bytes.length)
  , (addrChanSend,  mt_chan_sendAtom.bytes.length)
  , (addrChanRecv,  mt_chan_recvAtom.bytes.length)
  , (addrChanClose, mt_chan_closeAtom.bytes.length)
  , (addrSpawn,     mt_spawnAtom.bytes.length)
  , (addrRevBytes,  reverse_bytesAtom.bytes.length)
  , (addrStage1,    stage1_fnAtom.bytes.length)
  , (addrStage2,    stage2_fnAtom.bytes.length)
  , (addrCMain,     c_mainAtom.bytes.length)
  , (addrCh1,       g_ch1Atom.size)
  , (addrCh2,       g_ch2Atom.size)
  , (addrData,      g_dataAtom.size)
  , (addrCh1Buf,    g_ch1_bufAtom.size)
  , (addrCh2Buf,    g_ch2_bufAtom.size)
  , (addrCtx,       g_ctxAtom.size)
  , (addrWork,      g_workAtom.size)
  , (addrStack1,    g_stack1Atom.size)
  , (addrStack2,    g_stack2Atom.size)
  , (addrOut,       g_outAtom.size) ]

private theorem pipelineReverse_carve_disjoint :
    rangesDisjointIn pipelineReverseCarveRanges STACK_BASE_MIN = true := by
  exact_refl_true

/-! ## 2. Whole-Binary Panic-Freedom Theorem (`ElfBridge` + Sealed `miniThreadRTImpl`) -/

/-- Whole-binary multi-threaded panic-freedom for `pipeline_reverse_c.elf`. -/
public theorem pipelineReverse_panicFree :
    CaseStudies.MiniThreadRT.PipelineReversePanicFreeStmt := by
  obtain ⟨img, hparse, hentry, hbrk⟩ := pipelineReverse_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := MtStdExtra) MtCpuPre .gib64 hparse hbrk ?_
  intro cpu inputs s0 hcpu hvalid _hauxv hload
  rw [hentry]
  have hprops := elfLoadState_state_props hvalid hbrk hload
  have hsp16 : s0.sp.toNat % 16 = 0 := hprops.2.2.2.1
  have hstk_avail : 112 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    have := hprops.2.2.2.2.1; omega
  have hhdr := pipelineReverse_hdr_eq
  have hsl_read   : pipelineReverseMtReadStdinLimitSlice = (pipelineReverseBytes.drop 0x1f4).take mt_read_stdin_limitAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_start  : pipelineReverseStartSlice            = (pipelineReverseBytes.drop 0x230).take startAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_memeq  : pipelineReverseMtMemeqSlice          = (pipelineReverseBytes.drop 0x240).take mt_memeqAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_lock   : pipelineReverseMtMutexLockSlice      = (pipelineReverseBytes.drop 0x26c).take mt_mutex_lockAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_unlock : pipelineReverseMtMutexUnlockSlice    = (pipelineReverseBytes.drop 0x27c).take mt_mutex_unlockAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_init   : pipelineReverseMtChanInitSlice       = (pipelineReverseBytes.drop 0x284).take mt_chan_initAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_send   : pipelineReverseMtChanSendSlice       = (pipelineReverseBytes.drop 0x298).take mt_chan_sendAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_recv   : pipelineReverseMtChanRecvSlice       = (pipelineReverseBytes.drop 0x36c).take mt_chan_recvAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_close  : pipelineReverseMtChanCloseSlice      = (pipelineReverseBytes.drop 0x444).take mt_chan_closeAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_spawn  : pipelineReverseMtSpawnSlice          = (pipelineReverseBytes.drop 0x48c).take mt_spawnAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_rev    : pipelineReverseReverseBytesSlice     = (pipelineReverseBytes.drop 0x4d4).take reverse_bytesAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_st1    : pipelineReverseStage1FnSlice         = (pipelineReverseBytes.drop 0x50c).take stage1_fnAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_st2    : pipelineReverseStage2FnSlice         = (pipelineReverseBytes.drop 0x5e8).take stage2_fnAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have hsl_main   : pipelineReverseCMainSlice            = (pipelineReverseBytes.drop 0x670).take c_mainAtom.bytes.length :=
    pipelineReverse_slice_eq (by simp) (by decide +kernel)
  have realOf : ∀ {off : Nat} {a : CodeAtom} {sl : List (BitVec 8)},
      checkPhdrSliceCodeAtom pipelineReverseHdrBytes off a pl sl = true →
      codeAtomRealizesSlice a pl sl = true := fun h => by
    unfold checkPhdrSliceCodeAtom at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hreal_read   := realOf pipelineReverse_mt_read_stdin_limit_slice_ok
  have hreal_start  := realOf pipelineReverse_start_slice_ok
  have hreal_memeq  := realOf pipelineReverse_mt_memeq_slice_ok
  have hreal_lock   := realOf pipelineReverse_mt_mutex_lock_slice_ok
  have hreal_unlock := realOf pipelineReverse_mt_mutex_unlock_slice_ok
  have hreal_init   := realOf pipelineReverse_mt_chan_init_slice_ok
  have hreal_send   := realOf pipelineReverse_mt_chan_send_slice_ok
  have hreal_recv   := realOf pipelineReverse_mt_chan_recv_slice_ok
  have hreal_close  := realOf pipelineReverse_mt_chan_close_slice_ok
  have hreal_spawn  := realOf pipelineReverse_mt_spawn_slice_ok
  have hreal_rev    := realOf pipelineReverse_reverse_bytes_slice_ok
  -- Code-atom → sealed `mtRuntimeCodeFromAtoms` slot bridges
  have hStartSlot := mtStartSlot_of_codeAtom (Extra := MtStdExtra) (sym := "c_main")
    hreal_start (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide)
  rw [show pl.atomAddr startAtom.id = addrStart by decide,
      show pl.symAddr "c_main" = addrCMain by decide] at hStartSlot
  have hReadSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.readStdinLimit)
    hreal_read (by decide) (by decide) (by decide +kernel)
  rw [show pl.atomAddr mt_read_stdin_limitAtom.id = addrReadStdin by decide] at hReadSlot
  have hSpawnSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.spawn)
    hreal_spawn (by decide) (by decide) (by decide +kernel)
  rw [show pl.atomAddr mt_spawnAtom.id = addrSpawn by decide] at hSpawnSlot
  have hMemeqSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.memeq)
    hreal_memeq (by decide) (by decide) (by decide +kernel)
  rw [show pl.atomAddr mt_memeqAtom.id = addrMemeq by decide] at hMemeqSlot
  have hInitSlot := mtCodeSlotBound_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := MtImplWords.chanInit) (n := 20)
    hreal_init (by decide) (by decide) (by decide +kernel) (by decide)
  rw [show pl.atomAddr mt_chan_initAtom.id = addrChanInit by decide] at hInitSlot
  have hSendSlot := mtChanSendSlot_of_codeAtom (Extra := MtStdExtra)
    hreal_send hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show pl.atomAddr mt_chan_sendAtom.id = addrChanSend by decide,
      show pl.atomAddr mt_mutex_lockAtom.id = addrLock by decide,
      show pl.atomAddr mt_mutex_unlockAtom.id = addrUnlock by decide] at hSendSlot
  have hRecvSlot := mtChanRecvSlot_of_codeAtom (Extra := MtStdExtra)
    hreal_recv hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show pl.atomAddr mt_chan_recvAtom.id = addrChanRecv by decide,
      show pl.atomAddr mt_mutex_lockAtom.id = addrLock by decide,
      show pl.atomAddr mt_mutex_unlockAtom.id = addrUnlock by decide] at hRecvSlot
  have hCloseSlot := mtChanCloseSlot_of_codeAtom (Extra := MtStdExtra)
    hreal_close hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [show pl.atomAddr mt_chan_closeAtom.id = addrChanClose by decide,
      show pl.atomAddr mt_mutex_lockAtom.id = addrLock by decide,
      show pl.atomAddr mt_mutex_unlockAtom.id = addrUnlock by decide] at hCloseSlot
  have hRev_cw := mtCodeSlot_of_noReloc_codeAtom (Extra := MtStdExtra) (ws := reverseBytesWords)
    hreal_rev (by decide) (by decide) (by decide +kernel)
  rw [show pl.atomAddr reverse_bytesAtom.id = addrRevBytes by decide, mtOptCode_some] at hRev_cw
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_modintro
  mt_apply (entails_cut_pipe (loadState_fullStateFragAtConc_extract_with_stdin (Extra := MtStdExtra) .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOutS, ⟨hErrS, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN]
  mt_cases hPool as ⟨hLo, hHi⟩
  mt_apply (entails_cut_pipe (loadState_mainStack_ptsToBytes (Extra := MtStdExtra) hvalid hbrk hload 112 hstk_avail))
  mt_splitl [hHi]; · mt_exact hHi
  mt_intro hMStk
  mt_apply (entails_cut_pipe (mtMemPool_carve_below (Extra := MtStdExtra) (m := s0.mem) (bound := STACK_BASE_MIN)
    (by decide) pipelineReverse_carve_disjoint))
  mt_splitl [hLo]; · mt_exact hLo
  mt_intro hCarved
  simp only [pipelineReverseCarveRanges, List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
  mt_cases hCarved as ⟨pRead, ⟨pStart, ⟨pMemeq, ⟨pLock, ⟨pUnlock, ⟨pInit, ⟨pSend, ⟨pRecv, ⟨pClose,
    ⟨pSpawn, ⟨pRev, ⟨pSt1, ⟨pSt2, ⟨pMain,
    ⟨pCh1, ⟨pCh2, ⟨pData, ⟨pCh1Buf, ⟨pCh2Buf, ⟨pCtx, ⟨pWork, ⟨pWStk1, ⟨pWStk2, ⟨pOut, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hRead_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_read   pipelineReverse_mt_read_stdin_limit_slice_ok
  have hStart_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_start  pipelineReverse_start_slice_ok
  have hMemeq_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_memeq  pipelineReverse_mt_memeq_slice_ok
  have hLock_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_lock   pipelineReverse_mt_mutex_lock_slice_ok
  have hUnlock_c := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_unlock pipelineReverse_mt_mutex_unlock_slice_ok
  have hInit_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_init   pipelineReverse_mt_chan_init_slice_ok
  have hSend_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_send   pipelineReverse_mt_chan_send_slice_ok
  have hRecv_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_recv   pipelineReverse_mt_chan_recv_slice_ok
  have hClose_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_close  pipelineReverse_mt_chan_close_slice_ok
  have hSpawn_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_spawn  pipelineReverse_mt_spawn_slice_ok
  have hRev_c    := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_rev    pipelineReverse_reverse_bytes_slice_ok
  have hSt1_c    := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_st1    pipelineReverse_stage1_fn_slice_ok
  have hSt2_c    := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_st2    pipelineReverse_stage2_fn_slice_ok
  have hMain_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr hsl_main   pipelineReverse_c_main_slice_ok
  have hCh1_b    := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_ch1_bss_ok
  have hCh2_b    := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_ch2_bss_ok
  have hData_b   := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_data_bss_ok
  have hCh1Buf_b := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_ch1_buf_bss_ok
  have hCh2Buf_b := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_ch2_buf_bss_ok
  have hCtx_b    := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_ctx_bss_ok
  have hWork_b   := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_work_bss_ok
  have hWStk1_b  := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_stack1_bss_ok
  have hWStk2_b  := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_stack2_bss_ok
  have hOut_b    := mtMemPool_of_checkPhdrBssDataAtom (Extra := MtStdExtra) (ePhnum := 5) hparse hload hhdr pipelineReverse_g_out_bss_ok
  rw [show pl.atomAddr mt_read_stdin_limitAtom.id = addrReadStdin by decide] at hRead_c
  rw [show pl.atomAddr startAtom.id = addrStart by decide] at hStart_c
  rw [show pl.atomAddr mt_memeqAtom.id = addrMemeq by decide] at hMemeq_c
  rw [show pl.atomAddr mt_mutex_lockAtom.id = addrLock by decide] at hLock_c
  rw [show pl.atomAddr mt_mutex_unlockAtom.id = addrUnlock by decide] at hUnlock_c
  rw [show pl.atomAddr mt_chan_initAtom.id = addrChanInit by decide] at hInit_c
  rw [show pl.atomAddr mt_chan_sendAtom.id = addrChanSend by decide] at hSend_c
  rw [show pl.atomAddr mt_chan_recvAtom.id = addrChanRecv by decide] at hRecv_c
  rw [show pl.atomAddr mt_chan_closeAtom.id = addrChanClose by decide] at hClose_c
  rw [show pl.atomAddr mt_spawnAtom.id = addrSpawn by decide] at hSpawn_c
  rw [show pl.atomAddr reverse_bytesAtom.id = addrRevBytes by decide] at hRev_c
  rw [show pl.atomAddr stage1_fnAtom.id = addrStage1 by decide, hsl_st1] at hSt1_c
  rw [show pl.atomAddr stage2_fnAtom.id = addrStage2 by decide, hsl_st2] at hSt2_c
  rw [show pl.atomAddr c_mainAtom.id = addrCMain by decide, hsl_main] at hMain_c
  rw [show pl.atomAddr g_ch1Atom.id = addrCh1 by decide] at hCh1_b
  rw [show pl.atomAddr g_ch2Atom.id = addrCh2 by decide] at hCh2_b
  rw [show pl.atomAddr g_dataAtom.id = addrData by decide] at hData_b
  rw [show pl.atomAddr g_ch1_bufAtom.id = addrCh1Buf by decide] at hCh1Buf_b
  rw [show pl.atomAddr g_ch2_bufAtom.id = addrCh2Buf by decide] at hCh2Buf_b
  rw [show pl.atomAddr g_ctxAtom.id = addrCtx by decide] at hCtx_b
  rw [show pl.atomAddr g_workAtom.id = addrWork by decide] at hWork_b
  rw [show pl.atomAddr g_stack1Atom.id = addrStack1 by decide] at hWStk1_b
  rw [show pl.atomAddr g_stack2Atom.id = addrStack2 by decide] at hWStk2_b
  rw [show pl.atomAddr g_outAtom.id = addrOut by decide] at hOut_b
  rw [hRead_c, hStart_c, hMemeq_c, hLock_c, hUnlock_c, hInit_c, hSend_c, hRecv_c, hClose_c,
      hSpawn_c, hRev_c, hSt1_c, hSt2_c, hMain_c,
      hCh1_b, hCh2_b, hData_b, hCh1Buf_b, hCh2Buf_b, hCtx_b, hWork_b, hWStk1_b, hWStk2_b, hOut_b]
  simp only [show stage1_fnAtom.bytes.length = 220 from rfl,
    show stage2_fnAtom.bytes.length = 136 from rfl,
    show c_mainAtom.bytes.length = 348 from rfl,
    show g_ch1Atom.size = 40 from rfl, show g_ch2Atom.size = 40 from rfl,
    show g_dataAtom.size = 65536 from rfl, show g_ch1_bufAtom.size = 96 from rfl,
    show g_ch2_bufAtom.size = 96 from rfl, show g_ctxAtom.size = 24 from rfl,
    show g_workAtom.size = 65536 from rfl, show g_stack1Atom.size = 8192 from rfl,
    show g_stack2Atom.size = 8192 from rfl, show g_outAtom.size = 65536 from rfl]
  mt_cases pRead as ⟨#pReadF, _⟩
  mt_cases pStart as ⟨#pStartF, _⟩
  mt_cases pMemeq as ⟨#pMemeqF, _⟩
  mt_cases pLock as ⟨#pLockF, _⟩
  mt_cases pUnlock as ⟨#pUnlockF, _⟩
  mt_cases pInit as ⟨#pInitF, _⟩
  mt_cases pSend as ⟨#pSendF, _⟩
  mt_cases pRecv as ⟨#pRecvF, _⟩
  mt_cases pClose as ⟨#pCloseF, _⟩
  mt_cases pSpawn as ⟨#pSpawnF, _⟩
  mt_cases pRev as ⟨#pRevF, _⟩
  mt_cases pSt1 as ⟨#hSt1, _⟩
  mt_cases pSt2 as ⟨#hSt2, _⟩
  mt_cases pMain as ⟨#hMain, _⟩
  -- Assemble sealed `(miniThreadRTImpl pipeAddrs).RuntimeCode` + `reverse_bytes` codeWords
  mt_apply (entails_cut_pipe hStartSlot); mt_splitl []; · mt_exact pStartF
  mt_intro #hSlStart
  mt_apply (entails_cut_pipe hReadSlot); mt_splitl []; · mt_exact pReadF
  mt_intro #hSlRead
  mt_apply (entails_cut_pipe hSpawnSlot); mt_splitl []; · mt_exact pSpawnF
  mt_intro #hSlSpawn
  mt_apply (entails_cut_pipe hMemeqSlot); mt_splitl []; · mt_exact pMemeqF
  mt_intro #hSlMemeq
  mt_apply (entails_cut_pipe hInitSlot); mt_splitl []; · mt_exact pInitF
  mt_intro #hSlInit
  mt_apply (entails_cut_pipe hSendSlot); mt_splitl []; · mt_frame
  mt_intro #hSlSend
  mt_apply (entails_cut_pipe hRecvSlot); mt_splitl []; · mt_frame
  mt_intro #hSlRecv
  mt_apply (entails_cut_pipe hCloseSlot); mt_splitl []; · mt_frame
  mt_intro #hSlClose
  mt_apply (entails_cut_pipe hRev_cw); mt_splitl []; · mt_exact pRevF
  mt_intro ⟨_, #hRev⟩
  mt_apply (entails_cut_pipe (runtimeCode_of_atoms (Extra := MtStdExtra) pipeAddrs))
  mt_splitl []
  · mt_splitl []
    · mt_apply (mtCpuLse_of_profile (Extra := MtStdExtra) hcpu.2); mt_exact hCpu
    rw [mtRuntimeCodeFromAtoms_eq]
    have hEmp : ∀ P : MtIPropFor MtStdExtra, iprop(emp ∗ P) = P :=
      fun _ => mtIProp_eq_of_bientails BI.emp_sep
    have hEmpR : ∀ P : MtIPropFor MtStdExtra, iprop(P ∗ emp) = P :=
      fun _ => mtIProp_eq_of_bientails BI.sep_emp
    simp only [pipeAddrs, mtOptCode_none, mtOptCodeBound_none, mtOptSortU64Slot_none,
      mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none, hEmp, hEmpR]
    mt_frame
  mt_intro #hRt
  -- Bridge `termStop MtPanicFreeExitPhi` to `ElfPartialRunsTo` stop predicate and invoke sealed `_start` + `c_main`
  mt_apply (wpStop_mono (Extra := MtStdExtra) (prog := Program.pureMem)
    (stop1 := termStop MtPanicFreeExitPhi)
    (stop2 := termStop (fun _ term _ => match term with
      | .exited out => MtPanicFreePost inputs out ∧ True
      | .oom _ => False))
    (fun ms tr h => by
      rcases h with ⟨term, hterm, hphi⟩
      cases term with
      | exited out => exact ⟨.exited out, hterm, ⟨hphi, trivial⟩⟩
      | oom _ => exact False.elim hphi)
    mainTid ⊤ addrStart)
  mt_apply ((miniThreadRTImpl (Extra := MtStdExtra) pipeAddrs).start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR hExitTail
  mt_apply (c_main_spec (Extra := MtStdExtra) (miniThreadRTImpl (Extra := MtStdExtra) pipeAddrs)
    (rb := { elfInitMachineRegs s0.sp with x30 := addrStart + 4#64 })
    (stdin := inputs.stdin) (stkBs := List.replicate 112 0#8)
    (by simpa [elfInitMachineRegs, AtomSep.Process.initMachineRegs] using hsp16) (by simp))
  mt_splitl []; · mt_exact hSt1
  mt_splitl []; · mt_exact hSt2
  mt_splitl []; · mt_exact hMain
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hRev
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hMStk]; · dsimp only [elfInitMachineRegs, AtomSep.Process.initMachineRegs]; mt_exact hMStk
  mt_splitl [pCh1]; · mt_exact pCh1
  mt_splitl [pCh2]; · mt_exact pCh2
  mt_splitl [pData]; · mt_exact pData
  mt_splitl [pCh1Buf]; · mt_exact pCh1Buf
  mt_splitl [pCh2Buf]; · mt_exact pCh2Buf
  mt_splitl [pCtx]; · mt_exact pCtx
  mt_splitl [pWork]; · mt_exact pWork
  mt_splitl [pWStk1]; · mt_exact pWStk1
  mt_splitl [pWStk2]; · mt_exact pWStk2
  mt_splitl [pOut]; · mt_exact pOut
  mt_intro %rb' hR'
  mt_specialize hExitTail with %rb' %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hR' hOutS hErrS hFs
  mt_exact hExitTail

end CaseStudies.MiniThreadRT.Proofs.Programs.PipelineReverse
