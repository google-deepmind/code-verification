/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.MiniThreadRT.Spec.Top
import CaseStudies.MiniThreadRT.Generated.MtAtoms
import CaseStudies.MiniThreadRT.Generated.GoroutinePipeAtoms
import CaseStudies.MiniThreadRT.Generated.GoroutinePipePlacement
import CaseStudies.MiniThreadRT.Proofs.Runtime.Impl
import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeHelpers
import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeProducer
import CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipeMain
import ProofLib.Arm64.Concurrent.Lib.Ipm
import ProofLib.Arm64.Concurrent.Lib.Ghost
import ProofLib.Arm64.Concurrent.Lib.ElfBridge
import ProofLib.Arm64.Object.ElfSlice
import ProofLib.Arm64.Process.ElfInit
import ProofLib.Core.Process.FastElfCore

/-!
# Whole-Binary Multi-Threaded Panic-Freedom Proof for `goroutine_pipe`

Closes `CaseStudies.MiniThreadRT.GoroutinePipePanicFreeStmt` by instantiating the parametric
`c_main_spec` (`GoroutinePipeMain.lean`) and `producer_fn_spec` (`GoroutinePipeProducer.lean`)
with the sealed runtime implementation `miniThreadRTImpl goroutinePipeAddrs` and carving all linked
ELF code and `.bss` atoms out of the loaded binary image via `ElfBridge`.
-/

set_option autoImplicit false
local stepindex Nat

namespace CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe

open Arm64 Arm64.Process
open AtomSep.MtIris AtomSep.ObjLink
open AtomSep (MachineRegs fragCodeAt fragStdin fragStdout fragStderr fragFsEntries fragSigAltStack fragSigMask)
open ProofLib.Arm64.Concurrent.Lib ProofLib.Arm64.Concurrent.Lib.Ipm
open CaseStudies.MiniThreadRT
open CaseStudies.MiniThreadRT.Mt
open CaseStudies.MiniThreadRT.GoroutinePipe
open CaseStudies.MiniThreadRT.Proofs.Runtime
open Iris Iris.BI

/-! ## 1. Ghost-Camera Stack, ELF Parse, & File Slices -/

/-- Camera stack for `goroutine_pipe`: prepends `GhostVarUR (Nat × Bool)` to `MtStdExtra`
    (which already provides `GhostVarUR Nat`, `AuthSetUR Nat`, and `ExclTokUR`). -/
private abbrev PipeExtra : Nat → Iris.GFunctor :=
  consExtra (GhostVarUR (Nat × Bool)) MtStdExtra

private abbrev pl : LinkPlacement := goroutinePipePl

private def mainDataIds : MainDataIds where
  gChId    := g_chAtomId
  gDataId  := g_dataAtomId
  gChBufId := g_ch_bufAtomId
  gCtxId   := g_ctxAtomId
  gStackId := g_stackAtomId
  gOutId   := g_outAtomId
  str0Id   := str1_1_off0AtomId
  str19Id  := str1_1_off19AtomId

private def goroutinePipeFastDesc : FastElfCore.FastElfDesc :=
  { entry     := startPc
    phdrVaddr := 0x1000040#64
    phent     := 56
    phnum     := 5
    segments  :=
      [ { start      := 0x1000000#64
          perm       := { r := true, w := false, x := false }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3608
          padLen     := 488
          nonAnonLen := 4096 }
      , { start      := 0x1010000#64
          perm       := { r := true, w := false, x := true }
          regionSize := 4096
          fileStart  := 0
          fileLen    := 3608
          padLen     := 488
          nonAnonLen := 4096 }
      , { start      := 0x1020000#64
          perm       := { r := true, w := true, x := false }
          regionSize := 0x23000
          fileStart  := 0
          fileLen    := 0
          padLen     := 0x23000
          nonAnonLen := 0 } ]
    brkStart  := 0x1043000#64 }

private theorem goroutinePipe_parse_ok :
    ∃ img, ElfImage.parse goroutinePipeBytes = .ok img ∧
      img.entry = startPc ∧ img.brkStart.toNat ≤ STACK_BASE_MIN := by
  obtain ⟨img, hparse, _, hentry, _, _, _, hbrk⟩ :=
    FastElfCore.parseFor_ok_of_fastCheckElfDesc (cfg := Arm64.Process.arm64ElfCfg)
      (bytes := goroutinePipeBytes) (desc := goroutinePipeFastDesc) (bound := STACK_BASE_MIN)
      (by exact_refl_true) (by decide)
  exact ⟨img, hparse, hentry, hbrk⟩

private noncomputable abbrev goroutinePipeAllSlices : List (Nat × List (BitVec 8)) :=
  [ (0, goroutinePipeHdrBytes)
  , (0x1f4, goroutinePipeMtReadStdinLimitSlice)
  , (0x230, goroutinePipeStartSlice)
  , (0x240, goroutinePipeMtMemeqSlice)
  , (0x26c, goroutinePipeMtMutexLockSlice)
  , (0x27c, goroutinePipeMtMutexUnlockSlice)
  , (0x284, goroutinePipeMtChanInitSlice)
  , (0x298, goroutinePipeMtChanSendSlice)
  , (0x36c, goroutinePipeMtChanRecvSlice)
  , (0x444, goroutinePipeMtChanCloseSlice)
  , (0x48c, goroutinePipeMtSpawnSlice)
  , (0x4d4, goroutinePipeProducerFnSlice)
  , (0x554, goroutinePipeCMainSlice) ]

private theorem goroutinePipe_allSlices_ok :
    FastElfCore.checkSortedSubslices goroutinePipeBytes goroutinePipeAllSlices = true := by
  exact_refl_true

private theorem goroutinePipe_slice_eq {off : Nat} {sl : List (BitVec 8)} {len : Nat}
    (hmem : (off, sl) ∈ goroutinePipeAllSlices) (hlen : sl.length = len) :
    sl = (goroutinePipeBytes.drop off).take len := by
  have h := (FastElfCore.checkSortedSubslices_mem_sound goroutinePipe_allSlices_ok hmem).2
  rw [← hlen]; exact h.symm

private theorem goroutinePipe_hdr_eq :
    goroutinePipeHdrBytes = goroutinePipeBytes.take (64 + 56 * 5) := by
  simpa using goroutinePipe_slice_eq (off := 0) (sl := goroutinePipeHdrBytes) (len := 344)
    (by simp) (by decide +kernel)

private abbrev goroutinePipeCarveRanges : List (BitVec 64 × Nat) :=
  [ (readStdinPc,   mt_read_stdin_limitAtom.bytes.length)
  , (startPc,       startAtom.bytes.length)
  , (memeqPc,       mt_memeqAtom.bytes.length)
  , (mutexLockPc,   mt_mutex_lockAtom.bytes.length)
  , (mutexUnlockPc, mt_mutex_unlockAtom.bytes.length)
  , (chanInitPc,    mt_chan_initAtom.bytes.length)
  , (chanSendPc,    mt_chan_sendAtom.bytes.length)
  , (chanRecvPc,    mt_chan_recvAtom.bytes.length)
  , (chanClosePc,   mt_chan_closeAtom.bytes.length)
  , (spawnPc,       mt_spawnAtom.bytes.length)
  , (prodPc,        producer_fnAtom.bytes.length)
  , (cMainPc,       c_mainAtom.bytes.length)
  , (gChAddr,       g_chAtom.size)
  , (gDataAddr,     g_dataAtom.size)
  , (gChBufAddr,    g_ch_bufAtom.size)
  , (gCtxAddr,      g_ctxAtom.size)
  , (gStackAddr,    g_stackAtom.size)
  , (gOutAddr,      g_outAtom.size) ]

private theorem goroutinePipe_carve_disjoint :
    rangesDisjointIn goroutinePipeCarveRanges STACK_BASE_MIN = true := by
  exact_refl_true

/-! ## 2. Whole-Binary `ElfBridge` Link Theorem -/

/-- Whole-binary multi-threaded panic-freedom for `goroutine_pipe_c.elf`. -/
public theorem goroutinePipe_panicFree :
    CaseStudies.MiniThreadRT.GoroutinePipePanicFreeStmt := by
  obtain ⟨img, hparse, hentry, hbrk⟩ := goroutinePipe_parse_ok
  refine mt_elf_partial_adequacy_loadState_cpu (Extra := PipeExtra) MtCpuPre .gib64 hparse hbrk ?_
  intro cpu inputs s0 hcpu hvalid _hauxv hload
  rw [hentry]
  have hprops := elfLoadState_state_props hvalid hbrk hload
  have hsp16 : s0.sp.toNat % 16 = 0 := hprops.2.2.2.1
  have hstk_avail : 112 ≤ s0.sp.toNat - (inputs.init.stackTop.toNat - inputs.init.stackSize) := by
    have := hprops.2.2.2.2.1; omega
  have hhdr := goroutinePipe_hdr_eq
  have hsl_read   : goroutinePipeMtReadStdinLimitSlice = (goroutinePipeBytes.drop 0x1f4).take mt_read_stdin_limitAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_start  : goroutinePipeStartSlice            = (goroutinePipeBytes.drop 0x230).take startAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_memeq  : goroutinePipeMtMemeqSlice          = (goroutinePipeBytes.drop 0x240).take mt_memeqAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_lock   : goroutinePipeMtMutexLockSlice      = (goroutinePipeBytes.drop 0x26c).take mt_mutex_lockAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_unlock : goroutinePipeMtMutexUnlockSlice    = (goroutinePipeBytes.drop 0x27c).take mt_mutex_unlockAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_init   : goroutinePipeMtChanInitSlice       = (goroutinePipeBytes.drop 0x284).take mt_chan_initAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_send   : goroutinePipeMtChanSendSlice       = (goroutinePipeBytes.drop 0x298).take mt_chan_sendAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_recv   : goroutinePipeMtChanRecvSlice       = (goroutinePipeBytes.drop 0x36c).take mt_chan_recvAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_close  : goroutinePipeMtChanCloseSlice      = (goroutinePipeBytes.drop 0x444).take mt_chan_closeAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_spawn  : goroutinePipeMtSpawnSlice          = (goroutinePipeBytes.drop 0x48c).take mt_spawnAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_prod   : goroutinePipeProducerFnSlice       = (goroutinePipeBytes.drop 0x4d4).take producer_fnAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have hsl_main   : goroutinePipeCMainSlice            = (goroutinePipeBytes.drop 0x554).take c_mainAtom.bytes.length :=
    goroutinePipe_slice_eq (by simp) (by decide +kernel)
  have realOf : ∀ {off : Nat} {a : CodeAtom} {sl : List (BitVec 8)},
      checkPhdrSliceCodeAtom goroutinePipeHdrBytes off a pl sl = true →
      codeAtomRealizesSlice a pl sl = true := fun h => by
    unfold checkPhdrSliceCodeAtom at h; simp only [Bool.and_eq_true] at h; exact h.2
  have hreal_read   := realOf goroutinePipe_mt_read_stdin_limit_slice_ok
  have hreal_start  := realOf goroutinePipe_start_slice_ok
  have hreal_memeq  := realOf goroutinePipe_mt_memeq_slice_ok
  have hreal_lock   := realOf goroutinePipe_mt_mutex_lock_slice_ok
  have hreal_unlock := realOf goroutinePipe_mt_mutex_unlock_slice_ok
  have hreal_init   := realOf goroutinePipe_mt_chan_init_slice_ok
  have hreal_send   := realOf goroutinePipe_mt_chan_send_slice_ok
  have hreal_recv   := realOf goroutinePipe_mt_chan_recv_slice_ok
  have hreal_close  := realOf goroutinePipe_mt_chan_close_slice_ok
  have hreal_spawn  := realOf goroutinePipe_mt_spawn_slice_ok
  have hreal_prod   := realOf goroutinePipe_producer_fn_slice_ok
  have hreal_main   := realOf goroutinePipe_c_main_slice_ok
  have hprodSpec : ProducerAtomSpec producer_fnAtom g_chAtomId pl goroutinePipeProducerFnSlice :=
    { real := hreal_prod
      bytes := by decide +kernel
      relocs := by decide +kernel
      addr := by decide
      gCh := by decide
      sendSym := by decide
      closeSym := by decide
      sendDef := by decide
      closeDef := by decide
      sendVen := by decide
      closeVen := by decide }
  have hmainSpec : CMainAtomSpec c_mainAtom mainDataIds pl goroutinePipeCMainSlice :=
    { real := hreal_main
      bytes := by decide +kernel
      relocs := by decide +kernel
      addr := by decide
      gData := by decide
      gCh := by decide
      gChBuf := by decide
      gCtx := by decide
      prodTarget := by decide
      gStackTopRes := by decide
      gOut := by decide
      readSym := by decide
      chanInitSym := by decide
      spawnSym := by decide
      chanRecvSym := by decide
      memeqSym := by decide
      readDef := by decide
      chanInitDef := by decide
      spawnDef := by decide
      chanRecvDef := by decide
      memeqDef := by decide
      readVen := by decide
      chanInitVen := by decide
      spawnVen := by decide
      chanRecv1Ven := by decide
      chanRecv2Ven := by decide
      memeqVen := by decide }
  mt_start as ⟨hFull, ⟨#hCpu, ⟨hSingle, ⟨#hEr, hEx⟩⟩⟩⟩
  mt_modintro
  -- Weaken `MtPanicFreeExitPhi` to `ElfPartialRunsTo`'s termination predicate
  mt_apply (wpStop_mono (Extra := PipeExtra) (prog := Program.pureMem)
    (stop1 := termStop MtPanicFreeExitPhi)
    (fun _ _ ⟨term, hterm, hphi⟩ => ⟨term, hterm, by
      cases term with
      | exited out => exact ⟨hphi, trivial⟩
      | oom _ => exact hphi⟩) mainTid ⊤ startPc)
  mt_apply (entails_cut (loadState_fullStateFragAtConc_extract_with_stdin (Extra := PipeExtra) .gib64 hvalid hbrk hload))
  mt_splitl [hFull]; · mt_exact hFull
  mt_intro hExt
  mt_cases hExt as ⟨hR, ⟨hTp, ⟨hSas, ⟨hSm, ⟨_, ⟨hIn, ⟨hOutS, ⟨hErrS, ⟨hFs, hPool⟩⟩⟩⟩⟩⟩⟩⟩⟩
  rw [mtMemPool_split_at_bound s0.mem STACK_BASE_MIN]
  mt_cases hPool as ⟨hLo, hHi⟩
  mt_apply (entails_cut (loadState_mainStack_ptsToBytes (Extra := PipeExtra) hvalid hbrk hload 112 hstk_avail))
  mt_splitl [hHi]; · mt_exact hHi
  mt_intro hMStk
  mt_apply (entails_cut (mtMemPool_carve_below (Extra := PipeExtra) (m := s0.mem) (bound := STACK_BASE_MIN)
    (by decide) goroutinePipe_carve_disjoint))
  mt_splitl [hLo]; · mt_exact hLo
  mt_intro hCarved
  simp only [goroutinePipeCarveRanges, List.map_cons, List.map_nil, sepBigMt_cons, sepBigMt_nil]
  mt_cases hCarved as ⟨pRead, ⟨pStart, ⟨pMemeq, ⟨pLock, ⟨pUnlock, ⟨pInit, ⟨pSend, ⟨pRecv, ⟨pClose,
    ⟨pSpawn, ⟨pProd, ⟨pMain, ⟨pCh, ⟨pData, ⟨pChBuf, ⟨pCtx, ⟨pWStk, ⟨pOut, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  -- Extract persistent code fragments for all runtime atoms and program atoms
  have hRead_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_read   goroutinePipe_mt_read_stdin_limit_slice_ok
  have hStart_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_start  goroutinePipe_start_slice_ok
  have hMemeq_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_memeq  goroutinePipe_mt_memeq_slice_ok
  have hLock_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_lock   goroutinePipe_mt_mutex_lock_slice_ok
  have hUnlock_c := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_unlock goroutinePipe_mt_mutex_unlock_slice_ok
  have hInit_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_init   goroutinePipe_mt_chan_init_slice_ok
  have hSend_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_send   goroutinePipe_mt_chan_send_slice_ok
  have hRecv_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_recv   goroutinePipe_mt_chan_recv_slice_ok
  have hClose_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_close  goroutinePipe_mt_chan_close_slice_ok
  have hSpawn_c  := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_spawn  goroutinePipe_mt_spawn_slice_ok
  have hProd_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_prod   goroutinePipe_producer_fn_slice_ok
  have hMain_c   := mtMemPool_of_checkPhdrSliceCodeAtom (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr hsl_main   goroutinePipe_c_main_slice_ok
  have hCh_b     := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_ch_bss_ok
  have hData_b   := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_data_bss_ok
  have hChBuf_b  := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_ch_buf_bss_ok
  have hCtx_b    := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_ctx_bss_ok
  have hWStk_b   := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_stack_bss_ok
  have hOut_b    := mtMemPool_of_checkPhdrBssDataAtom   (Extra := PipeExtra) (ePhnum := 5) hparse hload hhdr goroutinePipe_g_out_bss_ok
  have ha_read   : pl.atomAddr mt_read_stdin_limitAtom.id = readStdinPc   := by decide
  have ha_start  : pl.atomAddr startAtom.id               = startPc       := by decide
  have ha_memeq  : pl.atomAddr mt_memeqAtom.id            = memeqPc       := by decide
  have ha_lock   : pl.atomAddr mt_mutex_lockAtom.id       = mutexLockPc   := by decide
  have ha_unlock : pl.atomAddr mt_mutex_unlockAtom.id     = mutexUnlockPc := by decide
  have ha_init   : pl.atomAddr mt_chan_initAtom.id        = chanInitPc    := by decide
  have ha_send   : pl.atomAddr mt_chan_sendAtom.id        = chanSendPc    := by decide
  have ha_recv   : pl.atomAddr mt_chan_recvAtom.id        = chanRecvPc    := by decide
  have ha_close  : pl.atomAddr mt_chan_closeAtom.id       = chanClosePc   := by decide
  have ha_spawn  : pl.atomAddr mt_spawnAtom.id            = spawnPc       := by decide
  rw [ha_read]   at hRead_c
  rw [ha_start]  at hStart_c
  rw [ha_memeq]  at hMemeq_c
  rw [ha_lock]   at hLock_c
  rw [ha_unlock] at hUnlock_c
  rw [ha_init]   at hInit_c
  rw [ha_send]   at hSend_c
  rw [ha_recv]   at hRecv_c
  rw [ha_close]  at hClose_c
  rw [ha_spawn]  at hSpawn_c
  rw [show pl.atomAddr producer_fnAtom.id = prodPc     by decide] at hProd_c
  rw [show pl.atomAddr c_mainAtom.id      = cMainPc    by decide] at hMain_c
  rw [show pl.atomAddr g_chAtom.id        = gChAddr    by decide] at hCh_b
  rw [show pl.atomAddr g_dataAtom.id      = gDataAddr  by decide] at hData_b
  rw [show pl.atomAddr g_ch_bufAtom.id    = gChBufAddr by decide] at hChBuf_b
  rw [show pl.atomAddr g_ctxAtom.id       = gCtxAddr   by decide] at hCtx_b
  rw [show pl.atomAddr g_stackAtom.id     = gStackAddr by decide] at hWStk_b
  rw [show pl.atomAddr g_outAtom.id       = gOutAddr   by decide] at hOut_b
  rw [hRead_c, hStart_c, hMemeq_c, hLock_c, hUnlock_c, hInit_c, hSend_c, hRecv_c, hClose_c, hSpawn_c,
      hProd_c, hMain_c, hCh_b, hData_b, hChBuf_b, hCtx_b, hWStk_b, hOut_b]
  mt_cases pRead   as ⟨#pReadF, _⟩
  mt_cases pStart  as ⟨#pStartF, _⟩
  mt_cases pMemeq  as ⟨#pMemeqF, _⟩
  mt_cases pLock   as ⟨#pLockF, _⟩
  mt_cases pUnlock as ⟨#pUnlockF, _⟩
  mt_cases pInit   as ⟨#pInitF, _⟩
  mt_cases pSend   as ⟨#pSendF, _⟩
  mt_cases pRecv   as ⟨#pRecvF, _⟩
  mt_cases pClose  as ⟨#pCloseF, _⟩
  mt_cases pSpawn  as ⟨#pSpawnF, _⟩
  mt_cases pProd   as ⟨#hProd, _⟩
  mt_cases pMain   as ⟨#hMain, _⟩
  -- Discharge `(miniThreadRTImpl goroutinePipeAddrs).RuntimeCode` via `runtimeCode_of_atoms`
  let rt := miniThreadRTImpl (Extra := PipeExtra) goroutinePipeAddrs
  have hStartSlot := mtStartSlot_of_codeAtom (Extra := PipeExtra) (sym := "c_main")
    hreal_start (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide) (by decide)
  rw [ha_start, show pl.symAddr "c_main" = cMainPc by decide] at hStartSlot
  have hReadSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.readStdinLimit)
    hreal_read (by decide) (by decide +kernel) (by decide +kernel)
  rw [ha_read] at hReadSlot
  have hSpawnSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.spawn)
    hreal_spawn (by decide) (by decide +kernel) (by decide +kernel)
  rw [ha_spawn] at hSpawnSlot
  have hMemeqSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.memeq)
    hreal_memeq (by decide) (by decide +kernel) (by decide +kernel)
  rw [ha_memeq] at hMemeqSlot
  have hLockSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.mutexLock)
    hreal_lock (by decide) (by decide +kernel) (by decide +kernel)
  rw [ha_lock] at hLockSlot
  have hUnlockSlot := mtCodeSlot_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.mutexUnlock)
    hreal_unlock (by decide) (by decide +kernel) (by decide +kernel)
  rw [ha_unlock] at hUnlockSlot
  have hInitSlot := mtCodeSlotBound_of_noReloc_codeAtom (Extra := PipeExtra) (ws := MtImplWords.chanInit) (n := 20)
    hreal_init (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [ha_init] at hInitSlot
  have hSendSlot := mtChanSendSlot_of_codeAtom (Extra := PipeExtra)
    hreal_send hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [ha_send, ha_lock, ha_unlock] at hSendSlot
  have hRecvSlot := mtChanRecvSlot_of_codeAtom (Extra := PipeExtra)
    hreal_recv hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [ha_recv, ha_lock, ha_unlock] at hRecvSlot
  have hCloseSlot := mtChanCloseSlot_of_codeAtom (Extra := PipeExtra)
    hreal_close hreal_lock hreal_unlock
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  rw [ha_close, ha_lock, ha_unlock] at hCloseSlot
  have hBuildRt :
      Iris.BI.Entails
        (BIBase.sep (mtCpuLse (Extra := PipeExtra))
        (BIBase.sep (ownMtFrag (Extra := PipeExtra) (atTid mainTid (fragCodeAt startPc goroutinePipeStartSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt readStdinPc goroutinePipeMtReadStdinLimitSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt spawnPc goroutinePipeMtSpawnSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt memeqPc goroutinePipeMtMemeqSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt mutexLockPc goroutinePipeMtMutexLockSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt mutexUnlockPc goroutinePipeMtMutexUnlockSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt chanInitPc goroutinePipeMtChanInitSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt chanSendPc goroutinePipeMtChanSendSlice)))
        (BIBase.sep (ownMtFrag (atTid mainTid (fragCodeAt chanRecvPc goroutinePipeMtChanRecvSlice)))
                    (ownMtFrag (atTid mainTid (fragCodeAt chanClosePc goroutinePipeMtChanCloseSlice)))))))))))))
        rt.RuntimeCode := by
    refine Iris.BI.Entails.trans ?_ (runtimeCode_of_atoms (Extra := PipeExtra) goroutinePipeAddrs)
    rw [mtRuntimeCodeFromAtoms_eq]
    simp only [goroutinePipeAddrs, mtOptCode_none, mtOptCodeBound_none,
      mtOptSortU64Slot_none, mtOptCondWaitSlot_none, mtOptBarrierWaitSlot_none,
      mt_emp_sep_eq, mt_sep_emp_eq]
    mt_start as ⟨#hLse, ⟨#hs, ⟨#hr, ⟨#hsp, ⟨#hm, ⟨#hl, ⟨#hu, ⟨#hi, ⟨#hse, ⟨#hre, #hcl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    mt_splitl []; · mt_exact hLse
    mt_splitl []
    · mt_splitl []; · mt_apply hStartSlot; mt_exact hs
      mt_splitl []; · mt_apply hReadSlot; mt_exact hr
      mt_splitl []; · mt_apply hSpawnSlot; mt_exact hsp
      mt_apply hMemeqSlot; mt_exact hm
    mt_splitl []
    · mt_splitl []; · mt_apply hLockSlot; mt_exact hl
      mt_apply hUnlockSlot; mt_exact hu
    mt_splitl []; · mt_apply hInitSlot; mt_exact hi
    mt_splitl []
    · mt_apply hSendSlot
      mt_splitl []; · mt_exact hse
      mt_splitl []; · mt_exact hl
      mt_exact hu
    mt_splitl []
    · mt_apply hRecvSlot
      mt_splitl []; · mt_exact hre
      mt_splitl []; · mt_exact hl
      mt_exact hu
    mt_apply hCloseSlot
    mt_splitl []; · mt_exact hcl
    mt_splitl []; · mt_exact hl
    mt_exact hu
  mt_apply (entails_cut hBuildRt)
  mt_splitl []
  · mt_splitl []; · mt_apply (mtCpuLse_of_profile (Extra := PipeExtra) hcpu.2); mt_exact hCpu
    mt_splitl []; · mt_exact pStartF
    mt_splitl []; · mt_exact pReadF
    mt_splitl []; · mt_exact pSpawnF
    mt_splitl []; · mt_exact pMemeqF
    mt_splitl []; · mt_exact pLockF
    mt_splitl []; · mt_exact pUnlockF
    mt_splitl []; · mt_exact pInitF
    mt_splitl []; · mt_exact pSendF
    mt_splitl []; · mt_exact pRecvF
    mt_exact pCloseF
  mt_intro #hRt
  -- Compose sealed `rt.start_spec_panicFree` with parametric `c_main_spec rt`
  mt_apply (rt.start_spec_panicFree (rb := elfInitMachineRegs s0.sp))
  mt_splitl []; · mt_exact hRt
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_intro hR hExitTail
  mt_apply (c_main_spec rt
    (rb := { elfInitMachineRegs s0.sp with x30 := startPc + 4#64 })
    (stdin := inputs.stdin) (stkBs := List.replicate 112 0#8)
    hprodSpec hmainSpec
    (by simpa [elfInitMachineRegs, AtomSep.Process.initMachineRegs] using hsp16) (by simp))
  mt_splitl []; · mt_exact hProd
  mt_splitl []; · mt_exact hMain
  mt_splitl []; · mt_exact hRt
  mt_splitl [hSingle]; · mt_exact hSingle
  mt_splitl []; · mt_exact hEr
  mt_splitl [hR]; · mt_exact hR
  mt_splitl [hEx]; · mt_exact hEx
  mt_splitl [hTp]; · mt_exact hTp
  mt_splitl [hSas]; · mt_exact hSas
  mt_splitl [hSm]; · mt_exact hSm
  mt_splitl [hIn]; · mt_exact hIn
  mt_splitl [hMStk]; · dsimp only [elfInitMachineRegs, AtomSep.Process.initMachineRegs]; mt_exact hMStk
  mt_splitl [pCh]; · mt_exact pCh
  mt_splitl [pData]; · mt_exact pData
  mt_splitl [pChBuf]; · mt_exact pChBuf
  mt_splitl [pCtx]; · mt_exact pCtx
  mt_splitl [pWStk]; · mt_exact pWStk
  mt_splitl [pOut]; · mt_exact pOut
  mt_intro %rb' hR'
  mt_specialize hExitTail with %rb' %([] : List (BitVec 8)) %(.own 1) %(initFsState inputs).entries hR' hOutS hErrS hFs
  mt_exact hExitTail

end CaseStudies.MiniThreadRT.Proofs.Programs.GoroutinePipe
